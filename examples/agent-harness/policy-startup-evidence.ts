import assert from 'node:assert/strict'
import {
  mkdir,
  mkdtemp,
  open,
  readFile,
  realpath,
  rm,
  writeFile,
  type FileHandle,
} from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { DatabaseSync } from 'node:sqlite'
import { setImmediate } from 'node:timers/promises'
import {
  callback,
  defineComponent,
  defineService,
  operation,
  published,
  select,
  type ComponentHandle,
  type LifecycleTraceEvent,
} from 'cordis-safe'
import { createManagedHarness, Tools } from './app.ts'
import {
  denied,
  digester,
  reader,
  value,
  type Agent,
  type AgentConfig,
  type Job,
  type Outcome,
} from './domain.ts'
import { createNativeHarness } from './native.ts'

type Revision = { readonly revision: number; readonly allowed: readonly string[] }
type Guard = { revision(): number; permit(name: string): boolean }
type Candidate = 'blue' | 'green'
type PolicySource = ReturnType<typeof openPolicySource>
type PolicyState = ReturnType<typeof policyState>
type ManagedHarness = Awaited<ReturnType<typeof createManagedHarness>>

const Policy = defineService('versioned workspace policy', {
  snapshot: published<Revision>(),
  edit: operation<(revision?: number) => number>(),
})
const StartupPolicy = select(Policy, { startup: ['snapshot'] })
const PolicyEditor = select(Policy, { invoke: ['edit'] })
const PolicyAdmin = defineService('workspace policy administration', {
  edit: callback<[], number | undefined, number>(),
})
const CompiledPolicy = defineService('compiled workspace allow-list', {
  revision: operation<Guard['revision']>(),
  permit: operation<Guard['permit']>(),
})
const Pipeline = select(Tools, { activate: ['pipeline'] })

const missingPolicy = denied('workspace policy not ready')
const refuseTool = denied('workspace policy')
const unguarded = (job: Job) => job.policyRevision === undefined
const fallbackOrder = { key: 'require-prepared-policy', priority: 150 }
const indexOrder = { key: 'compiled-workspace-policy', priority: 200 }

function openPolicySource(file: string, release: number) {
  const db = new DatabaseSync(file)
  try {
    const selection = db.prepare('SELECT revision, allowed FROM policies WHERE release = ?')
    const update = db.prepare('UPDATE policies SET revision = ?, allowed = ? WHERE release = ?')
    const current = () => {
      const row = selection.get(release)
      assert.ok(row)
      return {
        revision: Number(row.revision),
        allowed: JSON.parse(String(row.allowed)) as string[],
      }
    }
    return {
      snapshot: current(),
      edit(revision?: number) {
        if (revision !== undefined) update.run(revision, JSON.stringify(['digest']), release)
        return current().revision
      },
      close: () => db.close(),
    }
  } catch (error) {
    db.close()
    throw error
  }
}

function policyState(directory: string) {
  return {
    directory,
    reads: [] as [Candidate, number][],
    lifecycle: [] as string[],
    staleEntered: Promise.withResolvers<AbortSignal>(),
    late: Promise.withResolvers<void>(),
    upgraded: Promise.withResolvers<void>(),
    staleReadDenied: false,
  }
}

function waitForAbort(signal: AbortSignal): Promise<void> {
  if (signal.aborted) return Promise.resolve()
  return new Promise((resolve) => signal.addEventListener('abort', () => resolve(), { once: true }))
}

async function buildIndex(
  state: PolicyState,
  owner: Candidate,
  revision: Revision,
  signal: AbortSignal,
) {
  if (owner === 'green' && revision.revision === 1) {
    state.staleEntered.resolve(signal)
    await state.late.promise
    // A host driver can finish after cancellation. The receiving scope owns compensation.
  } else {
    signal.throwIfAborted()
  }
  const identity = owner + ':' + revision.revision
  const path = join(state.directory, owner + '-' + revision.revision + '.json')
  const file = await open(path, 'wx+')
  try {
    await file.writeFile(JSON.stringify(revision))
    const indexed = JSON.parse(await readFile(path, 'utf8')) as Revision
    assert.equal(JSON.stringify(indexed), JSON.stringify(revision))
    state.lifecycle.push('open:' + identity)
    return { file, path, identity, indexed }
  } catch (error) {
    await file.close()
    await rm(path, { force: true })
    throw error
  }
}

type IndexLease = Awaited<ReturnType<typeof buildIndex>>

async function releaseIndex(state: PolicyState, lease: IndexLease) {
  await lease.file.close()
  await rm(lease.path)
  state.lifecycle.push('close:' + lease.identity)
}

function makeGuard(file: FileHandle, index: Revision): Guard {
  return {
    revision() {
      assert.ok(file.fd >= 0, 'accepted policy generation still owns its index')
      return index.revision
    },
    permit: (name) => index.allowed.includes(name),
  }
}

async function enforce<Result>(
  guard: Guard,
  job: Job,
  forward: (job: Job) => Promise<Result>,
  refused: Result,
): Promise<Result> {
  const revision = guard.revision()
  if (!guard.permit(job.name)) return refused
  const result = await forward({ ...job, policyRevision: revision })
  assert.equal(guard.revision(), revision)
  return result
}

const GuardFallback = defineComponent(
  { name: 'required compiled policy', requires: [Pipeline] },
  (ctx) => {
    ctx
      .use(Pipeline)
      .pipeline('tool', fallbackOrder, (job, next) => (unguarded(job) ? value(missingPolicy) : next()))
  },
)

const Admin = defineComponent(
  { name: 'policy admin', requires: [PolicyEditor], exports: [PolicyAdmin] },
  (ctx) => {
    ctx.provide(PolicyAdmin)
    ctx.use(PolicyAdmin).edit((revision, scope) => scope.use(PolicyEditor).edit(revision))
  },
)

function sourceComponent(name: string, release: number) {
  return defineComponent(
    { name, exports: [{ service: Policy, priority: release }] },
    (ctx, file: string) => {
      const source = ctx.acquire({
        acquire: () => openPolicySource(file, release),
        release: (source) => source.close(),
      })
      ctx.provide(Policy, { snapshot: source.snapshot, edit: source.edit })
    },
  )
}

const InitialPolicy = sourceComponent('policy source v1', 1)
const ReplacementPolicy = sourceComponent('policy source v2', 2)

function compilerComponent(owner: Candidate) {
  return defineComponent(
    {
      name: owner + ' workspace policy compiler',
      requires: [Pipeline, StartupPolicy],
      provides: [CompiledPolicy],
    },
    (ctx, state: PolicyState) => {
      ctx.start(async (startup) => {
        const revision = startup.read(StartupPolicy).snapshot
        state.reads.push([owner, revision.revision])
        let index
        try {
          index = await startup.acquire({
            acquire: (signal) => buildIndex(state, owner, revision, signal),
            release: (lease) => releaseIndex(state, lease),
          })
        } catch (error) {
          if (owner === 'green' && startup.signal.aborted) {
            assert.throws(() => startup.read(StartupPolicy).snapshot)
            state.staleReadDenied = true
          }
          throw error
        }
        startup.provide(CompiledPolicy, makeGuard(index.file, index.indexed))
        if (owner === 'green' && revision.revision === 2) state.upgraded.resolve()
      })
      ctx
        .use(Pipeline)
        .pipeline('tool', indexOrder, (job, next, scope) =>
          enforce(scope.use(CompiledPolicy), job, next, value(refuseTool)),
        )
    },
  )
}

const Blue = compilerComponent('blue')
const Green = compilerComponent('green')

type PolicyEngine = {
  agent: Agent
  edit(revision: number): Promise<number>
  beginGreen(): void
  replaceSource(): Promise<void>
  awaitGreen(): Promise<void>
  close(): Promise<void>
}

async function awaitPublication(harness: ManagedHarness) {
  for (let turn = 0; turn < 25; turn++) {
    if (
      harness.runtime
        .inspect()
        .instances.some(
          ({ component, phase }) =>
            component === 'green workspace policy compiler' && phase === 'active',
        )
    )
      return
    await setImmediate()
  }
  assert.fail('staged green policy did not become active')
}

async function openManagedPolicy(
  config: AgentConfig,
  state: PolicyState,
  file: string,
): Promise<PolicyEngine> {
  const harness = await createManagedHarness(config, {
    traceLifecycle: true,
    extensions: [InitialPolicy, ReplacementPolicy, Admin, GuardFallback, Blue, Green],
  })
  const runtime = harness.runtime
  const installed = [
    runtime.install(InitialPolicy, file),
    runtime.install(Admin, undefined),
    runtime.install(GuardFallback, undefined),
  ]
  const blue = runtime.install(Blue, state)
  installed.push(blue)
  let drainBlue: Promise<void> | undefined
  let replacement: ComponentHandle | undefined
  await runtime.settle()
  const initial = runtime
    .inspect()
    .instances.find(({ component }) => component === 'blue workspace policy compiler')
  if (initial?.phase !== 'active') {
    throw new Error('initial policy failed to publish', { cause: initial?.failure })
  }
  return {
    agent: harness,
    async edit(revision) {
      const result = await runtime.bind(PolicyAdmin).edit(revision)
      assert.equal(result.kind, 'value')
      return result.value
    },
    beginGreen() {
      installed.push(runtime.install(Green, state))
    },
    async replaceSource() {
      replacement = runtime.install(ReplacementPolicy, file)
      drainBlue = runtime.dispose(blue)
    },
    async awaitGreen() {
      await state.upgraded.promise
      await awaitPublication(harness)
    },
    async close() {
      try {
        await drainBlue
        for (const handle of installed.reverse()) await runtime.dispose(handle)
        if (replacement) await runtime.dispose(replacement)
      } finally {
        await harness.close()
      }
    },
  }
}

async function openNativePolicy(
  config: AgentConfig,
  state: PolicyState,
  file: string,
): Promise<PolicyEngine> {
  const harness = await createNativeHarness(config)
  const { context, mountLayer } = harness
  type Source = { lease: PolicySource; epoch: number }
  const sources: (() => Promise<void>)[] = []
  async function source(epoch: number): Promise<Source> {
    let lease!: PolicySource
    const scope = context.isolate('startupPolicySource', Symbol())
    const fiber = scope.use((ctx) => {
      lease = openPolicySource(file, epoch)
      ctx.effect(() => lease.close)
      ctx.provide('startupPolicySource', lease)
    })
    await fiber
    sources.push(async () => {
      await fiber.dispose()
    })
    return { lease, epoch }
  }

  let current = await source(1)
  const fallback = await mountLayer({
    ...fallbackOrder,
    apply: async (job, next) => (unguarded(job) ? missingPolicy : next()),
  })
  const scopeForGreen = new AbortController()
  const available = new Set<() => Promise<void>>()
  async function compile(owner: Candidate, captured: Source, signal: AbortSignal) {
    // Capture committed data before waiting. Never read the mutable SQL row here.
    const revision = structuredClone(captured.lease.snapshot)
    state.reads.push([owner, revision.revision])
    const lease = await buildIndex(state, owner, revision, signal)
    if (captured !== current || signal.aborted) {
      state.staleReadDenied = true
      await releaseIndex(state, lease)
      return
    }

    const guard = makeGuard(lease.file, lease.indexed)
    const held = new Set<Promise<Outcome>>()
    const detach = await mountLayer({
      ...indexOrder,
      apply(job, next) {
        const call = enforce(guard, job, next, refuseTool)
        held.add(call)
        return call.finally(() => {
          held.delete(call)
        })
      },
    })
    const close = async () => {
      if (!available.delete(close)) return
      await detach()
      await Promise.allSettled(held)
      await releaseIndex(state, lease)
    }
    available.add(close)
    return close
  }
  const blue = await compile('blue', current, new AbortController().signal)
  assert.ok(blue)
  let warming: Promise<void> | undefined
  let draining: Promise<void> | undefined
  return {
    agent: harness,
    async edit(revision) {
      return current.lease.edit(revision)
    },
    beginGreen() {
      warming = (async () => {
        await compile('green', current, scopeForGreen.signal)
        assert.equal(current.epoch, 2)
        await compile('green', current, new AbortController().signal)
        state.upgraded.resolve()
      })()
    },
    async replaceSource() {
      current = await source(2)
      draining = blue()
      scopeForGreen.abort()
    },
    async awaitGreen() {
      await warming
    },
    async close() {
      try {
        await Promise.all([warming, draining])
        for (const release of available) await release()
        await fallback()
        for (const release of sources.reverse()) await release()
      } finally {
        await harness.close()
      }
    },
  }
}

function seedPolicy(file: string) {
  const db = new DatabaseSync(file)
  try {
    db.exec(
      'CREATE TABLE policies (release INTEGER PRIMARY KEY, revision INTEGER NOT NULL, allowed TEXT NOT NULL)',
    )
    const insert = db.prepare('INSERT INTO policies VALUES (?, ?, ?)')
    insert.run(1, 1, JSON.stringify(['read']))
    insert.run(2, 2, JSON.stringify(['digest']))
  } finally {
    db.close()
  }
}

async function exercisePolicy(openEngine: typeof openManagedPolicy) {
  const directory = await realpath(await mkdtemp(join(tmpdir(), 'cordis-policy-warmup-')))
  const filesystem = join(directory, 'workspace')
  const database = join(directory, 'sessions.sqlite')
  const rules = join(directory, 'config.sqlite')
  await mkdir(filesystem)
  const content = 'release qualification\n'
  await writeFile(join(filesystem, 'review.txt'), content)
  seedPolicy(rules)
  const state = policyState(directory)
  const actions: string[] = []
  const engine = await openEngine({ filesystem, database, actions }, state, rules)
  const { agent } = engine
  const trace: LifecycleTraceEvent[] = []
  const checkpoints: Record<string, number> = {}
  function mark(label: string) {
    for (const event of agent.trace()) trace.push(event)
    checkpoints[label] = trace.length
  }

  const cleanup: (() => Promise<void>)[] = []
  const heldEntered = Promise.withResolvers<string>()
  const resumeHeld = Promise.withResolvers<void>()
  const outcomes: Outcome[] = []
  let held: Promise<Outcome> | undefined
  try {
    for (const tool of [reader, digester]) {
      cleanup.push(await agent.mount(tool))
      cleanup.push(await agent.rule(tool.name, { allow: true, byteLimit: 1024 }, 1))
    }
    assert.deepEqual(state.reads, [['blue', 1]])
    held = agent.run('old', 'read review.txt', { entered: heldEntered, resume: resumeHeld.promise })
    assert.equal(await Promise.race([heldEntered.promise, held]), 'reader-blue')
    assert.equal(await engine.edit(99), 99)
    engine.beginGreen()
    const signal = await state.staleEntered.promise
    assert.deepEqual(state.reads, [
      ['blue', 1],
      ['green', 1],
    ])
    mark('staleHeld')

    await engine.replaceSource()
    await waitForAbort(signal)
    mark('staleClosed')
    outcomes.push(await agent.run('gap', 'digest review.txt'))
    assert.deepEqual(outcomes.at(-1), missingPolicy)
    state.late.resolve()
    await engine.awaitGreen()
    assert.deepEqual(state.reads, [
      ['blue', 1],
      ['green', 1],
      ['green', 2],
    ])
    assert.equal(state.staleReadDenied, true)
    assert.deepEqual(state.lifecycle, ['open:blue:1', 'open:green:1', 'close:green:1', 'open:green:2'])
    mark('freshReady')

    outcomes.push(await agent.run('refused', 'read review.txt'))
    assert.deepEqual(outcomes.at(-1), refuseTool)
    outcomes.push(await agent.run('new', 'digest review.txt'))
    assert.equal(outcomes.at(-1)?.kind, 'done')
    assert.ok(actions.includes('open:new:sha256'))
    assert.ok(!actions.includes('close:old:reader-blue'))
    assert.ok(!state.lifecycle.includes('close:blue:1'))

    resumeHeld.resolve()
    const old = await held
    outcomes.push(old)
    assert.deepEqual(old, { kind: 'done', module: 'reader-blue', output: content })
    assert.deepEqual(
      (await agent.history('old')).map(({ result }) => result),
      [old],
    )
    assert.equal((await agent.history('new'))[0].result.kind, 'done')
  } finally {
    resumeHeld.resolve()
    state.late.resolve()
    await Promise.allSettled([held])
    try {
      for (const dispose of cleanup.reverse()) await dispose()
      await engine.close()
    } finally {
      await rm(directory, { recursive: true, force: true })
    }
  }
  mark('end')
  assert.deepEqual(state.lifecycle, [
    'open:blue:1',
    'open:green:1',
    'close:green:1',
    'open:green:2',
    'close:blue:1',
    'close:green:2',
  ])
  return { actions, outcomes, reads: state.reads, lifecycle: state.lifecycle, trace, checkpoints }
}

function startupPolicyProbes(
  trace: readonly LifecycleTraceEvent[],
  checkpoints: Record<string, number>,
) {
  const reads = trace.flatMap((event, index) =>
    event.kind === 'snapshot-read' ? [{ event, index }] : [],
  )
  assert.equal(reads.length, 3)
  const [blue, stale, current] = reads
  assert.equal(stale.event.provider, blue.event.provider)
  assert.notEqual(stale.event.provider, current.event.provider)
  assert.ok(
    !trace
      .slice(0, current.index)
      .some((event) => event.kind === 'close' && event.generation === stale.event.provider),
    'the former provider is still live while the replacement is selected',
  )
  assert.equal(JSON.parse(stale.event.value).revision, 1)
  assert.equal(JSON.parse(current.event.value).revision, 2)
  assert.ok(
    !trace.some((event) => event.kind === 'publish' && event.generation === stale.event.generation),
  )
  assert.ok(
    !trace.some((event) => event.kind === 'fault' && event.generation === stale.event.generation),
  )
  assert.ok(
    trace.some((event) => event.kind === 'publish' && event.generation === current.event.generation),
  )
  return [
    {
      index: stale.index,
      event: { ...stale.event, value: JSON.stringify({ allowed: ['digest'], revision: 99 }) },
      reason: 'substitute the live mutable SQL row for the sealed policy revision',
    },
    {
      index: checkpoints.staleClosed,
      event: stale.event,
      reason: 'observe the former provider from a startup job after its captured view closed',
    },
    {
      index: current.index,
      event: { ...current.event, provider: stale.event.provider, value: stale.event.value },
      reason: 'use the previous live provider instead of the selected replacement binding',
    },
  ]
}

export async function runAgentStartupPolicyEvidence() {
  const managed = await exercisePolicy(openManagedPolicy)
  const native = await exercisePolicy(openNativePolicy)
  for (const key of ['actions', 'outcomes', 'reads', 'lifecycle'] as const) {
    assert.deepEqual(managed[key], native[key])
  }
  return {
    trace: managed.trace,
    probes: startupPolicyProbes(managed.trace, managed.checkpoints),
    checkpoints: managed.checkpoints,
    managed,
    native,
  }
}
