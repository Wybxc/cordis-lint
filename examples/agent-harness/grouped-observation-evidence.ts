import assert from 'node:assert/strict'
import { once } from 'node:events'
import { mkdtemp, open, readdir, rm, unlink } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { DatabaseSync } from 'node:sqlite'
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  operation,
  priorityRegister,
  select,
  type ComponentHandle,
  type PriorityObservation,
} from 'cordis-safe'
import {
  eventually,
  listenPrompt,
  readGate,
  readPromptDraft,
  type PromptDraft,
  type PromptResponse,
  type PromptSections,
  type ReadGate,
} from './prompt-publication-domain.ts'

type Section = { name: 'review' | 'worktree'; text: string; path: string }
type Policy = { name: 'internal' | 'public' | 'restricted'; disclose: boolean }
const approved: Section = {
  name: 'review',
  text: 'Summarize the audited change.',
  path: 'releases/audit.json',
}
const worktree: Section = {
  name: 'worktree',
  text: 'Summarize without exposing author paths.',
  path: 'drafts/private-review-notes.md',
}
const internal: Policy = { name: 'internal', disclose: true }
const redacted: Policy = { name: 'public', disclose: false }
const restricted: Policy = { name: 'restricted', disclose: false }
const base = 'dsh-ops:repository-tooling:mode-ptc'

function render(section: Section, policy: Policy): PromptResponse {
  return {
    build: section.name + '/' + policy.name,
    sections: [
      [base, section.text],
      [base + ':2', policy.disclose ? 'Source: ' + section.path : 'Source withheld'],
    ],
  }
}

function selected<Value>(observation: PriorityObservation<Value>) {
  assert.equal(observation.kind, 'value')
  return observation.value
}

export function holdCompilation() {
  const entered = Promise.withResolvers<void>()
  return {
    entered,
    resume: Promise.withResolvers<void>(),
    wait() {
      const signal = AbortSignal.timeout(4_000)
      return Promise.race([entered.promise, once(signal, 'abort').then(() => signal.throwIfAborted())])
    },
  }
}
type Pause = ReturnType<typeof holdCompilation>
type IndexAction = readonly [action: 'open' | 'close', index: string]
type Workspace = {
  directory: string
  actions: IndexAction[]
  signals: Map<string, AbortSignal>
  dependentManifest: boolean
  splitPolicy?: Pause
  groupedPolicy?: Pause
  obsolete?: Pause
}

async function openIndex(directory: string, actions: IndexAction[], key: string, rows: PromptSections) {
  const path = join(directory, key + '.sqlite')
  const db = new DatabaseSync(path)
  try {
    db.exec('CREATE TABLE prompt_section (ordinal INTEGER PRIMARY KEY, name TEXT, body TEXT)')
    const insert = db.prepare('INSERT INTO prompt_section VALUES (?, ?, ?)')
    for (const [ordinal, [name, body]] of rows.entries()) insert.run(ordinal, name, body)
    const query = db.prepare('SELECT name, body FROM prompt_section ORDER BY ordinal')
    actions.push(['open', key])
    return {
      read(): PromptSections {
        return query.all().map(({ name, body }) => [String(name), String(body)])
      },
      async close() {
        db.close()
        await unlink(path)
        actions.push(['close', key])
      },
    }
  } catch (error) {
    db.close()
    await unlink(path)
    throw error
  }
}

async function openManifest(workspace: Workspace, index: string, sections: PromptSections) {
  const label = index + '-manifest'
  const path = join(workspace.directory, label + '.json')
  const handle = await open(path, 'wx+')
  workspace.actions.push(['open', label])
  const source = Buffer.from(JSON.stringify(sections))
  async function close() {
    await handle.close()
    await unlink(path)
    workspace.actions.push(['close', label])
  }
  try {
    await handle.writeFile(source)
    return {
      async read(): Promise<PromptSections> {
        const bytes = Buffer.alloc(source.length)
        const result = await handle.read(bytes, 0, bytes.length, 0)
        assert.equal(result.bytesRead, bytes.length)
        return JSON.parse(bytes.toString())
      },
      close,
    }
  } catch (error) {
    await close()
    throw error
  }
}

const Sections = defineService('prompt section catalog', {
  profile: priorityRegister<[key: 'system'], Section>(),
})
const Policies = defineService('prompt citation policy', {
  rule: priorityRegister<[key: 'path'], Policy>(),
})
const SectionRead = select(Sections, { invoke: ['profile'] })
const PolicyRead = select(Policies, { invoke: ['rule'] })
const CachedSections = defineService('SQLite section index', {
  read: operation<() => Promise<Section>>(),
})
const CachedPolicy = defineService('compiled citation policy', {
  read: operation<() => Promise<Policy>>(),
})
const PromptIndex = defineService('SQLite prompt publication', {
  read: operation<(gate?: ReadGate) => Promise<PromptResponse>>(),
})
const Routes = defineService('Agent Harness prompt routes', {
  split: callback<[], undefined, PromptResponse>(),
  grouped: callback<[], ReadGate | undefined, PromptResponse>(),
})

const SectionProvider = defineComponent({ name: 'section provider', exports: [Sections] }, (ctx) => {
  ctx.provide(Sections)
  ctx.use(Sections).profile('system', { value: worktree, priority: 0 })
})
const PolicyProvider = defineComponent({ name: 'policy provider', exports: [Policies] }, (ctx) => {
  ctx.provide(Policies)
  ctx.use(Policies).rule('path', { value: redacted, priority: 0 })
})
const PolicyOverride = defineComponent(
  { name: 'independent citation policy owner', requires: [Policies] },
  (ctx, rule: Policy) => ctx.use(Policies).rule('path', { value: rule, priority: 1 }),
)
const ReviewGroup = defineComponent(
  { name: 'repository review', requires: [Sections, Policies], children: [PolicyOverride] },
  (ctx) => {
    ctx.use(Sections).profile('system', { value: approved, priority: 1 })
    ctx.spawn(PolicyOverride, internal)
  },
)
const Router = defineComponent({ name: 'prompt router', exports: [Routes] }, (ctx) =>
  ctx.provide(Routes),
)
const Split = defineComponent(
  {
    name: 'independent prompt compilers',
    requires: [Routes, SectionRead, PolicyRead],
    provides: [CachedSections, CachedPolicy],
  },
  (ctx, workspace: Workspace) => {
    ctx.derive(
      { service: SectionRead, member: 'profile', keys: ['system'] },
      CachedSections,
      async ({ revision, observation }, attempt) => {
        const { name, text, path } = selected(observation)
        const index = await attempt.acquire({
          acquire: () =>
            openIndex(workspace.directory, workspace.actions, 'sections-' + revision, [
              ['name', name],
              ['text', text],
              ['path', path],
            ]),
          release: (owned) => owned.close(),
        })
        return {
          async read() {
            const [[, name], [, text], [, path]] = index.read()
            assert.ok(name === 'review' || name === 'worktree')
            return { name, text, path }
          },
        }
      },
    )
    ctx.derive(
      { service: PolicyRead, member: 'rule', keys: ['path'] },
      CachedPolicy,
      async ({ observation }) => {
        const rule = selected(observation)
        const gate = rule.name === 'public' ? workspace.splitPolicy : undefined
        if (gate) {
          gate.entered.resolve()
          await gate.resume.promise
        }
        return {
          async read() {
            return rule
          },
        }
      },
    )
    ctx.use(Routes).split(async (_, scope) => {
      const [sections, rule] = await Promise.all([
        scope.use(CachedSections).read(),
        scope.use(CachedPolicy).read(),
      ])
      return render(sections, rule)
    })
  },
)
const Grouped = defineComponent(
  {
    name: 'grouped prompt compiler',
    requires: [Routes, SectionRead, PolicyRead],
    provides: [PromptIndex],
  },
  (ctx, workspace: Workspace) => {
    ctx.derive(
      [
        { service: SectionRead, member: 'profile', keys: ['system'] },
        { service: PolicyRead, member: 'rule', keys: ['path'] },
      ],
      PromptIndex,
      async ({ revision, observations: [section, policy] }, attempt) => {
        const rule = selected(policy)
        const rendered = render(selected(section), rule)
        const key = 'prompt-' + revision
        const manifest = workspace.dependentManifest
          ? await attempt.acquire({
              acquire: () => openManifest(workspace, key, rendered.sections),
              release: (owned) => owned.close(),
            })
          : undefined
        const index = await attempt.acquire({
          async acquire(signal) {
            const owned = await openIndex(
              workspace.directory,
              workspace.actions,
              key,
              manifest ? await manifest.read() : rendered.sections,
            )
            workspace.signals.set(key, signal)
            const gate =
              rule.name === 'restricted'
                ? workspace.obsolete
                : rule.name === 'public' && revision === 1
                  ? workspace.groupedPolicy
                  : undefined
            if (gate) {
              gate.entered.resolve()
              await gate.resume.promise
            }
            return owned
          },
          async release(owned) {
            try {
              if (manifest) assert.deepEqual(await manifest.read(), rendered.sections)
            } finally {
              await owned.close()
            }
          },
        })
        const draft: PromptDraft = {
          label: rendered.build,
          async read() {
            const sections = index.read()
            if (manifest) assert.deepEqual(await manifest.read(), sections)
            return { build: rendered.build, sections }
          },
          close: index.close,
        }
        return {
          async read(gate) {
            return readPromptDraft(draft, gate)
          },
        }
      },
    )
    ctx.use(Routes).grouped((gate, scope) => scope.use(PromptIndex).read(gate))
  },
)

export async function withGroupedPrompt<Output>(
  dynamic: boolean,
  run: (app: Awaited<ReturnType<typeof assemble>>) => Promise<Output>,
  { dependentManifest = false } = {},
) {
  const directory = await mkdtemp(join(tmpdir(), 'cordis-grouped-prompt-'))
  let app
  try {
    app = await assemble(directory, dynamic, dependentManifest)
    const result = await run(app)
    await app.close()
    assert.deepEqual(await readdir(directory), [])
    const { actions } = app.workspace
    assert.deepEqual(
      actions
        .filter(([action]) => action === 'open')
        .map(([, key]) => key)
        .sort(),
      actions
        .filter(([action]) => action === 'close')
        .map(([, key]) => key)
        .sort(),
    )
    app.capture()
    return {
      ...result,
      actions,
      trace: app.trace,
      reactiveTrace: app.reactiveTrace,
      chronologicalTrace: app.chronologicalTrace,
    }
  } finally {
    try {
      await app?.close()
    } finally {
      await rm(directory, { recursive: true, force: true })
    }
  }
}

async function assemble(directory: string, dynamic: boolean, dependentManifest: boolean) {
  const runtime = createLifecycleRuntime({
    roots: [SectionProvider, PolicyProvider, ReviewGroup, PolicyOverride, Router, Split, Grouped],
    traceChronological: true,
  })
  const workspace: Workspace = {
    directory,
    actions: [],
    signals: new Map(),
    dependentManifest,
    ...(dynamic && {
      splitPolicy: holdCompilation(),
      groupedPolicy: holdCompilation(),
      obsolete: holdCompilation(),
    }),
  }
  const live = new Set<ComponentHandle>()
  function mount<Config>(
    component: Parameters<typeof runtime.install<Config>>[0],
    config: Config,
    instance: number,
  ) {
    const handle = runtime.install(component, config, { instance })
    live.add(handle)
    return handle
  }
  function dispose(handle: ComponentHandle) {
    live.delete(handle)
    return runtime.dispose(handle)
  }
  const trace: ReturnType<typeof runtime.takeLifecycleTrace>[number][] = []
  const reactiveTrace: ReturnType<typeof runtime.takeReactiveTrace>[number][] = []
  const chronologicalTrace: ReturnType<typeof runtime.takeChronologicalTrace>[number][] = []
  function capture() {
    trace.push(...runtime.takeLifecycleTrace())
    reactiveTrace.push(...runtime.takeReactiveTrace())
    chronologicalTrace.push(...runtime.takeChronologicalTrace())
    return chronologicalTrace.length
  }
  const route = runtime.bind(Routes)
  const split = await listenPrompt(async () => selected(await route.split(undefined)))
  let grouped: Awaited<ReturnType<typeof listenPrompt>> | undefined
  let closing: Promise<void> | undefined
  function close() {
    closing ??= (async () => {
      workspace.groupedPolicy?.resume.resolve()
      workspace.splitPolicy?.resume.resolve()
      workspace.obsolete?.resume.resolve()
      try {
        for (const root of [...live].reverse()) await dispose(root)
        assert.deepEqual(runtime.inspect().cleanupFailures, [])
        assert.deepEqual(runtime.inspect().instances, [])
      } finally {
        try {
          await grouped?.close()
        } finally {
          await split.close()
        }
      }
    })()
    return closing
  }
  try {
    grouped = await listenPrompt(async (gate) => {
      const result = await route.grouped(gate)
      assert.notEqual(result.kind, 'conflict')
      return result.kind === 'value' ? result.value : undefined
    })
    mount(SectionProvider, undefined, 10)
    mount(PolicyProvider, undefined, 11)
    const review = dynamic ? mount(ReviewGroup, undefined, 12) : undefined
    mount(Router, undefined, 13)
    mount(Split, workspace, 14)
    const publisher = mount(Grouped, workspace, 15)
    const queuedLatest = capture()
    await runtime.settle()
    return {
      runtime,
      workspace,
      review,
      publisher,
      queuedLatest,
      split,
      grouped,
      restrict: () => mount(PolicyOverride, restricted, 16),
      dispose,
      capture,
      trace,
      reactiveTrace,
      chronologicalTrace,
      close,
    }
  } catch (error) {
    await close()
    throw error
  }
}

const response = (section: Section, rule: Policy) => ({ status: 200, ...render(section, rule) })

async function runDynamic(app: Awaited<ReturnType<typeof assemble>>) {
  const { runtime, workspace, split, grouped, review, capture, chronologicalTrace } = app
  const { splitPolicy, groupedPolicy, obsolete } = workspace
  assert.ok(review && splitPolicy && groupedPolicy && obsolete)
  const heldGate = readGate()
  const checkpoints: Record<string, number> = {}
  const mark = (name: string) => {
    checkpoints[name] = capture()
  }
  const owners = runtime
    .inspect()
    .instances.filter(({ scope }) => scope.at(-1)?.[1] === 12)
    .map(({ generation }) => {
      assert.ok(generation !== undefined)
      return generation
    })
  assert.equal(owners.length, 2)
  const sourceGenerations = () =>
    runtime
      .inspect()
      .instances.filter(({ scope }) => [10, 11].includes(scope[0][1]))
      .map(({ generation }) => generation)
  const original = sourceGenerations()
  const rawSections = runtime.bind(Sections)
  const rawPolicy = runtime.bind(Policies)
  async function current() {
    const [section, policy] = await Promise.all([rawSections.profile('system'), rawPolicy.rule('path')])
    return JSON.parse(JSON.stringify([selected(section), selected(policy)]))
  }
  assert.deepEqual(await current(), [approved, internal])
  assert.deepEqual(await split.get(), response(approved, internal))
  assert.deepEqual(await grouped.get(), response(approved, internal))
  const held = grouped.hold(heldGate)
  try {
    assert.equal(await Promise.race([heldGate.entered.promise, held]), 'review/internal')
    mark('beforeWithdrawal')
    await app.dispose(review)
    await Promise.all([splitPolicy.wait(), groupedPolicy.wait()])
    assert.deepEqual(await current(), [worktree, redacted])
    assert.deepEqual(sourceGenerations(), original)
    const mixed = await eventually(
      split.get,
      (reply) => reply.status === 200 && reply.build === 'worktree/internal',
    )
    assert.deepEqual(mixed, response(worktree, internal))
    const previous = await grouped.get()
    assert.deepEqual(previous, response(approved, internal))
    mark('pendingReplacement')

    groupedPolicy.resume.resolve()
    const published = await eventually(
      grouped.get,
      (reply) => reply.status === 200 && reply.build === 'worktree/public',
    )
    assert.deepEqual(published, response(worktree, redacted))
    assert.deepEqual(await split.get(), mixed)
    assert.ok(!workspace.actions.some(([op, key]) => op === 'close' && key === 'prompt-0'))
    mark('published')
    heldGate.resume.resolve()
    assert.deepEqual(await held, previous)
    await eventually(
      () => workspace.actions.some(([op, key]) => op === 'close' && key === 'prompt-0'),
      Boolean,
    )
    mark('oldDrained')

    splitPolicy.resume.resolve()
    await runtime.settle()
    assert.deepEqual(await split.get(), published)

    const extra = app.restrict()
    await obsolete.wait()
    assert.deepEqual(await current(), [worktree, restricted])
    assert.deepEqual(await grouped.get(), published)
    mark('lateAcquisition')
    await app.dispose(extra)
    await runtime.settle()
    assert.deepEqual(await grouped.get(), published)
    assert.ok(!workspace.actions.some(([op, key]) => op === 'close' && key === 'prompt-2'))
    mark('latestAfterSupersession')
    obsolete.resume.resolve()
    await eventually(
      () => workspace.actions.some(([op, key]) => op === 'close' && key === 'prompt-2'),
      Boolean,
    )
    assert.equal(workspace.signals.get('prompt-2')?.aborted, true)
    assert.deepEqual(await grouped.get(), published)
    assert.deepEqual(await split.get(), published)
    mark('lateCompensated')

    const cut = chronologicalTrace.findIndex(
      (entry, index) =>
        index >= checkpoints.beforeWithdrawal &&
        index < checkpoints.pendingReplacement &&
        entry.kind === 'visibility-cut' &&
        entry.action === 'close' &&
        entry.generations.length === owners.length &&
        owners.every((generation) => entry.generations.includes(generation)),
    )
    assert.ok(cut >= 0)
    const cutEnd = chronologicalTrace.findIndex(
      ({ kind }, index) => index > cut && kind === 'visibility-end',
    )
    assert.ok(cutEnd > cut)
    return { previous, mixed, published, checkpoints, cut, cutEnd, sources: original }
  } finally {
    heldGate.resume.resolve()
    await held.catch(() => {})
  }
}

/** Separate valid compilers and one coherent prompt publication over the same live sources. */
export async function runGroupedObservationEvidence() {
  const dynamic = await withGroupedPrompt(true, runDynamic)
  const staticAssembly = await withGroupedPrompt(false, async ({ split, grouped }) => {
    const published = await grouped.get()
    assert.deepEqual(await split.get(), published)
    return { published }
  })
  assert.deepEqual(dynamic.published, staticAssembly.published)
  return { dynamic, staticAssembly }
}
