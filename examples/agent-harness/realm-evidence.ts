import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { mkdir, mkdtemp, realpath, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { Context } from 'cordis'
import type { LifecycleTraceEvent } from 'cordis-safe'
import { createManagedTenantHarnesses } from './app.ts'
import { createNativeHarness } from './native.ts'
import {
  choose,
  reader,
  type Agent,
  type AgentConfig,
  type Outcome,
  type Tool,
  type Transcript,
} from './domain.ts'

type Tenant = 'alpha' | 'beta'
type Pair = {
  alpha: Agent
  beta: Agent
  admitAlpha(): void
  mountLate(tenant: Tenant, tool: Tool): Promise<() => Promise<void>>
  discardInvalidAlphaBatch?(): void
  assertBetaStable?(): void
  trace(): readonly LifecycleTraceEvent[]
  close(): Promise<void>
}
type OpenPair = (configs: Readonly<Record<Tenant, AgentConfig>>, infer: typeof choose) => Promise<Pair>

async function createNativePair(
  configs: Readonly<Record<Tenant, AgentConfig>>,
  infer: typeof choose,
): Promise<Pair> {
  const host = new Context()
  const modelInstance = Object.freeze({ infer })
  const provider = host.use((ctx) => ctx.provide('harnessModel', modelInstance))
  await provider
  const tenantContext = (tenant: Tenant) =>
    host.isolate('harnessToolbox', Symbol(tenant)).isolate('harnessJournal', Symbol(tenant))
  const alphaContext = tenantContext('alpha')
  const betaContext = tenantContext('beta')
  assert.equal(alphaContext.get('harnessModel'), modelInstance)
  assert.equal(betaContext.get('harnessModel'), modelInstance)
  const alpha = await createNativeHarness(configs.alpha, alphaContext)
  const beta = await createNativeHarness(configs.beta, betaContext)
  const allowed = new Set<Tenant>()
  return {
    alpha,
    beta,
    admitAlpha() {
      allowed.add('alpha')
    },
    async mountLate(tenant, tool) {
      if (!allowed.has(tenant)) throw new Error('The host has not admitted this module in this tenant.')
      return { alpha, beta }[tenant].mount(tool)
    },
    trace: () => [],
    async close() {
      await alpha.close()
      await beta.close()
      await provider.dispose()
    },
  }
}

const builtin: Tool = {
  ...reader,
  module: 'baseline-reader',
  description: 'standard reader',
}
const late: Tool = {
  ...reader,
  module: 'alpha-reviewed-reader',
  priority: 2,
  description: 'tenant-only audited reader',
}
const verify: Tool = {
  name: 'verify',
  module: 'alpha-release-digest',
  priority: 1,
  description: 'tenant-only checksum tool',
  kind: 'digest',
}
const alphaText = 'alpha-only release checklist\n'
const betaText = 'beta-only review transcript\n'
const read = (module: string, output: string): Outcome => ({
  kind: 'done',
  module,
  output,
})

async function exercise(open: OpenPair) {
  const temporary = await realpath(await mkdtemp(join(tmpdir(), 'cordis-agent-realms-')))
  async function defineConfig(tenant: Tenant, data: string): Promise<AgentConfig> {
    const root = join(temporary, tenant)
    const filesystem = join(root, 'workspace')
    await mkdir(filesystem, { recursive: true })
    await writeFile(join(filesystem, 'artifact.txt'), data)
    return {
      filesystem,
      database: join(root, 'sessions.sqlite'),
      actions: [],
      notices: [],
    }
  }
  const configs = {
    alpha: await defineConfig('alpha', alphaText),
    beta: await defineConfig('beta', betaText),
  }
  const modelCalls: { prompt: string; catalog: string[] }[] = []
  const pair = await open(configs, (prompt, catalog) => {
    modelCalls.push({
      prompt,
      catalog: catalog.map(({ name }) => name).sort(),
    })
    return choose(prompt, catalog)
  })
  const { alpha, beta } = pair
  const cleanup: (() => Promise<void>)[] = []
  const oldEntered = Promise.withResolvers<string>()
  const oldResume = Promise.withResolvers<void>()
  const lateEntered = Promise.withResolvers<string>()
  const lateResume = Promise.withResolvers<void>()
  let oldCall: Promise<Outcome> | undefined
  let lateCall: Promise<Outcome> | undefined
  let unloading: Promise<void> | undefined
  let rows: Record<Tenant, Transcript[]> = { alpha: [], beta: [] }
  const checkpoints: Record<string, number> = {}
  const mark = (name: string) => {
    checkpoints[name] = pair.trace().length
  }
  try {
    for (const agent of [alpha, beta]) {
      cleanup.push(await agent.mount(builtin))
      cleanup.push(await agent.rule('read', { allow: true, byteLimit: 4096 }, 1))
    }
    const alphaBase = read(builtin.module, alphaText)
    const alphaLate = read(late.module, alphaText)
    const betaBase = read(builtin.module, betaText)
    mark('beforeAlpha')
    assert.deepEqual(await alpha.run('shared-thread', 'read artifact.txt'), alphaBase)
    mark('beforeBeta')
    assert.deepEqual(await beta.run('shared-thread', 'read artifact.txt'), betaBase)
    mark('afterBeta')
    assert.notDeepEqual(
      (await alpha.history('shared-thread'))[0].result,
      (await beta.history('shared-thread'))[0].result,
    )
    oldCall = alpha.run('old-before-admit', 'read artifact.txt', {
      entered: oldEntered,
      resume: oldResume.promise,
    })
    assert.equal(await Promise.race([oldEntered.promise, oldCall]), builtin.module)
    mark('beforeRejected')
    pair.discardInvalidAlphaBatch?.()
    await assert.rejects(() => pair.mountLate('alpha', late))
    mark('afterRejected')
    mark('beforeAdmission')
    pair.admitAlpha()
    mark('afterAdmission')
    const unmount = await pair.mountLate('alpha', late)
    cleanup.push(unmount)
    cleanup.push(await pair.mountLate('alpha', verify))
    cleanup.push(await alpha.rule('verify', { allow: true, byteLimit: 4096 }, 1))
    await assert.rejects(() => pair.mountLate('beta', late))
    assert.deepEqual(await alpha.run('shared-thread', 'read artifact.txt'), alphaLate)
    assert.deepEqual(await beta.run('shared-thread', 'read artifact.txt'), betaBase)
    assert.equal(
      (await alpha.catalog()).some(({ value }) => value.name === 'verify'),
      true,
    )
    assert.deepEqual(
      (await beta.catalog()).map(({ value }) => value.name),
      ['read'],
    )
    assert.deepEqual(
      await alpha.run('same-name', 'verify artifact.txt'),
      read(verify.module, createHash('sha256').update(alphaText).digest('hex')),
    )
    assert.deepEqual(await beta.run('same-name', 'verify artifact.txt'), {
      kind: 'missing',
      detail: 'tool directory',
    })
    assert.deepEqual(await alpha.run('escape', 'read ../../beta/workspace/artifact.txt'), {
      kind: 'denied',
      detail: 'tool path escapes workspace',
    })
    oldResume.resolve()
    assert.deepEqual(await oldCall, alphaBase)

    lateCall = alpha.run('old-after-admit', 'read artifact.txt', {
      entered: lateEntered,
      resume: lateResume.promise,
    })
    assert.equal(await Promise.race([lateEntered.promise, lateCall]), late.module)
    let retired = false
    unloading = unmount().then(() => {
      retired = true
    })
    assert.deepEqual(await alpha.run('fresh-after-unload', 'read artifact.txt'), alphaBase)
    assert.deepEqual(await beta.run('fresh-after-unload', 'read artifact.txt'), betaBase)
    assert.equal(retired, false)
    assert.equal(configs.alpha.actions.includes('close:old-after-admit:' + late.module), false)
    assert.equal(
      configs.beta.actions.some((action) => action.includes(late.module)),
      false,
    )
    lateResume.resolve()
    assert.deepEqual(await lateCall, alphaLate)
    await unloading
    assert.equal(
      configs.alpha.actions.filter((action) => action === 'close:old-after-admit:' + late.module)
        .length,
      1,
    )
    pair.assertBetaStable?.()
    mark('afterAlphaDrain')

    rows = {
      alpha: await alpha.history('shared-thread'),
      beta: await beta.history('shared-thread'),
    }
    assert.deepEqual(
      rows.alpha.map(({ result }) => result),
      [alphaBase, alphaLate],
    )
    assert.deepEqual(
      rows.beta.map(({ result }) => result),
      [betaBase, betaBase],
    )
  } finally {
    oldResume.resolve()
    lateResume.resolve()
    await Promise.allSettled([oldCall, lateCall, unloading])
    try {
      for (const dispose of cleanup.reverse()) await dispose()
      await pair.close()
    } finally {
      await rm(temporary, { recursive: true, force: true })
    }
  }
  return {
    modelCalls,
    rows,
    actions: { alpha: configs.alpha.actions, beta: configs.beta.actions },
    notices: { alpha: configs.alpha.notices, beta: configs.beta.notices },
    trace: pair.trace(),
    checkpoints,
  }
}

function assertSharedModel(trace: readonly LifecycleTraceEvent[], expected: number) {
  const root = trace.find((event) => event.kind === 'root')
  assert.ok(root && root.kind === 'root')
  const begun = trace.find((event) => event.kind === 'begin' && event.instance === root.instance)
  assert.ok(begun && begun.kind === 'begin')
  const provider = trace.find(
    (event) => event.kind === 'provide' && event.generation === begun.generation,
  )
  assert.ok(provider && provider.kind === 'provide')
  const calls = trace.flatMap((event) =>
    event.kind === 'invocation' &&
    event.action.kind === 'call-start' &&
    event.action.provider[0] === provider.service
      ? [event.action.provider[1]]
      : [],
  )
  assert.equal(calls.length, expected)
  assert.deepEqual(new Set(calls), new Set([provider.generation]))
}

type Probe = { index: number; event: LifecycleTraceEvent; reason: string }
function realmProbes(
  trace: readonly LifecycleTraceEvent[],
  checkpoints: Record<string, number>,
): Probe[] {
  function tookTool(start: number, stop: number) {
    const route = trace
      .slice(start, stop)
      .find((event) => event.kind === 'route' && event.mode === 'selection' && event.authority)
    assert.ok(route && route.kind === 'route')
    const index = trace.findIndex((event) => event.kind === 'call' && event.request === route.request)
    const event = trace[index]
    assert.ok(event && event.kind === 'call')
    return { index, event }
  }
  const alpha = tookTool(checkpoints.beforeAlpha, checkpoints.beforeBeta)
  const beta = tookTool(checkpoints.beforeBeta, checkpoints.afterBeta)
  function openedHostRoute(start: number, stop: number) {
    const index = trace.findIndex(
      (event, index) =>
        index >= start && index < stop && event.kind === 'route' && event.caller === null,
    )
    const event = trace[index]
    assert.ok(event && event.kind === 'route' && event.realm !== undefined)
    return { index, event }
  }
  const hostAlpha = openedHostRoute(checkpoints.beforeAlpha, checkpoints.beforeBeta)
  const hostBeta = openedHostRoute(checkpoints.beforeBeta, checkpoints.afterBeta)
  assert.notEqual(hostAlpha.event.realm, hostBeta.event.realm)
  assert.notEqual(hostAlpha.event.service, hostBeta.event.service)

  assert.ok(
    !trace
      .slice(checkpoints.beforeRejected, checkpoints.afterRejected)
      .some((event) => event.kind === 'realm-admit' || event.kind === 'realm-placement'),
    'a refused batch must produce no placement or admission receipt',
  )
  const acceptedBatch = trace
    .slice(checkpoints.beforeAdmission, checkpoints.afterAdmission)
    .find((event) => event.kind === 'realm-admit')
  assert.ok(acceptedBatch && acceptedBatch.kind === 'realm-admit')
  const lateIndex = trace.findIndex(
    (event, index) =>
      index >= checkpoints.afterAdmission &&
      event.kind === 'root' &&
      acceptedBatch.roots.includes(event.component),
  )
  const lateRoot = trace[lateIndex]
  assert.ok(lateRoot && lateRoot.kind === 'root')
  assert.equal(lateRoot.realm, hostAlpha.event.realm)
  assert.deepEqual(acceptedBatch.roots, [lateRoot.component])
  assert.notEqual(alpha.event.registry, beta.event.registry)
  assert.notEqual(alpha.event.registration, beta.event.registration)
  return [
    {
      index: hostAlpha.index,
      event: { ...hostAlpha.event, realm: hostBeta.event.realm },
      reason: 'reuse Alpha’s physical command lane from a Beta host binding',
    },
    {
      index: lateIndex,
      event: { ...lateRoot, realm: hostBeta.event.realm },
      reason: 'mount the newly admitted Alpha component as a Beta root',
    },
    {
      index: alpha.index,
      event: { ...beta.event, request: alpha.event.request, call: alpha.event.call },
      reason: 'invoke Beta’s genuinely registered tool from Alpha’s already selected request',
    },
    {
      index: alpha.index,
      event: { ...alpha.event, pins: beta.event.pins },
      reason: 'substitute Beta’s physical pins while retaining Alpha’s valid registration',
    },
  ]
}

export async function runAgentRealmEvidence() {
  const native = await exercise(createNativePair)
  const managed = await exercise(createManagedTenantHarnesses)
  for (const key of ['modelCalls', 'rows', 'actions', 'notices'] as const) {
    assert.deepEqual(managed[key], native[key])
  }
  assertSharedModel(managed.trace, managed.modelCalls.length)
  const probes = realmProbes(managed.trace, managed.checkpoints)
  return { trace: managed.trace, probes, checkpoints: managed.checkpoints, managed, native }
}
