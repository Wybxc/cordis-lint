import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import {
  constants,
  copyFileSync,
  lstatSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from 'node:fs'
import { createRequire } from 'node:module'
import { tmpdir } from 'node:os'
import { basename, join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { parseArgs } from 'node:util'

const root = fileURLToPath(new URL('..', import.meta.url))
const manifest = JSON.parse(readFileSync(join(root, 'package.json'), 'utf8'))
const require = createRequire(import.meta.url)
const packages = ['cordis-safe', 'eslint-plugin-cordis']
const typescript = process.env.CORDIS_SMOKE_TYPESCRIPT ?? '5.9.3'
const pnpmEntrypoint = process.env.npm_execpath
const pnpm = (args, cwd = root) =>
  pnpmEntrypoint && /^pnpm\.[cm]?js$/.test(basename(pnpmEntrypoint))
    ? run(process.execPath, [pnpmEntrypoint, ...args], cwd)
    : run('pnpm', args, cwd)

function run(executable, args, cwd) {
  const result = spawnSync(executable, args, { cwd, encoding: 'utf8', maxBuffer: 8 * 1024 * 1024 })
  if (result.error) throw result.error
  if (result.status !== 0) {
    throw new Error(
      `${executable} ${args.join(' ')} exited ${result.status ?? result.signal}\n${result.stdout}${result.stderr}`,
    )
  }
  return result.stdout
}

function pack(tarballs) {
  pnpm(['build'])
  const names = new Map()
  for (const name of packages) {
    const before = new Set(readdirSync(tarballs))
    pnpm(['--filter', name, 'pack', '--pack-destination', tarballs])
    const added = readdirSync(tarballs).filter((file) => !before.has(file) && file.endsWith('.tgz'))
    assert.equal(added.length, 1, `Expected one tarball for ${name}.`)
    names.set(name, added[0])
  }
  return names
}

function installedManifest(directory, name) {
  return JSON.parse(readFileSync(join(directory, 'node_modules', name, 'package.json'), 'utf8'))
}

const declaration = {
  components: {
    host: {
      requires: [],
      provides: ['catalog'],
      program: [{ op: 'provide', key: 'catalog', initial: { status: 'ready' } }],
    },
    extension: {
      requires: ['catalog'],
      provides: [],
      world: { mode: { kind: 'value', value: 'extended' } },
      program: [
        { op: 'read', request: 'mode', as: 'mode' },
        { op: 'put-read', key: 'catalog', slot: 'status', from: 'mode' },
      ],
    },
  },
}
const rejected = {
  components: { bad: { requires: [], provides: ['missing'], program: [] } },
}

function createConsumer(directory, tarballs) {
  mkdirSync(directory)
  const packageFiles = Object.fromEntries(
    [...tarballs].map(([name, file]) => [name, `file:../tarballs/${file}`]),
  )
  const files = {
    'package.json': JSON.stringify({
      name: 'cordis-lint-pack-smoke',
      private: true,
      type: 'module',
      packageManager: manifest.packageManager,
      dependencies: { ...packageFiles, typescript },
    }),
    // pnpm accepts JSON as YAML. File overrides route transitive version ranges to the
    // same release candidates without requiring the package names to exist in a registry.
    'pnpm-workspace.yaml': JSON.stringify({ overrides: { ...packageFiles, typescript } }),
    'tsconfig.json': JSON.stringify({
      compilerOptions: { module: 'NodeNext', strict: true, target: 'ES2022', outDir: 'out', types: [] },
      files: ['consumer.ts', 'refused.ts', 'authored.ts', 'configured.ts', 'direct.ts', 'worker.ts'],
    }),
    'tsconfig.cordis.json': JSON.stringify({ extends: './tsconfig.json', files: ['standalone.ts'] }),
    'tsconfig.direct.json': JSON.stringify({
      extends: './tsconfig.json',
      compilerOptions: { declaration: true },
      files: ['direct.ts'],
    }),
    'tsconfig.authored.json': JSON.stringify({ extends: './tsconfig.json', files: ['authored.ts'] }),
    'tsconfig.configured.json': JSON.stringify({
      extends: './tsconfig.json',
      files: ['configured.ts'],
    }),
    'settings.json': JSON.stringify({ status: 'standalone' }),
    'configured.ts': `import { configurationInput, createScopedComponentAuthoring, defineRenderService } from 'cordis-safe'
interface Settings { status: string }
const cache = defineRenderService('cache', {})
const author = createScopedComponentAuthoring({ cache })
const provider = author.defineComponent({ exports: { cache: 7 } }, (ctx, settings: Settings) => {
  ctx.provide('cache', { status: settings.status })
})
export const plan = author.elaboratePlan({
  roots: ['provider'],
  config: configurationInput<Settings>(),
  components: { provider },
}, { trust: 'execute-render-callbacks' })
`,
    'standalone.ts': `import { definePlan } from 'cordis-safe'
import { analyzePlan } from 'eslint-plugin-cordis/analyzer'

export const plan = definePlan(${JSON.stringify(declaration)})
export const analysis = analyzePlan({ components: {} })
`,
    'consumer.ts': `import { createResourceRuntime, createRuntime, createScopedRuntime, definePlan, defineScopedPlan, describePlan, type Plan, type ResourceRuntime, type Runtime } from 'cordis-safe'
import { analyzePlan, type AnalysisReport } from 'eslint-plugin-cordis/analyzer'
import plugin from 'eslint-plugin-cordis'

export const plan: Plan = definePlan(${JSON.stringify(declaration)})
export const description = describePlan(plan)
export const analysis: AnalysisReport = analyzePlan({ components: {} })
export const runtime: Runtime = createRuntime(plan)
export let releases = 0
const resourcePlan = definePlan({
  components: {
    host: {
      requires: [],
      provides: ['events'],
      program: [
        { op: 'provide', key: 'events' },
        { op: 'acquire', driver: 'listener', key: 'events', slot: 'count', value: 1 },
      ],
    },
  },
})
export const resources: ResourceRuntime = createResourceRuntime(resourcePlan, {
  async listener() {
    return async () => { releases++ }
  },
})
const scopedPlan = defineScopedPlan({
  roots: ['source'],
  components: {
    source: {
      requires: [],
      private: [],
      exports: { public: 1 },
      program: [{ op: 'provide', key: 'public', initial: { status: 'ready' } }],
    },
  },
})
export const scoped = createScopedRuntime(scopedPlan)
export const strict = plugin.configs.strict
export const compiledPreset = plugin.configs.compiled
export const effectsPreset = plugin.configs.effects
`,
    'authored.ts': `import { createComponentAuthoring, createRuntime, defineRenderService } from 'cordis-safe'
const menu = defineRenderService('menu', {
  register: (name: string, href: string) => ({ slot: name, value: href }),
})
const { defineComponent, elaboratePlan } = createComponentAuthoring({ menu })
const host = defineComponent({ provides: ['menu'] }, (ctx) => ctx.provide('menu'))
const help = defineComponent({ requires: ['menu'] }, (ctx) => {
  ctx.use('menu').register('help', '/help')
})
export const plan = elaboratePlan(
  { config: null, components: { host, help } },
  { trust: 'execute-render-callbacks' },
)
export const constructed = createRuntime(plan)
`,
    'direct.ts': `import { callback, callbackNamespace, createLifecycleRuntime, defineComponent, defineRealm, defineService, executable, extendProtocol, multicast, multiset, operation, orderedContinuations, priorityRegister, published, select, withIdentity } from 'cordis-safe'
import type { ActivationOf, CallScope, EffectService, LifecycleTraceEvent, OperationsOf, ProviderOf } from 'cordis-safe'

interface Setting { title: string; labels: string[] }
const catalogId = Symbol('catalog')
const externalId = Symbol('external catalog')
const members = {
  get: callback<[route: readonly [string, string]], string, string>(),
  created: multicast<{ path: string }>(),
  request: executable<[section: string], string, string>(orderedContinuations()),
  setting: priorityRegister<[section: string], Setting>(),
  tags: multiset<[section: string], string>(),
  read: operation<(path: string) => string>(),
  policy: published<Setting>(),
}
export const catalog = withIdentity(catalogId, defineService('catalog', members))
const external = withIdentity(externalId, defineService('catalog', members))
const Counter = defineService('counter', { current: operation<() => number>() })
const ScopedStore = defineService('scoped store', {
  current: operation<() => number>(),
  add: operation<(amount: number) => Promise<number>>(),
})
const scopedStore = defineComponent({
  name: 'scoped store',
  requires: [Counter],
  exports: [ScopedStore],
}, (ctx) => {
  ctx.provide(ScopedStore, {
    current: () => 1,
    add: ctx.implement(async (scope, amount: number) => {
      const count: number = scope.use(Counter).current()
      const own: number = scope.self(ScopedStore).current()
      void (() => {
        // @ts-expect-error Caller-owned services do not enter the provider scope.
        scope.use(catalog)
        // @ts-expect-error Only the provider's own services are available through self.
        scope.self(Counter)
        // @ts-expect-error Own provisions use explicit self capability.
        scope.use(ScopedStore)
      })
      const local: Promise<number> = scope.withScope(child => {
        void (() => {
          // @ts-expect-error A local provider scope cannot gain undeclared dependencies.
          child.use(catalog)
        })
        return child.self(ScopedStore).current()
      })
      return count + own + amount + await local
    }),
  })
  void (() => {
    // @ts-expect-error A synchronous member cannot hold an asynchronous provider scope.
    ctx.provide(ScopedStore, {
      current: ctx.implement(async () => 1),
      add: async (amount: number) => amount,
    })
    // @ts-expect-error A scoped provider implementation must return a promise.
    ctx.implement(() => 1)
  })
})
const scopedCaller = defineService('scoped entry', { run: callback<[], number, number>() })
defineComponent({ name: 'scoped caller', requires: [ScopedStore, scopedCaller] }, (ctx) => {
  ctx.use(scopedCaller).run(async (amount, scope) => {
    const store = scope.use(ScopedStore)
    const current: number = store.current()
    const added: Promise<number> = store.add(amount)
    void (() => {
      // @ts-expect-error Consumers pass only public business arguments.
      store.add(scope, amount)
    })
    const local: Promise<number> = scope.withScope(child => {
      void (() => {
        // @ts-expect-error Local caller scopes have no provider self authority.
        child.self(ScopedStore)
      })
      return child.use(ScopedStore).current()
    })
    return current + await added + await local
  })
})
void scopedStore
const messages = defineService('messages', { sent: multicast<{ body: string }>() })
const extended = extendProtocol(messages, 'queued messages', { deleted: multicast<{ id: number }>() })
void (() => {
  // @ts-expect-error The extended protocol is a separate reference with a different interface.
  const mistaken: typeof messages = extended
  return mistaken
})
void (() => {
  const open: Record<string, typeof members.read> = { read: members.read }
  const patterned: Record<\`event:\${string}\`, typeof members.created> = {}
  const optional: Partial<typeof members> = members
  const conditional = Math.random() < 0.5 ? { read: members.read } : { created: members.created }
  const ambiguous = Math.random() < 0.5 ? members.read : members.created
  // @ts-expect-error A runtime member snapshot cannot implement an open method index.
  defineService('open', open)
  // @ts-expect-error A template-literal index is also open.
  defineService('patterned', patterned)
  // @ts-expect-error An optional operation might be present at runtime and require an implementation.
  defineService('optional', optional)
  // @ts-expect-error Define the service in each branch so its member table is precise.
  defineService('conditional', conditional)
  // @ts-expect-error An operation and multicast member have different phase interfaces.
  defineService('ambiguous', { change: ambiguous })
  // @ts-expect-error An extension likewise needs a finite member table.
  extendProtocol(messages, 'invalid extension', open)
})
let providerClosed = false
const provider = defineComponent({ name: 'provider', exports: [catalog] }, (ctx) => {
  ctx.start(async startup => {
    const lease = await startup.acquire({
      async acquire(signal) {
        signal.throwIfAborted()
        return { prefix: 'route:' }
      },
      release(lease) {
        providerClosed = lease.prefix === 'route:'
      },
    })
    const read: OperationsOf<typeof catalog>['read'] = path => lease.prefix + path
    const implementation: ProviderOf<typeof catalog> = {
      read,
      policy: { title: 'Help', labels: ['reference'] },
    }
    startup.provide(catalog, implementation)
  })
  void (() => {
    // @ts-expect-error A projected operation must return the protocol's declared result.
    ctx.provideAsync(catalog, { acquire: () => 1, operations: () => ({ read: () => 1 }), release() {} })
    // @ts-expect-error Startup cannot provision another nominal service.
    ctx.provideAsync(external, { acquire: () => '', operations: (text: string) => ({ read: () => text }), release() {} })
  })
})
const Contribute = select(catalog, { activate: ['created', 'get', 'setting', 'tags', 'request'] })
const Read = select(catalog, { invoke: ['read'] })
const Host = select(catalog, { invoke: ['created', 'get', 'setting', 'tags', 'request'] })
const PolicyInput = select(catalog, { startup: ['policy'] })
const observed: string[] = []
const listener = defineComponent({ name: 'listener', requires: [Contribute, Read, PolicyInput] }, (ctx, config: { slug: string }) => {
  ctx.start(async startup => {
    const { policy } = startup.read(PolicyInput)
    if (policy.title !== 'Help' || !Object.isFrozen(policy.labels)) {
      throw new Error('Expected the provider generation’s sealed input.')
    }
    void (() => {
      // @ts-expect-error Published inputs are deeply readonly.
      policy.labels.push('runtime data')
    })
  })
  const activation = ctx.use(Contribute)
  void (() => {
    // @ts-expect-error Annotation cannot widen activation authority.
    const unrestricted: ActivationOf<typeof catalog, EffectService> = activation
    // @ts-expect-error Data member activation requires a contribution, including its payload.
    activation.setting('docs')
    // @ts-expect-error Data contribution payloads are typed.
    activation.tags('docs', { label: 'reference' })
    return unrestricted
  })
  activation.setting('docs', { value: { title: 'Help', labels: ['reference'] }, priority: 5 })
  activation.tags('docs', 'reference')
  activation.tags('docs', 'reference')
  activation.created(({ path }) => { observed.push(path) })
  activation.request('docs', { key: 'outer', priority: 10 }, async (path, next) => {
    const result = await next(path + ':inner')
    return result.kind === 'value' ? { kind: 'value', value: result.value + ':outer' } : result
  })
  activation.request('docs', { key: 'end' }, (path, _next, scope) => ({
    kind: 'value', value: scope.use(Read).read(path),
  }))
  activation.get(['docs', config.slug], (path, scope) => {
    const business = scope.use(Read)
    void (() => {
      // @ts-expect-error Capturing the physical generation does not grant the base capability.
      scope.use(catalog)
      // @ts-expect-error The read projection cannot emit events.
      void business.created({ path })
      // @ts-expect-error The separate same-name protocol is outside this invocation's authority.
      scope.use(external)
      // @ts-expect-error Annotation cannot widen invocation authority.
      const unrestricted: CallScope = scope
      return unrestricted
    })
    return business.read(path)
  })
})
const ReactiveInput = defineService('reactive input', {
  value: priorityRegister<[string], number>(),
  label: priorityRegister<[], string>(),
})
const ReactiveReader = select(ReactiveInput, { invoke: ['value', 'label'] })
const ReactiveResult = defineService('reactive result', { read: operation<() => Promise<number>>() })
const ReactiveEndpoint = defineService('reactive endpoint', { get: callback<[], void, number>() })
const reactiveHost = defineComponent({ name: 'reactive host', exports: [ReactiveInput, ReactiveEndpoint] }, ctx => {
  ctx.provide(ReactiveInput)
  ctx.provide(ReactiveEndpoint)
  ctx.use(ReactiveInput).value('key', { value: 1 })
  ctx.use(ReactiveInput).label({ value: 'ready' })
})
const reactivePublisher = defineComponent({
  name: 'snapshot owner', requires: [ReactiveReader, ReactiveEndpoint], provides: [ReactiveResult],
}, ctx => {
  ctx.derive([
    { service: ReactiveReader, member: 'value', keys: ['key'] },
    { service: ReactiveReader, member: 'label', keys: [] },
  ], ReactiveResult, async ({ observations: [number, label] }, draft) => {
    const first = await draft.acquire({
      acquire: () => number.kind === 'value' ? number.value : -1,
      release() {},
    })
    const second = await draft.acquire({
      acquire: () => ({ value: first, label: label.kind === 'value' ? label.value : '' }),
      release() {},
    })
    return { async read() { return second.label === 'ready' ? second.value : -1 } }
  })
  ctx.use(ReactiveEndpoint).get((_request, scope) => scope.use(ReactiveResult).read())
})
const reactiveOverride = defineComponent({ name: 'reactive override', requires: [ReactiveInput] }, ctx => {
  ctx.use(ReactiveInput).value('key', { value: 2, priority: 1 })
})
export async function reactiveSmoke() {
  const runtime = createLifecycleRuntime({
    roots: [reactiveHost, reactivePublisher, reactiveOverride], traceChronological: true,
  })
  const provider = runtime.install(reactiveHost, undefined)
  const owner = runtime.install(reactivePublisher, undefined)
  const endpoint = runtime.bind(ReactiveEndpoint)
  await runtime.settle()
  const initial = await endpoint.get(undefined)
  const contributor = runtime.install(reactiveOverride, undefined)
  await runtime.settle()
  const updated = await endpoint.get(undefined)
  runtime.requestDispose(contributor)
  await runtime.drainRetired()
  await runtime.dispose(contributor)
  await runtime.dispose(owner)
  await runtime.dispose(provider)
  const closed = runtime.takeReactiveTrace().some(({ kind }) => kind === 'close')
  const chronological = runtime.takeChronologicalTrace()
  const provision = chronological.some(entry => entry.kind === 'lifecycle' &&
    entry.event.kind === 'provide' && entry.event.derive !== undefined &&
    'sources' in entry.event.derive && entry.event.derive.sources.length === 2)
  const captured = chronological.some(entry => entry.kind === 'reactive' &&
    entry.event.kind === 'watch-group' && entry.event.tokens.length === 2)
  const secondLease = chronological.some(entry => entry.kind === 'reactive' &&
    entry.event.kind === 'lease' && entry.event.ticket === 1 && entry.event.action === 'released')
  return [initial, updated, closed && provision && captured && secondLease && chronological.some(({ kind }) => kind === 'visibility-end')]
}
export async function directSmoke() {
  const runtime = createLifecycleRuntime({ roots: [provider, listener], traceLifecycle: true })
  const providerHandle = runtime.install(provider, undefined)
  const owned = runtime.install(listener, { slug: 'help' })
  await runtime.settle()
  const host = runtime.bind(Host)
  void (() => {
    // @ts-expect-error An event payload must match the member declaration.
    void host.created({ path: 123 })
    // @ts-expect-error Host data members are read-only observers.
    void host.setting('docs', { value: { title: 'Wrong', labels: [] } })
    // @ts-expect-error Host dispatch cannot call direct business methods.
    host.read('/help')
    // @ts-expect-error The registered domain key is a tuple.
    void host.get('docs:help', '/help')
    // @ts-expect-error Shared callback namespaces require matching request and response types.
    callback<[string], number, string>({ namespace: callbackNamespace<string, string>('shared') })
    // @ts-expect-error The second member has a distinct payload type.
    void runtime.bind(extended).deleted({ body: 'sent' })
    // @ts-expect-error Extensions cannot replace a declared operation.
    extendProtocol(catalog, 'invalid', { read: operation<() => void>() })
  })
  const answer = await host.get(['docs', 'help'], '/help')
  const event = await host.created({ path: '/help' })
  const setting = await host.setting('docs')
  if (setting.kind !== 'value') throw new Error('Expected the owned setting')
  const selected = setting.value
  void (() => {
    // @ts-expect-error Read observations are deeply readonly.
    selected.labels.push('unmanaged')
  })
  const tags = await host.tags('docs')
  const middleware = await host.request('docs', '/help')
  if (middleware.kind !== 'value' || middleware.value !== 'route:/help:inner:outer')
    throw new Error('Expected the ordered middleware response.')
  await runtime.dispose(owned)
  if ((await host.request('docs', '/help')).kind !== 'absent')
    throw new Error('Expected both middleware contributions to be withdrawn.')
  const after = [await host.get(['docs', 'help'], '/help'), await host.created({ path: '/missing' }),
    await host.setting('docs'), await host.tags('docs')]
  await runtime.dispose(providerHandle)
  const trace: readonly LifecycleTraceEvent[] = runtime.takeLifecycleTrace()
  const admission = trace.find((item) => item.kind === 'call')
  const scopeClosed = trace.findIndex((item) => item.kind === 'invocation'
    && item.call === admission?.call && item.action.kind === 'scope-closed')
  const schedulerAck = trace.findIndex((item) => item.kind === 'ack' && item.call === admission?.call)
  const startupPrepared = trace.findIndex((item) => item.kind === 'startup' && item.action === 'prepared')
  const startupLease = trace.findIndex((item) => item.kind === 'startup-lease')
  const startupProvision = trace.findIndex((item) => item.kind === 'startup-provide')
  const startupDone = trace.findIndex((item) => item.kind === 'startup-done')
  const seal = trace.find((item) => item.kind === 'snapshot-seal')
  const observation = trace.find((item) => item.kind === 'snapshot-read')
  const replayFacts = seal?.value === observation?.value &&
    seal !== undefined && observation?.provider === seal.generation &&
    observation?.authority?.member === seal.member &&
    startupLease >= 0 && startupPrepared > startupLease
    && startupProvision > startupPrepared && startupDone > startupProvision
    && trace.some((item) => item.kind === 'startup' && item.action === 'released')
    && admission !== undefined
    && scopeClosed >= 0 && schedulerAck > scopeClosed
    && trace.some((item) => item.kind === 'select' && item.request === admission.request
      && item.registrations.includes(admission.registration))
    && trace.some((item) => item.kind === 'route-end' && item.request === admission.request
      && item.successful)
    && trace.filter((item) => item.kind === 'ordered-enter').length === 2
    && trace.filter((item) => item.kind === 'ordered-next').length === 1
    && trace.some((item) => item.kind === 'own' && item.authority)
    && trace.some((item) => item.kind === 'projection-observe' && item.authority)
    && trace.some((item) => item.kind === 'invocation' && item.action.kind === 'call-start' && item.action.authority)
    && trace.at(-1)?.kind === 'remove'
    && runtime.takeLifecycleTrace().length === 0
  const tenant = defineRealm('isolated consumer')
  runtime.admit({ realm: tenant, roots: [provider, listener] })
  const region = runtime.lifecycleTraceIdentity({ kind: 'realm', realm: tenant })
  const placement = runtime.lifecycleTraceIdentity({ kind: 'placement', realm: tenant, component: provider })
  const physical = runtime.lifecycleTraceIdentity({ kind: 'lane', realm: tenant, service: catalog })
  const regionalProvider = runtime.install(provider, undefined, { realm: tenant })
  const regionalListener = runtime.install(listener, { slug: 'help' }, { realm: tenant })
  await runtime.settle()
  const scopedHost = runtime.bind(Host, { realm: tenant })
  const regional = await scopedHost.get(['docs', 'help'], '/help')
  const defaultView = await host.get(['docs', 'help'], '/help')
  await runtime.dispose(regionalListener)
  await runtime.dispose(regionalProvider)
  const regionTrace = runtime.takeLifecycleTrace()
  const admittedRegion = regionTrace.find(item => item.kind === 'realm-admit')
  const realmFacts = regional.kind === 'value' && regional.value === 'route:/help'
    && defaultView.kind === 'absent'
    && admittedRegion !== undefined && admittedRegion.roots.length === 2
    && placement !== undefined && admittedRegion.roots.includes(placement)
    && region !== undefined && physical !== undefined
    && regionTrace.some(item => item.kind === 'route' && item.realm === region && item.service === physical)
  return [answer, after[0], event, after[1], observed, selected.title, tags, after[2], after[3], providerClosed, replayFacts && realmFacts]

}
`,
    'refused.ts': `import { definePlan } from 'cordis-safe'
export const plan = definePlan(${JSON.stringify(rejected)})
`,
    'worker.ts': `import { workerDriver, type WorkerOperations } from 'cordis-safe/worker'

export async function workerSmoke() {
  const driver = workerDriver(new URL('../worker-thread.mjs', import.meta.url), { data: 7 })
  const lease: WorkerOperations = driver.acquire(new AbortController().signal)
  try {
    return await lease.receive(AbortSignal.timeout(5000))
  } finally {
    await driver.release(lease)
  }
}
`,
    'worker-thread.mjs': `import { parentPort, workerData } from 'node:worker_threads'
parentPort.postMessage(workerData)
parentPort.close()
`,
    'smoke.mjs': `import assert from 'node:assert/strict'
import { ESLint } from 'eslint'
import parser from '@typescript-eslint/parser'
import { analysis, compiledPreset, description, effectsPreset, releases, resources, runtime, scoped, strict } from './out/consumer.js'
import { constructed } from './out/authored.js'
import { directSmoke, reactiveSmoke } from './out/direct.js'
import { workerSmoke } from './out/worker.js'

assert.deepEqual(await workerSmoke(), { kind: 'message', value: 7 })

assert.deepEqual(await reactiveSmoke(), [{ kind: 'value', value: 1 }, { kind: 'value', value: 2 }, true])
assert.deepEqual(await directSmoke(), [
  { kind: 'value', value: 'route:/help' }, { kind: 'absent' },
  { kind: 'delivered', fulfilled: 1, rejected: [] }, { kind: 'absent' }, ['/help'],
  'Help', { kind: 'value', value: [{value: 'reference', count: 2}] },
  { kind: 'absent' }, { kind: 'value', value: [] }, true, true,
])

constructed.install('host')
const help = constructed.install('help')
constructed.settle()
assert.deepEqual(constructed.read('menu', 'help'), { kind: 'value', value: '/help' })
constructed.dispose(help)
constructed.settle()
assert.deepEqual(constructed.read('menu', 'help'), { kind: 'absent' })

assert.equal(analysis.verdict, 'admitted')
assert.equal(description.rankBound, 1)
assert.equal(description.preparedReads[0].outcome, 'value')
const owner = await resources.install('host')
await resources.settle()
assert.deepEqual(resources.read('events', 'count'), { kind: 'value', value: 1 })
assert.equal(resources.inspect().held.length, 1)
await resources.dispose(owner)
await resources.settle()
assert.deepEqual(resources.read('events', 'count'), { kind: 'absent' })
assert.equal(resources.inspect().released.length, 1)
assert.equal(releases, 1)
const publicProvider = scoped.install('source')
scoped.settle()
assert.deepEqual(scoped.selectExport('public'), { kind: 'selected', fiber: publicProvider, priority: 1 })
assert.deepEqual(scoped.read('public', 'status'), { kind: 'value', value: 'ready' })
scoped.dispose(publicProvider)
scoped.settle()
assert.deepEqual(scoped.selectExport('public'), { kind: 'absent' })
const host = runtime.install('host')
const extension = runtime.install('extension')
runtime.settle()
assert.deepEqual(runtime.read('catalog', 'status'), { kind: 'value', value: 'extended' })
runtime.dispose(extension)
runtime.settle()
assert.deepEqual(runtime.read('catalog', 'status'), { kind: 'value', value: 'ready' })
runtime.dispose(host)
runtime.settle()
assert.deepEqual(runtime.read('catalog', 'status'), { kind: 'absent' })

const eslint = new ESLint({
  overrideConfigFile: true,
  overrideConfig: [{
    ...strict, files: ['*.ts'],
    languageOptions: { parser, parserOptions: { project: './tsconfig.json', tsconfigRootDir: process.cwd() } },
  }, {
    ...compiledPreset, files: ['authored.ts'],
  }, {
    ...compiledPreset, files: ['configured.ts'],
    rules: {
      'cordis/closed-plan': 'off',
      'cordis/compiled-plan': ['error', { config: 'settings.json' }],
    },
  }, {
    ...effectsPreset, files: ['direct.ts'],
    rules: { 'cordis/closed-plan': 'off', ...effectsPreset.rules },
  }],
})
const [admitted, refused, authored, configured, direct] = await eslint.lintFiles(['consumer.ts', 'refused.ts', 'authored.ts', 'configured.ts', 'direct.ts'])
assert.deepEqual(admitted.messages, [])
assert.equal(refused.errorCount, 1)
assert.match(refused.messages[0].message, /^CL1013 /)
assert.equal(authored.errorCount, 2, JSON.stringify(authored.messages))
assert.ok(authored.messages.every((message) => /^CL5001 /.test(message.message)))
assert.deepEqual(configured.messages, [])
assert.deepEqual(direct.messages, [])
`,
  }
  for (const [path, source] of Object.entries(files)) writeFileSync(join(directory, path), source)
}

function install(directory) {
  // The second scratch install adds the ESLint host dependencies.
  pnpm(
    [
      'install',
      '--no-frozen-lockfile',
      '--ignore-scripts',
      '--config.strict-dep-builds=false',
      '--config.auto-install-peers=false',
    ],
    directory,
  )
}

function smoke(directory) {
  install(directory)
  for (const name of packages) {
    const installed = installedManifest(directory, name)
    assert.equal(installed.name, name)
    for (const range of Object.values(installed.dependencies ?? {})) {
      assert.ok(
        !range.startsWith('workspace:'),
        `Unpacked ${name} contains a workspace-only dependency.`,
      )
    }
  }
  assert.equal(installedManifest(directory, 'typescript').version, typescript)
  assert.equal(
    lstatSync(join(directory, 'node_modules', 'eslint'), { throwIfNoEntry: false }),
    undefined,
  )

  // Exercise the installed executable shim on POSIX. Windows uses the installed
  // bin declaration directly for the same entry point without shell quoting.
  const cli = installedManifest(directory, 'eslint-plugin-cordis')
  const bin =
    process.platform === 'win32'
      ? [
          process.execPath,
          join(directory, 'node_modules', 'eslint-plugin-cordis', cli.bin['cordis-lint']),
        ]
      : [join(directory, 'node_modules', '.bin', 'cordis-lint')]
  const invoke = (...args) => run(bin[0], [...bin.slice(1), ...args], directory)
  invoke('init')
  const result = JSON.parse(invoke('check', 'cordis.plan.json', '--strict', '--format', 'json'))
  assert.equal(result.verdict, 'admitted')
  assert.deepEqual(result.diagnostics, [])
  const direct = JSON.parse(
    invoke('check', '--effects', '--project', 'tsconfig.direct.json', '--format', 'json'),
  )
  assert.equal(direct.verdict, 'unknown')
  assert.equal(direct.components, 7)
  assert.equal(direct.diagnostics.filter(({ category }) => category === 'refusal').length, 0)
  assert.deepEqual(
    direct.obligations
      .filter(({ check }) => check === 'derivation-authority')
      .map(({ verdict }) => verdict),
    ['verified'],
  )
  const typeCheck = JSON.parse(
    invoke('check', '--project', 'tsconfig.cordis.json', '--strict', '--format', 'sarif'),
  )
  assert.equal(typeCheck.version, '2.1.0')
  assert.equal(typeCheck.runs[0].properties.verdict, 'admitted')
  assert.deepEqual(typeCheck.runs[0].results, [])
  const compiled = JSON.parse(
    invoke('compile', '--project', 'tsconfig.authored.json', '--entry', 'authored.ts'),
  )
  assert.equal(compiled.verdict, 'admitted')
  assert.equal(compiled.evidence.kind, 'interpreted-elaboration')
  assert.deepEqual(
    compiled.plan.components.help.program.map(({ slot, value }) => [slot, value]),
    [['help', '/help']],
  )

  const scoped = JSON.parse(
    invoke(
      'compile',
      '--project',
      'tsconfig.configured.json',
      '--entry',
      'configured.ts',
      '--config',
      'settings.json',
    ),
  )
  assert.equal(scoped.verdict, 'admitted')
  assert.equal(scoped.mode, 'scoped')
  assert.equal(scoped.liveness.eligible, true)
  assert.equal(scoped.controlConfluence.eligible, true)
  assert.equal(scoped.spawnConfluence.declarationEligible, true)
  assert.deepEqual(scoped.plan.roots, ['provider'])
  assert.deepEqual(scoped.plan.components.provider.program[0].initial, { status: 'standalone' })
  assert.match(scoped.evidence.configSha256, /^[0-9a-f]{64}$/)

  const consumerManifestPath = join(directory, 'package.json')
  const consumer = JSON.parse(readFileSync(consumerManifestPath, 'utf8'))
  consumer.dependencies.eslint = require('eslint/package.json').version
  consumer.dependencies['@typescript-eslint/parser'] =
    require('@typescript-eslint/parser/package.json').version
  writeFileSync(consumerManifestPath, JSON.stringify(consumer))
  install(directory)
  pnpm(['exec', 'tsc', '--project', 'tsconfig.json'], directory)
  pnpm(['exec', 'tsc', '--project', 'tsconfig.direct.json', '--emitDeclarationOnly'], directory)
  run(process.execPath, ['smoke.mjs'], directory)
}

function main() {
  const { values } = parseArgs({
    options: { output: { type: 'string' }, help: { type: 'boolean', short: 'h' } },
  })
  if (values.help) {
    process.stdout.write('Usage: pnpm test:pack [--output <directory>]\n')
    return
  }
  if (values.output === '') throw new Error('--output requires a directory.')
  if (!/^\d+\.\d+\.\d+(?:-[\dA-Za-z.-]+)?(?:\+[\dA-Za-z.-]+)?$/.test(typescript)) {
    throw new Error('CORDIS_SMOKE_TYPESCRIPT must be an exact TypeScript version.')
  }
  const scratch = mkdtempSync(join(tmpdir(), 'cordis-lint-pack-'))
  try {
    const tarballs = join(scratch, 'tarballs')
    const directory = join(scratch, 'consumer')
    mkdirSync(tarballs)
    const packed = pack(tarballs)
    createConsumer(directory, packed)
    smoke(directory)
    if (values.output !== undefined) {
      const output = resolve(values.output)
      mkdirSync(output, { recursive: true })
      const destinations = [...packed.values()].map((file) => [file, join(output, file)])
      for (const [, target] of destinations) {
        if (lstatSync(target, { throwIfNoEntry: false })) throw new Error(`${target} already exists.`)
      }
      for (const [file, target] of destinations)
        copyFileSync(join(tarballs, file), target, constants.COPYFILE_EXCL)
      process.stdout.write(`Verified tarballs copied to ${output}.\n`)
    }
    process.stdout.write(
      `Packed ${packages.length} Cordis packages and verified standalone and ESLint integration with TypeScript ${typescript}.\n`,
    )
  } finally {
    rmSync(scratch, { recursive: true, force: true })
  }
}

main()
