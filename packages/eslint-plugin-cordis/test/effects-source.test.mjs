import assert from 'node:assert/strict'
import { execFileSync, spawnSync } from 'node:child_process'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath, pathToFileURL } from 'node:url'
import parser from '@typescript-eslint/parser'
import { createLifecycleRuntime } from 'cordis-safe'
import { Linter } from 'eslint'
import plugin from 'eslint-plugin-cordis'
import {
  analyzeEffectsSource,
  analyzeProject,
  inspectEffectsAssembly,
} from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const directory = fileURLToPath(new URL('.', import.meta.url))
const bin = fileURLToPath(new URL('../bin/cordis-lint.mjs', import.meta.url))
const preamble = `import { setTimeout as pause } from 'node:timers/promises'
import { defineComponent as component, defineRegistryService, defineOperationalService, method } from 'cordis-safe'
const Registry = defineRegistryService<string, string>('routes')
const Host = defineOperationalService('host', { send: method<(value: string) => string>() })
`

function fixture(context, contents, imported = {}) {
  const root = mkdtempSync(join(directory, '.cordis-test-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  const file = join(root, 'effects.ts')
  const config = join(root, 'tsconfig.json')
  writeFileSync(file, contents)
  for (const [name, source] of Object.entries(imported)) writeFileSync(join(root, name), source)
  writeFileSync(
    config,
    JSON.stringify({
      compilerOptions: { module: 'NodeNext', target: 'es2022', types: ['node'], strict: true },
      files: ['effects.ts'],
    }),
  )
  const program = ts.createProgram([file], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    types: ['node'],
    strict: true,
  })
  return { root, file, config, program, source: program.getSourceFile(file), contents }
}

const refused = (reports) => reports.diagnostics.filter(({ category }) => category === 'refusal')

test('direct analysis recognizes genuine aliases while asynchronous registered work stays unknown', (context) => {
  const item = fixture(
    context,
    preamble +
      `
const alias = component
function unrelated(component: typeof alias) {
  return component({ name: 'not resolved' }, async () => {})
}
alias({ name: 'ok', requires: [Registry, Host] }, ({ use, acquire }) => {
  const stop = () => {}
  acquire({
    acquire() { process.on('exit', stop); return stop },
    release(value) { process.off('exit', value) },
  })
  const { register } = use(Registry)
  register('/ok', async (request, scope) => {
    await pause(1)
    const response = await fetch('https://example.test')
    return scope.use(Host).send(request + response.status)
  })
})
`,
  )
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.mode, 'effects')
  assert.equal(result.components, 1)
  assert.equal(result.plans, 0)
  assert.equal(result.verdict, 'unknown')
  assert.deepEqual(refused(result), [])
  assert.equal(result.obligations.filter(({ phase }) => phase === 'handler').length, 3)
  const convention = result.obligations.find(({ check }) => check === 'synchronous-activation')
  assert.equal(convention.verdict, 'verified')
  assert.equal(convention.evidence.kind, 'static-effect-proof')
  assert.ok(
    result.obligations
      .filter((item) => item !== convention)
      .every(({ verdict }) => verdict === 'unknown'),
  )
  assert.strictEqual(analyzeEffectsSource(item.program, item.source), result)
})

test('domain callback capabilities audit the trailing handler and leave projector effects unknown', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { defineCallbackService } from 'cordis-safe'
const Http = defineCallbackService<string, string>()('domain routes', {
  post(path: string, priority: number) {
    return { key: path + Math.random(), priority }
  },
})
component({ name: 'business', requires: [Http, Host, Registry] }, (activation) => {
  const routes = activation.use(Http)
  const { post: bind } = routes
  const bindPost = bind
  bindPost('/ok', 1, async (request, scope) => {
    await pause(1)
    const response = await fetch(request)
    return scope.use(Host).send(request + response.status)
  })

  const lookalike = { post() {} } as unknown as typeof routes
  lookalike.post('/fake', 1, (request) => {
    process.on('exit', () => {})
    return request
  })
  const wrongService = activation.use(Registry) as unknown as typeof routes
  wrongService.post('/wrong-service', 1, (request) => {
    process.on('exit', () => {})
    return request
  })
})
component({ name: 'broken', optional: [Http] }, (activation) => {
  activation.optional(Http)?.post('/broken', 1, async (request) => {
    process.on('exit', () => {})
    return activation.has(Http) ? request : ''
  })
})
`,
  )
  assert.deepEqual(item.program.getSemanticDiagnostics(item.source), [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.components, 2)
  assert.deepEqual(
    refused(result)
      .map(({ stableCode }) => stableCode)
      .sort(),
    ['CL6002', 'CL6003'],
  )
  const handlers = result.obligations.filter(({ phase }) => phase === 'handler')
  assert.equal(handlers.length, 6)
  assert.equal(handlers.filter(({ verdict }) => verdict === 'refuted').length, 2)
  assert.ok(handlers.every(({ verdict }) => verdict !== 'verified'))
  assert.ok(
    result.obligations
      .filter(({ phase, check }) => phase === 'activation' && check === 'managed-effects')
      .every(({ verdict }) => verdict === 'unknown'),
  )
})

test('closed event subscriptions count each listener and nested emissions remain unknown', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { defineEventService } from 'cordis-safe'
interface EventMap { saved: { id: number }; removed: number }
const Events = defineEventService<EventMap>('events')
const Notes = Events
component({ name: 'event provider', exports: [Notes], maxEffects: 1 }, (ctx) => ctx.provide(Notes))
component({ name: 'closed subscriber', requires: [Notes], maxEffects: 2 }, (ctx) => {
  const { on: subscribe } = ctx.use(Notes)
  subscribe('saved', async () => {})
  subscribe('removed', () => {})
})
component({ name: 're-emitter', requires: [Notes], maxEffects: 1 }, (ctx) => {
  ctx.use(Notes).on('removed', async (id, scope) => {
    await scope.emit(Notes, 'saved', { id })
  })
})
`,
  )
  assert.deepEqual(item.program.getSemanticDiagnostics(item.source), [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.components, 3)
  assert.equal(result.verdict, 'unknown')
  assert.deepEqual(refused(result), [])
  assert.deepEqual(
    result.obligations
      .filter(({ phase, check }) => phase === 'activation' && check === 'bounded-effects')
      .map(({ verdict, evidence }) => [verdict, evidence.effectUpperBound]),
    [
      ['verified', 1],
      ['verified', 2],
      ['verified', 1],
    ],
  )
  assert.equal(
    result.obligations.filter(({ phase, verdict }) => phase === 'handler' && verdict === 'verified')
      .length,
    6,
  )
  assert.equal(
    result.obligations.filter(({ phase, verdict }) => phase === 'handler' && verdict === 'unknown')
      .length,
    3,
  )
})

test('authentic event handlers retain scope and ambient-effect diagnostics', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { defineEventService, type EventCapability } from 'cordis-safe'
type EventMap = { saved: string }
const Events = defineEventService<EventMap>('events')
component({ name: 'event handlers', optional: [Events], requires: [Registry] }, (ctx) => {
  const routes = ctx.use(Registry)
  const forged = routes as unknown as EventCapability<EventMap>
  forged.on('saved', () => { process.on('exit', () => {}) })
  ctx.optional(Events)?.on('saved', async () => {
    process.on('exit', () => {})
    ctx.has(Events)
  })
})
`,
  )
  assert.deepEqual(item.program.getSemanticDiagnostics(item.source), [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'refused')
  assert.deepEqual(
    refused(result)
      .map(({ stableCode }) => stableCode)
      .sort(),
    ['CL6002', 'CL6003'],
  )
  const handlers = result.obligations.filter(({ phase }) => phase === 'handler')
  assert.equal(handlers.length, 3)
  assert.equal(handlers.filter(({ verdict }) => verdict === 'refuted').length, 2)
})

test('strict direct checks count closed tuple registrations and multicast protocol members', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { callback, defineService, multicast, withIdentity } from 'cordis-safe'
const SiteIdentity = Symbol('site identity')
const Site = withIdentity(SiteIdentity, defineService('site', {
  render: callback<[readonly [string, string]], string, string>(),
  changed: multicast<{ id: number }>(),
}))
component({ name: 'site provider', exports: [Site], maxEffects: 1 }, (ctx) => ctx.provide(Site))
component({ name: 'notebook', requires: [Site], maxEffects: 2 }, (ctx) => {
  const { render, changed } = ctx.use(Site)
  const register = render
  register(['alpha', '/notes'], async () => 'notes')
  changed(async () => {})
})
`,
  )
  assert.deepEqual(item.program.getSemanticDiagnostics(item.source), [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'admitted', JSON.stringify(result.diagnostics))
  assert.deepEqual(
    result.obligations
      .filter(({ phase, check }) => phase === 'activation' && check === 'bounded-effects')
      .map(({ evidence }) => evidence.effectUpperBound),
    [1, 2],
  )
  assert.equal(result.obligations.filter(({ phase }) => phase === 'handler').length, 6)
})

test('strict direct checks preserve service and capability identity across local helper calls', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { callback, defineProtocol, withIdentity } from 'cordis-safe'
const SiteIdentity = Symbol()
const Site = withIdentity(SiteIdentity, defineProtocol('site', {
  render: callback<[string], string, string>(),
}))
const ServiceAlias = Site
const forwardService = (service: typeof Site) => {
  const alias = service
  return alias
}
component({ name: 'provider', exports: [Site], maxEffects: 1 }, (ctx) => ctx.provide(Site))
component({ name: 'subscriber', requires: [Site], maxEffects: 1 }, (ctx) => {
  const getCapability = (service: typeof Site) => ctx.use(service)
  const register = (facade: ReturnType<typeof getCapability>) => {
    const render = facade.render
    render('/notes', async () => 'notes')
  }
  const capability = getCapability(forwardService(ServiceAlias))
  register(capability)
})
`,
  )
  assert.deepEqual(item.program.getSemanticDiagnostics(item.source), [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'admitted', JSON.stringify(result.diagnostics))
  assert.ok(result.obligations.every(({ verdict }) => verdict === 'verified'))
  assert.deepEqual(
    result.obligations
      .filter(({ phase, check }) => phase === 'activation' && check === 'bounded-effects')
      .map(({ evidence }) => evidence.effectUpperBound),
    [1, 1],
  )
  assert.equal(result.obligations.filter(({ phase }) => phase === 'handler').length, 3)
})

test('extended mixed protocols keep their inherited callback and operational members in distinct phases', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { extendProtocol } from 'cordis-safe'
import * as Vendor from './vendor.js'
import { Notice as changed } from './vendor.js'
const Site = extendProtocol(Vendor.Base, 'site', {
  changed,
  restarted: Vendor.Notice,
})
const Alias = Site
component({ name: 'site provider', exports: [Site], maxEffects: 1 }, (ctx) => {
  const api = {
    async lookup(_id: string) { return 'notes' },
    ignored() { process.on('exit', () => {}) },
  }
  ctx.provide(Site, api)
})
component({ name: 'subscriber', requires: [Alias], maxEffects: 2 }, (ctx) => {
  const facade = ctx.use(Alias)
  const render = facade.render
  render(['/notes', 'index'], async () => 'notes')
  facade.changed(async () => {})
})
`,
    {
      'vendor.ts': `
import { callback, defineService, multicast, operation } from 'cordis-safe'
export const Notice = multicast<{ id: number }>()
const lookup = operation<(id: string) => Promise<string>>()
const descriptor = callback<[readonly [path: string, section: string]], string, string>()
const render = descriptor
export const Base = defineService('third party site', { lookup, render })
`,
    },
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'admitted', JSON.stringify(result.diagnostics))
  assert.deepEqual(refused(result), [])
  assert.equal(result.obligations.filter(({ phase }) => phase === 'operation').length, 3)
  assert.equal(result.obligations.filter(({ phase }) => phase === 'handler').length, 6)
  assert.deepEqual(
    result.obligations
      .filter(({ phase, check }) => phase === 'activation' && check === 'bounded-effects')
      .map(({ evidence }) => evidence.effectUpperBound),
    [1, 2],
  )
})

test('mutable and opaque protocol descriptor compositions remain unknown', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { defineService, multicast } from 'cordis-safe'
const original = multicast<number>()
let changed = original
const Mutable = defineService('mutable binding', { changed })
const Wrapped = defineService('opaque wrapper', { changed: wrap(original) })
declare function wrap<V>(value: V): V
const table = { changed: original }
const Shared = defineService('mutable container', table)
const Picked = defineService('mutable property', { changed: table.changed })

component({ name: 'mutable', requires: [Mutable] }, (ctx) => ctx.use(Mutable).changed(() => {}))
component({ name: 'opaque', requires: [Wrapped] }, (ctx) => ctx.use(Wrapped).changed(() => {}))
component({ name: 'container', requires: [Shared] }, (ctx) => ctx.use(Shared).changed(() => {}))
component({ name: 'property', requires: [Picked] }, (ctx) => ctx.use(Picked).changed(() => {}))
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'unknown')
  assert.deepEqual(refused(result), [])
  assert.equal(
    result.obligations.filter(
      ({ phase, check, verdict }) =>
        phase === 'activation' && check === 'bounded-effects' && verdict === 'unknown',
    ).length,
    4,
  )
})

test('protocol operation contracts track deferred activation capture and leave opaque calls unknown', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { callback, defineService, extendProtocol, multicast, operation } from 'cordis-safe'
const Base = defineService('base', { lookup: operation<(path: string) => string>() })
const Site = extendProtocol(Base, 'site', {
  render: callback<[path: string], string, string>(),
  changed: multicast<number>(),
})
component({ name: 'capturing provider', exports: [Site], maxEffects: 1 }, (ctx) => {
  const create = (captured: typeof ctx) => {
    const isActive = () => captured.has(Site)
    return { lookup() { return isActive() ? 'active' : 'closed' } }
  }
  ctx.provide(Site, create(ctx))
})
component({ name: 'business calls', requires: [Site], maxEffects: 2 }, (ctx) => {
  ctx.use(Site).render('/notes', (path, scope) => scope.use(Site).lookup(path))
  ctx.use(Site).changed(async (revision, scope) => {
    await scope.use(Site).render('/notes', String(revision))
  })
})
const Unknown = extendProtocol(Site, 'opaque', loadDescriptors())
declare function loadDescriptors(): { extra: ReturnType<typeof multicast<boolean>> }
component({ name: 'opaque extension', requires: [Unknown] }, (ctx) => {
  ctx.use(Unknown).extra(() => {})
})
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.deepEqual(
    refused(result).map(({ stableCode }) => stableCode),
    ['CL6002'],
  )
  assert.match(refused(result)[0].message, /operation captures activation authority/)
  assert.equal(
    result.obligations.filter(({ phase, verdict }) => phase === 'operation' && verdict === 'refuted')
      .length,
    1,
  )
  assert.ok(
    result.obligations.some(
      ({ phase, check, verdict, evidence }) =>
        phase === 'activation' &&
        check === 'bounded-effects' &&
        verdict === 'verified' &&
        evidence.effectUpperBound === 1,
    ),
  )
  assert.ok(
    result.obligations
      .filter(({ phase }) => phase === 'handler')
      .every(({ verdict }) => verdict === 'unknown'),
  )
  assert.ok(
    result.obligations.some(
      ({ phase, check, verdict }) =>
        phase === 'activation' && check === 'bounded-effects' && verdict === 'unknown',
    ),
  )
})

test('scoped provider implementation audits real owned authority and accepts the same-generation builder in projection', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { defineService, operation } from 'cordis-safe'
const Source = defineService('source', { label: operation<() => string>() })
const Store = defineService('store', { read: operation<(key: string) => Promise<string>>() })
let external: unknown

component({ name: 'bad provider', requires: [Source], exports: [Store], maxEffects: 1 }, (activation) => {
  const { implement } = activation
  const wrap = implement
  activation.provide(Store, {
    read: wrap(async (scope, key: string) => {
      const escaped = scope.self(Store)
      external = escaped
      return scope.use(Source).label() + key
    }),
  })
})
component({ name: 'projected provider', requires: [Source], exports: [Store], maxEffects: 1 }, (activation) => {
  activation.provideAsync(Store, {
    acquire() { return 'lease' },
    release() {},
    operations(lease) {
      return { read: activation.implement(async (scope, key: string) =>
        scope.use(Source).label() + lease + key) }
    },
  })
})
component({ name: 'fake builder', requires: [Registry] }, (activation) => {
  const borrowed = activation.use(Registry) as unknown as typeof activation
  borrowed.implement(async (scope) => {
    external = scope
    return 'a capability is not activation authority'
  })
  const fake = { implement(value: unknown) { return value } } as unknown as typeof activation
  fake.implement(async (scope) => {
    external = scope
    return 'not a scoped provider'
  })
})
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.deepEqual(
    refused(result).map(({ stableCode }) => stableCode),
    ['CL6002'],
  )
  assert.match(refused(result)[0].message, /outside this callback/)
  const operations = result.obligations.filter(({ phase }) => phase === 'operation')
  assert.equal(operations.length, 6)
  assert.equal(operations.filter(({ verdict }) => verdict === 'refuted').length, 1)
  assert.equal(operations.filter(({ verdict }) => verdict === 'unknown').length, 5)
  assert.deepEqual(
    result.structuralWords.slice(0, 2).map(({ steps }) => steps.map(({ op }) => op)),
    [['provide'], ['provideAsync']],
  )
})

test('structured local scopes diagnose exact child escapes through immutable aliases', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { callback, defineService, operation } from 'cordis-safe'
const Entry = defineService('entry', { run: callback<[key: string], string, unknown>() })
const LocalOperations = defineService('local operations', {
  probe: operation<() => Promise<unknown>>(),
  snapshot: operation<() => string>(),
})
const Resource = defineService('resource', { read: operation<() => string>() })
let external: unknown

component({ name: 'managed local handler', requires: [Entry, Host], resources: [Resource] }, (ctx) => {
  ctx.use(Entry).run('store', async (_payload, scope) => {
    const { withScope } = scope
    const fork = withScope
    const store = (child: typeof scope) => {
      const borrowed = child
      const capability = borrowed.use(Host)
      const alias = capability
      external = alias
      return 'okay'
    }
    const work = store
    return fork(work)
  })
  ctx.use(Entry).run('resource', async (_payload, scope) => {
    return scope.withScope(async (child) => {
      const lease = await child.acquire(Resource, {
        acquire: () => ({ read: () => 'lease' }),
        release: () => {},
      })
      return lease
    })
  })
  ctx.use(Entry).run('raw', async (_payload, scope) => {
    return scope.withScope(async (child) => {
      void Promise.resolve().then(() => child.use(Host).send('detached'))
      return 'raw promise remains unknown'
    })
  })
  ctx.use(Entry).run('fake', async (_payload, scope) => {
    const fake = { withScope(_body: unknown) {} } as unknown as typeof scope
    return fake.withScope(async (child) => {
      external = child
      return 'no authentic local scope'
    })
  })
})
component({ name: 'managed provider child', exports: [LocalOperations] }, (ctx) => {
  ctx.provide(LocalOperations, {
    snapshot: () => 'own',
    probe: ctx.implement(async (scope) => {
      return scope.withScope(async (child) => {
        const own = child.self(LocalOperations)
        return own.snapshot
      })
    }),
  })
})
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  const findings = refused(result)
  assert.deepEqual(
    findings.map(({ stableCode }) => stableCode),
    ['CL6002', 'CL6002', 'CL6002'],
  )
  const at = (text) => item.contents.split('\n').findIndex((line) => line.includes(text)) + 1
  assert.deepEqual(
    findings.map(({ line }) => line),
    [at('external = alias'), at('return lease'), at('return own.snapshot')],
  )
  assert.equal(findings.filter(({ message }) => /outside this callback/.test(message)).length, 1)
  assert.equal(
    findings.filter(({ message }) => /return value carries effect authority/i.test(message)).length,
    2,
  )
  const children = result.obligations.filter(({ phase }) => phase === 'local-scope')
  const effects = children.filter(({ check }) => check !== 'async-work-ownership')
  assert.equal(effects.length, 12)
  assert.equal(effects.filter(({ verdict }) => verdict === 'refuted').length, 3)
  assert.equal(effects.filter(({ verdict }) => verdict === 'unknown').length, 9)
  assert.deepEqual(
    children
      .filter(({ check }) => check === 'async-work-ownership')
      .map(({ verdict, line, evidence }) => [verdict, line, evidence.ownership]),
    [
      ['verified', at('const lease = await child.acquire'), 'framework-resource'],
      ['unknown', at('void Promise.resolve().then'), undefined],
    ],
  )
  assert.ok(result.diagnostics.some(({ message }) => /including detached promises/.test(message)))
})

test('actual runtime binding and escaped host members are refused in all managed phases', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { callback, createLifecycleRuntime, defineService, operation, type LifecycleRuntime } from 'cordis-safe'
const Site = defineService('site', {
  read: callback<[], string, string>(),
  inspect: operation<() => void>(),
})
const create = createLifecycleRuntime
const hostRuntime = create({ roots: [] })
const aliasedRuntime = hostRuntime
const host = hostRuntime.bind(Site)
const { read: hostRead } = host
const escaped = hostRead
void escaped('allowed at the host')

const fakeRuntime = { bind() { return host } } as unknown as LifecycleRuntime
const fakeHost = { read: () => Promise.resolve(undefined) } as unknown as typeof host
declare function chooseRuntime(): LifecycleRuntime
const opaqueRuntime = chooseRuntime()

component({ name: 'managed', exports: [Site] }, (ctx) => {
  aliasedRuntime.bind(Site)
  void escaped('activation')
  fakeRuntime.bind(Site)
  opaqueRuntime.bind(Site)
  void fakeHost.read('unknown')

  ctx.provide(Site, { inspect() { void escaped('provider') } })
  ctx.use(Site).read(async (request, scope) => {
    hostRuntime.bind(Site)
    const invoke = escaped
    await invoke(request)
    scope.use(Site).inspect()
    await fakeHost.read(request)
    return request
  })
})
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  const findings = refused(result)
  assert.equal(findings.length, 5, JSON.stringify(findings))
  assert.ok(findings.every(({ stableCode }) => stableCode === 'CL6003'))
  assert.equal(findings.filter(({ message }) => message.startsWith('runtime.bind')).length, 2)
  assert.equal(
    findings.filter(({ message }) => message.startsWith('bound host protocol member')).length,
    3,
  )
  assert.equal(findings.filter(({ message }) => message.includes('activation scope')).length, 2)
  assert.equal(findings.filter(({ message }) => message.includes('invocation scope')).length, 3)
  assert.deepEqual(
    result.obligations
      .filter(({ check, verdict }) => check === 'managed-effects' && verdict === 'refuted')
      .map(({ phase }) => phase)
      .sort(),
    ['activation', 'handler', 'operation'],
  )
})

test('closed protocol data writes preserve evidence through typed helpers and aliases', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { defineProtocol, multiset, priorityRegister } from 'cordis-safe'
interface Settings { active: boolean; rules: readonly { label: string }[] }
const Catalog = defineProtocol('catalog', {
  settings: priorityRegister<[tenant: string], Settings>(),
  tags: multiset<[key: readonly [string, string]], string>(),
})
component({ name: 'provider', exports: [Catalog], maxEffects: 1 }, (ctx) => ctx.provide(Catalog))
component({ name: 'contributor', requires: [Catalog], maxEffects: 2 }, (ctx) => {
  const facade = ctx.use(Catalog)
  const forward = (member: typeof facade, value: Settings) => {
    const settings = member.settings
    const priority = 2
    settings('alpha', { value, priority })
    member.tags(['alpha', 'tools'], 'search')
  }
  forward(facade, { active: true, rules: [{ label: 'open' }] })
})
`,
  )
  const diagnostics = item.program
    .getSemanticDiagnostics(item.source)
    .map(({ messageText }) => ts.flattenDiagnosticMessageText(messageText, '\n'))
  assert.deepEqual(diagnostics, [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'admitted', JSON.stringify(result.diagnostics))
  assert.ok(result.obligations.every(({ verdict }) => verdict === 'verified'))
  assert.deepEqual(
    result.obligations
      .filter(({ phase, check }) => phase === 'activation' && check === 'bounded-effects')
      .map(({ evidence }) => evidence.effectUpperBound),
    [1, 2],
  )
  assert.equal(result.obligations.filter(({ phase }) => phase === 'handler').length, 0)
})

test('dynamic data writes stay unknown and a function payload is not mistaken for an event handler', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { callback, defineProtocol, multiset, priorityRegister, type JsonValue } from 'cordis-safe'
const Catalog = defineProtocol('catalog', {
  settings: priorityRegister<[string], unknown>(),
  tags: multiset<[string], unknown>(),
  render: callback<[string], string, string>(),
})
declare const dynamic: JsonValue
component({ name: 'dynamic', requires: [Catalog] }, (ctx) => {
  ctx.use(Catalog).tags('alpha', dynamic)
})
component({ name: 'function payload', requires: [Catalog] }, (ctx) => {
  const invalidData = (() => { process.on('exit', () => {}) }) as unknown as JsonValue
  ctx.use(Catalog).tags('alpha', invalidData)
})
component({ name: 'forged callback signature', requires: [Catalog] }, (ctx) => {
  const members = ctx.use(Catalog)
  const notARenderHandler = members.tags as unknown as typeof members.render
  notARenderHandler('alpha', () => { process.on('exit', () => {}); return 'false positive' })
})
component({ name: 'malformed priority', requires: [Catalog] }, (ctx) => {
  ctx.use(Catalog).settings('alpha', { value: true, priority: 1.5 })
})
`,
  )
  const diagnostics = item.program
    .getSemanticDiagnostics(item.source)
    .map(({ messageText }) => ts.flattenDiagnosticMessageText(messageText, '\n'))
  assert.deepEqual(diagnostics, [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'unknown')
  assert.deepEqual(refused(result), [])
  assert.equal(result.obligations.filter(({ phase }) => phase === 'handler').length, 0)
  assert.equal(
    result.obligations.filter(
      ({ check, verdict }) => check === 'bounded-effects' && verdict === 'unknown',
    ).length,
    4,
  )
})

test('projected protocol handlers are audited through authentic immutable capability aliases', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { callback, defineProtocol, multicast, operation } from 'cordis-safe'
const Site = defineProtocol('site', {
  lookup: operation<(path: string) => string>(),
  render: callback<[string], string, string>({ key(path) { return ['render', path] } }),
  changed: multicast<number>(),
})
component({ name: 'mixed subscriber', optional: [Site] }, (ctx) => {
  const facade = ctx.optional(Site)
  facade?.render('/real', (request) => ctx.has(Site) ? request : '')
  facade?.changed(async () => {
    await pause(1)
    process.on('exit', () => {})
  })
  const forged = { render() {} } as unknown as NonNullable<typeof facade>
  forged.render('/fake', (request) => {
    process.on('exit', () => {})
    return request
  })
})
`,
  )
  assert.deepEqual(item.program.getSemanticDiagnostics(item.source), [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'refused')
  assert.deepEqual(
    refused(result)
      .map(({ stableCode }) => stableCode)
      .sort(),
    ['CL6002', 'CL6003'],
  )
  const handlers = result.obligations.filter(({ phase }) => phase === 'handler')
  assert.equal(handlers.length, 6)
  assert.equal(handlers.filter(({ verdict }) => verdict === 'refuted').length, 2)
  assert.ok(
    result.obligations.some(
      ({ phase, check, verdict }) =>
        phase === 'activation' && check === 'managed-effects' && verdict === 'unknown',
    ),
  )
})

test('structural receipts join equal order across branches and retain distinct construction occurrences', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { defineService, operation, withIdentity } from 'cordis-safe'
import { Base, SameName } from './tokens.js'
const Name = Symbol()
const alias = withIdentity(Name, Base)
const Child = component({ name: 'child' }, () => {})
const Another = component({ name: 'child' }, () => {})
const Clock = defineService('clock', { read: operation<() => number>() })

component({ name: 'stable', exports: [Base], children: [Child] }, (ctx, flag: boolean) => {
  const select = (a: typeof Base, b: typeof Base) => {
    if (flag) return a
    return b
  }
  const stage = (ref: typeof Base) => ctx.provide(ref)
  if (flag) {
    stage(select(Base, alias))
    ctx.spawn(Child, undefined)
    return
  }
  stage(alias)
  ctx.spawn(Child, undefined)
})
component({ name: 'different order', exports: [Base, SameName] }, (ctx, flag: boolean) => {
  if (flag) {
    ctx.provide(Base)
    ctx.provide(SameName)
  } else {
    ctx.provide(SameName)
    ctx.provide(Base)
  }
})
component({ name: 'different child', children: [Child, Another] }, (ctx, flag: boolean) => {
  if (flag) ctx.spawn(Child, undefined)
  else ctx.spawn(Another, undefined)
})
component({ name: 'single evaluation', exports: [Base], children: [Child] }, (ctx) => {
  const ordinaryData = { acquire: ctx.provide(Base), release: undefined }
  ctx.spawn(Child, undefined)
})
component({ name: 'async startup', exports: [Clock] }, (ctx) => {
  ctx.provideAsync(Clock, {
    acquire() { return 1 },
    release() {},
    operations(lease) { return { read() { return lease } } },
  })
})
component({ name: 'opaque activation' }, () => { throw new Error('application failure') })
component({ name: 'deferred', requires: [Registry] }, (ctx) => {
  ctx.use(Registry).register('/notes', () => { throw new Error('handler failure') })
})
export function fresh() {
  const Key = defineService('fresh', {})
  return component({ name: 'fresh target', exports: [Key] }, (ctx) => ctx.provide(Key))
}
`,
    {
      'tokens.ts': `
import { defineService } from 'cordis-safe'
export const Base = defineService('same', {})
export const SameName = defineService('same', {})
`,
    },
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const report = analyzeEffectsSource(item.program, item.source)
  const byName = (name) => {
    const start = item.contents.indexOf("component({ name: '" + name + "'")
    assert.notEqual(start, -1)
    return report.structuralWords.find(({ component }) => component.offset === start)
  }
  const stable = byName('stable')
  assert.equal(stable.status, 'exact')
  assert.equal(stable.scope, 'normally-returning-activation')
  assert.deepEqual(
    stable.steps.map(({ op }) => op),
    ['provide', 'spawn'],
  )
  assert.equal(stable.steps[0].target.file, join(item.root, 'tokens.ts'))
  assert.equal(stable.steps[0].target.line, 3)
  assert.equal(stable.steps[1].target.offset, item.contents.indexOf("component({ name: 'child'"))
  assert.ok(Object.isFrozen(stable) && Object.isFrozen(stable.steps[0].target))
  for (const name of ['different order', 'different child']) {
    const mismatch = byName(name)
    assert.equal(mismatch.status, 'unknown')
    assert.match(mismatch.reason, /disagree on structural effect order or reference identity/)
  }
  assert.deepEqual(
    byName('single evaluation').steps.map(({ op }) => op),
    ['provide', 'spawn'],
  )
  assert.deepEqual(
    byName('async startup').steps.map(({ op }) => op),
    ['provideAsync'],
  )
  assert.equal(byName('opaque activation').status, 'unknown')
  assert.deepEqual(byName('deferred').steps, [])
  assert.match(byName('fresh target').reason, /singleton constructor identity/)
  const cli = spawnSync(
    process.execPath,
    [bin, 'check', '--effects', '--project', item.config, '--format', 'json'],
    { cwd: item.root, encoding: 'utf8' },
  )
  assert.equal(cli.status, 0, cli.stderr)
  const fromCli = JSON.parse(cli.stdout).structuralWords.find(
    ({ component }) => component.offset === stable.component.offset,
  )
  assert.equal(fromCli.component.file, 'effects.ts')
  assert.equal(fromCli.steps[0].target.file, 'tokens.ts')
})

test('explicit module roots produce a conditional source assembly and diagnose exact profile premises', async (context) => {
  const item = fixture(
    context,
    `
export {
  roots,
  missingGlobal,
  missingLocal,
  omittedProvision,
  privateCycle,
  optional,
  dynamic,
  mutableArray,
} from './assembly.js'
`,
    {
      'tokens.ts': `
import { defineService } from 'cordis-safe'
export const Public = defineService('public', {})
export const First = defineService('same name', {})
export const Second = defineService('same name', {})
`,
      'assembly.ts': `
import { defineComponent, local, withIdentity } from 'cordis-safe'
import { Public, First, Second } from './tokens.js'
import * as Tokens from './tokens.js'
const Identity = Symbol()
const FirstAlias = withIdentity(Identity, First)
const Provider = defineComponent({ name: 'provider', exports: [Public] }, (ctx) => ctx.provide(Public))
const Child = defineComponent({
  name: 'branch',
  requires: [Public, local(First)],
  exports: [{ service: Second, priority: 2 }],
}, (ctx) => ctx.provide(Tokens.Second))
const Parent = defineComponent({
  name: 'branch',
  requires: [Public],
  provides: [First],
  children: [Child],
}, (ctx, flag: boolean) => {
  if (flag) ctx.provide(First)
  else ctx.provide(FirstAlias)
  ctx.spawn(Child, undefined)
})
const chosen = Object.freeze([Provider, Parent])
export { chosen as roots }

const NoGlobal = defineComponent({
  name: 'no global',
  provides: [First],
  children: [Child],
}, (ctx) => {
  ctx.provide(First)
  ctx.spawn(Child, undefined)
})
export const missingGlobal = Object.freeze([Provider, NoGlobal])
const NoLocal = defineComponent({
  name: 'no local',
  requires: [Public],
  children: [Child],
}, (ctx) => ctx.spawn(Child, undefined))
export const missingLocal = Object.freeze([Provider, NoLocal])
const Incomplete = defineComponent({ name: 'missing provide', exports: [Public] }, () => {})
export const omittedProvision = Object.freeze([Incomplete])
const PrivateSelf = defineComponent({ name: 'private KAbove cycle', requires: [First], provides: [First] }, (ctx) => ctx.provide(First))
export const privateCycle = Object.freeze([PrivateSelf])
const Optional = defineComponent({ name: 'optional profile', optional: [First] }, () => {})
export const optional = Object.freeze([Optional])
let Mutable = Provider
export function replace() { Mutable = Incomplete }
export const dynamic = Object.freeze([Mutable])
export const mutableArray = [Provider, Parent] as const
const Unselected = defineComponent({ name: 'not a root' }, () => { throw new Error('unselected') })
`,
    },
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const inspect = (exportName) =>
    inspectEffectsAssembly(item.config, { entry: 'effects.ts', exportName })
  const result = inspect()
  assert.equal(result.kind, 'conditional-source-assembly')
  assert.equal(result.status, 'candidate', JSON.stringify(result.issues))
  assert.equal(result.programBound, 2)
  assert.deepEqual(
    result.rows.map(({ name }) => name),
    ['provider', 'branch', 'branch'],
  )
  assert.equal(result.roots.length, 2)
  assert.ok(Object.values(result.checks).every((status) => status === 'verified'))
  const [provider, parent, child] = result.rows
  assert.notEqual(parent.component.id, child.component.id)
  assert.notEqual(parent.provisions[0].service.id, child.provisions[0].service.id)
  assert.equal(parent.provisions[0].service.file, 'tokens.ts')
  assert.equal(parent.provisions[0].priority, null)
  assert.equal(child.provisions[0].priority, 2)
  assert.equal(
    child.requirements.find(({ local }) => local).service.id,
    parent.provisions[0].service.id,
  )
  assert.deepEqual(result.ranks, [
    [provider.component.id, 0],
    [parent.component.id, 1],
    [child.component.id, 2],
  ])
  for (const [name, check] of Object.entries({
    missingGlobal: 'globalInheritance',
    missingLocal: 'localCapture',
    omittedProvision: 'totalProvision',
    privateCycle: 'kAbove',
    optional: 'requiredOnly',
  })) {
    const invalid = inspect(name)
    assert.equal(invalid.status, 'refused')
    assert.equal(invalid.checks[check], 'refused')
    assert.ok(invalid.issues.some((issue) => issue.check === check && issue.at.file === 'assembly.ts'))
  }
  assert.equal(inspect('optional').checks.kAbove, 'verified')
  for (const name of ['dynamic', 'mutableArray', 'missing']) {
    const opaque = inspect(name)
    assert.equal(opaque.status, 'unknown')
    assert.equal(opaque.checks.source, 'unknown')
  }
  const cli = spawnSync(
    process.execPath,
    [
      bin,
      'inspect',
      '--effects',
      '--project',
      item.config,
      '--entry',
      'effects.ts',
      '--format',
      'json',
    ],
    { cwd: item.root, encoding: 'utf8' },
  )
  assert.equal(cli.status, 0, cli.stderr)
  assert.deepEqual(JSON.parse(cli.stdout), JSON.parse(JSON.stringify(result)))

  // Explicitly load this controlled fixture outside the analyzer and compare both runtime branches.
  for (const input of ['effects', 'assembly', 'tokens']) {
    const source = readFileSync(join(item.root, input + '.ts'), 'utf8')
    const { outputText } = ts.transpileModule(source, {
      compilerOptions: { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 },
    })
    writeFileSync(join(item.root, input + '.js'), outputText)
  }
  const { roots } = await import(pathToFileURL(join(item.root, 'effects.js')).href)
  for (const flag of [false, true]) {
    const runtime = createLifecycleRuntime({ roots, traceLifecycle: true })
    const supplied = runtime.install(roots[0], undefined)
    const nested = runtime.install(roots[1], flag)
    try {
      await runtime.settle()
      const trace = runtime.takeLifecycleTrace()
      const realizedRoots = trace.filter(({ kind }) => kind === 'root')
      const spawned = trace.filter(({ kind }) => kind === 'spawn')
      assert.equal(realizedRoots.length, 2)
      assert.equal(spawned.length, 1)
      const byComponent = new Map([
        [realizedRoots[0].component, provider],
        [realizedRoots[1].component, parent],
        [spawned[0].component, child],
      ])
      const services = new Map()
      for (const declared of trace.filter(({ kind }) => kind === 'declare')) {
        const expected = byComponent.get(declared.component).provisions
        assert.deepEqual(
          declared.provisions.map(([, priority]) => priority),
          expected.map(({ priority }) => priority),
        )
        declared.provisions.forEach(([id], index) => services.set(expected[index].service.id, id))
      }
      assert.equal(new Set(services.values()).size, 3)
      const byInstance = new Map(
        [...realizedRoots, ...spawned].map((item) => [item.instance, byComponent.get(item.component)]),
      )
      for (const begin of trace.filter(({ kind }) => kind === 'begin')) {
        const expected = byInstance
          .get(begin.instance)
          .word.map((step) =>
            step.op === 'spawn'
              ? ['spawn', spawned[0].component]
              : [step.op, services.get(step.service.id)],
          )
        const actual = trace
          .filter((item) => item.generation === begin.generation)
          .filter(({ kind }) => kind === 'provide' || kind === 'spawn')
          .map((item) =>
            item.kind === 'spawn'
              ? ['spawn', item.component]
              : [item.asynchronous ? 'provideAsync' : 'provide', item.service],
          )
        assert.deepEqual(actual, expected)
      }
      assert.equal(trace.filter(({ kind }) => kind === 'publish').length, 3)
    } finally {
      await runtime.dispose(nested)
      await runtime.dispose(supplied)
    }
  }
})

test('source assembly ranks distinct projection grants on one physical dependency', (context) => {
  const item = fixture(
    context,
    `
import { defineComponent, defineService, local, multicast, multiset, select } from 'cordis-safe'
const Notes = defineService('notes', { tags: multiset<[], string>(), created: multicast<string>() })
const Reader = select(Notes, { invoke: ['tags'] })
const Observer = select(Notes, { activate: ['created'] })
const ObserverAlias = Observer
const Provider = defineComponent({ name: 'notes', exports: [Notes] }, ctx => ctx.provide(Notes))
const Consumer = defineComponent({
  name: 'consumer', requires: [Reader], optional: [ObserverAlias],
}, () => {})
const Duplicate = defineComponent({ name: 'duplicate', requires: [Observer, ObserverAlias] }, () => {})
const Ambiguous = defineComponent({ name: 'ambiguous', requires: [Reader, local(Observer)] }, () => {})
export const roots = Object.freeze([Provider, Consumer])
export const duplicate = Object.freeze([Provider, Duplicate])
export const ambiguous = Object.freeze([Provider, Ambiguous])
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const inspect = (exportName) =>
    inspectEffectsAssembly(item.config, { entry: 'effects.ts', exportName })
  const result = inspect()
  assert.equal(result.status, 'candidate', JSON.stringify(result.issues))
  assert.equal(result.checks.requiredOnly, 'verified')
  const [provider, consumer] = result.rows
  assert.equal(consumer.requirements.length, 1)
  const [dependency] = consumer.requirements
  assert.equal(dependency.service.id, provider.provisions[0].service.id)
  assert.equal(dependency.optional, false)
  assert.equal(dependency.directAccess, false)
  assert.deepEqual(
    dependency.projections.map(({ invoke, activate }) => [invoke, activate]),
    [
      [['tags'], []],
      [[], ['created']],
    ],
  )
  assert.equal(new Set(dependency.projections.map(({ reference }) => reference.id)).size, 2)
  assert.ok(
    inspect('duplicate').issues.some(({ message }) => /Duplicate dependency identity/.test(message)),
  )
  assert.ok(
    inspect('ambiguous').issues.some(({ message }) => /both a local and a global/.test(message)),
  )
})

test('source assembly preserves Realm placement identity, exact import grants, and distinct own lanes', (context) => {
  const item = fixture(
    context,
    `
import { defineComponent, defineRealm, defineService, multiset, select } from 'cordis-safe'
const Model = defineService('model', { tools: multiset<[], string>() })
const Tools = defineService('tools', { names: multiset<[], string>() })
const Reader = select(Model, { invoke: ['tools'] })
const Another = select(Model, { invoke: ['tools'] })
const shared = defineRealm('shared')
const alpha = defineRealm('tenant', { imports: [{ service: Model, from: shared, allow: [Reader] }] })
const beta = defineRealm('tenant', { imports: [{ service: Model, from: alpha }] })
const extended = defineRealm('other', { imports: [{ service: Model, from: alpha, allow: [Another] }] })
const Provider = defineComponent({ name: 'model', exports: [Model] }, ctx => ctx.provide(Model))
const Worker = defineComponent({
  name: 'worker', requires: [Reader], provides: [Model], exports: [Tools],
}, ctx => {
  ctx.provide(Model)
  ctx.provide(Tools)
})
const Wrong = defineComponent({ name: 'wrong authority', requires: [Another] }, () => {})
const Writer = defineComponent({ name: 'wrong export', exports: [Model] }, ctx => ctx.provide(Model))
function environment(): typeof alpha { return alpha }
const opaqueRealm = environment()
export const roots = Object.freeze([
  Object.freeze({ component: Provider, realm: shared }),
  Object.freeze({ component: Worker, realm: alpha }),
  Object.freeze({ component: Worker, realm: beta }),
])
export const wrong = Object.freeze([Object.freeze({ component: Wrong, realm: beta })])
export const widen = Object.freeze([Object.freeze({ component: Wrong, realm: extended })])
export const wrongExport = Object.freeze([Object.freeze({ component: Writer, realm: alpha })])
export const unknown = Object.freeze([Object.freeze({ component: Worker, realm: opaqueRealm })])
export const mutable = Object.freeze([{ component: Worker, realm: alpha }])
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const inspect = (exportName) =>
    inspectEffectsAssembly(item.config, { entry: 'effects.ts', exportName })
  const result = inspect()
  assert.equal(result.status, 'candidate', JSON.stringify(result.issues))
  assert.deepEqual(
    result.rows.map((row) => row.name),
    ['model', 'worker', 'worker'],
  )
  const [provider, a, b] = result.rows
  assert.notEqual(a.component.id, b.component.id)
  assert.notEqual(a.realm.id, b.realm.id)
  assert.notEqual(a.provisions[0].service.id, b.provisions[0].service.id)
  assert.notEqual(a.provisions[1].service.id, b.provisions[1].service.id)
  assert.equal(a.requirements[0].service.id, b.requirements[0].service.id)
  assert.equal(a.requirements[0].service.id, provider.provisions[0].service.id)
  assert.notEqual(a.requirements[0].service.id, a.provisions[0].service.id)
  assert.equal(result.realms.length, 3)
  const inherited = result.realms[2].imports[0]
  assert.equal(inherited.origin.id, provider.realm.id)
  assert.equal(inherited.from.id, a.realm.id)
  assert.deepEqual(inherited.allow, result.realms[1].imports[0].allow)
  assert.equal(new Map(result.ranks).get(a.component.id), 1)
  assert.equal(new Map(result.ranks).get(b.component.id), 1)
  assert.ok(inspect('wrong').issues.some(({ message }) => /exact service or projection/.test(message)))
  assert.ok(inspect('widen').issues.some(({ message }) => /cannot widen/.test(message)))
  assert.ok(inspect('wrongExport').issues.some(({ message }) => /cannot publicly export/.test(message)))
  assert.equal(inspect('unknown').status, 'unknown')
  assert.equal(inspect('mutable').status, 'unknown')
})

test('invocation analysis locates authentic Realm and audit host operations from a handler', (context) => {
  const item = fixture(
    context,
    `
import { callback, createLifecycleRuntime, defineComponent, defineRealm, defineService } from 'cordis-safe'
const realm = defineRealm('tenant')
const Routes = defineService('routes', { get: callback<[], null, null>() })
const Registry = defineComponent({ name: 'registry', exports: [Routes] }, ctx => ctx.provide(Routes))
const Handler = defineComponent({ name: 'handler', requires: [Routes] }, ctx => {
  ctx.use(Routes).get(() => {
    runtime.admit({ realm, roots: [Registry] })
    runtime.lifecycleTraceIdentity({ kind: 'realm', realm })
    runtime.takeChronologicalTrace()
    return null
  })
})
const runtime = createLifecycleRuntime({ roots: [{ realm, component: Registry }, { realm, component: Handler }] })
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  const refusals = result.diagnostics.filter(({ stableCode }) => stableCode === 'CL6003')
  assert.equal(refusals.length, 3)
  assert.match(refusals[0].message, /runtime.admit belongs at the host boundary/)
  assert.match(refusals[1].message, /runtime.lifecycleTraceIdentity belongs at the host boundary/)
  assert.match(refusals[2].message, /runtime.takeChronologicalTrace belongs at the host boundary/)
})

test('reaction metadata stays outside strict effects and sealed assembly certificates', (context) => {
  const item = fixture(
    context,
    `
import { defineComponent, defineService, select } from 'cordis-safe'
const Subject = defineService('subject', {})
const Exact = select(Subject, {})
const Host = defineComponent({ name: 'host', exports: [Subject] }, ctx => ctx.provide(Subject))
const Effect = defineComponent({ name: 'effect', requires: [Exact] }, () => {})
const Plugin = defineComponent({
  name: 'plugin',
  "reactions": [{ component: Effect, subject: Exact }],
}, () => {})
export const roots = Object.freeze([Host, Plugin])
export const ordinaryRoots = Object.freeze([Host])
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'unknown')
  assert.deepEqual(refused(result), [])
  const reaction = result.structuralWords.at(-1)
  assert.equal(reaction.status, 'unknown')
  assert.match(reaction.reason, /Declared reactions.*endpoint ranks and grants/)
  assert.equal(result.structuralWords[0].status, 'exact')
  assert.equal(result.structuralWords[1].status, 'exact')
  assert.ok(result.diagnostics.some(({ message }) => /Declared reactions/.test(message)))

  const cli = spawnSync(
    process.execPath,
    [bin, 'check', '--effects', '--project', item.config, '--strict', '--format', 'json'],
    { cwd: item.root, encoding: 'utf8' },
  )
  assert.equal(cli.status, 1, cli.stderr)
  assert.equal(JSON.parse(cli.stdout).verdict, 'unknown')

  const assembly = inspectEffectsAssembly(item.config, { entry: 'effects.ts', lexical: true })
  assert.equal(assembly.status, 'unknown')
  assert.equal(assembly.lexical.status, 'unknown')
  assert.equal(assembly.checks.source, 'unknown')
  assert.equal(assembly.ranks, undefined)
  assert.deepEqual(
    assembly.rows.map(({ name }) => name),
    ['host', 'plugin', 'effect'],
  )
  assert.equal(assembly.reactionCatalog.status, 'verified')
  const [host, owner, effect] = assembly.rows
  const [edge] = owner.declaredReactions
  assert.equal(edge.component.id, effect.component.id)
  assert.equal(edge.service.id, host.provisions[0].service.id)
  assert.equal(edge.projection.id, effect.requirements[0].projections[0].reference.id)
  assert.deepEqual(assembly.reactionCatalog.ranks, [
    [host.component.id, 0],
    [owner.component.id, 0],
    [effect.component.id, 1],
  ])
  const lexicalCli = spawnSync(
    process.execPath,
    [
      bin,
      'inspect',
      '--effects',
      '--lexical',
      '--project',
      item.config,
      '--entry',
      'effects.ts',
      '--format',
      'json',
    ],
    { cwd: item.root, encoding: 'utf8' },
  )
  assert.equal(lexicalCli.status, 1, lexicalCli.stderr)
  const json = JSON.parse(lexicalCli.stdout)
  assert.equal(json.status, 'unknown')
  assert.deepEqual(json.reactionCatalog, assembly.reactionCatalog)
  const ordinary = inspectEffectsAssembly(item.config, {
    entry: 'effects.ts',
    exportName: 'ordinaryRoots',
    lexical: true,
  })
  assert.equal(ordinary.status, 'candidate')
  assert.equal(ordinary.lexical.status, 'candidate')
})

test('reaction placement resolves imported subject lanes and independent lexical private lanes', async (context) => {
  const item = fixture(
    context,
    `
import { defineComponent, defineRealm, defineService, local, select } from 'cordis-safe'
const Tools = defineService('tools', {})
const Exact = select(Tools, {})
const Shared = defineRealm('shared')
const Tenant = defineRealm('tenant', { imports: [{ service: Tools, from: Shared, allow: [Exact] }] })
const Agent = defineComponent({ name: 'agent', exports: [Tools] }, ctx => ctx.provide(Tools))
const Private = defineComponent({ name: 'local branch', requires: [local(Tools)] }, () => {})
const Effect = defineComponent({
  name: 'effect',
  requires: [Exact],
  provides: [Tools],
  children: [Private],
}, ctx => {
  ctx.provide(Tools)
  ctx.spawn(Private, undefined)
})
const Plugin = defineComponent({ name: 'plugin', reactions: [{ component: Effect, subject: Exact }] }, () => {})
export const roots = Object.freeze([
  Object.freeze({ realm: Shared, component: Agent }),
  Object.freeze({ realm: Tenant, component: Plugin }),
])
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = inspectEffectsAssembly(item.config, { entry: 'effects.ts', lexical: true })
  assert.equal(result.reactionCatalog.status, 'verified', JSON.stringify(result.issues))
  assert.equal(result.lexical.status, 'unknown')
  const [agent, plugin, effect, branch] = result.rows
  assert.equal(plugin.declaredReactions[0].service.id, agent.provisions[0].service.id)
  assert.equal(effect.requirements[0].service.id, agent.provisions[0].service.id)
  assert.equal(branch.requirements[0].service.id, effect.provisions[0].service.id)
  assert.notEqual(effect.provisions[0].service.id, agent.provisions[0].service.id)
  assert.deepEqual(
    result.reactionCatalog.ranks.map(([, rank]) => rank),
    [0, 0, 1, 2],
  )
  const output = join(item.root, 'effects.mjs')
  writeFileSync(
    output,
    ts.transpileModule(item.contents, {
      compilerOptions: { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 },
    }).outputText,
  )
  const { roots } = await import(pathToFileURL(output))
  assert.doesNotThrow(() => createLifecycleRuntime({ roots }))
})

test('reaction declaration audit refuses unsafe closure and keeps opaque edges unknown', (context) => {
  const item = fixture(
    context,
    `
import { defineComponent, defineService, select } from 'cordis-safe'
const Tools = defineService('tools', {})
const Policy = defineService('policy', {})
const Exact = select(Tools, {})
const Equivalent = select(Tools, {})
const Effect = defineComponent({ name: 'effect', requires: [Exact] }, () => {})
const Wrong = defineComponent({ name: 'wrong subject alias', requires: [Equivalent] }, () => {})
const WrongDirect = defineComponent({
  name: 'wrong direct grant',
  reactions: [{ component: Wrong, subject: Exact }],
}, () => {})
const Optional = defineComponent({ name: 'optional subject', optional: [Exact] }, () => {})
const WrongOptional = defineComponent({
  name: 'wrong optional grant',
  reactions: [{ component: Optional, subject: Exact }],
}, () => {})
const PrivateUser = defineComponent({ name: 'missing private', requires: [Exact, Policy] }, () => {})
const WrongInheritance = defineComponent({
  name: 'missing inherited global',
  reactions: [{ component: PrivateUser, subject: Exact }],
}, () => {})

const Leaf = defineComponent({ name: 'broad leaf', requires: [Tools] }, () => {})
const Middle = defineComponent({ name: 'middle', optional: [Exact], children: [Leaf] }, () => {})
const Descendant = defineComponent({ name: 'effect with descendant', requires: [Exact], children: [Middle] }, () => {})
const WrongDescendant = defineComponent({
  name: 'wrong descendant grant',
  reactions: [{ component: Descendant, subject: Exact }],
}, () => {})

const Shadow = defineComponent({ name: 'own shadow', requires: [Exact], provides: [Tools] }, ctx => ctx.provide(Tools))
const WrongShadow = defineComponent({
  name: 'wrong provisions',
  reactions: [{ component: Shadow, subject: Exact }],
}, () => {})
const Exporting = defineComponent({ name: 'exporting effect', requires: [Exact], exports: [Policy] }, ctx => ctx.provide(Policy))
const WrongRank = defineComponent({
  name: 'cycle through reaction edge',
  requires: [Policy],
  reactions: [{ component: Exporting, subject: Exact }],
}, () => {})
const Duplicate = defineComponent({
  name: 'duplicate target',
  reactions: [{ component: Effect, subject: Exact }, { component: Effect, subject: Exact }],
}, () => {})
const indirect = () => Exact
const opaqueSubject = indirect()
const Opaque = defineComponent({
  name: 'opaque subject expression',
  reactions: [{ component: Effect, subject: opaqueSubject }],
}, () => {})
export const wrongDirect = Object.freeze([WrongDirect])
export const wrongOptional = Object.freeze([WrongOptional])
export const wrongInheritance = Object.freeze([WrongInheritance])
export const wrongDescendant = Object.freeze([WrongDescendant])
export const wrongShadow = Object.freeze([WrongShadow])
export const wrongRank = Object.freeze([WrongRank])
export const duplicate = Object.freeze([Duplicate])
export const opaque = Object.freeze([Opaque])
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  function inspect(exportName) {
    return inspectEffectsAssembly(item.config, { entry: 'effects.ts', exportName, lexical: true })
  }
  for (const [entry, message] of [
    ['wrongDirect', /must require its exact global subject grant/],
    ['wrongOptional', /must require its exact global subject grant/],
    ['wrongInheritance', /cannot inherit global service/],
    ['wrongDescendant', /broad leaf must inherit the exact reaction subject grant/],
    ['wrongShadow', /own shadow cannot provide its captured reaction subject lane/],
    ['wrongRank', /child and reaction edges and export dependencies contain a cycle/],
    ['duplicate', /can declare a reaction target only once/],
  ]) {
    const value = inspect(entry)
    assert.equal(value.status, 'refused')
    assert.equal(value.lexical.status, 'refused')
    assert.equal(value.reactionCatalog.status, 'refused')
    assert.equal(value.reactionCatalog.ranks, undefined)
    assert.ok(
      value.issues.some(
        ({ check, verdict, message: actual, at }) =>
          check === 'reactions' &&
          verdict === 'refused' &&
          at?.file === 'effects.ts' &&
          message.test(actual),
      ),
      JSON.stringify(value.issues),
    )
  }
  const opaque = inspect('opaque')
  assert.equal(opaque.status, 'unknown')
  assert.equal(opaque.reactionCatalog.status, 'unknown')
  const issue = opaque.issues.find(({ check }) => check === 'reactions')
  assert.equal(issue.verdict, 'unknown')
  assert.match(issue.message, /immutable service or projection for the reaction subject/)
  assert.match(item.contents.split('\n')[issue.at.line - 1], /subject: opaqueSubject/)
})

test('managed callbacks and drivers reject only authentic host reaction calls', (context) => {
  const item = fixture(
    context,
    `
import {
  callback, createLifecycleRuntime, defineComponent, defineService,
  type ComponentHandle, type LifecycleRuntime,
} from 'cordis-safe'
const Routes = defineService('routes', { get: callback<[], null, null>() })
const Registry = defineComponent({ name: 'registry', exports: [Routes] }, ctx => ctx.provide(Routes))
const Effect = defineComponent({ name: 'effect' }, () => {})
declare const owner: ComponentHandle
declare const subject: ComponentHandle
const ordinary = { react() {} }
const standIn = ordinary as unknown as LifecycleRuntime
function attach(target: LifecycleRuntime) {
  target['react'](owner, Effect, subject, undefined)
}
const Owner = defineComponent({ name: 'owner', requires: [Routes] }, (ctx) => {
  runtime.react(owner, Effect, subject, undefined) // activation
  ordinary.react()
  standIn.react(owner, Effect, subject, undefined)
  ctx.acquire({
    acquire() {
      attach(runtime) // acquisition
      return 1
    },
    release() { runtime.react(owner, Effect, subject, undefined) }, // release
  })
  ctx.start({
    async acquire() {
      runtime.react(owner, Effect, subject, undefined) // startup driver
      return 1
    },
    release() {},
  })
  ctx.start(async startup => {
    await startup.acquire({
      async acquire() {
        runtime.react(owner, Effect, subject, undefined) // scoped startup driver
        return 1
      },
      release() {},
    })
  })
  ctx.use(Routes).get(async (_request, scope) => {
    attach(runtime) // handler
    await scope.withScope(async () => {
      runtime.react(owner, Effect, subject, undefined) // local scope
    })
    ordinary.react()
    standIn.react(owner, Effect, subject, undefined)
    return null
  })
})
const runtime = createLifecycleRuntime({ roots: [Registry, Owner] })
runtime.react(owner, Effect, subject, undefined) // host
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  const violations = refused(result).filter(({ stableCode }) => stableCode === 'CL6003')
  const lines = item.contents.split('\n')
  assert.deepEqual(
    violations.map(({ line }) => lines[line - 1].split('// ')[1]).sort(),
    [
      'activation',
      'acquisition',
      'release',
      'startup driver',
      'scoped startup driver',
      'handler',
      'local scope',
    ].sort(),
  )
  assert.ok(
    violations.every(({ message }) => /^runtime\.react belongs at the host boundary/.test(message)),
  )
  assert.equal(violations.filter(({ message }) => /known helper/.test(message)).length, 2)
  assert.deepEqual(
    result.obligations
      .filter(
        ({ evidence }) =>
          evidence.kind === 'direct-effect-witness' && evidence.property === 'host-reaction',
      )
      .map(({ phase, verdict }) => [phase, verdict])
      .sort(),
    [
      ['activation', 'refuted'],
      ['handler', 'refuted'],
      ['local-scope', 'refuted'],
      ['startup-scope', 'refuted'],
    ],
  )
})

test('lifecycle waits in requests and release drivers belong at the host boundary', (context) => {
  const item = fixture(
    context,
    `
import { callback, createLifecycleRuntime, defineComponent, defineService, type ComponentHandle } from 'cordis-safe'
const Routes = defineService('routes', { get: callback<[], null, null>() })
const Registry = defineComponent({ name: 'registry', exports: [Routes] }, ctx => ctx.provide(Routes))
declare const handle: ComponentHandle
const Handler = defineComponent({ name: 'handler', requires: [Routes] }, ctx => {
  ctx.acquire({
    acquire: () => 1,
    async release() { await runtime.settle() },
  })
  ctx.use(Routes).get(async () => {
    runtime.requestDispose(handle)
    await runtime.dispose(handle)
    await runtime.restart(handle)
    await runtime.settle()
    await runtime.drainRetired()
    return null
  })
})
const runtime = createLifecycleRuntime({ roots: [Registry, Handler] })
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  const refusals = result.diagnostics.filter(({ stableCode }) => stableCode === 'CL6003')
  assert.deepEqual(
    refusals.map(({ message }) => message.match(/^runtime\.(\w+)/)?.[1]),
    ['settle', 'dispose', 'restart', 'settle', 'drainRetired'],
  )
  assert.match(refusals[0].message, /managed release cannot wait/)
})

test('lifecycle waits carry exact helper witnesses from managed calls and releases', (context) => {
  const item = fixture(
    context,
    `
import {
  callback, createLifecycleRuntime, defineComponent, defineService,
  type LifecycleRuntime,
} from 'cordis-safe'
import * as work from './helpers.js'

const Routes = defineService('routes', { get: callback<[], null, null>() })
const Host = defineComponent({ name: 'host', exports: [Routes] }, ctx => ctx.provide(Routes))
const wait = work.waitAtHost
const relay = (target: LifecycleRuntime) => {
  const alias = target
  return wait(alias)
}
const Consumer = defineComponent({ name: 'consumer', requires: [Routes] }, ctx => {
  async function release() {
    await relay(runtime)
  }
  ctx.acquire({ acquire: () => 1, release })
  ctx.start({ acquire: async () => 1, release: async () => { await relay(runtime) } })
  ctx.use(Routes).get(async (_request, scope) => {
    const signal = scope.signal
    signal.addEventListener('abort', () => relay(runtime))
    await scope.withScope(async () => { await relay(runtime) })
    return null
  })
})
const runtime = createLifecycleRuntime({ roots: [Host, Consumer] })
`,
    {
      'helpers.ts': `
import type { LifecycleRuntime } from 'cordis-safe'
export const waitAtHost = async (runtime: LifecycleRuntime) => {
  await runtime.settle()
}
`,
    },
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  const violations = refused(result).filter(({ stableCode }) => stableCode === 'CL6003')
  assert.equal(violations.length, 4)
  for (const violation of violations) {
    assert.equal(violation.file, item.file)
    assert.match(violation.message, /runtime.settle.*known helper/)
  }
  assert.ok(violations.some(({ message }) => /cancellation listener cannot wait/.test(message)))
  const witnesses = result.obligations.filter(
    ({ evidence }) =>
      evidence.kind === 'direct-effect-witness' && evidence.property === 'host-lifecycle-wait',
  )
  assert.deepEqual(witnesses.map(({ phase }) => phase).sort(), ['activation', 'handler', 'local-scope'])
  for (const { evidence } of witnesses) {
    assert.ok(evidence.sites.length >= 3)
    assert.match(evidence.sites.at(-1).file, /helpers\.ts$/)
  }
})

test('tracks the invocation signal through local helpers and namespace imports', (context) => {
  const item = fixture(
    context,
    `
import {
  callback, createLifecycleRuntime, defineComponent, defineService,
  type CallScope, type LifecycleRuntime,
} from 'cordis-safe'
import * as events from './events.js'

const Routes = defineService('routes', { get: callback<[], null, null>() })
const Host = defineComponent({ name: 'host', exports: [Routes] }, ctx => ctx.provide(Routes))
const attach = (scope: Pick<CallScope, 'signal'>, target: LifecycleRuntime) => {
  const alias = scope
  events.attach(alias.signal, target)
}
const externalSignal = new AbortController().signal
const Consumer = defineComponent({ name: 'consumer', requires: [Routes] }, ctx => {
  ctx.use(Routes).get((_request, scope) => {
    attach(scope, runtime)
    events.attach(externalSignal, runtime)
    events.reassign(scope.signal, externalSignal, runtime)
    return null
  })
})
const runtime = createLifecycleRuntime({ roots: [Host, Consumer] })
`,
    {
      'events.ts': `
import type { LifecycleRuntime } from 'cordis-safe'

export const attach = (signal: AbortSignal, target: LifecycleRuntime) => {
  const source = signal
  source.addEventListener('abort', async () => { await target.drainRetired() })
}
export const reassign = (signal: AbortSignal, different: AbortSignal, target: LifecycleRuntime) => {
  signal = different
  attach(signal, target)
}
`,
    },
  )
  assert.deepEqual(
    ts
      .getPreEmitDiagnostics(item.program)
      .map(({ messageText }) => ts.flattenDiagnosticMessageText(messageText, '\n')),
    [],
  )
  const result = analyzeEffectsSource(item.program, item.source)
  const refusals = refused(result).filter(({ stableCode }) => stableCode === 'CL6003')
  assert.equal(refusals.length, 1)
  assert.match(refusals[0].message, /runtime\.drainRetired.*cancellation listener.*known helper/)
  const witness = result.obligations.find(
    ({ evidence }) =>
      evidence.kind === 'direct-effect-witness' && evidence.property === 'host-lifecycle-wait',
  )
  assert.ok(witness)
  assert.equal(witness.phase, 'handler')
  assert.deepEqual(
    witness.evidence.sites.map(({ file }) => file.endsWith('/events.ts')),
    [false, false, true, true],
  )
})

test('follows genuine cancellation signals through destructuring', (context) => {
  const item = fixture(
    context,
    `
import {
  callback, createLifecycleRuntime, defineComponent, defineService,
  type CallScope, type LifecycleRuntime,
} from 'cordis-safe'
import { attach } from './events.js'
const Routes = defineService('routes', { get: callback<[string], null, null>() })
const Host = defineComponent({ name: 'host', exports: [Routes] }, ctx => ctx.provide(Routes))
const unowned = new AbortController().signal
const Consumer = defineComponent({ name: 'consumer', requires: [Routes] }, ctx => {
  const routes = ctx.use(Routes)
  routes.get('/parameter', (_request, { signal: cancelled }) => {
    cancelled.addEventListener('abort', () => { void runtime.settle() })
    return null
  })
  routes.get('/local', (_request, scope) => {
    const alias = scope
    const { signal: cancelled } = alias
    cancelled.addEventListener('abort', () => { void runtime.drainRetired() })
    return null
  })
  routes.get('/helper', (_request, scope) => {
    attach(scope, runtime)
    attach({ signal: unowned }, runtime)
    return null
  })
  routes.get('/unowned', (_request, scope) => {
    let { signal } = scope
    signal = unowned
    signal.addEventListener('abort', () => { void runtime.settle() })
    return null
  })
})
const runtime = createLifecycleRuntime({ roots: [Host, Consumer] })
`,
    {
      'events.ts': `
import type { CallScope, LifecycleRuntime } from 'cordis-safe'
export const attach = ({ signal: abort }: Pick<CallScope, 'signal'>, target: LifecycleRuntime) => {
  abort.addEventListener('abort', () => { void target.drainRetired() })
}
`,
    },
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  const refusals = refused(result).filter(({ stableCode }) => stableCode === 'CL6003')
  assert.deepEqual(
    refusals.map(({ message }) => message.match(/^runtime\.(\w+)/)?.[1]),
    ['settle', 'drainRetired', 'drainRetired'],
  )
  assert.ok(refusals.every(({ message }) => message.includes('cancellation listener')))
  assert.match(refusals.at(-1).message, /known helper/)
})

test('opaque targets, rebound parameters and unexecuted helpers stay unknown', (context) => {
  const item = fixture(
    context,
    `
import {
  callback, createLifecycleRuntime, defineComponent, defineService,
  type LifecycleRuntime,
} from 'cordis-safe'

declare const different: LifecycleRuntime
declare const choose: () => () => Promise<void>
const Routes = defineService('routes', { get: callback<[], null, null>() })
const Host = defineComponent({ name: 'host', exports: [Routes] }, ctx => ctx.provide(Routes))
const switchTarget = (target: LifecycleRuntime) => {
  target = different
  return target.settle()
}
const unexecuted = () => {
  if (false) return runtime.settle()
  return Promise.resolve()
  return runtime.settle()
}
function* deferred() { yield runtime.settle() }
let mutable = () => runtime.settle()
mutable = () => Promise.resolve()
const Consumer = defineComponent({ name: 'consumer', requires: [Routes] }, ctx => {
  ctx.acquire({ acquire: () => 1, release: mutable })
  ctx.use(Routes).get(async () => {
    await mutable()
    await switchTarget(runtime)
    await unexecuted()
    deferred()
    await choose()()
    return null
  })
})
const runtime = createLifecycleRuntime({ roots: [Host, Consumer] })
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'unknown')
  assert.deepEqual(refused(result), [])
})

test('known member projections retain distinct activation and invoked host authority', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { createLifecycleRuntime, defineService, multicast, operation, select } from 'cordis-safe'
const Notes = defineService('notes', {
  created: multicast<string>(),
  list: operation<() => string[]>(),
})
const Subscribe = select(Notes, { activate: ['created'] })
const subscription = Subscribe
const Emit = select(Notes, { invoke: ['created'] })
const host = createLifecycleRuntime({ roots: [] }).bind(Emit)
component({ name: 'subscriber', requires: [subscription] }, (ctx) => {
  const notes = ctx.use(subscription)
  const { created } = notes
  created(() => {
    ctx.has(subscription)
  })
  created(async (note) => {
    await host.created(note)
  })
})
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.obligations.filter(({ phase }) => phase === 'handler').length, 6)
  const findings = refused(result)
  assert.deepEqual(
    findings.map(({ stableCode }) => stableCode),
    ['CL6002', 'CL6003'],
  )
})

test('ordered executable handlers track continuation and invocation authority separately', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { createLifecycleRuntime, defineService, executable, orderedContinuations } from 'cordis-safe'
const Pipeline = defineService('pipeline', {
  route: executable<[], string, string>(orderedContinuations())
})
const host = createLifecycleRuntime({ roots: [] }).bind(Pipeline)
let retained: unknown
component({ name: 'middleware', requires: [Pipeline, Host] }, (ctx) => {
  const { route } = ctx.use(Pipeline)
  const register = route
  register({ key: 'audit', priority: 10 }, (input, next, scope) => {
    const resume = next
    retained = resume
    return resume(scope.use(Host).send(input))
  })
  register({ key: 'boundary', priority: 20 }, (input, next) => {
    return next(input)
  })
  register({ key: 'outside', priority: 30 }, (input) => {
    return host.route(input)
  })
  const fake = ((..._args: unknown[]) => {}) as typeof register
  fake({ key: 'unmanaged' }, (input, next) => {
    retained = next
    return next(input)
  })
})
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  const handlers = result.obligations.filter(
    ({ phase, check }) => phase === 'handler' && check !== 'ordered-continuation',
  )
  assert.equal(handlers.length, 9)
  assert.equal(handlers.filter(({ verdict }) => verdict === 'refuted').length, 2)
  assert.equal(handlers.filter(({ verdict }) => verdict === 'unknown').length, 7)
  const lineOf = (text) => item.contents.split('\n').findIndex((line) => line.includes(text)) + 1
  assert.deepEqual(
    refused(result).map(({ line }) => line),
    [lineOf('retained = resume'), lineOf('return host.route(input)')],
  )
})

test('ordered registration proves a closed activation effect, independently of the handler', (context) => {
  const item = fixture(
    context,
    `
import {
  defineComponent, defineService, executable, orderedContinuations, select, type RegistryKey,
} from 'cordis-safe'

const Pipeline = defineService('pipeline', {
  route: executable<[key: RegistryKey], string, string>(orderedContinuations()),
})
const Activate = select(Pipeline, { activate: ['route'] })
const Invoke = select(Pipeline, { invoke: ['route'] })

defineComponent({ name: 'closed orders', requires: [Activate], maxEffects: 2 }, ctx => {
  const { route } = ctx.use(Activate)
  const order = { key: 'audit', priority: 40 }
  route(['tool', [1, null]], order, async (input, next) => await next(input))
  route('tool', { key: 'terminal' }, () => ({ kind: 'absent' }))
})
defineComponent({ name: 'wrong budget', requires: [Activate], maxEffects: 0 }, ctx => {
  ctx.use(Activate).route('tool', { key: 'bounded' }, () => ({ kind: 'absent' }))
})
defineComponent({ name: 'expired activation capture', requires: [Activate] }, ctx => {
  const addLayer = (active: typeof ctx) => {
    active.use(Activate).route('tool', { key: 'capture' }, (_, next) => {
      active.has(Activate)
      return next()
    })
  }
  addLayer(ctx)
})
defineComponent({ name: 'invocation only', requires: [Activate, Invoke] }, ctx => {
  ctx.use(Activate).route('tool', { key: 'call again' }, (input, _, scope) =>
    scope.use(Invoke).route('other', input))
})
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  const activation = result.obligations.filter(({ phase }) => phase === 'activation')
  const declarations = item.contents.split('\n')
  const active = (name, check) =>
    activation.find(
      ({ line, check: actual }) => actual === check && declarations[line - 1].includes(name),
    )
  assert.equal(active("'closed orders'", 'managed-effects').verdict, 'verified')
  assert.deepEqual(active("'closed orders'", 'bounded-effects').evidence, {
    kind: 'static-effect-proof',
    fragment: 'closed-callback',
    effectUpperBound: 2,
    effectLimit: 2,
  })
  assert.equal(active("'closed orders'", 'scope-lifetime').verdict, 'unknown')
  assert.equal(active("'wrong budget'", 'managed-effects').verdict, 'verified')
  assert.equal(active("'wrong budget'", 'bounded-effects').verdict, 'unknown')
  assert.equal(active("'expired activation capture'", 'managed-effects').verdict, 'verified')
  assert.equal(active("'invocation only'", 'bounded-effects').evidence.effectUpperBound, 1)

  const handlers = result.obligations.filter(
    ({ phase, check }) => phase === 'handler' && check !== 'ordered-continuation',
  )
  assert.equal(handlers.length, 15)
  assert.equal(handlers.filter(({ verdict }) => verdict === 'unknown').length, 14)
  assert.equal(handlers.filter(({ verdict }) => verdict === 'refuted').length, 1)
  assert.deepEqual(
    refused(result).map(({ stableCode, line }) => [stableCode, declarations[line - 1].trim()]),
    [['CL6002', 'active.has(Activate)']],
  )
})

test('ordered registration leaves nonlocal keys, invalid order data and forged receivers unknown', (context) => {
  const item = fixture(
    context,
    `
import {
  defineComponent, defineService, executable, orderedContinuations, select,
  type ActivationOf, type ExecutableOrder, type RegistryKey,
} from 'cordis-safe'

const Pipeline = defineService('pipeline', {
  route: executable<[key: RegistryKey], string, string>(orderedContinuations()),
})
const Activate = select(Pipeline, { activate: ['route'] })
const stop = () => ({ kind: 'absent' } as const)
let escaped: unknown

defineComponent({ name: 'unknown key', requires: [Activate] }, (ctx, key: string) => {
  ctx.use(Activate).route(key, { key: 'literal' }, stop)
})
defineComponent({ name: 'nested plain object', requires: [Activate] }, ctx => {
  ctx.use(Activate).route([[{ id: 1 }]] as unknown as RegistryKey, { key: 'bad tuple' }, stop)
})
defineComponent({ name: 'nonfinite key', requires: [Activate] }, ctx => {
  ctx.use(Activate).route([1e308 + 1e308], { key: 'overflow' }, stop)
})
defineComponent({ name: 'unknown order', requires: [Activate] }, (ctx, order: ExecutableOrder) => {
  ctx.use(Activate).route('tool', order, stop)
})
defineComponent({ name: 'empty order key', requires: [Activate] }, ctx => {
  ctx.use(Activate).route('tool', { key: '' }, stop)
})
defineComponent({ name: 'fractional priority', requires: [Activate] }, ctx => {
  ctx.use(Activate).route('tool', { key: 'literal', priority: 1.5 }, stop)
})
defineComponent({ name: 'unsafe priority', requires: [Activate] }, ctx => {
  ctx.use(Activate).route('tool', { key: 'literal', priority: 9007199254740992 }, stop)
})
defineComponent({ name: 'negative priority', requires: [Activate] }, ctx => {
  ctx.use(Activate).route('tool', { key: 'literal', priority: -1 }, stop)
})
defineComponent({ name: 'getter', requires: [Activate] }, ctx => {
  ctx.use(Activate).route('tool', { get key() { return 'not own data' } }, stop)
})
defineComponent({ name: 'extra property', requires: [Activate] }, ctx => {
  const order = { key: 'literal', extra: true }
  ctx.use(Activate).route('tool', order, stop)
})
defineComponent({ name: 'forged receiver', requires: [Activate] }, (_ctx, fake: ActivationOf<typeof Pipeline>) => {
  fake.route('tool', { key: 'literal' }, (_, next) => {
    escaped = next
    return next()
  })
})
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  for (const check of ['managed-effects', 'bounded-effects', 'scope-lifetime']) {
    const obligations = result.obligations.filter(
      ({ phase, check: actual }) => phase === 'activation' && actual === check,
    )
    assert.equal(obligations.length, 11)
    assert.ok(obligations.every(({ verdict }) => verdict === 'unknown'))
  }
  assert.deepEqual(refused(result), [])
  const lines = item.contents.split('\n')
  const handlers = result.obligations.filter(
    ({ phase, check }) => phase === 'handler' && check !== 'ordered-continuation',
  )
  assert.equal(handlers.length, 10 * 3)
  assert.ok(handlers.every(({ verdict }) => verdict === 'unknown'))
  assert.ok(result.diagnostics.every(({ line }) => !lines[line - 1].includes('escaped = next')))
})

test('ordered continuation evidence follows local symbols and refuses to guess about deferred use', (context) => {
  const item = fixture(
    context,
    `
import { defineComponent, defineService, executable, orderedContinuations, select } from 'cordis-safe'
const Pipeline = defineService('pipeline', {
  route: executable<[], string, string>(orderedContinuations()),
})
const Layers = select(Pipeline, { activate: ['route'] })
const empty = { kind: 'absent' } as const
declare function opaque<T>(work: () => T): T

defineComponent({ name: 'layers', requires: [Layers] }, ctx => {
  const { route } = ctx.use(Layers)
  route({ key: 'alias' }, async (input, next) => {
    const invoke = (next as typeof next)
    const resume = invoke
    try {
      await Promise.resolve()
      return await resume(input)
    } finally {
      opaque(() => input)
    }
  })
  route({ key: 'shadowed' }, (_input, next) => {
    const elsewhere = (next: () => void) => next()
    elsewhere(() => {})
    return empty
  })
  route({ key: 'twice' }, async (_input, next) => {
    await next()
    return next()
  })
  route({ key: 'loop' }, async (_input, next) => {
    for (let i = 0; i < 2; i++) await next()
    return empty
  })
  route({ key: 'deferred' }, (_input, next) => {
    const alias = next
    queueMicrotask(() => { void alias() })
    return empty
  })
  route({ key: 'mutable' }, (_input, next) => {
    let alias = next
    return alias()
  })
  route({ key: 'object' }, (_input, next) => {
    const forwarded = { next }
    return forwarded.next()
  })
  route({ key: 'argument' }, (_input, next) => {
    return opaque(next)
  })
  route({ key: 'eval' }, (_input, next) => {
    eval('next()')
    return empty
  })
  route({ key: 'rest' }, (_input, ...rest) => rest[0]())
  route({ key: 'arguments' }, function (_input, next) {
    return (arguments[1] as typeof next)()
  })
  route({ key: 'await using' }, async (_input, next) => {
    await using alias = next as typeof next & AsyncDisposable
    return await alias()
  })
})
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  const lines = item.contents.split('\n')
  const checks = new Map(
    result.obligations
      .filter(({ check }) => check === 'ordered-continuation')
      .map((obligation) => [/key: '([^']+)'/.exec(lines[obligation.line - 1])[1], obligation]),
  )
  for (const [name, bound] of [
    ['alias', 1],
    ['shadowed', 0],
  ]) {
    assert.equal(checks.get(name).verdict, 'verified')
    assert.deepEqual(checks.get(name).evidence, {
      kind: 'static-effect-proof',
      fragment: 'call-local-continuation',
      continuationUpperBound: bound,
    })
    checks.delete(name)
  }
  assert.equal(checks.get('object').verdict, 'verified')
  assert.equal(checks.get('object').evidence.continuationUpperBound, 1)
  checks.delete('object')
  assert.equal(checks.size, 9)
  const unresolved = new Set(['twice', 'deferred', 'argument'])
  for (const [name, obligation] of checks) {
    assert.equal(obligation.verdict, 'unknown')
    const { continuationCandidate, ...evidence } = obligation.evidence
    assert.deepEqual(evidence, {
      kind: 'direct-effect-source',
      runtimeGate: 'one-shot-continuation',
      unknownReason: unresolved.has(name) ? 'precision-limitation' : 'outside-profile',
    })
    if (name === 'twice') {
      assert.deepEqual(continuationCandidate.openPremises, ['await-settlement'])
      assert.deepEqual(
        continuationCandidate.attempts.map(({ site, via }) => [lines[site.line - 1].trim(), via]),
        [
          ['await next()', []],
          ['return next()', []],
        ],
      )
    } else {
      assert.equal(continuationCandidate, undefined, name)
    }
  }
  assert.ok(
    result.obligations
      .filter(({ phase, check }) => phase === 'handler' && check === 'managed-effects')
      .every(({ verdict }) => verdict === 'unknown'),
  )
})

test('startup observation evidence follows grants while allowing immutable data to outlive the facade', (context) => {
  const { program, source } = fixture(
    context,
    `
import { defineComponent, defineService, operation, published, select } from 'cordis-safe'
const Policy = defineService('policy', {
  rules: published<{ revision: number; allow: boolean }>(),
  live: operation<() => number>(),
})
const Output = defineService('output', { revision: operation<() => number>() })
const Reader = select(Policy, { startup: ['rules'] })
const SameMask = select(Policy, { startup: ['rules'] })
const InvokeOnly = select(Policy, { invoke: ['live'] })
const alias = Reader
let retained: (() => number) | undefined
function unresolved(): typeof Reader { return Reader }
defineComponent({ name: 'valid', optional: [Reader], exports: [Output] }, ctx => {
  ctx.start(async startup => {
    const observe = startup.read
    const view = observe(alias)
    const { rules } = view
    startup.provide(Output, { revision: () => rules.revision })
  })
})
defineComponent({ name: 'escape', requires: [Reader] }, ctx => {
  ctx.start(async startup => {
    const view = startup.read(Reader)
    retained = () => view.rules.revision
  })
})
defineComponent({ name: 'authority', requires: [Reader, InvokeOnly] }, ctx => {
  ctx.start(async startup => {
    void startup.read(SameMask).rules
    void startup.read(InvokeOnly as unknown as typeof Reader).rules
  })
})
defineComponent({ name: 'unknown', requires: [Reader] }, ctx => {
  ctx.start(async startup => { void startup.read(unresolved()).rules })
})
void retained
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
  const result = analyzeEffectsSource(program, source)
  const reads = result.obligations.filter(({ check }) => check === 'startup-read-authority')
  assert.deepEqual(
    reads.map(({ verdict }) => verdict),
    ['verified', 'verified', 'refuted', 'refuted', 'unknown'],
  )
  assert.deepEqual(reads[0].evidence, {
    kind: 'static-effect-proof',
    fragment: 'declared-startup-observation',
  })
  const failures = result.diagnostics.filter(({ stableCode }) => stableCode === 'CL6004')
  assert.equal(failures.length, 2)
  assert.match(failures[0].message, /same service or projection/)
  assert.match(failures[1].message, /no published startup members/)
  const escapes = result.diagnostics.filter(({ stableCode }) => stableCode === 'CL6002')
  assert.equal(escapes.length, 1, JSON.stringify(result.diagnostics))
  assert.match(escapes[0].message, /assigned to storage outside/)
})

test('startup read evidence requires the original scope or method binding', async (context) => {
  const item = fixture(
    context,
    `
import { defineComponent, defineService, published, select } from 'cordis-safe'
const Policy = defineService('snapshot policy', { rules: published<{ revision: number }>() })
const View = select(Policy, { startup: ['rules'] })
const Other = select(Policy, { startup: ['rules'] })
const Provider = defineComponent({ name: 'provider', exports: [Policy] }, ctx => {
  ctx.provide(Policy, { rules: { revision: 7 } })
})
export const observed: Record<string, number> = {}
const adapter = { read: () => ({ rules: { revision: 42 } }) }
const ReplacedGranted = defineComponent({ name: 'replacement of granted scope', requires: [View] }, ctx => {
  ctx.start(async startup => {
    startup = adapter as unknown as typeof startup
    observed.direct = startup.read(View).rules.revision
  })
})
const ReplacedUndeclared = defineComponent({ name: 'replacement through closure', requires: [View] }, ctx => {
  ctx.start(async startup => {
    const swap = () => { startup = adapter as unknown as typeof startup }
    swap()
    observed.closure = startup.read(Other).rules.revision
  })
})
const ReplacedMethod = defineComponent({ name: 'replacement of destructured method', requires: [View] }, ctx => {
  ctx.start(async ({ read }) => {
    ({ read } = adapter as unknown as { read: typeof read })
    observed.destructured = read(Other).rules.revision
  })
})
const ReplacedVar = defineComponent({ name: 'replacement by var initializer', requires: [View] }, ctx => {
  ctx.start(async startup => {
    var startup = adapter as unknown as typeof startup
    observed.redeclared = startup.read(View).rules.revision
  })
})
const Genuine = defineComponent({ name: 'authentic alias', requires: [View] }, ctx => {
  ctx.start(async startup => {
    const borrowed = startup
    const { read } = borrowed
    observed.genuine = read(View).rules.revision
  })
})
const GenuineUndeclared = defineComponent({ name: 'authentic scope with undeclared reference', requires: [View] }, ctx => {
  ctx.start(async startup => {
    observed.forbidden = startup.read(Other).rules.revision
  })
})
export const roots = [Provider, ReplacedGranted, ReplacedUndeclared, ReplacedMethod, ReplacedVar, Genuine, GenuineUndeclared]
`,
  )
  assert.deepEqual(
    ts.getPreEmitDiagnostics(item.program).map(({ messageText }) => messageText),
    [],
  )
  const result = analyzeEffectsSource(item.program, item.source)
  const reads = result.obligations.filter(({ check }) => check === 'startup-read-authority')
  assert.deepEqual(
    reads.map(({ verdict }) => verdict),
    ['unknown', 'unknown', 'unknown', 'unknown', 'verified', 'refuted'],
  )
  assert.equal(result.diagnostics.filter(({ stableCode }) => stableCode === 'CL6004').length, 1)

  const emitted = join(item.root, 'effects.mjs')
  const { outputText } = ts.transpileModule(item.contents, {
    compilerOptions: { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 },
  })
  writeFileSync(emitted, outputText)
  const { roots, observed } = await import(pathToFileURL(emitted).href)
  const runtime = createLifecycleRuntime({ roots, traceLifecycle: true })
  const handles = roots.map((component) => runtime.install(component, undefined))
  try {
    await runtime.settle()
    const events = runtime.takeLifecycleTrace()
    const publications = events
      .filter(({ kind }) => kind === 'publish')
      .map(({ generation }) => generation)
    const failures = events.filter(({ kind }) => kind === 'fault').map(({ generation }) => generation)
    const actualReads = events.filter(({ kind }) => kind === 'snapshot-read')
    assert.deepEqual(observed, {
      direct: 42,
      closure: 42,
      destructured: 42,
      redeclared: 42,
      genuine: 7,
    })
    assert.equal(publications.length, 6)
    assert.equal(failures.length, 1)
    assert.equal(actualReads.length, 1)
    assert.equal(actualReads[0].generation, publications.at(-1))
    assert.equal(actualReads[0].value, '{"revision":7}')
  } finally {
    await Promise.all(handles.map((handle) => runtime.dispose(handle)))
  }
})

test('derivation analysis checks exact member grants and scope escape independently of opaque work', (context) => {
  const { program, source } = fixture(
    context,
    `
import { defineComponent, defineService, operation, priorityRegister, select } from 'cordis-safe'
const Source = defineService('data', { rules: priorityRegister<[string], number>() })
const Reader = select(Source, { invoke: ['rules'] })
const SameMask = select(Source, { invoke: ['rules'] })
const Writer = select(Source, { activate: ['rules'] })
const Result = defineService('output', { read: operation<() => Promise<number>>() })
const reader = Reader
const key: 'rules' = 'rules'
defineComponent({ name: 'checked', requires: [Reader], exports: [Result] }, ctx => {
  const derive = ctx.derive
  derive({ service: reader, member: 'rules', keys: ['main'] }, Result, async (input, scope) => {
    const lease = await scope.acquire({ acquire: () => input.revision, release() {} })
    const dependent = await scope.acquire({ acquire: () => ({ revision: lease }), release() {} })
    return { async read() { return dependent.revision } }
  })
})
defineComponent({ name: 'bad source identity', requires: [Reader], exports: [Result] }, ctx => {
  ctx.derive({ service: SameMask, member: 'rules', keys: ['main'] }, Result, async () =>
    ({ async read() { return 0 } }),
  )
})
defineComponent({ name: 'bad source mode', requires: [Writer, Reader], exports: [Result] }, ctx => {
  ctx.derive({ service: Writer as unknown as typeof Reader, member: 'rules', keys: ['main'] }, Result, async () =>
    ({ async read() { return 0 } }),
  )
})
defineComponent({ name: 'bad output', requires: [Reader] }, ctx => {
  ctx.derive({ service: Reader, member: 'rules', keys: ['main'] }, Result as never, async () =>
    ({ async read() { return 0 } }),
  )
})
defineComponent({ name: 'unknown member', requires: [Reader], exports: [Result] }, ctx => {
  ctx.derive({ service: Reader, member: key, keys: ['main'] }, Result, async () =>
    ({ async read() { return 0 } }),
  )
})
defineComponent({ name: 'retains scope', requires: [Reader], exports: [Result] }, ctx => {
  ctx.derive({ service: Reader, member: 'rules', keys: ['main'] }, Result, async (_input, scope) =>
    ({ async read() { return scope.acquire({ acquire: () => 1, release() {} }) } })
  )
})
`,
  )
  assert.deepEqual(
    ts
      .getPreEmitDiagnostics(program)
      .map((diagnostic) => ts.flattenDiagnosticMessageText(diagnostic.messageText, '\n')),
    [],
  )
  const result = analyzeEffectsSource(program, source)
  const authority = result.obligations.filter(({ check }) => check === 'derivation-authority')
  assert.deepEqual(
    authority.map(({ verdict }) => verdict),
    ['verified', 'refuted', 'refuted', 'refuted', 'unknown', 'verified'],
  )
  assert.deepEqual(authority[0].evidence, {
    kind: 'static-effect-proof',
    fragment: 'declared-derivation-observation',
  })
  assert.equal(result.diagnostics.filter(({ stableCode }) => stableCode === 'CL6005').length, 3)
  const escaped = result.diagnostics.filter(({ stableCode }) => stableCode === 'CL6002')
  assert.equal(escaped.length, 1)
  assert.match(escaped[0].message, /return value carries effect authority/)
  const bound = result.obligations.find(
    ({ phase, check }) => phase === 'derivation-scope' && check === 'bounded-effects',
  )
  assert.equal(bound?.verdict, 'unknown')
  assert.deepEqual(bound.evidence, {
    kind: 'direct-effect-source',
    runtimeGate: 'derivation-lease-limit',
  })
})

test('grouped derivation checks every exact input and keeps opaque tuples unknown', (context) => {
  const { program, source } = fixture(
    context,
    `
import { defineComponent, defineService, operation, priorityRegister, select } from 'cordis-safe'
const Sections = defineService('sections', { text: priorityRegister<[], string>() })
const Policy = defineService('policy', { level: priorityRegister<[string], number>() })
const Reader = select(Sections, { invoke: ['text'] })
const SameMask = select(Sections, { invoke: ['text'] })
const Output = defineService('draft', { read: operation<() => Promise<string>>() })
const reader = Reader
const build = () => ({ async read() { return 'draft' } })
declare const opaque: () => readonly [{ readonly service: typeof Reader; readonly member: 'text'; readonly keys: readonly [] }]
defineComponent({ name: 'complete tuple', requires: [Reader, Policy], exports: [Output] }, ctx => {
  ctx.derive([
    { service: Policy, member: 'level', keys: ['tenant'] },
    { service: reader, member: 'text', keys: [] },
  ], Output, async ({ observations: [level, text] }) => {
    const threshold: number = level.kind === 'value' ? level.value : 0
    const section: string = text.kind === 'value' ? text.value : ''
    return { async read() { return section.slice(0, threshold) } }
  })
})
defineComponent({ name: 'wrong grant', requires: [Reader, Policy], exports: [Output] }, ctx => {
  ctx.derive([
    { service: Policy, member: 'level', keys: ['tenant'] },
    { service: SameMask as typeof Reader, member: 'text', keys: [] },
  ], Output, build)
})
defineComponent({ name: 'opaque', requires: [Reader], exports: [Output] }, ctx => {
  ctx.derive(opaque(), Output, build)
})
defineComponent({ name: 'empty', requires: [Reader], exports: [Output] }, ctx => {
  ctx.derive([] as unknown as ReturnType<typeof opaque>, Output, build)
})
`,
  )
  assert.deepEqual(
    ts
      .getPreEmitDiagnostics(program)
      .map((item) => ts.flattenDiagnosticMessageText(item.messageText, '\n')),
    [],
  )
  const result = analyzeEffectsSource(program, source)
  assert.deepEqual(
    result.obligations
      .filter(({ check }) => check === 'derivation-authority')
      .map(({ verdict }) => verdict),
    ['verified', 'refuted', 'unknown', 'refuted'],
  )
  const refusals = result.diagnostics.filter(({ stableCode }) => stableCode === 'CL6005')
  assert.equal(refusals.length, 2)
  assert.match(refusals[0].message, /input 2/)
  assert.match(refusals[1].message, /at least one input/)
})

test('source assembly retains a startup grant and admits an inspectable published provider', (context) => {
  const item = fixture(
    context,
    `
import { defineComponent, defineService, operation, published, select } from 'cordis-safe'
const Policy = defineService('policy', {
  rules: published<{ revision: number; allow: boolean }>(),
  live: operation<() => number>(),
})
const Reader = select(Policy, { startup: ['rules'] })
const Provider = defineComponent({ name: 'policy', exports: [Policy], maxEffects: 1 }, ctx => {
  ctx.provide(Policy, { rules: { revision: 1, allow: true }, live: () => 1 })
})
const Consumer = defineComponent({ name: 'reader', requires: [Reader] }, () => {})
export const roots = Object.freeze([Provider, Consumer])
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const assembly = inspectEffectsAssembly(item.config, { entry: 'effects.ts' })
  assert.equal(assembly.status, 'candidate', JSON.stringify(assembly.issues))
  assert.equal(assembly.checks.totalProvision, 'verified')
  assert.deepEqual(assembly.rows[1].requirements[0].projections[0].startup, ['rules'])
})

test('startup scope authority is inspected separately and arbitrary work remains unknown', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { defineService, operation } from 'cordis-safe'
const Managed = defineService('managed', { probe: operation<() => Promise<boolean>>() })
let external: unknown
component({ name: 'startup escape' }, ({ start }) => {
  const schedule = start
  schedule(async (startup) => {
    const alias = startup
    external = alias.provide
    await Promise.resolve()
  })
})
component({ name: 'stale activation', requires: [Registry] }, (ctx) => {
  ctx.start(async (startup) => {
    ctx.has(Registry)
    await startup.acquire({
      acquire: () => null,
      release: () => { startup.acquire({ acquire: () => 1, release: () => {} }) },
    })
  })
})
component({ name: 'detached startup' }, (ctx) => {
  ctx.start(async () => {
    void Promise.resolve().then(() => {})
  })
})
component({ name: 'local impostor' }, (ctx) => {
  const fake = { start(_body: unknown) {} } as unknown as typeof ctx
  fake.start(async (startup) => { external = startup })
})
component({ name: 'owned startup lease', exports: [Host] }, (ctx) => {
  ctx.start(async (startup) => {
    const lease = await startup.acquire({
      acquire: () => ({ prefix: 'owned:' }),
      release: () => {},
    })
    startup.provide(Host, { send: (value) => lease.prefix + value })
  })
})
component({ name: 'retained startup authority', exports: [Managed] }, (ctx) => {
  ctx.start(async (startup) => {
    startup.provide(Managed, {
      probe: startup.implement(async () => Boolean(startup)),
    })
  })
})
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  const bounds = result.obligations.filter(({ phase }) => phase === 'startup-scope')
  assert.equal(bounds.length, 15)
  assert.equal(bounds.filter(({ verdict }) => verdict === 'refuted').length, 2)
  assert.ok(bounds.every(({ verdict }) => verdict !== 'verified'))
  const findings = refused(result)
  assert.equal(findings.length, 4, JSON.stringify(findings))
  assert.ok(
    findings.some(({ message }) => /startup computation captures activation authority/.test(message)),
  )
  assert.ok(
    findings.some(({ message }) => /cleanup runs after this effect scope has closed/.test(message)),
  )
  assert.ok(findings.some(({ message }) => /operation captures startup authority/.test(message)))
  assert.ok(result.diagnostics.some(({ message }) => /startup scope termination/i.test(message)))
})

test('startup driver registration proves its activation bound and leaves driver contracts unknown', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { defineProtocol, operation } from 'cordis-safe'
const Store = defineProtocol('store', { lookup: operation<(key: string) => string>() })
component({ name: 'startup', exports: [Store], maxEffects: 2 }, (ctx) => {
  const reserve = ctx.start
  const driver = {
    async acquire() { await pause(1); return 'lease' },
    release(_lease: string) {},
  }
  const enqueue = (candidate: typeof driver) => reserve(candidate)
  enqueue(driver)
  ctx.provideAsync(Store, {
    async acquire() { await pause(1); return { prefix: 'value' } },
    operations(lease) { return { lookup: (key: string) => lease.prefix + key } },
    release() {},
  })
})
`,
  )
  const diagnostics = item.program
    .getSemanticDiagnostics(item.source)
    .map(({ messageText }) => ts.flattenDiagnosticMessageText(messageText, '\n'))
  assert.deepEqual(diagnostics, [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'unknown', JSON.stringify(result.diagnostics))
  assert.deepEqual(refused(result), [])
  assert.deepEqual(
    result.obligations.map(({ check, verdict }) => [check, verdict]),
    [
      ['synchronous-activation', 'verified'],
      ['scope-lifetime', 'unknown'],
      ['managed-effects', 'unknown'],
      ['bounded-effects', 'verified'],
    ],
  )
  assert.equal(
    result.obligations.find(({ check }) => check === 'bounded-effects').evidence.effectUpperBound,
    2,
  )
  assert.ok(result.diagnostics.some(({ message }) => /startup driver termination/.test(message)))
})

test('a local named cleanup proves the startup registration count while the driver stays unknown', (context) => {
  const item = fixture(
    context,
    preamble +
      `
component({ name: 'named release', maxEffects: 1 }, (ctx) => {
  function release({ key }: { key: string }) {
    process.emitWarning(key)
  }
  ctx.start({
    async acquire() {
      const lease = { key: 'managed' }
      try { await pause(1); return lease } catch (error) { release(lease); throw error }
    },
    release,
  })
})
`,
  )
  assert.deepEqual(
    item.program
      .getSemanticDiagnostics(item.source)
      .map(({ messageText }) => ts.flattenDiagnosticMessageText(messageText, '\n')),
    [],
  )
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'unknown')
  assert.deepEqual(refused(result), [])
  assert.deepEqual(
    Object.fromEntries(result.obligations.map(({ check, verdict }) => [check, verdict])),
    {
      'synchronous-activation': 'verified',
      'scope-lifetime': 'unknown',
      'managed-effects': 'unknown',
      'bounded-effects': 'verified',
    },
  )
  assert.equal(
    result.obligations.find(({ check }) => check === 'bounded-effects').evidence.effectUpperBound,
    1,
  )
  assert.ok(result.diagnostics.some(({ message }) => /startup driver termination/.test(message)))
})

test('named startup cleanup with an alias or an assignment remains outside the proof fragment', (context) => {
  const item = fixture(
    context,
    preamble +
      `
component({ name: 'alias in deferred body', maxEffects: 1 }, (ctx) => {
  function release() {}
  ctx.start({ acquire() { const alias = release; alias(); return 'lease' }, release })
})
component({ name: 'mutable release declaration', requires: [Registry], maxEffects: 1 }, (ctx) => {
  function release() { ctx.has(Registry) }
  ctx.start({ acquire() { release = () => {}; return 'lease' }, release: release })
})
component({ name: 'body executes during activation', maxEffects: 1 }, (ctx) => {
  function release() {}
  release()
  ctx.start({ acquire() { return 'lease' }, release })
})
`,
  )
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'unknown')
  assert.deepEqual(refused(result), [])
  assert.deepEqual(
    result.obligations.filter(({ check }) => check === 'bounded-effects').map(({ verdict }) => verdict),
    ['unknown', 'unknown', 'unknown'],
  )
  assert.equal(
    result.diagnostics.filter(({ message }) => /named cleanup binding/.test(message)).length,
    2,
  )
})

test('named startup cleanup still reports direct and transitive capture of activation authority', (context) => {
  const item = fixture(
    context,
    preamble +
      `
component({ name: 'direct capture', requires: [Registry], maxEffects: 1 }, (ctx) => {
  function release() { ctx.has(Registry) }
  ctx.start({ acquire() { return 'lease' }, release })
})
component({ name: 'indirect capture', requires: [Registry], maxEffects: 1 }, (ctx) => {
  const touch = () => ctx.has(Registry)
  const helper = touch
  function close() { helper() }
  ctx.start({ acquire() { return 'lease' }, release: close })
})
`,
  )
  assert.deepEqual(
    item.program
      .getSemanticDiagnostics(item.source)
      .map(({ messageText }) => ts.flattenDiagnosticMessageText(messageText, '\n')),
    [],
  )
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'refused')
  assert.deepEqual(
    refused(result).map(({ stableCode }) => stableCode),
    ['CL6002', 'CL6002'],
  )
  assert.deepEqual(
    result.obligations.filter(({ check }) => check === 'scope-lifetime').map(({ verdict }) => verdict),
    ['refuted', 'refuted'],
  )
})

test('startup acquire, projection and release report detached authority across known helper parameters', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { defineProtocol, operation } from 'cordis-safe'
const Store = defineProtocol('store', { lookup: operation<(key: string) => string>() })
component({ name: 'forwarded drivers', exports: [Store] }, (ctx) => {
  const makeDriver = (detached: typeof ctx) => ({
    async acquire() { detached.has(Store); return 'lease' },
    release() { ctx.has(Store) },
  })
  const queue = ctx.start
  queue(makeDriver(ctx))
  const aliased = ctx
  ctx.provideAsync(Store, {
    async acquire() { return 'lease' },
    operations() { aliased.has(Store); return { lookup: (key: string) => key } },
    release() {},
  })
})
`,
  )
  const diagnostics = item.program
    .getSemanticDiagnostics(item.source)
    .map(({ messageText }) => ts.flattenDiagnosticMessageText(messageText, '\n'))
  assert.deepEqual(diagnostics, [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'refused')
  const captures = refused(result)
  assert.deepEqual(
    captures.map(({ stableCode }) => stableCode),
    ['CL6002', 'CL6002', 'CL6002'],
  )
  assert.ok(
    captures.every(({ message }) => /startup driver captures activation authority/.test(message)),
  )
  assert.ok(captures.every(({ file, endLine }) => file === item.file && endLine))
  assert.equal(result.obligations.find(({ check }) => check === 'scope-lifetime').verdict, 'refuted')
  assert.equal(result.obligations.find(({ check }) => check === 'bounded-effects').verdict, 'verified')
})

test('direct analysis distinguishes deferred activation capture, export of authority and ambient effects', (context) => {
  const item = fixture(
    context,
    preamble +
      `
let escaped: unknown
component({ name: 'bad', requires: [Registry] }, (activation) => {
  const { register } = activation.use(Registry)
  const aliased = activation
  register('/bad', async (request) => {
    const handle = aliased.has(Registry)
    const processAlias = process
    processAlias.on('exit', () => {})
    return handle ? request : ''
  })
  const root = globalThis as typeof globalThis & { leaked: boolean }
  root.leaked = true
  escaped = { authority: activation }
})
component({ name: 'async' }, async () => {
  await Promise.resolve()
})
component({ name: 'returning a promise' }, () => Promise.resolve())
`,
  )
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'refused')
  assert.equal(result.components, 3)
  const actual = refused(result)
  assert.deepEqual(actual.map(({ stableCode }) => stableCode).sort(), [
    'CL6001',
    'CL6001',
    'CL6002',
    'CL6002',
    'CL6003',
    'CL6003',
  ])
  assert.ok(actual.every(({ file, endLine, endColumn }) => file === item.file && endLine && endColumn))
  assert.ok(
    result.obligations.some(
      ({ phase, check, verdict }) =>
        phase === 'handler' && check === 'scope-lifetime' && verdict === 'refuted',
    ),
  )
})

test('CL6001 uses the returned JavaScript value instead of its TypeScript type', async (context) => {
  const item = fixture(
    context,
    `
import { defineComponent, type ComponentRef } from 'cordis-safe'
function typed(): Promise<void> { return undefined as unknown as Promise<void> }
export const Cast = defineComponent({ name: 'cast' }, () => undefined as unknown as Promise<void>)
export const Opaque = defineComponent({ name: 'opaque' }, () => typed())
export const Unreachable = defineComponent({ name: 'unreachable' }, () => {
  if (false) return Promise.resolve()
})
export const Standard = defineComponent({ name: 'standard' }, () => Promise.resolve())
export const Native = defineComponent({ name: 'native' }, () => {
  return (async () => {})()
})
defineComponent({ name: 'nonreturning' }, () => (async () => { for (;;) {} })())
export let Shadowed: ComponentRef<void>
{
  const Promise = { resolve: () => undefined as unknown as Promise<void> }
  Shadowed = defineComponent({ name: 'shadowed' }, () => Promise.resolve())
}
`,
  )
  assert.deepEqual(
    ts.getPreEmitDiagnostics(item.program).map(({ messageText }) => messageText),
    [],
  )
  const result = analyzeEffectsSource(item.program, item.source)
  const convention = result.obligations.filter(({ check }) => check === 'synchronous-activation')
  const statuses = convention.map(({ verdict, evidence }) => [
    verdict,
    evidence.fragment ?? evidence.property ?? evidence.runtimeGate,
    evidence.assumption,
  ])
  assert.deepEqual(statuses, [
    ['verified', 'return-convention', undefined],
    ['unknown', 'synchronous-activation', undefined],
    ['verified', 'return-convention', undefined],
    ['refuted', 'activation-return', 'standard-promise-intrinsics'],
    ['refuted', 'activation-return', undefined],
    ['unknown', 'synchronous-activation', undefined],
    ['unknown', 'synchronous-activation', undefined],
  ])
  assert.equal(result.diagnostics.filter(({ stableCode }) => stableCode === 'CL6001').length, 2)

  const emitted = join(item.root, 'effects.mjs')
  const { outputText } = ts.transpileModule(item.contents, {
    compilerOptions: { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 },
  })
  writeFileSync(emitted, outputText)
  const { Cast, Opaque, Unreachable, Standard, Native, Shadowed } = await import(
    pathToFileURL(emitted).href
  )
  const components = [Cast, Opaque, Unreachable, Standard, Native, Shadowed]
  const runtime = createLifecycleRuntime({ roots: components, traceLifecycle: true })
  const handles = components.map((component) => runtime.install(component, undefined))
  await runtime.settle()
  const events = runtime
    .takeLifecycleTrace()
    .filter(({ kind }) => kind === 'fault' || kind === 'publish')
  assert.deepEqual(
    events.map(({ kind }) => kind),
    ['publish', 'publish', 'publish', 'fault', 'fault', 'publish'],
  )
  await Promise.all(handles.map((handle) => runtime.dispose(handle)))
})

test('cataloged registrations preserve handler scope analysis through the owned record', (context) => {
  const item = fixture(
    context,
    `import { catalogedCallback, defineComponent, defineService, select } from 'cordis-safe'
const entries = catalogedCallback<[string], string, string, { description: string }>()
const Tools = defineService('tools', { directory: entries.entries, tool: entries.callback })
const Writer = select(Tools, { activate: ['tool'] })
let escaped: unknown
defineComponent({ name: 'plugin', requires: [Writer] }, (ctx) => {
  const tools = ctx.use(Writer)
  tools.tool('read', {
    value: { description: 'Read' },
    handle(input, scope) {
      escaped = scope
      return input
    },
  })
})
`,
  )
  const result = analyzeEffectsSource(item.program, item.source)
  assert.ok(
    result.obligations.some(
      ({ phase, check, verdict }) =>
        phase === 'handler' && check === 'scope-lifetime' && verdict === 'refuted',
    ),
  )
  assert.ok(
    refused(result).some(({ message }) => /assigned to storage outside this callback/.test(message)),
  )
})

test('check --effects and the typed ESLint rule share source refusals without interpreting code', (context) => {
  const item = fixture(
    context,
    preamble +
      `
throw new Error('source audit must not execute this')
component({ name: 'bad' }, async () => {})
`,
  )
  const command = spawnSync(
    process.execPath,
    [bin, 'check', '--effects', '--project', item.config, '--format', 'json'],
    { cwd: item.root, encoding: 'utf8' },
  )
  assert.equal(command.status, 1, command.stderr)
  const output = JSON.parse(command.stdout)
  assert.equal(output.mode, 'effects')
  assert.equal(output.components, 1)
  assert.equal(output.verdict, 'refused')
  assert.ok(output.diagnostics.some(({ code }) => code === 'CL6001'))
  assert.equal(analyzeProject(item.config, { mode: 'effects' }).verdict, 'refused')

  const linter = new Linter({ cwd: item.root })
  const issues = linter.verify(
    item.contents,
    [
      {
        files: ['**/*.ts'],
        languageOptions: { parser, parserOptions: { programs: [item.program] } },
        plugins: { cordis: plugin },
        rules: { 'cordis/direct-effects': 'error' },
      },
    ],
    { filename: item.file },
  )
  assert.equal(issues.length, 1)
  assert.equal(issues[0].ruleId, 'cordis/direct-effects')
  assert.match(issues[0].message, /CL6001/)
})

test('project-only direct auditing keeps opaque execution unknown and strict fails closed', (context) => {
  const item = fixture(context, preamble + "component({name:'open'}, () => { Math.random() })\n")
  const args = [bin, 'check', '--effects', '--project', item.config, '--format', 'json']
  const report = JSON.parse(execFileSync(process.execPath, args, { encoding: 'utf8' }))
  assert.equal(report.verdict, 'unknown')
  assert.equal(report.components, 1)
  assert.equal(spawnSync(process.execPath, [...args, '--strict'], { encoding: 'utf8' }).status, 1)
})

test('business state writes are allowed, while storing a call scope and installing an unowned interval are refused', (context) => {
  const item = fixture(
    context,
    preamble +
      `
component({ name: 'business', requires: [Registry] }, (activation) => {
  activation.use(Registry).register('/notes', async (request, scope) => {
    const state = globalThis as typeof globalThis & { durableData: string; leakedScope: unknown }
    state.durableData = request
    state.leakedScope = scope
    setInterval(() => {}, 100)
    return request
  })
})
`,
  )
  const report = analyzeEffectsSource(item.program, item.source)
  assert.deepEqual(
    refused(report).map(({ stableCode }) => stableCode),
    ['CL6002', 'CL6003'],
  )
  assert.ok(
    report.obligations.some(
      ({ phase, check, verdict }) =>
        phase === 'handler' && check === 'managed-effects' && verdict === 'refuted',
    ),
  )
})

test('invocation checks reject callback timers while preserving awaited waits and local bindings', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { setTimeout as schedule, setImmediate as immediate } from 'node:timers'
component({ name: 'timer user', requires: [Registry] }, (ctx) => {
  ctx.use(Registry).register('/notes', async (request) => {
    schedule(() => {}, 10) // imported callback timer
    immediate(() => {}) // immediate callback
    globalThis.setTimeout(() => {}, 10) // global callback timer
    await pause(1) // awaited promise
    {
      const setTimeout = (body: () => void) => body()
      setTimeout(() => {}) // local binding
    }
    return request
  })
})
`,
  )
  const report = analyzeEffectsSource(item.program, item.source)
  const lines = item.contents.split('\n')
  assert.deepEqual(
    refused(report)
      .filter(({ stableCode }) => stableCode === 'CL6003')
      .map(({ line }) => lines[line - 1].split('// ')[1]),
    ['imported callback timer', 'immediate callback', 'global callback timer'],
  )
})

test('managed timer registrations contribute to the activation bound and check their own callback', (context) => {
  const item = fixture(
    context,
    preamble +
      `
component({ name: 'timed', maxEffects: 2 }, (ctx) => {
  const schedule = (body: () => void) => ctx.timeout(0, body, { ref: false })
  schedule(() => {})
  ctx.interval(10, () => {})
})
`,
  )
  assert.deepEqual(
    ts.getPreEmitDiagnostics(item.program).map(({ code }) => code),
    [],
  )
  const result = analyzeProject(item.config, { mode: 'effects' })
  assert.equal(result.verdict, 'admitted')
  const bound = result.obligations.find(
    ({ phase, check }) => phase === 'activation' && check === 'bounded-effects',
  )
  assert.equal(bound?.evidence.effectUpperBound, 2)
  assert.equal(
    result.obligations.filter(({ phase, verdict }) => phase === 'handler' && verdict === 'verified')
      .length,
    6,
  )
})

test('a managed timer callback cannot reuse activation authority or install a detached timer', (context) => {
  const item = fixture(
    context,
    preamble +
      `
component({ name: 'timed', requires: [Registry], maxEffects: 1 }, (ctx) => {
  ctx.interval(10, (scope) => {
    ctx.has(Registry)
    scope.signal.throwIfAborted()
    setTimeout(() => {}, 1)
  })
})
`,
  )
  assert.deepEqual(
    ts.getPreEmitDiagnostics(item.program).map(({ code }) => code),
    [],
  )
  const output = analyzeEffectsSource(item.program, item.source)
  assert.deepEqual(
    refused(output)
      .map(({ stableCode }) => stableCode)
      .sort(),
    ['CL6002', 'CL6003'],
  )
})

test('type assertions cannot substitute a fake namespace or a mutable callback property', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import * as original from 'cordis-safe'
const substitute = { defineComponent: () => {} } as unknown as typeof original
substitute.defineComponent({name:'lookalike'}, async () => {})
const installed = original
installed['defineComponent']({name:'real'}, () => {})
const typedAs = { async callback() {} }
const overridden: typeof typedAs = { async callback() {} }
component({name:'opaque'}, overridden.callback)
`,
  )
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.components, 2)
  assert.equal(result.verdict, 'unknown')
  assert.deepEqual(refused(result), [])
  assert.ok(result.diagnostics.some(({ message }) => /could not be resolved/.test(message)))
})

test('strict direct checks accept closed managed effects through immutable aliases and acyclic helpers', (context) => {
  const item = fixture(
    context,
    preamble +
      `
const router = Registry
const path = (name: string) => '/' + name
component({ name: 'router', exports: [router], maxEffects: 1 }, (ctx) => ctx.provide(router))
component({ name: 'plugin', requires: [router], maxEffects: 1 }, ({ use, has }) => {
  const { register } = use(router)
  const add = (key: string) => register(key, async () => {
    const body = 'operational'
    return body + '!'
  })
  if (has(router)) add(path('ready'))
})
`,
  )
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'admitted', JSON.stringify(result.diagnostics))
  assert.equal(result.components, 2)
  assert.deepEqual(result.diagnostics, [])
  assert.ok(
    result.obligations.every(
      ({ verdict, evidence }) => verdict === 'verified' && evidence.kind === 'static-effect-proof',
    ),
  )
  assert.deepEqual(
    result.obligations
      .filter(({ check }) => check === 'bounded-effects')
      .map(({ evidence }) => evidence.effectUpperBound)
      .sort(),
    [0, 1, 1],
  )
  assert.ok(result.obligations.some(({ phase }) => phase === 'handler'))

  const args = [bin, 'check', '--effects', '--project', item.config, '--strict', '--format', 'json']
  const report = JSON.parse(execFileSync(process.execPath, args, { encoding: 'utf8' }))
  assert.equal(report.verdict, 'admitted')
  assert.equal(report.coverage.unknown, 0)
  assert.equal(report.coverage.verified, result.obligations.length)
})

test('bounds, unchecked configuration access and recursive helpers remain independently unknown', (context) => {
  const item = fixture(
    context,
    preamble +
      `
component({ name: 'budget', exports: [Registry], maxEffects: 0 }, (ctx) => ctx.provide(Registry))
component({ name: 'getters' }, (_scope, config: {path:string}) => { if (config.path) {} })
const loop = (): void => { loop() }
component({ name: 'recursive' }, () => { loop() })
`,
  )
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'unknown')
  assert.equal(result.components, 3)
  const budget = result.obligations.filter(({ line }) => line === 6)
  assert.ok(budget.some(({ check, verdict }) => check === 'managed-effects' && verdict === 'verified'))
  assert.ok(
    budget.some(
      ({ check, verdict, evidence }) =>
        check === 'bounded-effects' &&
        verdict === 'unknown' &&
        evidence.runtimeGate === 'activation-effect-limit',
    ),
  )
  assert.ok(
    result.obligations.filter(
      ({ check, verdict }) => check === 'synchronous-activation' && verdict === 'verified',
    ).length === 3,
  )
  assert.ok(result.diagnostics.some(({ message }) => /acyclic/.test(message)))
})

test('opaque prototype reads and mutable captures cannot receive a closed-callback proof', (context) => {
  const item = fixture(
    context,
    preamble +
      `
component({ name: 'proto' }, (ctx) => {
  const inherited = (ctx as unknown as { constructor: unknown }).constructor
  if (inherited) {}
})
const Responses = defineRegistryService<void, {status:string}>('responses')
component({ name: 'shared result', requires: [Responses] }, (ctx) => {
  const shared = { status: 'ready' }
  ctx.use(Responses).register('/shared', async () => shared)
})
`,
  )
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'unknown')
  assert.ok(result.diagnostics.some(({ message }) => /different callback/.test(message)))
  assert.ok(
    result.obligations.some(
      ({ phase, check, verdict }) =>
        phase === 'handler' && check === 'managed-effects' && verdict === 'unknown',
    ),
  )
})

test('first-class constructor uses prevent strict coverage from silently omitting definitions', (context) => {
  const item = fixture(
    context,
    preamble +
      `
component({ name: 'known' }, () => {})
const builders = [component]
builders[0]({ name: 'untracked' }, () => {})
`,
  )
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.components, 1)
  assert.equal(result.verdict, 'unknown')
  assert.ok(result.diagnostics.some(({ message }) => /first-class value/.test(message)))
  assert.ok(
    result.obligations.some(
      ({ check, verdict }) => check === 'managed-effects' && verdict === 'unknown',
    ),
  )
})

test('a lexical proof catalog removes false private rank cycles and specializes a shared child', (context) => {
  const item = fixture(
    context,
    `
import { defineComponent, defineRealm, defineService, local } from 'cordis-safe'
const Tenant = defineRealm('tenant')
const X = defineService('X', {})
const Y = defineService('Y', {})
const Public = defineService('public', {})
const Shared = defineComponent({ name: 'shared', requires: [local(X), Public] }, () => {})
const AB = defineComponent({ name: 'AB', requires: [local(X), Public], provides: [Y], children: [Shared] }, (ctx) => {
  ctx.provide(Y)
  ctx.spawn(Shared, undefined)
})
const BA = defineComponent({ name: 'BA', requires: [local(Y), Public], provides: [X], children: [Shared] }, (ctx) => {
  ctx.provide(X)
  ctx.spawn(Shared, undefined)
})
const A = defineComponent({ name: 'A', requires: [Public], provides: [X], children: [AB] }, (ctx) => {
  ctx.provide(X)
  ctx.spawn(AB, undefined)
})
const B = defineComponent({ name: 'B', requires: [Public], provides: [Y], children: [BA] }, (ctx) => {
  ctx.provide(Y)
  ctx.spawn(BA, undefined)
})
const Provider = defineComponent({ name: 'provider', exports: [Public] }, (ctx) => ctx.provide(Public))
export const roots = Object.freeze([
  Object.freeze({ realm: Tenant, component: A }),
  Object.freeze({ realm: Tenant, component: B }),
  Object.freeze({ realm: Tenant, component: Provider }),
])
const Latent = defineComponent({ name: 'latent provider', exports: [Public] }, (ctx) => ctx.provide(Public))
const DormantEdge = defineComponent({ name: 'latent consumer', requires: [Public], provides: [X], children: [Latent] }, (ctx) => ctx.provide(X))
export const latentCycle = Object.freeze([Object.freeze({ realm: Tenant, component: DormantEdge })])
export const reversed = Object.freeze([
  Object.freeze({ realm: Tenant, component: Provider }),
  Object.freeze({ realm: Tenant, component: B }),
  Object.freeze({ realm: Tenant, component: A }),
])
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const raw = inspectEffectsAssembly(item.config, { entry: 'effects.ts' })
  assert.equal(raw.lexical, undefined)
  const result = inspectEffectsAssembly(item.config, { entry: 'effects.ts', lexical: true })
  assert.equal(result.checks.kAbove, 'refused')
  const lexical = result.lexical
  assert.equal(lexical.status, 'candidate', JSON.stringify(lexical.issues))
  assert.equal(lexical.rows.length, result.rows.length + 1)
  const parentA = lexical.rows.find(({ name }) => name === 'A')
  const parentB = lexical.rows.find(({ name }) => name === 'B')
  const ab = lexical.rows.find(({ name }) => name === 'AB')
  const ba = lexical.rows.find(({ name }) => name === 'BA')
  const local = (row) => row.requirements.find(({ local }) => local).service.id
  const own = (row) => row.provisions[0].service.id
  const child = (row) => row.word.find(({ op }) => op === 'spawn').component.id
  assert.equal(local(ab), own(parentA))
  assert.equal(local(ba), own(parentB))
  const shared = lexical.rows.filter(({ name }) => name === 'shared')
  assert.deepEqual(shared.map(local).sort(), [own(parentA), own(ba)].sort())
  assert.equal(
    shared.find((row) => row.component.id === child(ab)).requirements[0].service.id,
    own(parentA),
  )
  assert.equal(shared.find((row) => row.component.id === child(ba)).requirements[0].service.id, own(ba))
  assert.equal(
    new Set(
      lexical.contexts
        .filter(({ component }) => shared.some((row) => row.component.id === component.id))
        .map(({ placement }) => placement.id),
    ).size,
    1,
  )
  const original = result.rows.find(({ name }) => name === 'provider')
  const lifted = lexical.rows.find(({ name }) => name === 'provider')
  assert.equal(own(original), own(lifted))
  assert.ok(
    shared.every((row) => row.requirements.some((req) => !req.local && req.service.id === own(lifted))),
  )
  const reversed = inspectEffectsAssembly(item.config, {
    entry: 'effects.ts',
    exportName: 'reversed',
    lexical: true,
  })
  const ids = (alternative) => alternative.lexical.rows.map(({ component }) => component.id).sort()
  assert.deepEqual(ids(reversed), ids(result))
  const latent = inspectEffectsAssembly(item.config, {
    entry: 'effects.ts',
    exportName: 'latentCycle',
    lexical: true,
  })
  assert.equal(latent.status, 'candidate')
  assert.equal(latent.lexical.status, 'refused')
  assert.ok(latent.lexical.issues.some(({ check }) => check === 'kAbove'))
  const cli = (...flags) =>
    spawnSync(process.execPath, [bin, 'inspect', ...flags], { cwd: item.root, encoding: 'utf8' })
  const flags = ['--effects', '--project', item.config, '--entry', 'effects.ts', '--format', 'json']
  assert.equal(cli(...flags).status, 1)
  const selected = cli(...flags, '--lexical')
  assert.equal(selected.status, 0, selected.stderr)
  const selectedReport = JSON.parse(selected.stdout)
  assert.equal(selectedReport.kind, 'conditional-lexical-source-assembly')
  assert.equal(selectedReport.status, 'candidate')
  assert.equal(selectedReport.rawStatus, 'refused')
  assert.deepEqual(selectedReport.ranks, lexical.ranks)
  const unknown = cli(...flags, '--lexical', '--export', 'missing')
  assert.equal(unknown.status, 1)
  assert.equal(JSON.parse(unknown.stdout).status, 'unknown')
  const rejected = cli(...flags, '--lexical', '--export', 'latentCycle')
  assert.equal(rejected.status, 1)
  assert.equal(JSON.parse(rejected.stdout).status, 'refused')
  const wrongFlag = cli('--lexical')
  assert.equal(wrongFlag.status, 2)
  assert.match(wrongFlag.stderr, /--lexical is available with inspect --effects/)
  for (const { component, requirements, provisions } of lexical.rows) {
    const rank = new Map(lexical.ranks)
    const providers = lexical.rows.filter((row) =>
      row.provisions.some(({ service }) => requirements.some((dep) => dep.service.id === service.id)),
    )
    assert.ok(providers.every((row) => rank.get(row.component.id) < rank.get(component.id)))
    assert.ok(
      provisions.every(({ service }) => !requirements.some((dep) => dep.service.id === service.id)),
    )
  }
})

test('a proven cross-module parameter forwarder exposes a returned scope or capability', (context) => {
  const item = fixture(
    context,
    `
import { callback, defineComponent, defineService } from 'cordis-safe'
import { forward, mutable, unrelated, drop, asyncForward, throughCjs } from './bridge.js'
import * as bridge from './bridge.js'
const Slots = defineService('direct callbacks', { resolve: callback<[string], unknown, unknown>() })
defineComponent({ name: 'owner', requires: [Slots] }, ctx => {
  const slots = ctx.use(Slots)
  slots.resolve('scope escape', (_, scope) => forward(scope))
  const alias = bridge.forward
  slots.resolve('facade escape', (_, scope) => {
    const facade = scope.use(Slots)
    return { retained: alias(facade) }
  })
  slots.resolve('constant retained data', (_input, _scope) => forward('value'))
  slots.resolve('written binding', (_, scope) => mutable(scope))
  slots.resolve('unrelated signature', (_, scope) => unrelated(scope))
  slots.resolve('discarded', (_, scope) => drop(scope))
  slots.resolve('await is unsupported here', (_, scope) => asyncForward(scope))
  slots.resolve('mutable module exports are unproved', (_, scope) => throughCjs(scope))
  const forged = { forward: drop } as typeof bridge
  slots.resolve('ordinary object receiver is unproved', (_, scope) => forged.forward(scope))
})
`,
    {
      'bridge.ts': `
export { forward, mutable, unrelated, drop, asyncForward } from './origin.js'
export { forward as throughCjs } from './common.cjs'
`,
      'common.cts': `
export { forward } from './origin.js'
module.exports = { forward: () => undefined }
`,
      'origin.ts': `
export const forward = <Value>(value: Value): Value => { return value }
export let mutable: (value: unknown) => unknown = forward
mutable = () => undefined
export declare const unrelated: typeof forward
export const drop = <Value>(_value: Value): unknown => null
export const asyncForward = async <Value>(value: Value): Promise<Value> => value
`,
    },
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  const escapes = refused(result)
  assert.deepEqual(
    escapes.map(({ stableCode, line }) => [stableCode, item.contents.split('\n')[line - 1].trim()]),
    [
      ['CL6002', "slots.resolve('scope escape', (_, scope) => forward(scope))"],
      ['CL6002', 'return { retained: alias(facade) }'],
    ],
  )
  assert.equal(result.obligations.filter(({ phase }) => phase === 'handler').length, 27)
})

test('publication bodies cannot carry leased methods beyond the callback', (context) => {
  const item = fixture(
    context,
    `
import { callback, defineComponent, defineService, operation, select } from 'cordis-safe'
import { forward } from './alias.js'
const Output = defineService('publication', {
  read: operation<() => Promise<number>>(),
  signal: operation<() => Promise<string>>(),
})
const View = select(Output, { invoke: ['read', 'signal'] })
const Routes = defineService('routes', { request: callback<[string], unknown, unknown>() })
let saved: (() => Promise<number>) | undefined
defineComponent({ name: 'reader', requires: [Routes, View] }, ctx => {
  const routes = ctx.use(Routes)
  routes.request('assign', (_, scope) => scope.withPublication(View, operations => {
    saved = operations.read
    return operations.read()
  }))
  routes.request('return', (_, scope) => scope.withPublication(View, ({ signal }) => forward(signal)))
  routes.request('query', (_, scope) => scope.withPublication(View, async ({ read }) => {
    return { value: await read() }
  }))
})
void saved
`,
    { 'alias.ts': 'export const forward = <T>(value: T): T => value' },
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const result = analyzeEffectsSource(item.program, item.source)
  assert.deepEqual(
    refused(result).map(({ stableCode, line }) => [
      stableCode,
      item.contents.split('\n')[line - 1].trim(),
    ]),
    [
      ['CL6002', 'saved = operations.read'],
      [
        'CL6002',
        "routes.request('return', (_, scope) => scope.withPublication(View, ({ signal }) => forward(signal)))",
      ],
    ],
  )
  const publication = result.obligations.filter(({ phase }) => phase === 'publication-scope')
  assert.equal(publication.length, 9)
  assert.equal(publication.filter(({ verdict }) => verdict === 'refuted').length, 2)
  assert.equal(publication.filter(({ verdict }) => verdict === 'verified').length, 0)
})

test('branch-local registrations compose through helpers without inflating the activation budget', (context) => {
  const item = fixture(
    context,
    `
import { callback, defineComponent, defineService } from 'cordis-safe'
const Routes = defineService('routes', { get: callback<[path: string], null, string>() })
const Provider = defineComponent({ name: 'provider', exports: [Routes] }, ctx => ctx.provide(Routes))
const RoutesPlugin = defineComponent({
  name: 'one registration per path', requires: [Routes], maxEffects: 1,
}, (ctx, healthy: boolean) => {
  const routes = ctx.use(Routes)
  const config = { health: '/health', fallback: { path: '/status' } }
  const { health, fallback: { path } } = config
  const add = (capability: typeof routes, key: string) => {
    capability.get(key, () => 'ready')
  }
  if (healthy) {
    add(routes, health)
    return
  }
  add(routes, path)
})
const NoBudget = defineComponent({ name: 'no budget', requires: [Routes], maxEffects: 0 }, ctx => {
  ctx.use(Routes).get('/unavailable', () => 'unexpected')
})
export const roots = Object.freeze([Provider, RoutesPlugin])
export const overBudget = Object.freeze([Provider, NoBudget])
`,
  )
  assert.deepEqual(ts.getPreEmitDiagnostics(item.program), [])
  const report = analyzeEffectsSource(item.program, item.source)
  const [provider, registration, overBudget] = report.obligations.filter(
    ({ phase, check }) => phase === 'activation' && check === 'bounded-effects',
  )
  assert.equal(provider.verdict, 'verified')
  assert.equal(registration.verdict, 'verified')
  assert.equal(registration.evidence.effectUpperBound, 1)
  assert.equal(overBudget.verdict, 'unknown')
  assert.equal(overBudget.evidence.effectLimit, 0)
  assert.equal(overBudget.evidence.effectUpperBound, 1)

  const inspect = (exportName) =>
    inspectEffectsAssembly(item.config, { entry: 'effects.ts', exportName })
  assert.equal(inspect('roots').checks.bounds, 'verified')
  const assembly = inspect('overBudget')
  assert.equal(assembly.status, 'unknown')
  assert.equal(assembly.checks.bounds, 'unknown')
  assert.equal(assembly.rows[1].activationEffectUpperBound, 1)
  assert.deepEqual(assembly.rows[1].word, [])
  assert.equal(assembly.programBound, 1)
  assert.match(assembly.issues.find(({ check }) => check === 'bounds').message, /exceeds maxEffects 0/)
})

test('literal-unreachable host operations do not cause direct refusals', (context) => {
  const item = fixture(
    context,
    preamble +
      `
const listener = () => {}
component({ name: 'unreachable effects' }, () => {
  if (false) process.on('beforeExit', listener)
  if (!false) {} else process.on('beforeExit', listener)
  false && process.on('beforeExit', listener)
  true || process.on('beforeExit', listener)
  true ? 0 : process.on('beforeExit', listener)
  while (false) process.on('beforeExit', listener)
  for (; false; process.on('beforeExit', listener)) process.on('beforeExit', listener)
})
component({ name: 'reachable effect' }, () => {
  if (true) process.on('beforeExit', listener)
})
`,
  )
  assert.deepEqual(
    ts.getPreEmitDiagnostics(item.program).map(({ code }) => code),
    [],
  )
  const result = analyzeEffectsSource(item.program, item.source)
  const [reachable] = refused(result)
  assert.equal(refused(result).length, 1)
  assert.equal(reachable.stableCode, 'CL6003')
  assert.match(item.contents.split('\n')[reachable.line - 1], /if \(true\) process\.on/)
})

test('module initialization gaps stay distinct from direct callback judgments', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import './registered.js'
export const Plugin = component({ name: 'closed activation' }, () => {})
`,
    {
      'registered.ts': `
const listener = () => {}
process.on('beforeExit', listener)
if (false) process.on('beforeExit', listener)
export function deferred() { process.on('beforeExit', listener) }
`,
    },
  )
  assert.deepEqual(
    ts.getPreEmitDiagnostics(item.program).map(({ code }) => code),
    [],
  )
  const callbackReport = analyzeEffectsSource(item.program, item.source)
  assert.equal(callbackReport.verdict, 'admitted')
  assert.ok(callbackReport.obligations.every(({ verdict }) => verdict === 'verified'))

  const project = analyzeProject(item.config, { mode: 'effects' })
  assert.equal(project.verdict, 'unknown')
  assert.equal(project.coverage.unknown, 1)
  const [moduleInitialization] = project.obligations.filter(
    ({ kind }) => kind === 'module-initialization',
  )
  assert.equal(moduleInitialization.verdict, 'unknown')
  assert.deepEqual(moduleInitialization.evidence, {
    kind: 'module-initialization-effect',
    operation: 'process.on',
  })
  assert.equal(moduleInitialization.file, join(item.root, 'registered.ts'))
  assert.equal(moduleInitialization.line, 3)
  assert.deepEqual(
    project.diagnostics.map(({ stableCode, category }) => [stableCode, category]),
    [['CL6006', 'unknown']],
  )

  const args = [bin, 'check', '--effects', '--project', item.config, '--format', 'json']
  for (const strict of [false, true]) {
    const run = spawnSync(process.execPath, strict ? [...args, '--strict'] : args, {
      cwd: item.root,
      encoding: 'utf8',
    })
    assert.equal(run.status, strict ? 1 : 0, run.stderr)
    const output = JSON.parse(run.stdout)
    assert.equal(output.verdict, 'unknown')
    assert.deepEqual(
      output.diagnostics.map(({ code, file, line }) => [code, file, line]),
      [['CL6006', 'registered.ts', 3]],
    )
  }
})

test('module initialization checks static blocks, static fields and class key evaluation', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import './classes.js'
export const Plugin = component({ name: 'closed activation' }, () => {})
`,
    {
      'classes.ts': `
const listener = () => {}
export class PluginTelemetry {
  static { process.on('beforeExit', listener) } // static block
  [String(process.on('beforeExit', listener))]() {} // computed method key
  static installation = process.on('beforeExit', listener) // static field
  readonly installation = process.on('beforeExit', listener) // dormant instance field
  deferred() { process.on('beforeExit', listener) } // dormant method
  get deferredAccessor() { return process.on('beforeExit', listener) } // dormant accessor
  static { if (false) process.on('beforeExit', listener) } // unreachable
}
`,
    },
  )
  assert.deepEqual(
    ts.getPreEmitDiagnostics(item.program).map(({ code }) => code),
    [],
  )
  const report = analyzeProject(item.config, { mode: 'effects' })
  const diagnostics = report.diagnostics.filter(({ stableCode }) => stableCode === 'CL6006')
  const lines = readFileSync(join(item.root, 'classes.ts'), 'utf8').split('\n')
  assert.deepEqual(diagnostics.map(({ line }) => lines[line - 1].split('// ')[1]).sort(), [
    'computed method key',
    'static block',
    'static field',
  ])
  assert.ok(
    diagnostics.every(
      ({ file, category }) => file === join(item.root, 'classes.ts') && category === 'unknown',
    ),
  )
  assert.equal(report.verdict, 'unknown')
  const callbackFacts = report.obligations.filter(({ kind }) => kind !== 'module-initialization')
  assert.ok(callbackFacts.every(({ verdict }) => verdict === 'verified'))
})

test('module initialization follows direct local and imported helpers and keeps unresolved calls unknown', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import { register as imported } from './helpers.js'
import { createLifecycleRuntime } from 'cordis-safe'
const Plugin = component({ name: 'closed activation' }, () => {})
const runtime = createLifecycleRuntime({ roots: [Plugin] })
const handle = runtime.install(Plugin, undefined)
await runtime.dispose(handle)
const start = () => imported()
start()
function enterAgain(): void {
  enterAgain() // recursive helper
}
enterAgain()
let dynamic = process.argv.length > 4 ? (() => 1) : (() => 2)
dynamic() // unresolved helper
function* dormant() { process.on('beforeExit', () => {}) } // generator body
dormant()
const neverCalled = () => process.on('beforeExit', () => {}) // unused helper
`,
    {
      'helpers.ts': `
const listener = () => {}
export function register() { process.on('beforeExit', listener) } // imported helper body
`,
    },
  )
  assert.deepEqual(
    ts.getPreEmitDiagnostics(item.program).map(({ code }) => code),
    [],
  )
  const report = analyzeProject(item.config, { mode: 'effects' })
  const diagnostics = report.diagnostics.filter(({ stableCode }) => stableCode === 'CL6006')
  assert.deepEqual(
    diagnostics
      .map(({ file, line }) => readFileSync(file, 'utf8').split('\n')[line - 1].split('// ')[1])
      .sort(),
    ['imported helper body', 'recursive helper', 'unresolved helper'],
  )
  assert.equal(report.verdict, 'unknown')
  assert.equal(report.coverage.unknown, 3)
  assert.deepEqual(
    report.obligations
      .filter(({ kind }) => kind === 'module-initialization')
      .map(({ evidence }) => evidence.operation)
      .sort(),
    ['a recursive project helper call', 'an unresolved project helper call', 'process.on'],
  )
})

test('module initialization leaves project constructor and decorator execution open', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import './constructors.js'
export const Plugin = component({ name: 'closed activation' }, () => {})
`,
    {
      'constructors.ts': `
function decorate(..._arguments: readonly unknown[]): void {}
@decorate // class decorator
export class Telemetry {
  @decorate // member decorator
  start() { process.on('beforeExit', () => {}) } // dormant body
  instance = process.on('beforeExit', () => {}) // unproved instance initialization
}
new Telemetry() // project constructor
new Date() // host constructor
new (class {})() // class-expression constructor
`,
    },
  )
  assert.deepEqual(
    ts.getPreEmitDiagnostics(item.program).map(({ code }) => code),
    [],
  )
  const result = analyzeProject(item.config, { mode: 'effects' })
  const file = join(item.root, 'constructors.ts')
  const lines = readFileSync(file, 'utf8').split('\n')
  assert.deepEqual(
    result.diagnostics
      .map(({ stableCode, file: at, line }) => [stableCode, at, lines[line - 1].split('// ')[1]])
      .sort(),
    ['class decorator', 'class-expression constructor', 'member decorator', 'project constructor'].map(
      (site) => ['CL6006', file, site],
    ),
  )
  assert.equal(result.verdict, 'unknown')
})

test('closed activation evaluates branch effects and resolves initialized defining frames', (context) => {
  const item = fixture(
    context,
    `
import assert from 'node:assert/strict'
import { callback, createLifecycleRuntime, defineComponent, defineService } from 'cordis-safe'

const Routes = defineService('guarded routes', {
  route: callback<[key: string], string, string>(),
})
const Provider = defineComponent({ name: 'routes', exports: [Routes], maxEffects: 1 }, (ctx) => {
  ctx.provide(Routes)
})
const Closed = defineComponent({ name: 'closed branches', requires: [Routes], maxEffects: 1 }, (ctx) => {
  const routes = ctx.use(Routes)
  const beforeInitialization = () => threshold
  const threshold: number = 3
  const register = () => {
    routes.route('ready', (input) => input)
    return false
  }
  const choice = beforeInitialization() > 2 ? register : () => true
  if (choice() && true) routes.route('dead', (input) => input)
  const empty: string | undefined = ''
  empty ?? routes.route('also dead', (input) => input)
})
const Either = defineComponent({ name: 'either branch', requires: [Routes], maxEffects: 1 }, (ctx, configured: boolean) => {
  const routes = ctx.use(Routes)
  configured ? routes.route('yes', (input) => input) : routes.route('no', (input) => input)
})
const Annotated = defineComponent({ name: 'erased receiver annotation', requires: [Routes], maxEffects: 1 }, (ctx) => {
  const routes = ctx.use(Routes)
  const register = function (this: void, useRoute: boolean) {
    if (useRoute) routes.route('annotated', (input) => input)
  }
  register(true)
})
const Early = defineComponent({ name: 'read before initialization', requires: [Routes], maxEffects: 1 }, (ctx) => {
  const read = () => enabled
  if (read()) ctx.use(Routes).route('early', (input) => input)
  const enabled = true
})
const Sibling = defineComponent({ name: 'another factory frame', requires: [Routes], maxEffects: 1 }, (ctx) => {
  const create = (stop: boolean, prior?: () => boolean) => {
    const read = () => enabled
    if (stop) return read
    const enabled = true
    if (prior && prior()) ctx.use(Routes).route('wrong frame', (input) => input)
    return read
  }
  const earlier = create(true)
  create(false, earlier)
})
const runtime = createLifecycleRuntime({ roots: [Provider, Closed, Either, Annotated, Early, Sibling] })
const handles = [
  runtime.install(Provider, undefined),
  runtime.install(Closed, undefined),
  runtime.install(Either, false),
  runtime.install(Annotated, undefined),
  runtime.install(Early, undefined),
  runtime.install(Sibling, undefined),
]
try {
  await runtime.settle()
  assert.equal(runtime.inspect().instances.filter(({ phase }) => phase === 'failed').length, 2)
  assert.deepEqual(await runtime.bind(Routes).route('ready', 'one'), { kind: 'value', value: 'one' })
  assert.deepEqual(await runtime.bind(Routes).route('no', 'two'), { kind: 'value', value: 'two' })
  assert.deepEqual(await runtime.bind(Routes).route('annotated', 'three'), { kind: 'value', value: 'three' })
  for (const key of ['dead', 'also dead', 'yes', 'early', 'wrong frame']) {
    assert.deepEqual(await runtime.bind(Routes).route(key, key), { kind: 'absent' })
  }
} finally {
  for (const handle of handles.reverse()) await runtime.dispose(handle)
}
`,
  )
  assert.deepEqual(item.program.getSemanticDiagnostics(item.source), [])
  const report = analyzeEffectsSource(item.program, item.source)
  const limits = report.obligations
    .filter(({ phase, check }) => phase === 'activation' && check === 'bounded-effects')
    .map(({ verdict, evidence }) => [verdict, evidence.effectUpperBound])
  assert.deepEqual(limits, [
    ['verified', 1],
    ['verified', 1],
    ['verified', 1],
    ['verified', 1],
    ['unknown', undefined],
    ['unknown', undefined],
  ])
  assert.ok(
    report.diagnostics.some(({ message }) =>
      /not been initialized in this defining invocation/.test(message),
    ),
  )
  const run = spawnSync(process.execPath, [item.file], {
    cwd: item.root,
    encoding: 'utf8',
    timeout: 10_000,
  })
  assert.ifError(run.error)
  assert.equal(run.status, 0, run.stderr)
})
