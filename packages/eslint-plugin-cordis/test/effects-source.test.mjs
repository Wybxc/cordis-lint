import assert from 'node:assert/strict'
import { execFileSync, spawnSync } from 'node:child_process'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import parser from '@typescript-eslint/parser'
import { Linter } from 'eslint'
import plugin from 'eslint-plugin-cordis'
import { analyzeEffectsSource, analyzeProject } from 'eslint-plugin-cordis/analyzer'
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
