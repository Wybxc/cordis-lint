import assert from 'node:assert/strict'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineRealm,
  defineService,
  operation,
  priorityRegister,
  select,
} from '../lib/index.js'

const value = (value) => ({ kind: 'value', value })

test('realms isolate equal-priority exports and allow atomic host admission of late plug-ins', async () => {
  const Model = defineService('model', { observe: operation() })
  const ModelRead = select(Model, { invoke: ['observe'] })
  const Tools = defineService('tools', { run: callback(), status: priorityRegister() })
  const ToolsRun = select(Tools, { invoke: ['run'] })
  const ToolsStatus = select(Tools, { invoke: ['status'] })
  const Index = defineService('index', {})
  const Stats = defineService('stats', { get: callback() })
  const Shared = defineRealm('shared')
  const Alpha = defineRealm('alpha', {
    imports: [{ service: Model, from: Shared, allow: [ModelRead] }],
  })
  const Beta = defineRealm('beta', { imports: [{ service: Model, from: Shared, allow: [ModelRead] }] })
  const Provider = defineComponent({ name: 'model-provider', exports: [Model] }, (ctx) =>
    ctx.provide(Model, { observe: () => 'shared' }),
  )
  const Child = defineComponent(
    { name: 'child', requires: [ModelRead], exports: [Stats] },
    (ctx, tenant) => {
      ctx.provide(Stats)
      ctx.use(Stats).get((_query, scope) => [tenant, scope.use(ModelRead).observe()])
    },
  )
  const App = defineComponent(
    { name: 'app', requires: [ModelRead], optional: [Index], exports: [Tools], children: [Child] },
    (ctx, tenant) => {
      ctx.provide(Tools)
      ctx.use(Tools).run('same', (_input, scope) => [tenant, scope.use(ModelRead).observe()])
      ctx.use(Tools).status({ value: tenant })
      ctx.spawn(Child, tenant)
    },
  )
  const Plugin = defineComponent({ name: 'plugin', requires: [Tools] }, (ctx) => {
    ctx.use(Tools).run('late', () => 'alpha plug-in')
  })
  const Cycle = defineComponent({ name: 'cycle', requires: [Tools], exports: [Index] }, (ctx) =>
    ctx.provide(Index),
  )
  const runtime = createLifecycleRuntime({
    roots: [
      { component: Provider, realm: Shared },
      { component: App, realm: Alpha },
      { component: App, realm: Beta },
    ],
    traceLifecycle: true,
    traceInvocations: true,
  })
  const model = runtime.install(Provider, undefined, { realm: Shared })
  const a = runtime.install(App, 'alpha', { realm: Alpha })
  const b = runtime.install(App, 'beta', { realm: Beta })
  const alpha = runtime.bind(ToolsRun, { realm: Alpha })
  const beta = runtime.bind(ToolsRun, { realm: Beta })
  assert.throws(() => runtime.bind(Model, { realm: Alpha }), /does not grant/)
  assert.throws(() => runtime.bind(Tools, { realm: {} }), /Expected a Realm/)
  assert.deepEqual(await alpha.run('same', null), value(['alpha', 'shared']))
  assert.deepEqual(await beta.run('same', null), value(['beta', 'shared']))
  assert.deepEqual(await runtime.bind(Stats, { realm: Alpha }).get(null), value(['alpha', 'shared']))
  assert.deepEqual(await runtime.bind(Stats, { realm: Beta }).get(null), value(['beta', 'shared']))
  assert.deepEqual(await alpha.run('late', null), { kind: 'absent' })
  assert.deepEqual(await runtime.bind(Tools, { realm: Alpha }).status(), value('alpha'))
  assert.deepEqual(await runtime.bind(ToolsStatus, { realm: Beta }).status(), value('beta'))

  const positive = runtime.takeLifecycleTrace()
  const routes = positive.filter(({ kind, authority }) => kind === 'route' && authority)
  assert.equal(routes[0].service, routes[2].service)
  assert.notEqual(routes[0].service, routes[1].service)
  assert.notEqual(routes[0].authority.projection, routes[1].authority.projection)
  const observations = positive.filter(({ kind }) => kind === 'projection-observe')
  assert.deepEqual(
    observations.map(({ realm }) => realm),
    [routes[0].realm, routes[1].realm],
  )
  assert.equal(observations[0].authority, undefined)
  assert.ok(observations[1].authority)
  const modelCalls = positive.filter(
    ({ kind, action }) => kind === 'invocation' && action.kind === 'call-start',
  )
  assert.equal(modelCalls.length, 4)
  assert.equal(new Set(modelCalls.map(({ action }) => action.authority.projection)).size, 1)
  assert.equal(new Set(modelCalls.map(({ action }) => action.provider.join(':'))).size, 1)
  assert.equal(positive.filter(({ kind }) => kind === 'declare').length, 5)

  const before = runtime.inspect()
  assert.throws(() => runtime.admit({ realm: Alpha, roots: [Plugin, Cycle] }), /cycle prevents ranking/)
  assert.throws(() => runtime.install(Plugin, undefined, { realm: Alpha }), /was not admitted/)
  assert.throws(
    () =>
      runtime.admit({
        realm: Alpha,
        get roots() {
          assert.fail('executed getter')
        },
      }),
    /data properties/,
  )
  assert.deepEqual(runtime.inspect(), before)
  assert.deepEqual(runtime.takeLifecycleTrace(), [])
  runtime.admit({ realm: Alpha, roots: [Plugin, Plugin] })
  const publication = runtime.takeLifecycleTrace().at(-1)
  assert.equal(publication.kind, 'realm-admit')
  assert.equal(publication.roots.length, 1)
  runtime.admit({ realm: Alpha, roots: [Plugin] })
  assert.deepEqual(runtime.takeLifecycleTrace(), [])
  const plugIn = runtime.install(Plugin, undefined, { realm: Alpha })
  assert.throws(() => runtime.install(Plugin, undefined, { realm: Beta }), /was not admitted/)
  assert.deepEqual(await alpha.run('late', null), value('alpha plug-in'))
  assert.deepEqual(await beta.run('late', null), { kind: 'absent' })
  await runtime.dispose(plugIn)
  assert.deepEqual(await alpha.run('late', null), { kind: 'absent' })
  await Promise.all([runtime.dispose(a), runtime.dispose(b), runtime.dispose(model)])
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
})

test('a provider scope keeps both the same-family imported binding and its private own binding pinned', async () => {
  const Model = defineService('model', { read: operation() })
  const SharedRead = select(Model, { invoke: ['read'] })
  const Lens = defineService('lens', { compare: operation() })
  const Route = defineService('route', { query: callback() })
  const Shared = defineRealm('shared')
  const Tenant = defineRealm('tenant', {
    imports: [{ service: Model, from: Shared, allow: [SharedRead] }],
  })
  const entered = Promise.withResolvers()
  const proceed = Promise.withResolvers()
  const released = []
  const observed = []
  const publishModel = (ctx, label) => {
    let active = false
    ctx.acquire({
      acquire() {
        active = true
      },
      release() {
        active = false
        released.push(label)
      },
    })
    ctx.provide(Model, {
      read() {
        assert.equal(active, true)
        return label
      },
    })
  }
  const ModelProvider = defineComponent({ name: 'shared-model', exports: [Model] }, (ctx) =>
    publishModel(ctx, 'shared'),
  )
  const TenantProvider = defineComponent(
    { name: 'tenant-model', requires: [SharedRead], provides: [Model], exports: [Lens] },
    (ctx) => {
      assert.equal(ctx.has(Model), false)
      assert.equal(ctx.has(SharedRead), true)
      publishModel(ctx, 'private')
      assert.equal(ctx.has(Model), true)
      ctx.provide(Lens, {
        compare: ctx.implement(async (scope) => {
          assert.throws(() => scope.use(Model), /outside this invocation/)
          assert.throws(() => scope.self(SharedRead), /outside this provider/)
          const imported = scope.use(SharedRead)
          const privateModel = scope.self(Model)
          observed.push([imported.read(), privateModel.read()])
          await scope.withScope((child) => {
            assert.equal(child.use(SharedRead).read(), 'shared')
            assert.equal(child.self(Model).read(), 'private')
          })
          entered.resolve()
          await proceed.promise
          return [imported.read(), privateModel.read()]
        }),
      })
    },
  )
  let runtime
  let checkedHostGuards = false
  const Consumer = defineComponent({ name: 'entrant', requires: [Lens], exports: [Route] }, (ctx) => {
    ctx.provide(Route)
    ctx.use(Route).query((_input, call) => {
      assert.throws(
        () => runtime.install(ModelProvider, undefined, { realm: Shared }),
        /business callback/,
      )
      assert.throws(() => runtime.admit({ realm: Tenant, roots: [Consumer] }), /business callback/)
      assert.throws(() => runtime.bind(Route, { realm: Tenant }), /business callback/)
      checkedHostGuards = true
      return call.use(Lens).compare()
    })
  })
  runtime = createLifecycleRuntime({
    roots: [
      { component: ModelProvider, realm: Shared },
      { component: TenantProvider, realm: Tenant },
      { component: Consumer, realm: Tenant },
    ],
    traceLifecycle: true,
    traceInvocations: true,
  })
  const roots = [
    runtime.install(ModelProvider, undefined, { realm: Shared }),
    runtime.install(TenantProvider, undefined, { realm: Tenant }),
    runtime.install(Consumer, undefined, { realm: Tenant }),
  ]
  try {
    const query = runtime.bind(Route, { realm: Tenant })
    const pending = query.query(null)
    await Promise.race([entered.promise, pending])
    assert.deepEqual(observed, [['shared', 'private']])
    assert.equal(checkedHostGuards, true)
    const old = runtime.inspect().instances
    const shared = old.find(({ component }) => component === 'shared-model').generation
    const privateOwner = old.find(({ component }) => component === 'tenant-model').generation
    const retiring = runtime.dispose(roots[0])
    assert.deepEqual(released, [])
    assert.deepEqual(await query.query(null), { kind: 'absent' })
    proceed.resolve()
    assert.deepEqual(await pending, value(['shared', 'private']))
    await retiring
    assert.deepEqual(released, ['private', 'shared'])

    const trace = runtime.takeLifecycleTrace()
    const nested = trace.find(({ kind }) => kind === 'provider-call')
    assert.ok(nested.pins.includes(shared))
    assert.ok(nested.pins.includes(privateOwner))
    const reads = trace.filter(
      ({ kind, call, action }) =>
        kind === 'invocation' && call === nested.call && action.kind === 'call-start',
    )
    assert.deepEqual(
      reads.map(({ action }) => action.provider[1]),
      [shared, privateOwner, shared, privateOwner],
    )
    assert.notEqual(reads[0].action.provider[0], reads[1].action.provider[0])
    assert.ok(reads[0].action.authority)
    assert.equal(reads[1].action.authority, undefined)
    const sharedLane = trace.find(
      (entry) => entry.kind === 'lane' && entry.lane === reads[0].action.provider[0],
    )
    const privateLane = trace.find(
      (entry) => entry.kind === 'lane' && entry.lane === reads[1].action.provider[0],
    )
    assert.equal(sharedLane.protocol, privateLane.protocol)
    assert.notEqual(sharedLane.realm, privateLane.realm)
  } finally {
    proceed.resolve()
    await Promise.all(roots.map((root) => runtime.dispose(root)))
  }
})

test('initial Realm placement records refuse accessors and proxies without invoking hooks', () => {
  const Realm = defineRealm('guarded')
  const Plugin = defineComponent({ name: 'plugin' }, () => {})
  const getter = {
    realm: Realm,
    get component() {
      assert.fail('accessor executed')
    },
  }
  const proxy = new Proxy(
    { realm: Realm, component: Plugin },
    {
      has() {
        assert.fail('trap executed')
      },
    },
  )
  for (const root of [getter, proxy])
    assert.throws(() => createLifecycleRuntime({ roots: [root] }), /data properties|plain object/)
})

test('the public declarations preserve distinct imported and private provider capabilities', () => {
  const source = fileURLToPath(new URL('./realm.types.ts', import.meta.url))
  const program = ts.createProgram([source], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    noEmit: true,
    strict: true,
    skipLibCheck: true,
  })
  assert.deepEqual(
    ts
      .getPreEmitDiagnostics(program)
      .map(({ messageText }) => ts.flattenDiagnosticMessageText(messageText, '\n')),
    [],
  )
})

test('trace identity lookup only reads exact ordinals already issued by the runtime', () => {
  const Shared = defineRealm('identical')
  const Other = defineRealm('identical')
  const Family = defineService('model', {})
  const LocalFamily = defineService('model', {})
  const Tenant = defineRealm('tenant', { imports: [{ service: Family, from: Shared }] })
  const Model = defineComponent({ name: 'model', exports: [Family] }, (ctx) => ctx.provide(Family))
  const Consumer = defineComponent({ name: 'model', requires: [Family] }, () => {})
  const Late = defineComponent({ name: 'model', exports: [LocalFamily] }, (ctx) =>
    ctx.provide(LocalFamily),
  )
  const options = {
    roots: [
      { realm: Shared, component: Model },
      { realm: Tenant, component: Consumer },
    ],
  }
  const runtime = createLifecycleRuntime({ ...options, traceLifecycle: true })
  const lookup = (probe) => runtime.lifecycleTraceIdentity(probe)
  const placement = (realm, component) => ({ kind: 'placement', realm, component })
  const lane = (realm, service) => ({ kind: 'lane', realm, service })
  const trace = runtime.takeLifecycleTrace()
  const shared = lookup({ kind: 'realm', realm: Shared })
  const tenant = lookup({ kind: 'realm', realm: Tenant })
  const dependency = lookup(lane(Shared, Family))
  assert.ok(Number.isSafeInteger(shared) && Number.isSafeInteger(tenant) && shared !== tenant)
  assert.ok(
    trace.some((event) => event.kind === 'lane' && event.realm === shared && event.lane === dependency),
  )
  assert.ok(
    trace.some(
      (event) =>
        event.kind === 'realm-placement' &&
        event.realm === tenant &&
        event.component === lookup(placement(Tenant, Consumer)),
    ),
  )
  assert.equal(lookup(lane(Tenant, Family)), undefined)
  assert.equal(lookup(lane(Shared, LocalFamily)), undefined)
  assert.equal(lookup(placement(Other, Model)), undefined)
  assert.equal(lookup(placement(Tenant, Late)), undefined)
  assert.equal(lookup({ kind: 'realm', realm: Other }), undefined)
  assert.equal(createLifecycleRuntime(options).lifecycleTraceIdentity(lane(Shared, Family)), undefined)
  assert.throws(
    () =>
      lookup({
        get kind() {
          assert.fail('executed getter')
        },
        realm: Shared,
      }),
    /data properties/,
  )
  assert.throws(
    () =>
      lookup(
        new Proxy(lane(Shared, Family), {
          get() {
            assert.fail('executed trap')
          },
        }),
      ),
    /plain object/,
  )
  assert.throws(() => lookup({ ...lane(Shared, Family), component: Model }), /exact Realm/)
  assert.deepEqual(runtime.takeLifecycleTrace(), [])
  runtime.admit({ realm: Tenant, roots: [Late] })
  const admitted = runtime.takeLifecycleTrace()
  const late = lookup(placement(Tenant, Late))
  const localFamily = lookup(lane(Tenant, LocalFamily))
  assert.ok(admitted.some((event) => event.kind === 'realm-admit' && event.roots.includes(late)))
  assert.ok(
    admitted.some(
      (event) => event.kind === 'lane' && event.realm === tenant && event.lane === localFamily,
    ),
  )
  assert.deepEqual(runtime.takeLifecycleTrace(), [])
})
