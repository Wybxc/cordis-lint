import assert from 'node:assert/strict'

export async function runRealmDualEvidence(api) {
  const {
    callback,
    createLifecycleRuntime,
    defineComponent,
    defineRealm,
    defineService,
    multiset,
    operation,
    select,
  } = api

  const Model = defineService('model', { name: operation(), status: multiset() })
  const SharedRead = select(Model, { invoke: ['name', 'status'] })
  const EqualMask = select(Model, { invoke: ['name', 'status'] })
  const Broker = defineService('broker', { compare: operation() })
  const Routes = defineService('realm routes', { compare: callback() })

  const central = defineRealm('central')
  const limited = defineRealm('limited', {
    imports: [{ service: Model, from: central, allow: [SharedRead] }],
  })
  const tenant = defineRealm('tenant', { imports: [{ service: Model, from: limited }] })
  const SharedModel = defineComponent({ name: 'shared model', exports: [Model] }, (ctx) => {
    ctx.provide(Model, { name: () => 'shared' })
  })
  const TenantBroker = defineComponent(
    { name: 'broker', requires: [SharedRead], provides: [Model], exports: [Broker] },
    (ctx) => {
      ctx.provide(Model, { name: () => 'private' })
      ctx.provide(Broker, {
        compare: ctx.implement(async (scope) => [
          scope.self(Model).name(),
          scope.use(SharedRead).name(),
        ]),
      })
    },
  )
  const Registry = defineComponent({ name: 'registry', exports: [Routes] }, (ctx) =>
    ctx.provide(Routes),
  )
  const Endpoint = defineComponent({ name: 'endpoint', requires: [Routes, Broker] }, (ctx) => {
    ctx.use(Routes).compare((_input, scope) => scope.use(Broker).compare())
  })
  const runtime = createLifecycleRuntime({
    roots: [Registry, { realm: central, component: SharedModel }],
    traceLifecycle: true,
  })
  const handles = [
    runtime.install(Registry, undefined),
    runtime.install(SharedModel, undefined, { realm: central }),
  ]
  try {
    assert.deepEqual(await runtime.bind(EqualMask, { realm: central }).status(), {
      kind: 'value',
      value: [],
    })
    const roots = [TenantBroker, Registry, Endpoint]
    runtime.admit({ realm: tenant, roots })
    handles.push(...roots.map((component) => runtime.install(component, undefined, { realm: tenant })))
    assert.deepEqual(await runtime.bind(Routes).compare(null), { kind: 'absent' })
    assert.deepEqual(await runtime.bind(Routes, { realm: tenant }).compare(null), {
      kind: 'value',
      value: ['private', 'shared'],
    })
  } finally {
    await Promise.all(handles.reverse().map((handle) => runtime.dispose(handle)))
  }

  const trace = runtime.takeLifecycleTrace()
  const calls = trace.filter(
    (event) => event.kind === 'invocation' && event.action.kind === 'call-start',
  )
  const shared = calls.find(({ action }) => action.authority)
  const own = shared && calls.find(({ call, action }) => call === shared.call && !action.authority)
  assert.ok(own && shared)
  assert.notEqual(own.action.provider[0], shared.action.provider[0])
  assert.notEqual(own.action.provider[1], shared.action.provider[1])
  assert.ok(
    trace.some(
      (event) =>
        event.kind === 'provider-call' &&
        event.call === shared.call &&
        event.pins.includes(own.action.provider[1]) &&
        event.pins.includes(shared.action.provider[1]),
    ),
  )
  const clone = trace.find((event) => event.kind === 'projection-observe' && event.authority)
  const inherited = trace.find(
    (event) =>
      event.kind === 'realm' && event.imports.length === 1 && event.imports[0].allow === undefined,
  )
  assert.ok(clone && inherited && clone.authority.projection !== shared.action.authority.projection)
  assert.ok(trace.indexOf(clone) < trace.indexOf(inherited))
  const index = trace.indexOf(shared)
  const probes = [
    {
      index: trace.indexOf(inherited),
      event: {
        ...inherited,
        imports: [{ ...inherited.imports[0], allow: [clone.authority.projection] }],
      },
      reason: 'widen a Realm import with a genuine equal-mask projection on the correct source lane',
    },
    {
      index,
      event: { ...shared, action: { ...shared.action, provider: own.action.provider } },
      reason: 'use an imported projection on the pinned private lane of the same protocol',
    },
    {
      index,
      event: { ...shared, action: { ...shared.action, authority: undefined } },
      reason: 'drop the required import projection while using the valid shared generation',
    },
  ]
  return { trace, probes, note: 'provider self and imported view for the same protocol' }
}
