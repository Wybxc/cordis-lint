import assert from 'node:assert/strict'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import {
  callback,
  callbackNamespace,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  local,
  multicast,
  operation,
  priorityRegister,
  select,
} from '../lib/index.js'

const value = (value) => ({ kind: 'value', value })

test('two projected authorities share one provider selection and authorize only their named members', async () => {
  const Database = defineService('database', {
    read: operation(),
    write: operation(),
    audit: multicast(),
    reload: multicast(),
  })
  const readPermissions = { invoke: ['read'], activate: ['audit'] }
  const Read = select(Database, readPermissions)
  const Write = select(Database, { invoke: ['write'], activate: ['reload'] })
  const UnlistedRead = select(Database, { invoke: ['read'], activate: ['audit'] })
  readPermissions.invoke.push('write')
  readPermissions.activate.push('reload')
  const HTTP = defineService('http', { request: callback() })
  const HTTPClient = select(HTTP, { invoke: ['request'] })
  let audits = 0
  const Provider = defineComponent({ name: 'provider', exports: [Database] }, (ctx) => {
    const generation = Object.freeze({})
    ctx.provide(Database, { read: () => generation, write: () => generation })
  })
  const Consumer = defineComponent(
    { name: 'consumer', requires: [Read], optional: [Write], exports: [HTTP] },
    (ctx) => {
      const read = ctx.use(Read)
      assert.deepEqual(Object.keys(read), ['audit'])
      assert.deepEqual(Object.keys(ctx.optional(Write)), ['reload'])
      read.audit(() => {
        audits++
      })
      ctx.provide(HTTP)
      ctx.use(HTTP).request(async (_input, scope) => {
        const read = scope.use(Read)
        const write = scope.use(Write)
        assert.deepEqual(Object.keys(read), ['read'])
        assert.deepEqual(Object.keys(write), ['write'])
        assert.throws(() => scope.use(Database), /outside this invocation/)
        assert.throws(() => scope.use(UnlistedRead), /outside this invocation/)
        assert.throws(() => scope.use({}), /outside this invocation/)
        return scope.withScope((child) => {
          assert.throws(() => child.use(Database), /outside this invocation/)
          return read.read() === child.use(Write).write()
        })
      })
    },
  )
  const Denied = defineComponent({ name: 'denied', requires: [Read] }, (ctx) => {
    ctx.use(Database)
  })
  const runtime = createLifecycleRuntime({ roots: [Provider, Consumer, Denied], traceLifecycle: true })
  const consumer = runtime.install(Consumer)
  assert.equal(runtime.inspect().instances[0].phase, 'waiting')
  const provider = runtime.install(Provider)
  const denied = runtime.install(Denied)
  const binding = runtime.bind(HTTPClient)
  assert.deepEqual(Object.keys(runtime.bind(Read)), [])
  assert.deepEqual(await binding.request(null), value(true))
  assert.deepEqual(await runtime.bind(select(Database, { invoke: ['audit'] })).audit(null), {
    kind: 'delivered',
    fulfilled: 1,
    rejected: [],
  })
  assert.equal(audits, 1)
  const observed = runtime.inspect().instances
  assert.equal(observed.find(({ component }) => component === 'denied').phase, 'failed')
  assert.equal(observed.find(({ component }) => component === 'consumer').dependencies.length, 1)
  const recorded = runtime.takeLifecycleTrace()
  const consumerComponent = recorded.find(
    ({ kind, instance }) => kind === 'root' && instance === observed[0].instance,
  ).component
  const declaration = recorded.find(
    (event) => event.kind === 'declare' && event.component === consumerComponent,
  )
  assert.equal(declaration.dependencies.length, 1)
  const [service, isLocal, optional] = declaration.dependencies[0]
  assert.deepEqual([isLocal, optional], [false, false])
  const operational = recorded.filter(
    ({ kind, action }) => kind === 'invocation' && action.kind === 'call-start',
  )
  assert.deepEqual(
    operational.map(({ action }) => action.provider),
    [
      [service, observed.find(({ component }) => component === 'provider').generation],
      [service, observed.find(({ component }) => component === 'provider').generation],
    ],
  )
  await Promise.all([runtime.dispose(denied), runtime.dispose(consumer), runtime.dispose(provider)])
})

test('applied projection receipts identify the activation owner, call ticket and physical provider', async () => {
  const Service = defineService('service', {
    lookup: callback(),
    total: priorityRegister(),
  })
  const Contribution = select(Service, { activate: ['lookup', 'total'] })
  const Client = select(Service, { invoke: ['lookup', 'total'] })
  const API = defineService('api', { run: callback() })
  const Provider = defineComponent({ name: 'provider', exports: [Service] }, (ctx) =>
    ctx.provide(Service),
  )
  const Contributor = defineComponent({ name: 'contributor', requires: [Contribution] }, (ctx) => {
    const write = ctx.use(Contribution)
    write.lookup((name) => `found ${name}`)
    write.total({ value: 42 })
  })
  const Consumer = defineComponent({ name: 'consumer', requires: [Client], exports: [API] }, (ctx) => {
    ctx.provide(API)
    ctx.use(API).run(async (name, scope) => {
      const read = scope.use(Client)
      // These deliberately invalid JS calls must not start work against the underlying service.
      assert.throws(() => scope.dispatch(Service, '', null), /outside this invocation/)
      assert.throws(
        () => scope.emit(Client, '', null),
        /Expected an event service|Expected a service identity/,
      )
      return [await read.lookup(name), await read.total()]
    })
  })
  const runtime = createLifecycleRuntime({
    roots: [Provider, Contributor, Consumer],
    traceLifecycle: true,
  })
  const host = runtime.bind(Client)
  assert.deepEqual(await host.total(), { kind: 'absent' })
  const provider = runtime.install(Provider)
  const contributor = runtime.install(Contributor)
  const consumer = runtime.install(Consumer)
  assert.deepEqual(await runtime.bind(API).run('needle'), value([value('found needle'), value(42)]))
  assert.deepEqual(await host.lookup('host'), value('found host'))
  assert.deepEqual(await host.total(), value(42))

  const state = runtime.inspect().instances
  const generation = (name) => state.find(({ component }) => component === name).generation
  const trace = runtime.takeLifecycleTrace()
  const activate = trace.find((event) => event.kind === 'projection' && event.activate.length)
  const invoke = trace.find((event) => event.kind === 'projection' && event.invoke.length)
  assert.equal(activate.service, invoke.service)
  assert.notEqual(activate.projection, invoke.projection)
  assert.deepEqual(activate.activate, invoke.invoke)
  const member = (projection, index) => ({
    projection: projection.projection,
    member: projection.activate[index] ?? projection.invoke[index],
  })
  const owned = trace.filter((event) => event.kind === 'own' && event.authority)
  assert.deepEqual(
    owned.map(({ generation, resource, authority, binding }) => ({
      generation,
      resource,
      authority,
      binding,
    })),
    [
      {
        generation: generation('contributor'),
        resource: 'registry',
        authority: member(activate, 0),
        binding: [activate.service, generation('provider')],
      },
      {
        generation: generation('contributor'),
        resource: 'data',
        authority: member(activate, 1),
        binding: [activate.service, generation('provider')],
      },
    ],
  )
  const work = trace.filter(
    (event) => event.kind === 'invocation' && event.action.kind === 'call-start',
  )
  assert.equal(work.length, 2)
  assert.deepEqual(
    work.map(({ action }) => action.authority),
    [member(invoke, 0), member(invoke, 1)],
  )
  assert.deepEqual(
    work.map(({ action }) => action.provider),
    [
      [invoke.service, generation('provider')],
      [invoke.service, generation('provider')],
    ],
  )
  const owner = trace.find((event) => event.kind === 'call' && event.call === work[0].call)
  assert.equal(owner.owner, generation('consumer'))
  const routed = trace.filter((event) => event.kind === 'route' && event.authority)
  assert.deepEqual(
    routed.map(({ authority, caller, work }) => ({ authority, caller, work })),
    [
      { authority: member(invoke, 0), caller: work[0].call, work: work[0].action.ticket },
      { authority: member(invoke, 0), caller: null, work: null },
    ],
  )
  const observed = trace.filter((event) => event.kind === 'projection-observe')
  assert.deepEqual(
    observed.map(({ authority, result, generation }) => ({ authority, result, generation })),
    [
      { authority: member(invoke, 1), result: 'absent', generation: undefined },
      { authority: member(invoke, 1), result: 'value', generation: generation('provider') },
    ],
  )
  await Promise.all([
    runtime.dispose(consumer),
    runtime.dispose(contributor),
    runtime.dispose(provider),
  ])
})

test('an optional private projection can use the nearest physical provider', async () => {
  const Cache = defineService('cache', { load: operation() })
  const Reader = select(Cache, { invoke: ['load'] })
  const API = defineService('API', { get: callback() })
  const Child = defineComponent({ name: 'child', optional: [local(Reader)], exports: [API] }, (ctx) => {
    assert.equal(ctx.has(Reader), true)
    ctx.provide(API)
    ctx.use(API).get((_request, scope) => scope.use(Reader).load())
  })
  const Parent = defineComponent({ name: 'parent', provides: [Cache], children: [Child] }, (ctx) => {
    ctx.provide(Cache, { load: () => 'private' })
    ctx.spawn(Child, undefined)
  })
  assert.throws(
    () => defineComponent({ name: 'ambiguous', requires: [Cache, local(Reader)] }, () => {}),
    /Ambiguous local and global/,
  )
  const runtime = createLifecycleRuntime({ roots: [Parent] })
  const parent = runtime.install(Parent)
  assert.deepEqual(await runtime.bind(API).get(null), value('private'))
  await runtime.dispose(parent)
})

test('named callback permissions follow explicit shared namespaces and preserve independent registries', async () => {
  const namespace = callbackNamespace('shared')
  const HTTP = defineService('http', {
    request: callback({ namespace }),
    internal: callback({ namespace }),
    independent: callback(),
  })
  const Install = select(HTTP, { activate: ['internal', 'independent'] })
  const Public = select(HTTP, { invoke: ['request'] })
  const Router = defineComponent({ name: 'router', exports: [HTTP] }, (ctx) => ctx.provide(HTTP))
  const Plugin = defineComponent({ name: 'plugin', requires: [Install] }, (ctx) => {
    const register = ctx.use(Install)
    register.internal(() => 'shared')
    register.independent(() => 'private')
  })
  const runtime = createLifecycleRuntime({ roots: [Router, Plugin] })
  const router = runtime.install(Router)
  const plugin = runtime.install(Plugin)
  const publicAPI = runtime.bind(Public)
  assert.deepEqual(Object.keys(publicAPI), ['request'])
  assert.deepEqual(await publicAPI.request(null), value('shared'))
  assert.deepEqual(await runtime.bind(HTTP).independent(null), value('private'))
  await runtime.dispose(plugin)
  assert.deepEqual(await publicAPI.request(null), { kind: 'absent' })
  await runtime.dispose(router)
})

test('projection runtime rejects invented members, phase errors, forged tokens and provider roles', () => {
  const Service = defineService('service', { read: operation(), claimed: callback() })
  const Read = select(Service, { invoke: ['read'] })
  assert.throws(() => select(Service, { activate: ['read'] }), /declared activate member/)
  assert.throws(() => select(Service, { invoke: ['unknown'] }), /declared invoke member/)
  assert.throws(() => select(Service, { invoke: ['read', 'read'] }), /Duplicate invoke member/)
  assert.throws(
    () =>
      select(Service, {
        get invoke() {
          assert.fail('executed getter')
        },
      }),
    /own lists/,
  )
  assert.throws(() => select(Read, {}), /service protocol/)
  for (const declaration of [
    { exports: [Read] },
    { provides: [Read] },
    { resources: [Read] },
    { requires: [{}] },
  ]) {
    assert.throws(
      () => defineComponent({ name: 'unexpected', ...declaration }, () => {}),
      /service identity/,
    )
  }
})

test('projection types enforce exact nominal aliases and phase surfaces', () => {
  const program = ts.createProgram([fileURLToPath(new URL('./projection.types.ts', import.meta.url))], {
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
