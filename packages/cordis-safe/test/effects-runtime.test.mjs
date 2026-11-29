import assert from 'node:assert/strict'
import { AsyncResource } from 'node:async_hooks'
import { test } from 'node:test'
import {
  callback,
  callbackNamespace,
  catalogedCallback,
  createLifecycleRuntime,
  defineCallbackService,
  defineComponent,
  defineEventService,
  defineOperationalService,
  defineIdentityKey,
  defineProtocol,
  defineService,
  defineRegistryService,
  extendProtocol,
  inCallbackNamespace,
  multicast,
  multiset,
  operation,
  priorityRegister,
  withIdentity,
} from '../lib/index.js'

const Router = defineRegistryService('router')
const router = defineComponent({ name: 'router', exports: [Router] }, (ctx) => ctx.provide(Router))

function dispatch(runtime, key) {
  return runtime.dispatch(Router, key, undefined)
}

test('sticky activation failure rolls back effects and leaves closed capabilities unusable', async () => {
  let escaped
  const plugin = defineComponent({ name: 'plugin', requires: [Router], maxEffects: 1 }, (ctx) => {
    escaped = ctx.use(Router)
    escaped.register('/first', () => 1)
    assert.throws(() => escaped.register('/second', () => 2), /exceeded/)
  })
  const runtime = createLifecycleRuntime({ roots: [router, plugin] })
  runtime.install(router, undefined)
  const handle = runtime.install(plugin, undefined)
  await runtime.settle()
  const failure = runtime.inspect().instances.find(({ component }) => component === 'plugin')
  assert.equal(failure.phase, 'failed')
  assert.match(failure.failure.message, /exceeded/)
  assert.deepEqual(await dispatch(runtime, '/first'), { kind: 'absent' })
  assert.throws(() => escaped.register('/closed', () => 3), /scope is closed/)
  await runtime.dispose(handle)
})

test('orchestrator identities survive supersession and remain reserved during retirement', async () => {
  const lease = Promise.withResolvers()
  const close = Promise.withResolvers()
  const user = defineComponent({ name: 'user', requires: [Router] }, (ctx) => {
    ctx.use(Router).register('/run', () => {
      lease.resolve()
      return close.promise
    })
  })
  const runtime = createLifecycleRuntime({ roots: [router, user] })
  runtime.install(router, undefined)
  const first = runtime.install(user, undefined, { instance: 41 })
  const scope = () => runtime.inspect().instances.find(({ component }) => component === 'user')?.scope
  assert.deepEqual(scope(), [['root', 41]])
  await runtime.restart(first)
  assert.deepEqual(scope(), [['root', 41]])
  const response = dispatch(runtime, '/run')
  await lease.promise
  const disposed = runtime.dispose(first)
  assert.throws(() => runtime.install(user, undefined, { instance: 41 }), /already live/)
  assert.deepEqual(await dispatch(runtime, '/run'), { kind: 'absent' })
  close.resolve('completed')
  assert.deepEqual(await response, { kind: 'value', value: 'completed' })
  await disposed
  runtime.install(user, undefined, { instance: 41 })
  assert.deepEqual(scope(), [['root', 41]])
})

test('direct graph requires exact service identities and declared child inheritance', () => {
  const unrelatedRouter = defineRegistryService('router')
  const child = defineComponent({ name: 'child', requires: [Router] }, () => {})
  const parent = defineComponent(
    { name: 'parent', requires: [unrelatedRouter], children: [child] },
    (ctx) => ctx.spawn(child, undefined),
  )
  assert.throws(() => createLifecycleRuntime({ roots: [router, parent] }), /parent/)
  assert.throws(() => defineComponent({ name: 'invalid' }, async () => {}), /synchronous/)
})

test('invocation can own a declared temporary service without exposing the raw resource', async () => {
  const Scratch = defineOperationalService('scratch', ['read'])
  const order = []
  let escaped
  const plugin = defineComponent(
    { name: 'temporary resource', requires: [Router], resources: [Scratch] },
    (ctx) =>
      ctx.use(Router).register('/scratch', async (_, scope) => {
        const handle = await scope.acquire(Scratch, {
          async acquire() {
            order.push('acquire')
            return { read: () => ({ value: 42 }), secret: 'host only' }
          },
          release(resource) {
            order.push(resource.secret)
          },
        })
        escaped = handle
        assert.deepEqual(Object.keys(handle), ['read'])
        return handle.read()
      }),
  )
  const runtime = createLifecycleRuntime({ roots: [router, plugin] })
  runtime.install(router, undefined)
  runtime.install(plugin, undefined)
  assert.deepEqual(await dispatch(runtime, '/scratch'), { kind: 'value', value: { value: 42 } })
  assert.deepEqual(order, ['acquire', 'host only'])
  assert.throws(() => escaped.read(), /scope is closed/)
})

test('an enclosing call holds its generation until detached nested dispatch drains', async () => {
  const Events = defineRegistryService('events')
  const events = defineComponent({ name: 'events', exports: [Events] }, (ctx) => ctx.provide(Events))
  const entered = Promise.withResolvers()
  const complete = Promise.withResolvers()
  const worker = defineComponent({ name: 'worker', requires: [Events] }, (ctx) => {
    ctx.use(Events).register('update', () => {
      entered.resolve()
      return complete.promise
    })
  })
  const publisher = defineComponent({ name: 'publisher', requires: [Router, Events] }, (ctx) => {
    ctx.use(Router).register('/update', (_, scope) => {
      void scope.dispatch(Events, 'update', undefined)
      return 'ok'
    })
  })
  const runtime = createLifecycleRuntime({ roots: [router, events, worker, publisher] })
  runtime.install(router, undefined)
  const eventGeneration = runtime.install(events, undefined)
  runtime.install(worker, undefined)
  const owner = runtime.install(publisher, undefined)
  const response = dispatch(runtime, '/update')
  await entered.promise
  const draining = runtime.dispose(eventGeneration)
  const retiring = runtime.dispose(owner)
  assert.deepEqual(await dispatch(runtime, '/update'), { kind: 'absent' })
  assert.deepEqual(
    runtime
      .inspect()
      .instances.filter(({ phase }) => phase === 'draining')
      .map(({ component }) => component),
    ['events', 'worker', 'publisher'],
  )
  complete.resolve()
  assert.deepEqual(await response, { kind: 'value', value: 'ok' })
  await Promise.all([draining, retiring])
  assert.deepEqual(
    runtime.inspect().instances.map(({ component, phase }) => [component, phase]),
    [
      ['router', 'active'],
      ['worker', 'waiting'],
    ],
  )
})

test('the final call acknowledgment unblocks retirement after the other pins drain', async () => {
  const Route = defineService('ack route', { run: callback() })
  const entered = [Promise.withResolvers(), Promise.withResolvers()]
  const resume = [Promise.withResolvers(), Promise.withResolvers()]
  let releases = 0
  const Owner = defineComponent({ name: 'owner', exports: [Route] }, (ctx) => {
    ctx.acquire({
      acquire() {},
      release() {
        releases++
      },
    })
    ctx.provide(Route)
    ctx.use(Route).run(async (index) => {
      if (index === null) return 'steady'
      entered[index].resolve()
      await resume[index].promise
      return index
    })
  })
  const runtime = createLifecycleRuntime({ roots: [Owner], traceLifecycle: true })
  const handle = runtime.install(Owner, undefined)
  const { run } = runtime.bind(Route)
  assert.deepEqual(await run(null), { kind: 'value', value: 'steady' })
  const steady = runtime.takeLifecycleTrace()
  const steadyCall = steady.find(({ kind }) => kind === 'call')
  assert.ok(steady.some(({ kind, call }) => kind === 'ack' && call === steadyCall.call))
  assert.equal(runtime.inspect().instances[0].callsAndDependents, 0)
  const first = run(0)
  const second = run(1)
  await Promise.all(entered.map(({ promise }) => promise))
  const retirement = runtime.dispose(handle)
  assert.equal(runtime.inspect().instances[0].callsAndDependents, 2)
  resume[0].resolve()
  assert.deepEqual(await first, { kind: 'value', value: 0 })
  assert.equal(runtime.inspect().instances[0].phase, 'draining')
  assert.equal(runtime.inspect().instances[0].callsAndDependents, 1)
  assert.equal(releases, 0)
  const partiallyDrained = runtime.takeLifecycleTrace()
  assert.equal(
    partiallyDrained.some(({ kind }) => kind === 'clean'),
    false,
  )
  resume[1].resolve()
  assert.deepEqual(await second, { kind: 'value', value: 1 })
  await retirement
  assert.equal(releases, 1)
  assert.deepEqual(runtime.inspect().instances, [])
  const trace = [...partiallyDrained, ...runtime.takeLifecycleTrace()]
  const calls = trace.filter(({ kind }) => kind === 'call')
  const acks = trace.filter(({ kind }) => kind === 'ack')
  assert.deepEqual(
    acks.map(({ call }) => call),
    calls.map(({ call }) => call),
  )
  assert.ok(trace.indexOf(acks[1]) < trace.findIndex(({ kind }) => kind === 'clean'))
})

test('closing a subtree hides all descendant exports before abort listeners can reenter', async () => {
  const SiblingService = defineOperationalService('sibling', ['ping'])
  const sibling = defineComponent({ name: 'provider child', exports: [SiblingService] }, (ctx) => {
    ctx.provide(SiblingService, { ping: () => 1 })
  })
  let activated = false
  const consumer = defineComponent({ name: 'late consumer', requires: [SiblingService] }, () => {
    activated = true
  })
  const watcher = defineComponent({ name: 'watcher child' }, (ctx) => {
    ctx.signal.addEventListener('abort', () => runtime.install(consumer, undefined), { once: true })
  })
  const parent = defineComponent({ name: 'parent', children: [watcher, sibling] }, (ctx) => {
    ctx.spawn(watcher, undefined)
    ctx.spawn(sibling, undefined)
  })
  const runtime = createLifecycleRuntime({ roots: [parent, consumer] })
  const handle = runtime.install(parent, undefined)
  await runtime.dispose(handle)
  assert.equal(activated, false)
  assert.deepEqual(
    runtime.inspect().instances.map(({ component, phase }) => [component, phase]),
    [['late consumer', 'waiting']],
  )
})

test('provider restart retires a failed direct activation view and admits the replacement', async () => {
  let fail = true
  const plugin = defineComponent({ name: 'reloadable', requires: [Router] }, (ctx) => {
    ctx.use(Router).register('/reload', () => 'fresh route')
    if (fail) throw new Error('startup failed against the old provider')
  })
  const runtime = createLifecycleRuntime({ roots: [router, plugin] })
  const provider = runtime.install(router, undefined)
  runtime.install(plugin, undefined)
  await runtime.settle()
  assert.equal(runtime.inspect().instances.at(-1).phase, 'failed')
  assert.deepEqual(await dispatch(runtime, '/reload'), { kind: 'absent' })

  fail = false
  await runtime.restart(provider)
  assert.equal(runtime.inspect().instances.at(-1).phase, 'active')
  assert.deepEqual(await dispatch(runtime, '/reload'), { kind: 'value', value: 'fresh route' })
})

test('named callback methods share priorities only in an explicit namespace', async () => {
  const namespace = callbackNamespace('http get')
  const Http = defineCallbackService()('http', {
    get: inCallbackNamespace(namespace, (path) => path),
    prefer: inCallbackNamespace(namespace, (path, priority) => ({ key: path, priority })),
  })
  const host = defineComponent({ name: 'http', exports: [Http] }, (ctx) => ctx.provide(Http))
  const route = defineComponent({ name: 'route', requires: [Http] }, (ctx, priority) => {
    const router = ctx.use(Http)
    if (priority === 0) router.get('/help', async (request) => 'default:' + request)
    else router.prefer('/help', priority, () => 'preferred')
  })
  const runtime = createLifecycleRuntime({ roots: [host, route] })
  runtime.install(host, undefined)
  runtime.install(route, 0)
  const selected = runtime.install(route, 5)
  const dispatch = () => runtime.dispatchCallback(Http, 'get', ['/help'], 'manual')
  assert.deepEqual(await dispatch(), { kind: 'value', value: 'preferred' })
  assert.deepEqual(await runtime.dispatch(Http, [namespace, '/help'], 'manual'), { kind: 'absent' })
  await runtime.dispose(selected)
  assert.deepEqual(await dispatch(), { kind: 'value', value: 'default:manual' })
  await assert.rejects(
    runtime.dispatchCallback(Http, 'unknown', [], undefined),
    /Unknown callback method/,
  )
})

test('a refused named registration rolls back its earlier entries before publication', async () => {
  let projected = 0
  const Http = defineCallbackService()('http', {
    get(path) {
      projected++
      return 'GET ' + path
    },
  })
  const host = defineComponent({ name: 'http', exports: [Http] }, (ctx) => ctx.provide(Http))
  const route = defineComponent({ name: 'limited', requires: [Http], maxEffects: 1 }, (ctx) => {
    const { get } = ctx.use(Http)
    get('/one', () => 1)
    assert.throws(() => get('/two', () => 2), /exceeded/)
  })
  const runtime = createLifecycleRuntime({ roots: [host, route] })
  runtime.install(host, undefined)
  runtime.install(route, undefined)
  await runtime.settle()
  assert.equal(projected, 1)
  assert.equal(runtime.inspect().instances.at(-1).phase, 'failed')
  assert.deepEqual(await runtime.dispatchCallback(Http, 'get', ['/one'], undefined), { kind: 'absent' })
})

test('event subscriptions preserve duplicate callbacks and withdraw by activation owner', async () => {
  const Events = defineEventService('events')
  const source = defineComponent({ name: 'source', exports: [Events] }, (ctx) => ctx.provide(Events))
  const seen = []
  const listener = (value) => {
    seen.push(value)
  }
  const subscriber = defineComponent({ name: 'subscriber', requires: [Events] }, (ctx, count) => {
    const events = ctx.use(Events)
    for (let index = 0; index < count; index++) events.on('update', listener)
  })
  const refused = defineComponent(
    { name: 'refused subscriber', requires: [Events], maxEffects: 1 },
    (ctx) => {
      const events = ctx.use(Events)
      events.on('update', listener)
      events.on('update', listener)
    },
  )
  const runtime = createLifecycleRuntime({ roots: [source, subscriber, refused] })
  runtime.install(source, undefined)
  const first = runtime.install(subscriber, 2)
  const second = runtime.install(subscriber, 1)
  runtime.install(refused, undefined)
  await runtime.settle()
  assert.equal(
    runtime.inspect().instances.find(({ component }) => component === 'refused subscriber').phase,
    'failed',
  )
  const emit = (value) => runtime.emit(Events, 'update', value)
  assert.deepEqual(await emit(1), { kind: 'delivered', fulfilled: 3, rejected: [] })
  await runtime.dispose(first)
  assert.deepEqual(await emit(2), { kind: 'delivered', fulfilled: 1, rejected: [] })
  await runtime.dispose(second)
  assert.deepEqual(await emit(3), { kind: 'absent' })
  assert.deepEqual(seen, [1, 1, 1, 2])
})

test('detached emission drains inside its caller and cannot be restarted through a closed scope', async () => {
  const Events = defineEventService('events')
  const source = defineComponent({ name: 'source', exports: [Events] }, (ctx) => ctx.provide(Events))
  const entered = Promise.withResolvers()
  const complete = Promise.withResolvers()
  const subscriber = defineComponent({ name: 'subscriber', requires: [Events] }, (ctx) => {
    ctx.use(Events).on('update', () => {
      entered.resolve()
      return complete.promise
    })
  })
  let emitAgain
  const publisher = defineComponent({ name: 'publisher', requires: [Router, Events] }, (ctx) => {
    ctx.use(Router).register('/emit', (_, scope) => {
      emitAgain = () => scope.emit(Events, 'update', undefined)
      void emitAgain()
      return 'queued'
    })
  })
  const runtime = createLifecycleRuntime({ roots: [source, router, subscriber, publisher] })
  runtime.install(router, undefined)
  const provider = runtime.install(source, undefined)
  runtime.install(subscriber, undefined)
  runtime.install(publisher, undefined)
  const response = dispatch(runtime, '/emit')
  await entered.promise
  const retirement = runtime.dispose(provider)
  assert.deepEqual(await runtime.emit(Events, 'update', undefined), { kind: 'absent' })
  assert.deepEqual(await dispatch(runtime, '/emit'), { kind: 'absent' })
  assert.equal(
    runtime.inspect().instances.find(({ component }) => component === 'source').phase,
    'draining',
  )
  complete.resolve()
  assert.deepEqual(await response, { kind: 'value', value: 'queued' })
  await retirement
  assert.throws(emitAgain, /scope is closed/)
})

test('cataloged callbacks bind their observer to the exact writer and validate before registering', async () => {
  const pair = catalogedCallback()
  const foreign = catalogedCallback()
  assert.throws(
    () => defineService('mismatched catalog', { run: pair.callback, list: foreign.entries }),
    /associated registration member/,
  )
  assert.throws(
    () => defineService('repeated writer', { run: pair.callback, alias: pair.callback }),
    /more than one writer/,
  )

  const Tool = defineService('cataloged tools', { run: pair.callback, list: pair.entries })
  const provider = defineComponent({ name: 'tool provider', exports: [Tool] }, (ctx) =>
    ctx.provide(Tool),
  )
  const description = { label: 'registered' }
  const good = defineComponent({ name: 'good', requires: [Tool] }, (ctx) => {
    ctx.use(Tool).run('good', { value: description, handle: () => 'ok' })
  })
  let reads = 0
  const invalid = defineComponent({ name: 'invalid', requires: [Tool] }, (ctx) => {
    ctx.use(Tool).run('invalid', {
      value: {
        get label() {
          reads++
          return 'invalid'
        },
      },
      handle: () => 'unexpected',
    })
  })
  const runtime = createLifecycleRuntime({ roots: [provider, good, invalid] })
  runtime.install(provider, undefined)
  runtime.install(good, undefined)
  runtime.install(invalid, undefined)
  await runtime.settle()
  description.label = 'changed externally'

  const tools = runtime.bind(Tool)
  assert.equal(reads, 0)
  assert.deepEqual(await tools.run('invalid', null), { kind: 'absent' })
  assert.deepEqual(await tools.run('good', null), { kind: 'value', value: 'ok' })
  assert.deepEqual(await tools.list(), {
    kind: 'value',
    value: [{ value: Object.assign(Object.create(null), { label: 'registered' }), count: 1 }],
  })
})

test('a mixed protocol shares a generation while each operation retains its phase and ownership', async () => {
  const Workspace = withIdentity(
    Symbol('workspace'),
    defineProtocol('workspace', {
      save: operation(),
      changed: multicast(),
      render: callback(),
      preview: callback(),
    }),
  )
  const HostRoutes = defineProtocol('host routes', { run: callback() })
  let saves = []
  const received = []
  const provider = defineComponent(
    { name: 'workspace provider', exports: [Workspace] },
    (ctx, generation) => {
      ctx.provide(Workspace, { save: (document) => saves.push([generation, document]) })
    },
  )
  const routes = defineComponent({ name: 'routes provider', exports: [HostRoutes] }, (ctx) =>
    ctx.provide(HostRoutes),
  )
  let capturedActivation
  let capturedInvocation
  const entered = Promise.withResolvers()
  const release = Promise.withResolvers()
  const worker = defineComponent(
    { name: 'workspace worker', requires: [Workspace, HostRoutes] },
    (ctx) => {
      const activation = ctx.use(Workspace)
      capturedActivation = activation
      assert.equal(activation.save, undefined)
      activation.render(['a:b', 'c'], (doc) => 'render:' + doc)
      activation.render(['a', 'b:c'], (doc) => 'distinct:' + doc)
      activation.preview(['a:b', 'c'], (doc) => 'preview:' + doc)
      activation.changed((note) => {
        received.push(note)
      })
      ctx.use(HostRoutes).run('write', async (doc, scope) => {
        const workspace = scope.use(Workspace)
        capturedInvocation = workspace
        entered.resolve()
        await release.promise
        await assert.rejects(unauthorizedHost().render(['a:b', 'c'], doc), /invocation scope/)
        workspace.save(doc)
        await workspace.changed(doc)
        return doc
      })
    },
  )
  const runtime = createLifecycleRuntime({ roots: [provider, routes, worker] })
  const first = runtime.install(provider, 1)
  runtime.install(routes, undefined)
  const workerHandle = runtime.install(worker, undefined)
  const host = runtime.bind(Workspace)
  const entry = runtime.bind(HostRoutes)
  const unauthorizedHost = () => host
  assert.equal(host.save, undefined)
  assert.deepEqual(await host.render(['a:b', 'c'], 'note'), { kind: 'value', value: 'render:note' })
  assert.deepEqual(await host.render(['a', 'b:c'], 'note'), { kind: 'value', value: 'distinct:note' })
  assert.deepEqual(await host.preview(['a:b', 'c'], 'note'), { kind: 'value', value: 'preview:note' })
  assert.deepEqual(await host.preview(['a', 'b:c'], 'note'), { kind: 'absent' })
  assert.throws(() => capturedActivation.changed(() => {}), /activation scope is closed/)
  const request = entry.run('write', 'in flight')
  await entered.promise
  const shutdown = runtime.dispose(first)
  assert.deepEqual(await host.render(['a:b', 'c'], 'note'), { kind: 'absent' })
  assert.equal(runtime.inspect().instances[0].phase, 'draining')
  release.resolve()
  assert.deepEqual(await request, { kind: 'value', value: 'in flight' })
  assert.deepEqual(saves, [[1, 'in flight']])
  assert.deepEqual(received, [])
  await shutdown
  assert.throws(() => capturedInvocation.save('too late'), /scope is closed/)
  const next = runtime.install(provider, 2)
  assert.deepEqual(await host.changed('replacement'), { kind: 'delivered', fulfilled: 1, rejected: [] })
  assert.deepEqual(received, ['replacement'])
  await runtime.dispose(workerHandle)
  assert.deepEqual(await host.render(['a:b', 'c'], 'note'), { kind: 'absent' })
  await runtime.dispose(next)
})

test('a bound protocol cannot turn managed work into host dispatch on another runtime', async () => {
  const Routes = defineProtocol('routes', { read: callback() })
  let calls = 0
  const Provider = defineComponent({ name: 'provider', exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
    ctx.use(Routes).read(() => ++calls)
  })
  const hostRuntime = createLifecycleRuntime({ roots: [Provider] })
  assert.equal(Reflect.defineProperty(hostRuntime, 'bind', { value: () => ({}) }), false)
  assert.equal(
    Reflect.defineProperty(Object.getPrototypeOf(hostRuntime), 'bind', { value: () => ({}) }),
    false,
  )
  const provider = hostRuntime.install(Provider, undefined)
  const host = hostRuntime.bind(Routes)
  const hostContext = new AsyncResource('protocol-host')
  let activationCalls

  const Entry = defineProtocol('entry', { test: callback(), inspect: operation() })
  const inspect = () => hostContext.runInAsyncScope(host.read, undefined, null)
  const Component = defineComponent({ name: 'component', exports: [Entry] }, (ctx) => {
    const sync = hostContext.runInAsyncScope(host.read, undefined, null)
    const queued = Promise.resolve().then(() => host.read(null))
    activationCalls = Promise.all([
      assert.rejects(sync, /activation scope/),
      assert.rejects(queued, /activation scope/),
    ])
    assert.throws(() => hostRuntime.restart(provider), /activation scope/)
    ctx.provide(Entry, { inspect })
    ctx.use(Entry).test(async (_, scope) => {
      await assert.rejects(inspect(), /invocation scope/)
      await assert.rejects(host.read(null), /invocation scope/)
      await assert.rejects(scope.use(Entry).inspect(), /invocation scope/)
      return 'finished'
    })
  })

  const managedRuntime = createLifecycleRuntime({ roots: [Component] })
  const component = managedRuntime.install(Component, undefined)
  try {
    await activationCalls
    assert.deepEqual(await managedRuntime.bind(Entry).test(null), {
      kind: 'value',
      value: 'finished',
    })
    assert.equal(calls, 0)
    assert.deepEqual(await host.read(null), { kind: 'value', value: 1 })
  } finally {
    hostContext.emitDestroy()
    await managedRuntime.dispose(component)
    await hostRuntime.dispose(provider)
  }
})

test('provider operations admit nested work and refuse reentry along the same call path', async () => {
  const externalContext = new AsyncResource('provider recursion')
  const Store = defineProtocol('managed store', {
    value: operation(),
    run: operation(),
    sum: operation(),
  })
  const Entry = defineProtocol('entry', { run: callback() })
  const Provider = defineComponent({ name: 'provider', exports: [Store, Entry] }, (ctx) => {
    ctx.provideAsync(Store, {
      async acquire() {
        return 4
      },
      operations(value) {
        return {
          value: () => value,
          run: ctx.implement(async (scope, input) => {
            if (input === 'reenter') {
              return externalContext.runInAsyncScope(scope.self(Store).run, undefined, input)
            }
            return scope.withScope((child) => child.self(Store).value() + input)
          }),
          sum: ctx.implement(async (scope, inputs) => {
            const results = await Promise.all(inputs.map(scope.self(Store).run))
            return results.reduce((left, right) => left + right, 0)
          }),
        }
      },
      release() {},
    })
    ctx.provide(Entry)
    ctx.use(Entry).run((input, scope) => scope.use(Store).sum(input))
  })
  const runtime = createLifecycleRuntime({ roots: [Provider], traceLifecycle: true })
  const root = runtime.install(Provider, undefined)
  await runtime.settle()
  const entry = runtime.bind(Entry)
  try {
    assert.deepEqual(await entry.run([1, 2]), { kind: 'value', value: 11 })
    await assert.rejects(entry.run(['reenter']), /cannot reenter itself/)
    assert.deepEqual(await entry.run([3]), { kind: 'value', value: 7 })
    const admissions = runtime.takeLifecycleTrace().filter(({ kind }) => kind === 'provider-call')
    assert.equal(admissions.length, 7)
    assert.equal(admissions[1].parent, admissions[0].call)
    assert.equal(admissions[2].parent, admissions[0].call)
  } finally {
    externalContext.emitDestroy()
    await runtime.dispose(root)
  }
})

test('local scope cancellation revokes descendants before a parent abort listener can reenter', async () => {
  const Entry = defineProtocol('scope cancellation', { run: callback() })
  const controller = new AbortController()
  const entered = Promise.withResolvers()
  const resume = Promise.withResolvers()
  const reason = new Error('request cancelled')
  let revoked
  let descendantWasAborted
  const Component = defineComponent({ name: 'scope owner', exports: [Entry] }, (ctx) => {
    ctx.provide(Entry)
    ctx.use(Entry).run(async (_, scope) => {
      let descendant
      scope.signal.addEventListener('abort', () => {
        descendantWasAborted = descendant.signal.aborted
        try {
          descendant.withScope(() => {})
        } catch (error) {
          revoked = error
        }
      })
      return scope.withScope((child) =>
        child.withScope(async (grandchild) => {
          descendant = grandchild
          entered.resolve()
          await resume.promise
        }),
      )
    })
  })
  const runtime = createLifecycleRuntime({ roots: [Component] })
  const root = runtime.install(Component, undefined)
  const result = runtime.bind(Entry, { signal: controller.signal }).run(null)
  try {
    await entered.promise
    controller.abort(reason)
    assert.equal(descendantWasAborted, true)
    assert.equal(revoked, reason)
    resume.resolve()
    await assert.rejects(result, (error) => error === reason)
  } finally {
    resume.resolve()
    await runtime.dispose(root)
  }
})

test('host cancellation dispatches scope listeners in managed invocation context', async () => {
  const Entry = defineProtocol('scope cancellation listener', { run: callback() })
  const abort = new AbortController()
  const entered = Promise.withResolvers()
  const resume = Promise.withResolvers()
  const observed = Promise.withResolvers()
  const reason = new Error('host cancelled invocation')
  const Owner = defineComponent({ name: 'scope cancellation owner', exports: [Entry] }, (ctx) => {
    ctx.provide(Entry)
    ctx.use(Entry).run(async (_, scope) => {
      scope.signal.addEventListener(
        'abort',
        async () => {
          await Promise.resolve()
          try {
            void runtime.settle()
            observed.resolve(undefined)
          } catch (cause) {
            observed.resolve(cause)
          }
        },
        { once: true },
      )
      entered.resolve()
      await resume.promise
    })
  })
  const runtime = createLifecycleRuntime({ roots: [Owner] })
  const root = runtime.install(Owner, undefined)
  const invocation = runtime.bind(Entry, { signal: abort.signal }).run(null)
  const rejected = assert.rejects(invocation, (error) => error === reason)
  try {
    await entered.promise
    abort.abort(reason)
    assert.match(
      (await observed.promise)?.message ?? '',
      /Lifecycle waiting is unavailable in business callbacks/,
    )
  } finally {
    resume.resolve()
    await rejected
    await runtime.dispose(root)
  }
})

test('a local release failure belongs to its enclosing call once, including detached scopes', async () => {
  const Entry = defineProtocol('scope cleanup', { run: callback() })
  const File = defineProtocol('temporary file', { read: operation() })
  const defect = new Error('file release failed')
  const releases = []
  const Component = defineComponent(
    { name: 'scope owner', exports: [Entry], resources: [File] },
    (ctx) => {
      ctx.provide(Entry)
      ctx.use(Entry).run(async (awaited, parent) => {
        await parent.acquire(File, {
          acquire: () => ({ read: () => '' }),
          release: () => releases.push('parent'),
        })
        const work = parent.withScope((child) =>
          child.withScope(async (nested) => {
            await nested.acquire(File, {
              acquire: () => ({ read: () => '' }),
              release: () => {
                releases.push('child')
                throw defect
              },
            })
          }),
        )
        if (awaited) await work
        return 'returned'
      })
    },
  )
  const runtime = createLifecycleRuntime({ roots: [Component] })
  const root = runtime.install(Component, undefined)
  const host = runtime.bind(Entry)
  try {
    for (const awaited of [true, false]) {
      await assert.rejects(host.run(awaited), (error) => {
        assert.ok(error instanceof AggregateError)
        assert.deepEqual(error.errors, [defect])
        return true
      })
    }
    assert.deepEqual(releases, ['child', 'parent', 'child', 'parent'])
  } finally {
    await runtime.dispose(root)
  }
})

test('registry key snapshots are structural and reject exotic or cyclic values without reading getters', async () => {
  const ServiceIdentity = Symbol()
  const Registry = withIdentity(ServiceIdentity, defineRegistryService('same diagnostic name'))
  const Other = defineRegistryService('same diagnostic name')
  assert.notEqual(Registry, Other)
  assert.throws(() => withIdentity(ServiceIdentity, Other), /already associated/)
  const Provider = defineComponent({ name: 'registry', exports: [Registry] }, (ctx) =>
    ctx.provide(Registry),
  )
  const firstIdentity = defineIdentityKey('equal diagnostic name')
  const otherIdentity = defineIdentityKey('equal diagnostic name')
  const tuple = ['part', [1n, true, null, firstIdentity]]
  const One = defineComponent({ name: 'subscriber', requires: [Registry] }, (ctx) => {
    const registry = ctx.use(Registry)
    registry.register(tuple, () => 'token')
    registry.register(-0, () => 'zero')
  })
  let getterReads = 0
  const accessor = Object.defineProperty([], '0', {
    get() {
      getterReads++
      return 'invalid'
    },
  })
  const cyclic = []
  cyclic.push(cyclic)
  const Confused = defineComponent({ name: 'unauthorized', requires: [Registry] }, (ctx) =>
    ctx.use(Other),
  )
  const runtime = createLifecycleRuntime({ roots: [Provider, One, Confused] })
  runtime.install(Provider, undefined)
  const owner = runtime.install(One, undefined)
  runtime.install(Confused, undefined)
  tuple[1][0] = 2n
  assert.deepEqual(await runtime.dispatch(Registry, ['part', [1n, true, null, firstIdentity]], null), {
    kind: 'value',
    value: 'token',
  })
  assert.deepEqual(await runtime.dispatch(Registry, tuple, null), { kind: 'absent' })
  assert.deepEqual(await runtime.dispatch(Registry, ['part', [1n, true, null, otherIdentity]], null), {
    kind: 'absent',
  })
  assert.deepEqual(await runtime.dispatch(Registry, 0, null), { kind: 'value', value: 'zero' })
  assert.equal(
    runtime.inspect().instances.find(({ component }) => component === 'unauthorized').phase,
    'failed',
  )
  for (const key of [accessor, cyclic, [undefined], [NaN], [Infinity], new Proxy(['x'], {})]) {
    await assert.rejects(runtime.dispatch(Registry, key, null), TypeError)
  }
  assert.equal(getterReads, 0)
  await runtime.dispose(owner)
  assert.deepEqual(await runtime.dispatch(Registry, ['part', [1n, true, null, firstIdentity]], null), {
    kind: 'absent',
  })
})

test('explicit protocol extensions and namespaces isolate base providers and preserve exact withdrawal', async () => {
  const namespace = callbackNamespace('file reads')
  const Base = defineProtocol('files', {
    read: callback({ namespace, key: (name) => name }),
  })
  const Extended = extendProtocol(Base, 'indexed files', {
    override: callback({ namespace, key: (name) => ({ key: name, priority: 1 }) }),
    changed: multicast(),
  })
  assert.notEqual(Extended, Base)
  assert.throws(() => extendProtocol(Base, 'duplicate', { read: operation() }), /already defined/)
  const BaseProvider = defineComponent({ name: 'files', exports: [Base] }, (ctx) => ctx.provide(Base))
  const Provider = defineComponent({ name: 'indexed files', exports: [Extended] }, (ctx) =>
    ctx.provide(Extended),
  )
  const Reader = defineComponent({ name: 'reader', requires: [Extended] }, (ctx) => {
    ctx.use(Extended).read('report', () => 'base behavior')
  })
  const Override = defineComponent({ name: 'override', requires: [Extended] }, (ctx) => {
    ctx.use(Extended).override('report', () => 'priority behavior')
  })
  const runtime = createLifecycleRuntime({ roots: [BaseProvider, Provider, Reader, Override] })
  runtime.install(BaseProvider, undefined)
  runtime.install(Provider, undefined)
  runtime.install(Reader, undefined)
  const overriding = runtime.install(Override, undefined)
  const host = runtime.bind(Extended)
  assert.deepEqual(await runtime.bind(Base).read('report', undefined), { kind: 'absent' })
  assert.deepEqual(await host.read('report', undefined), { kind: 'value', value: 'priority behavior' })
  await runtime.dispose(overriding)
  assert.deepEqual(await host.read('report', undefined), { kind: 'value', value: 'base behavior' })
})

test('scoped data reads keep the provider generation and return point-in-time snapshots', async () => {
  const Settings = defineProtocol('settings', { tags: multiset() })
  const Routes = defineProtocol('read routes', { get: callback() })
  const Provide = defineComponent({ name: 'settings', exports: [Settings] }, (ctx, tag) => {
    ctx.provide(Settings)
    ctx.use(Settings).tags('tenant', tag)
  })
  const Serve = defineComponent({ name: 'serve', exports: [Routes] }, (ctx) => ctx.provide(Routes))
  const entered = Promise.withResolvers()
  const resume = Promise.withResolvers()
  const Reader = defineComponent({ name: 'reader', requires: [Settings, Routes] }, (ctx) => {
    ctx.use(Routes).get('/read', async (_, scope) => {
      const settings = scope.use(Settings)
      const before = await settings.tags('tenant')
      entered.resolve()
      await resume.promise
      return [before, await settings.tags('tenant')]
    })
  })
  const runtime = createLifecycleRuntime({ roots: [Provide, Serve, Reader] })
  const old = runtime.install(Provide, 'old')
  const routeProvider = runtime.install(Serve, undefined)
  const reader = runtime.install(Reader, undefined)
  const request = runtime.bind(Routes).get('/read', undefined)
  await entered.promise

  const retired = runtime.dispose(old)
  const fresh = runtime.install(Provide, 'fresh')
  assert.deepEqual(await runtime.bind(Settings).tags('tenant'), {
    kind: 'value',
    value: [{ value: 'fresh', count: 1 }],
  })
  assert.equal(runtime.inspect().instances[0].phase, 'draining')
  resume.resolve()
  assert.deepEqual(await request, {
    kind: 'value',
    value: [
      { kind: 'value', value: [{ value: 'old', count: 1 }] },
      { kind: 'value', value: [] },
    ],
  })

  await retired
  await runtime.dispose(reader)
  await runtime.dispose(fresh)
  await runtime.dispose(routeProvider)
})

test('a refused data contribution rolls back earlier members of the same activation', async () => {
  const Settings = defineProtocol('settings', { limit: priorityRegister(), tags: multiset() })
  const Provide = defineComponent({ name: 'settings', exports: [Settings] }, (ctx) => {
    ctx.provide(Settings)
    ctx.use(Settings).limit('tenant', { value: 5 })
  })
  let reads = 0
  let leaked
  const Plugin = defineComponent({ name: 'plugin', requires: [Settings] }, (ctx) => {
    leaked = ctx.use(Settings)
    leaked.tags('tenant', 'uncommitted')
    leaked.limit('tenant', { value: 10, priority: 1 })
    assert.throws(
      () =>
        leaked.limit('tenant', {
          get value() {
            reads++
            return 50
          },
        }),
      /data value/,
    )
  })
  const runtime = createLifecycleRuntime({ roots: [Provide, Plugin] })
  runtime.install(Provide, undefined)
  runtime.install(Plugin, undefined)
  await runtime.settle()
  assert.equal(reads, 0)
  assert.equal(
    runtime.inspect().instances.find(({ component }) => component === 'plugin').phase,
    'failed',
  )
  const settings = runtime.bind(Settings)
  assert.deepEqual(await settings.limit('tenant'), { kind: 'value', value: 5 })
  assert.deepEqual(await settings.tags('tenant'), { kind: 'value', value: [] })
  assert.throws(() => leaked.tags('tenant', 'late'), /activation scope is closed/)
})

test('business callbacks can request their own retirement without waiting on their current call', async () => {
  const Routes = defineService('self-retiring route', { run: callback() })
  const entered = Promise.withResolvers()
  const leave = Promise.withResolvers()
  let handle
  const Owner = defineComponent({ name: 'self-retiring owner', exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
    ctx.use(Routes).run(async () => {
      await Promise.resolve()
      assert.throws(() => runtime.settle(), /Lifecycle waiting is unavailable in business callbacks/)
      assert.throws(
        () => runtime.restart(handle),
        /Lifecycle waiting is unavailable in business callbacks/,
      )
      assert.throws(() => runtime.dispose(handle), /requestDispose/)
      assert.throws(
        () => runtime.drainRetired(),
        /Lifecycle waiting is unavailable in business callbacks/,
      )
      assert.equal(runtime.inspect().instances[0].phase, 'active')
      assert.equal(runtime.requestDispose(handle), undefined)
      entered.resolve()
      await leave.promise
      return 'acknowledged'
    })
  })
  const runtime = createLifecycleRuntime({ roots: [Owner], traceLifecycle: true })
  handle = runtime.install(Owner, undefined)
  const call = runtime.bind(Routes).run(null)
  await entered.promise
  const finished = runtime.dispose(handle)
  assert.equal(runtime.inspect().instances[0].phase, 'draining')
  assert.equal(runtime.inspect().instances[0].callsAndDependents, 1)
  leave.resolve()
  assert.deepEqual(await call, { kind: 'value', value: 'acknowledged' })
  await finished
  assert.deepEqual(runtime.inspect().instances, [])
  assert.deepEqual(
    runtime
      .takeLifecycleTrace()
      .filter(({ kind }) => kind === 'request')
      .map(({ action }) => action),
    ['dispose'],
  )
})

test('a managed release cannot wait for itself while abort notifications can still orchestrate and route', async () => {
  const Routes = defineService('notification route', { read: callback() })
  const Listener = defineComponent({ name: 'listener', exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
    ctx.use(Routes).read(() => 'host result')
  })
  const Peer = defineComponent({ name: 'retirement peer' }, () => {})
  let owner
  let peer
  let notified
  let disposedPeer
  let awaitNotification
  let checkedRelease = false
  const arbitraryContext = new AsyncResource('host-owned context')
  const Owner = defineComponent({ name: 'managed release' }, (ctx) => {
    ctx.signal.addEventListener('abort', () => {
      assert.throws(() => runtime.drainRetired(), /outside managed retirement/)
      notified = host.read(null)
      disposedPeer = runtime.dispose(peer)
      awaitNotification = runtime.settle()
    })
    ctx.acquire({
      acquire() {
        return 1
      },
      async release() {
        await Promise.resolve()
        assert.throws(() => runtime.settle(), /during managed resource release/)
        assert.throws(() => runtime.restart(owner), /during managed resource release/)
        assert.throws(() => runtime.dispose(owner), /during managed resource release/)
        assert.throws(() => runtime.drainRetired(), /during managed resource release/)
        checkedRelease = true
      },
    })
    ctx.acquire({
      acquire() {},
      release() {
        arbitraryContext.runInAsyncScope(() => {
          assert.throws(() => runtime.settle(), /during managed resource release/)
        })
      },
    })
  })
  const runtime = createLifecycleRuntime({ roots: [Listener, Peer, Owner] })
  const reader = runtime.install(Listener, undefined)
  const host = runtime.bind(Routes)
  peer = runtime.install(Peer, undefined)
  owner = runtime.install(Owner, undefined)
  await runtime.dispose(owner)
  assert.ok(notified && disposedPeer && awaitNotification)
  assert.deepEqual(await notified, { kind: 'value', value: 'host result' })
  await Promise.all([disposedPeer, awaitNotification])
  assert.equal(checkedRelease, true)
  assert.deepEqual(runtime.inspect().cleanupFailures, [])
  assert.deepEqual(
    runtime.inspect().instances.map(({ component }) => component),
    ['listener'],
  )
  arbitraryContext.emitDestroy()
  await runtime.dispose(reader)
})
