import assert from 'node:assert/strict'
import { test } from 'node:test'
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineProtocol,
  operation,
  priorityRegister,
} from '../lib/index.js'

const absent = { kind: 'absent' }

test('startup prepares mixed provisions and publishes only after its ordered drivers settle', async () => {
  const Service = defineProtocol('service', {
    execute: callback(),
    query: operation(),
    limit: priorityRegister(),
  })
  const started = Promise.withResolvers()
  const acquired = Promise.withResolvers()
  const second = Promise.withResolvers()
  const finish = Promise.withResolvers()
  let escaped
  const order = []
  const Provider = defineComponent({ name: 'provider', exports: [Service], maxEffects: 4 }, (ctx) => {
    ctx.provideAsync(Service, {
      acquire() {
        order.push('first acquire')
        started.resolve()
        return acquired.promise
      },
      operations(lease) {
        order.push('operations')
        return { query: () => lease.value }
      },
      release(lease) {
        order.push(`first release ${lease.value}`)
      },
    })
    const service = ctx.use(Service)
    escaped = service.limit
    service.limit('key', { value: { enabled: true } })
    service.execute('key', (_, scope) => scope.use(Service).query())
    ctx.start({
      acquire() {
        order.push('second acquire')
        second.resolve()
        return finish.promise
      },
      release(lease) {
        order.push(`second release ${lease}`)
      },
    })
  })
  const runtime = createLifecycleRuntime({
    roots: [Provider],
    traceStartup: true,
    traceInvocations: true,
  })
  const generation = runtime.install(Provider, undefined)
  const service = runtime.bind(Service)
  const settled = runtime.settle()
  await started.promise
  assert.deepEqual(order, ['first acquire'])
  assert.equal(runtime.inspect().instances[0].phase, 'starting')
  assert.deepEqual(await service.execute('key', undefined), absent)
  assert.deepEqual(await service.limit('key'), absent)
  assert.throws(() => escaped('key', { value: {} }), /activation scope is closed/)

  acquired.resolve({ value: 7 })
  await second.promise
  assert.deepEqual(order, ['first acquire', 'operations', 'second acquire'])
  assert.deepEqual(await service.execute('key', undefined), absent)
  finish.resolve('worker')
  await settled
  assert.deepEqual(await service.execute('key', undefined), { kind: 'value', value: 7 })
  assert.equal((await service.limit('key')).value.enabled, true)
  await runtime.dispose(generation)
  assert.deepEqual(order, [
    'first acquire',
    'operations',
    'second acquire',
    'second release worker',
    'first release 7',
  ])
  assert.deepEqual(await service.execute('key', undefined), absent)
  assert.deepEqual(
    runtime
      .takeStartupTrace()
      .map((event) => ('ticket' in event ? [event.kind, event.ticket] : [event.kind])),
    [
      ['begin'],
      ['reserve', 0],
      ['reserve', 1],
      ['start', 0],
      ['acquired', 0],
      ['prepared', 0],
      ['start', 1],
      ['acquired', 1],
      ['prepared', 1],
      ['publish'],
      ['close'],
      ['claim', 1],
      ['released', 1],
      ['claim', 0],
      ['released', 0],
      ['dispose'],
    ],
  )
  assert.deepEqual(runtime.takeStartupTrace(), [])
  assert.deepEqual(
    runtime
      .takeInvocationTrace()
      .filter(({ kind }) => kind === 'publish')
      .map(({ generation }) => generation),
    [0],
  )
})

test('closing a dependency waits for late startup compensation and discards unstarted tickets', async () => {
  const Dependency = defineProtocol('dependency', { state: operation() })
  const Export = defineProtocol('consumer', { call: callback() })
  const entered = Promise.withResolvers()
  const result = Promise.withResolvers()
  const releasing = Promise.withResolvers()
  const cleanup = Promise.withResolvers()
  const order = []
  let signal
  const Source = defineComponent({ name: 'dependency', exports: [Dependency] }, (ctx) => {
    ctx.acquire({
      acquire: () => 1,
      release: () => {
        order.push('dependency released')
      },
    })
    ctx.provide(Dependency, { state: () => 0 })
  })
  const Consumer = defineComponent(
    {
      name: 'consumer',
      requires: [Dependency],
      exports: [Export],
    },
    (ctx) => {
      ctx.provide(Export)
      ctx.use(Export).call(() => 'never published')
      ctx.start({
        acquire(startupSignal) {
          signal = startupSignal
          signal.addEventListener('abort', () => {
            assert.throws(() => runtime.settle(), /Startup drivers cannot orchestrate/)
            order.push('cancelled')
          })
          entered.resolve()
          return result.promise
        },
        async release(lease) {
          order.push(`late lease ${lease}`)
          releasing.resolve()
          await cleanup.promise
        },
      })
      ctx.start({
        acquire() {
          assert.fail('a retired episode must not start another driver')
        },
        release() {
          assert.fail('an unstarted driver owns no lease')
        },
      })
    },
  )
  const runtime = createLifecycleRuntime({ roots: [Source, Consumer], traceStartup: true })
  const source = runtime.install(Source, undefined)
  const consumer = runtime.install(Consumer, undefined)
  await entered.promise
  const retirement = runtime.dispose(source)
  const consumerRetired = runtime.dispose(consumer)
  assert.equal(signal.aborted, true)
  assert.deepEqual(await runtime.bind(Export).call(undefined), absent)
  assert.deepEqual(order, ['cancelled'])
  result.resolve('connection')
  await releasing.promise
  assert.equal(
    runtime.inspect().instances.find(({ component }) => component === 'dependency').phase,
    'draining',
  )
  assert.deepEqual(order, ['cancelled', 'late lease connection'])
  cleanup.resolve()
  await Promise.all([retirement, consumerRetired])
  assert.deepEqual(order, ['cancelled', 'late lease connection', 'dependency released'])
  const trace = runtime.takeStartupTrace()
  assert.deepEqual(trace[0], { kind: 'begin', generation: 1, dependencies: [0] })
  assert.deepEqual(
    trace.map(({ kind }) => kind),
    ['begin', 'reserve', 'reserve', 'start', 'close', 'acquired', 'claim', 'released', 'dispose'],
  )
})

test('a stale acquisition refusal does not poison retry against a changed view', async () => {
  const Optional = defineProtocol('optional mode', { get: operation() })
  const View = defineProtocol('view', { read: callback() })
  const Option = defineComponent({ name: 'optional mode', exports: [Optional] }, (ctx) => {
    ctx.provide(Optional, { get: () => true })
  })
  const first = Promise.withResolvers()
  const obsolete = Promise.withResolvers()
  let attempts = 0
  const Consumer = defineComponent(
    {
      name: 'consumer',
      optional: [Optional],
      exports: [View],
    },
    (ctx) => {
      const optional = ctx.has(Optional)
      ctx.provide(View)
      ctx.use(View).read(() => optional)
      ctx.start({
        acquire() {
          attempts++
          if (!optional) {
            first.resolve()
            return obsolete.promise
          }
          return true
        },
        release() {},
      })
    },
  )
  const runtime = createLifecycleRuntime({ roots: [Option, Consumer], traceStartup: true })
  runtime.install(Consumer, undefined)
  await first.promise
  runtime.install(Option, undefined)
  obsolete.reject(new Error('obsolete refusal'))
  await runtime.settle()
  assert.equal(attempts, 2)
  assert.deepEqual(await runtime.bind(View).read(undefined), { kind: 'value', value: true })
  const consumer = runtime.inspect().instances.find(({ component }) => component === 'consumer')
  assert.equal(consumer.phase, 'active')
  assert.equal(consumer.failure, undefined)
  const trace = runtime.takeStartupTrace()
  assert.deepEqual(
    trace.filter(({ generation }) => generation === 0).map(({ kind }) => kind),
    ['begin', 'reserve', 'start', 'close', 'refused', 'dispose'],
  )
})

test('a refused synchronous stage runs no driver and charges startup reservations to the same budget', async () => {
  const Service = defineProtocol('service', { call: callback() })
  const Provider = defineComponent({ name: 'provider', exports: [Service], maxEffects: 1 }, (ctx) => {
    ctx.start({
      acquire() {
        assert.fail('driver must remain unstarted')
      },
      release() {
        assert.fail('unstarted driver cannot release')
      },
    })
    assert.throws(() => ctx.provide(Service), /activation effect bound/)
  })
  const runtime = createLifecycleRuntime({ roots: [Provider], traceStartup: true })
  runtime.install(Provider, undefined)
  await runtime.settle()
  const failure = runtime.inspect().instances[0]
  assert.equal(failure.phase, 'failed')
  assert.match(failure.failure.message, /activation effect bound/)
  assert.deepEqual(runtime.takeStartupTrace(), [])
})

test('invalid projected operations settle before compensation and a failed release is recorded once', async () => {
  const Service = defineProtocol('service', { use: operation() })
  const entered = Promise.withResolvers()
  const projection = Promise.withResolvers()
  const error = new Error('release failed')
  let releases = 0
  const Provider = defineComponent({ name: 'provider', exports: [Service] }, (ctx) => {
    ctx.provideAsync(Service, {
      acquire: () => 1,
      operations() {
        entered.resolve()
        return projection.promise
      },
      release() {
        releases++
        throw error
      },
    })
  })
  const runtime = createLifecycleRuntime({ roots: [Provider], traceStartup: true })
  const provider = runtime.install(Provider, undefined)
  await entered.promise
  const retired = runtime.dispose(provider)
  assert.equal(releases, 0)
  await new Promise((resolve) => setImmediate(resolve))
  assert.equal(runtime.inspect().instances[0].phase, 'draining')
  assert.equal(releases, 0)
  projection.resolve({})
  await retired
  assert.equal(releases, 1)
  assert.equal(runtime.inspect().cleanupFailures[0].error, error)
  assert.deepEqual(
    runtime.takeStartupTrace().map(({ kind }) => kind),
    ['begin', 'reserve', 'start', 'acquired', 'close', 'claim', 'leaked', 'dispose'],
  )
})

test('a current refusal rolls back the prepared prefix and requires a retry trigger', async () => {
  const Service = defineProtocol('service', { use: callback() })
  const failure = new Error('database not ready')
  let shouldFail = true
  const order = []
  const Provider = defineComponent({ name: 'service', exports: [Service] }, (ctx) => {
    ctx.provide(Service)
    ctx.use(Service).use(() => 'published')
    ctx.start({
      acquire() {
        order.push('first')
        return 1
      },
      release() {
        order.push('release first')
      },
    })
    ctx.start({
      acquire() {
        order.push('second')
        if (shouldFail) throw failure
        return 2
      },
      release() {
        order.push('release second')
      },
    })
    ctx.start({
      acquire() {
        order.push('third')
        return 3
      },
      release() {
        order.push('release third')
      },
    })
  })
  const runtime = createLifecycleRuntime({ roots: [Provider] })
  const endpoint = runtime.bind(Service)
  const instance = runtime.install(Provider, undefined)
  await runtime.settle()
  assert.deepEqual(order, ['first', 'second', 'release first'])
  assert.deepEqual(await endpoint.use(undefined), absent)
  assert.equal(runtime.inspect().instances[0].failure, failure)

  shouldFail = false
  await runtime.settle()
  assert.deepEqual(order, ['first', 'second', 'release first'])
  await runtime.restart(instance)
  assert.deepEqual(await endpoint.use(undefined), { kind: 'value', value: 'published' })
  await runtime.dispose(instance)
  assert.deepEqual(order, [
    'first',
    'second',
    'release first',
    'first',
    'second',
    'third',
    'release third',
    'release second',
    'release first',
  ])
})
