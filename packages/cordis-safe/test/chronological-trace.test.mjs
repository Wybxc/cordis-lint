import assert from 'node:assert/strict'
import { AsyncResource } from 'node:async_hooks'
import { test } from 'node:test'
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  operation,
  priorityRegister,
  select,
} from '../lib/index.js'

const lifecycle = (kind) => (receipt) => receipt.kind === 'lifecycle' && receipt.event.kind === kind
const reactive = (kind) => (receipt) => receipt.kind === 'reactive' && receipt.event.kind === kind

test('chronological receipts authenticate the derived position and the whole fixed-point close before abort reentry', async () => {
  const Input = defineService('input', { prompt: priorityRegister() })
  const Read = select(Input, { invoke: ['prompt'] })
  const Output = defineService('output', { read: operation() })
  const Trigger = defineService('trigger', { ready: operation() })
  const Provider = defineComponent({ name: 'provider', exports: [Input] }, (ctx) => ctx.provide(Input))
  const Gate = defineComponent({ name: 'trigger', exports: [Trigger] }, (ctx) =>
    ctx.provide(Trigger, { ready() {} }),
  )
  const View = defineComponent({ name: 'view', requires: [Read], exports: [Output] }, (ctx) => {
    ctx.derive({ service: Read, member: 'prompt', keys: [['watch']] }, Output, ({ observation }) => ({
      async read() {
        return observation
      },
    }))
  })
  const Contributor = defineComponent(
    { name: 'contributors', requires: [Input, Trigger] },
    (ctx, config) => {
      ctx.use(Input).prompt(['watch'], { value: config.value, priority: 5 })
      ctx.signal.addEventListener('abort', config.onClose)
    },
  )
  const Neighbor = defineComponent({ name: 'neighbor', requires: [Input] }, (ctx) => {
    ctx.use(Input).prompt(['neighbor'], { value: 777, priority: 12 })
  })
  const runtime = createLifecycleRuntime({
    roots: [Provider, Gate, View, Contributor, Neighbor],
    traceChronological: true,
  })
  const provider = runtime.install(Provider, undefined)
  const gate = runtime.install(Gate, undefined)
  const view = runtime.install(View, undefined)
  await runtime.settle()
  const plain = runtime.takeLifecycleTrace()
  const ordinary = runtime.takeReactiveTrace()
  assert.ok(plain.every((event) => !('derive' in event) && !('data' in event)))
  assert.ok(ordinary.every((event) => !('observation' in event)))
  plain.find(({ kind }) => kind === 'provide').service = 999
  ordinary.find(({ kind }) => kind === 'watch').owner = 999

  const probe = runtime.bind(Read)
  const reentrantRead = Promise.withResolvers()
  const hostContext = new AsyncResource('audit test host context')
  const first = runtime.install(Contributor, {
    value: { b: 2, a: 1 },
    onClose: () => {
      reentrantRead.resolve(probe.prompt(['watch']))
      assert.throws(() => runtime.takeChronologicalTrace(), /outside managed retirement/)
      hostContext.runInAsyncScope(() => {
        assert.throws(() => runtime.takeChronologicalTrace(), /outside managed retirement/)
      })
    },
  })
  await runtime.settle()
  const neighbor = runtime.install(Neighbor, undefined)
  await runtime.settle()
  const second = runtime.install(Contributor, { value: { a: 1, b: 2 }, onClose() {} })
  await runtime.settle()
  await runtime.dispose(gate)
  await runtime.settle()
  assert.deepEqual(await reentrantRead.promise, { kind: 'absent' })
  const trace = runtime.takeChronologicalTrace()

  const provision = trace.find((receipt) => lifecycle('provide')(receipt) && receipt.event.derive).event
  const watch = trace.find(reactive('watch')).event
  assert.equal(provision.generation, watch.owner)
  assert.deepEqual(
    [provision.derive.service, provision.derive.provider],
    [watch.service, watch.provider],
  )
  const declaredGrant = trace.find(lifecycle('projection')).event
  assert.deepEqual(provision.derive.authority, {
    projection: declaredGrant.projection,
    member: declaredGrant.invoke[0],
  })
  assert.deepEqual(watch.tokens, [])
  const ownership = trace
    .filter(lifecycle('own'))
    .map(({ event }) => event)
    .filter(({ data }) => data)
  assert.ok(
    ownership.every(({ binding }) => binding[0] === watch.service && binding[1] === watch.provider),
  )
  assert.deepEqual(
    ownership.map(({ data }) => [
      data.position === provision.derive.position,
      data.priority,
      data.value,
    ]),
    [
      [true, 5, '{"a":1,"b":2}'],
      [false, 12, '777'],
      [true, 5, '{"a":1,"b":2}'],
    ],
  )
  assert.deepEqual(
    trace.filter(reactive('revision')).map(({ event }) => event.tokens),
    [[ownership[0].token], [ownership[0].token, ownership[2].token], []],
  )
  assert.deepEqual(
    trace.filter(reactive('attempt')).map(({ event }) => event.observation),
    [
      { kind: 'absent' },
      { kind: 'value', value: '{"a":1,"b":2}' },
      { kind: 'value', value: '{"a":1,"b":2}' },
      { kind: 'absent' },
    ],
  )
  const closed = [ownership[0].generation, ownership[2].generation]
  const boundary = trace.findIndex(
    (receipt) =>
      receipt.kind === 'visibility-cut' &&
      receipt.action === 'close' &&
      receipt.generations.length === 2,
  )
  assert.deepEqual(trace[boundary].generations, closed)
  assert.deepEqual(
    trace.slice(boundary - 2, boundary).map(({ event }) => event.generations),
    closed.map((generation) => [generation]),
  )
  assert.deepEqual(
    trace.slice(boundary + 1, boundary + 4).map(({ kind, event }) => event?.kind ?? kind),
    ['revision', 'visibility-end', 'projection-observe'],
  )
  await Promise.all([first, second, neighbor, view, provider].map((handle) => runtime.dispose(handle)))
})

test('ordinary trace flags leave chronological recording disabled', async () => {
  const Definition = defineComponent({ name: 'ordinary' }, () => {})
  const runtime = createLifecycleRuntime({
    roots: [Definition],
    traceLifecycle: true,
    traceReactive: true,
  })
  await runtime.dispose(runtime.install(Definition, undefined))
  assert.ok(runtime.takeLifecycleTrace().some(({ kind }) => kind === 'publish'))
  assert.deepEqual(runtime.takeChronologicalTrace(), [])
})

test('private chronology is unavailable from activation, startup, business, derivation and cleanup in another runtime', async () => {
  const Input = defineService('data', { source: priorityRegister() })
  const Output = defineService('operations', { operation: operation() })
  const Routes = defineService('routes', { read: callback() })
  const Private = defineComponent({ name: 'private receipts', exports: [Input] }, (ctx) => {
    ctx.provide(Input)
    ctx.use(Input).source({ value: 'protected value' })
  })
  const audit = createLifecycleRuntime({ roots: [Private], traceChronological: true })
  const privateHandle = audit.install(Private, undefined)
  const witnessed = new Set()
  function deny(phase) {
    assert.throws(() => audit.takeChronologicalTrace(), TypeError)
    witnessed.add(phase)
  }
  const Published = defineComponent({ name: 'public source', exports: [Input] }, (ctx) =>
    ctx.provide(Input),
  )
  const Work = defineComponent(
    { name: 'work', requires: [Input], exports: [Output, Routes] },
    (ctx) => {
      deny('activation')
      ctx.acquire({
        acquire() {},
        async release() {
          await Promise.resolve()
          deny('cleanup')
        },
      })
      ctx.start(async () => {
        await Promise.resolve()
        deny('startup')
      })
      ctx.derive({ service: Input, member: 'source', keys: [] }, Output, async (_value, attempt) => {
        await Promise.resolve()
        deny('derive')
        await attempt.acquire({
          acquire() {},
          async release() {
            await Promise.resolve()
            deny('derive release')
          },
        })
        return {
          async operation() {
            return 'public response'
          },
        }
      })
      ctx.provide(Routes)
      ctx.use(Routes).read(async (_payload, scope) => {
        await Promise.resolve()
        deny('business')
        return scope.use(Output).operation()
      })
    },
  )
  const runtime = createLifecycleRuntime({ roots: [Published, Work] })
  const provider = runtime.install(Published, undefined)
  const worker = runtime.install(Work, undefined)
  await runtime.settle()
  assert.deepEqual(await runtime.bind(Routes).read(null), { kind: 'value', value: 'public response' })
  await Promise.all([runtime.dispose(worker), runtime.dispose(provider)])
  assert.deepEqual(runtime.inspect().cleanupFailures, [])
  assert.deepEqual([...witnessed].sort(), [
    'activation',
    'business',
    'cleanup',
    'derive',
    'derive release',
    'startup',
  ])
  assert.ok(
    audit
      .takeChronologicalTrace()
      .some(
        (receipt) => lifecycle('own')(receipt) && receipt.event.data?.value === '"protected value"',
      ),
  )
  await audit.dispose(privateHandle)
})

test('an unprepared current startup faults once and releases its lease before explicit retry', async () => {
  const Service = defineService('lease-backed service', { read: operation() })
  const Routes = defineService('lease-backed route', { read: callback() })
  const disposed = []
  const projected = []
  let acquisitions = 0
  const nativeAborted = Object.getOwnPropertyDescriptor(AbortSignal.prototype, 'aborted').get
  const Provider = defineComponent({ name: 'staged service', exports: [Service, Routes] }, (ctx) => {
    ctx.provide(Routes)
    ctx.use(Routes).read((_payload, scope) => scope.use(Service).read())
    ctx.provideAsync(Service, {
      acquire(signal) {
        const epoch = ++acquisitions
        if (epoch === 1) {
          Object.defineProperty(signal, 'aborted', { value: true })
          assert.equal(nativeAborted.call(signal), false)
        }
        return epoch
      },
      operations(epoch) {
        projected.push(epoch)
        return { read: () => epoch }
      },
      release(epoch) {
        disposed.push(epoch)
      },
    })
  })
  const runtime = createLifecycleRuntime({ roots: [Provider], traceChronological: true })
  const handle = runtime.install(Provider, undefined)
  await runtime.settle()
  assert.equal(acquisitions, 1)
  assert.deepEqual(projected, [])
  assert.deepEqual(disposed, [1])
  const [instance] = runtime.inspect().instances
  assert.equal(instance.phase, 'failed')
  assert.match(instance.failure.message, /current startup job did not finish preparation/)
  assert.deepEqual(await runtime.bind(Routes).read(null), { kind: 'absent' })
  const trace = runtime.takeChronologicalTrace()
  const fault = trace.findIndex(lifecycle('fault'))
  assert.ok(fault >= 0)
  const generation = trace[fault].event.generation
  assert.deepEqual(trace.slice(fault + 1, fault + 4), [
    { kind: 'lifecycle', event: { kind: 'close', generation, generations: [generation] } },
    { kind: 'visibility-cut', action: 'close', generations: [generation] },
    { kind: 'visibility-end' },
  ])
  assert.ok(trace.every(({ kind }) => kind !== 'close-origin'))
  assert.deepEqual(
    trace.filter(lifecycle('startup')).map(({ event }) => event.action),
    ['start', 'acquired', 'claim', 'released'],
  )

  await runtime.restart(handle)
  assert.equal(acquisitions, 2)
  assert.deepEqual(projected, [2])
  assert.deepEqual(await runtime.bind(Routes).read(null), { kind: 'value', value: 2 })
  await runtime.dispose(handle)
  assert.deepEqual(disposed, [1, 2])
})
