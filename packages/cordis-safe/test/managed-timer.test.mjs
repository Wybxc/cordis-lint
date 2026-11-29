import assert from 'node:assert/strict'
import { createHook } from 'node:async_hooks'
import { test } from 'node:test'
import { setTimeout as wait } from 'node:timers/promises'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { createLifecycleRuntime, defineComponent, defineService, operation } from '../lib/index.js'

function until(predicate) {
  return new Promise((resolve, reject) => {
    const deadline = performance.now() + 1_000
    const poll = () => {
      if (predicate()) resolve()
      else if (performance.now() >= deadline) reject(new Error('Timer condition was not reached.'))
      else setTimeout(poll, 1)
    }
    poll()
  })
}

test('a callback already offered by Node cannot enter after its owner closes', async () => {
  let deliveries = 0
  const Worker = defineComponent({ name: 'worker' }, (ctx) => {
    ctx.timeout(1, () => {
      deliveries++
    })
  })
  const runtime = createLifecycleRuntime({ roots: [Worker], traceLifecycle: true })
  let timer
  let installing = false
  let offered = false
  let hookError
  let worker
  const hook = createHook({
    init(id, type) {
      if (installing && type === 'Timeout') timer = id
    },
    before(id) {
      if (id !== timer) return
      hook.disable()
      try {
        runtime.requestDispose(worker)
        offered = true
      } catch (error) {
        hookError = error
      }
    },
  }).enable()
  try {
    installing = true
    worker = runtime.install(Worker, undefined)
    installing = false
    assert.equal(typeof timer, 'number')
    await until(() => offered || hookError)
    assert.ifError(hookError)
    await runtime.dispose(worker)
    assert.equal(deliveries, 0)
    const trace = runtime.takeLifecycleTrace()
    const reservation = trace.find((event) => event.kind === 'own' && event.timer)
    assert.deepEqual(reservation.timer, { mode: 'timeout', delay: 1 })
    assert.equal(trace.filter((event) => event.kind === 'timer-call').length, 0)
    assert.equal(
      trace.filter((event) => event.kind === 'undo' && event.token === reservation.token).length,
      1,
    )
  } finally {
    installing = false
    hook.disable()
    if (worker) await runtime.dispose(worker)
  }
})

test('a serial interval retains exact ownership until its body and detached managed work finish', async () => {
  const Probe = defineService('probe', { run: operation() })
  const bodyGate = Promise.withResolvers()
  const operationGate = Promise.withResolvers()
  let bodies = 0
  let released = false
  let scopeSignal
  let workerReleased = false
  const Provider = defineComponent({ name: 'provider', exports: [Probe] }, (ctx) => {
    ctx.acquire({
      acquire: () => ({}),
      release: () => {
        released = true
      },
    })
    ctx.provide(Probe, {
      async run() {
        await operationGate.promise
        assert.equal(released, false)
      },
    })
  })
  const Worker = defineComponent({ name: 'interval worker', requires: [Probe] }, (ctx) => {
    ctx.acquire({
      acquire: () => ({}),
      release: () => {
        workerReleased = true
      },
    })
    ctx.interval(1, async (scope) => {
      bodies++
      scopeSignal = scope.signal
      assert.throws(() => runtime.bind(Probe), /Use the invocation scope/)
      assert.throws(() => runtime.drainRetired(), /unavailable in business callbacks/)
      void scope.use(Probe).run()
      await bodyGate.promise
    })
  })
  const runtime = createLifecycleRuntime({
    roots: [Provider, Worker],
    traceLifecycle: true,
    traceInvocations: true,
  })
  const provider = runtime.install(Provider, undefined)
  const worker = runtime.install(Worker, undefined)
  try {
    await until(() => bodies > 0)
    assert.equal(runtime.inspect().timerFailures, undefined)
    await wait(10)
    assert.equal(bodies, 1)
    let retirementAcknowledged = false
    const retiring = runtime.dispose(provider).then(() => {
      retirementAcknowledged = true
    })
    assert.equal(scopeSignal.aborted, true)
    await wait(0)
    assert.equal(retirementAcknowledged, false)
    assert.equal(released, false)
    assert.equal(workerReleased, false)
    bodyGate.resolve()
    await wait(0)
    assert.equal(retirementAcknowledged, false)
    assert.equal(released, false)
    assert.equal(workerReleased, false)
    operationGate.resolve()
    await retiring
    await runtime.dispose(worker)
    assert.equal(released, true)
    assert.equal(workerReleased, true)
    assert.equal(bodies, 1)
    assert.equal(runtime.inspect().timerFailures, undefined)
    const trace = runtime.takeLifecycleTrace()
    const reservation = trace.find((event) => event.kind === 'own' && event.timer)
    assert.deepEqual(reservation.timer, { mode: 'interval', delay: 1 })
    const delivery = trace.find((event) => event.kind === 'timer-call')
    assert.equal(delivery.timer, reservation.token)
    assert.equal(delivery.owner, reservation.generation)
    assert.equal(delivery.registry, delivery.owner)
    assert.equal(delivery.providers.length, 1)
    assert.deepEqual(delivery.pins, [delivery.owner, delivery.providers[0][1]])
    assert.equal(trace.filter((event) => event.kind === 'timer-call').length, 1)
    const local = (kind) =>
      trace.findIndex(
        (event) =>
          event.kind === 'invocation' && event.call === delivery.call && event.action.kind === kind,
      )
    const ack = trace.findIndex((event) => event.kind === 'ack' && event.call === delivery.call)
    const undo = trace.findIndex((event) => event.kind === 'undo' && event.token === reservation.token)
    assert.ok(local('signal') < local('body-end') && local('signal') >= 0)
    assert.ok(local('body-end') < local('operation-finish') && local('body-end') >= 0)
    assert.ok(local('operation-finish') < ack && local('operation-finish') >= 0)
    assert.ok(ack < undo && ack >= 0)
    const legacy = runtime.takeInvocationTrace()
    const admission = legacy.find((event) => event.kind === 'admit')
    assert.equal(admission.owner, delivery.owner)
    assert.equal(admission.registry, delivery.owner)
    assert.ok(legacy.some((event) => event.kind === 'ack' && event.invocation === admission.invocation))
  } finally {
    bodyGate.resolve()
    operationGate.resolve()
    await runtime.dispose(worker)
    await runtime.dispose(provider)
  }
})

test('timers start after publication and rollback abandons timers without delivery', async () => {
  const startup = Promise.withResolvers()
  const entered = Promise.withResolvers()
  const regularFailure = new Error('timer application failed')
  let timeoutCount = 0
  let intervalCount = 0
  const Worker = defineComponent({ name: 'starting timers' }, (ctx) => {
    ctx.timeout(0, async () => {
      timeoutCount++
      throw regularFailure
    })
    ctx.interval(1, () => {
      intervalCount++
      entered.resolve()
    })
    ctx.start(() => startup.promise)
  })
  let rollbackCount = 0
  const Fault = defineComponent({ name: 'rollback timers', maxEffects: 1 }, (ctx) => {
    ctx.timeout(0, () => {
      rollbackCount++
    })
    ctx.timeout(0, () => {})
  })
  const runtime = createLifecycleRuntime({ roots: [Worker, Fault], traceLifecycle: true })
  const worker = runtime.install(Worker, undefined)
  const fault = runtime.install(Fault, undefined)
  try {
    await wait(10)
    assert.equal(timeoutCount, 0)
    assert.equal(intervalCount, 0)
    assert.equal(rollbackCount, 0)
    const failed = runtime.inspect().instances.find(({ component }) => component === 'rollback timers')
    assert.match(failed.failure.message, /exceeded its activation effect bound/)
    startup.resolve()
    await runtime.settle()
    await until(() => timeoutCount === 1 && intervalCount >= 2)
    await entered.promise
    const failures = runtime.inspect().timerFailures
    assert.deepEqual(
      failures.map(({ error }) => error),
      [regularFailure],
    )
    const trace = runtime.takeLifecycleTrace()
    const published = trace.findIndex((event) => event.kind === 'publish')
    assert.ok(published >= 0)
    assert.equal(
      trace.slice(0, published).some((event) => event.kind === 'timer-call'),
      false,
    )
    assert.equal(rollbackCount, 0)
    assert.ok(
      trace.some((event) => event.kind === 'undo' && event.generation !== trace[published].generation),
    )
  } finally {
    startup.resolve()
    await runtime.dispose(fault)
    await runtime.dispose(worker)
  }
})

test('timers reject invalid Node delays and non-callable bodies during activation', async () => {
  const Fault = defineComponent({ name: 'bad timer' }, (ctx, attempt) => attempt(ctx))
  const runtime = createLifecycleRuntime({ roots: [Fault] })
  for (const [attempt, message] of [
    [(ctx) => ctx.timeout(NaN, () => {}), /Invalid managed timeout delay/],
    [(ctx) => ctx.interval(0, () => {}), /Invalid managed interval delay/],
    [(ctx) => ctx.timeout(2_147_483_648, () => {}), /Invalid managed timeout delay/],
    [(ctx) => ctx.timeout(0.5, () => {}), /Invalid managed timeout delay/],
    [(ctx) => ctx.timeout(0, function* () {}), /Expected a callable managed timer body/],
    [(ctx) => ctx.timeout(0, new Proxy(() => {}, {})), /Expected a callable managed timer body/],
    [(ctx) => ctx.timeout(0, () => {}, { ref: 'false' }), /Expected plain managed timer options/],
    [
      (ctx) =>
        ctx.timeout(0, () => {}, {
          get ref() {
            throw new Error('getter executed')
          },
        }),
      /Expected plain managed timer options/,
    ],
  ]) {
    const handle = runtime.install(Fault, attempt)
    await runtime.settle()
    assert.equal(runtime.inspect().instances[0].phase, 'failed')
    assert.match(runtime.inspect().instances[0].failure.message, message)
    await runtime.dispose(handle)
  }
})

test('timer bodies receive only an invocation scope with the declared authority', () => {
  const source = fileURLToPath(new URL('./managed-timer.types.ts', import.meta.url))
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

test('managed timers can opt out of keeping the Node process alive', async () => {
  const Worker = defineComponent({ name: 'unreferenced timer' }, (ctx) => {
    ctx.timeout(10_000, () => {}, { ref: false })
    ctx.interval(10_000, () => {})
  })
  const runtime = createLifecycleRuntime({ roots: [Worker] })
  const registrations = []
  const hook = createHook({
    init(_id, type, _trigger, resource) {
      if (type === 'Timeout') registrations.push(resource)
    },
  }).enable()
  let worker
  try {
    worker = runtime.install(Worker, undefined)
    assert.deepEqual(
      registrations.map((timer) => timer.hasRef()),
      [false, true],
    )
  } finally {
    hook.disable()
    if (worker) await runtime.dispose(worker)
  }
})
