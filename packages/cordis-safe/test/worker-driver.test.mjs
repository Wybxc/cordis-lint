import assert from 'node:assert/strict'
import { test } from 'node:test'
import { callback, createLifecycleRuntime, defineComponent, defineService } from 'cordis-safe'
import { WorkerResource, workerDriver } from 'cordis-safe/worker'

const script = new URL(
  '../../../verification/conformance/fixtures/managed-worker-thread.mjs',
  import.meta.url,
)
const deadline = () => AbortSignal.timeout(10000)
const message = (value) => ({ kind: 'message', value })

test('the Worker lease snapshots data, joins physical exit, and fences messages', async () => {
  const data = { snapshot: ['before'] }
  const supplied = new URL(script)
  const driver = workerDriver(supplied, { data })
  data.snapshot[0] = 'after'
  supplied.pathname = '/wrong-script.mjs'
  const worker = driver.acquire(deadline())
  try {
    const ready = await worker.receive(deadline())
    assert.deepEqual(ready, message({ data: { snapshot: ['before'] }, thread: worker.threadId() }))
    const readCancellation = new AbortController()
    const reason = new Error('cancel a single Worker receive')
    const read = worker.receive(readCancellation.signal)
    await assert.rejects(worker.receive(deadline()), /pending receive/)
    readCancellation.abort(reason)
    await assert.rejects(read, (error) => error === reason)

    let getter = false
    assert.throws(() =>
      worker.postMessage({
        get value() {
          getter = true
          return 1
        },
      }),
    )
    assert.equal(getter, false)
    worker.postMessage({ request: 7 })
    assert.deepEqual(await worker.receive(deadline()), message({ request: 7 }))

    const observing = worker.wait(deadline())
    const pendingRead = assert.rejects(worker.receive(deadline()), /lease is closed/)
    const released = driver.release(worker)
    assert.equal(driver.release(worker), released)
    assert.throws(() => worker.postMessage(null), /lease is closed/)
    await pendingRead
    await released
    const exit = await observing
    assert.ok(Number.isInteger(exit.code))
    assert.equal(await worker.wait(deadline()), exit)
    assert.throws(() => workerDriver(script).release(worker), /from this driver/)
  } finally {
    await driver.release(worker)
  }
})

test('Worker module failure and natural exit are observed after acquisition', async () => {
  const failure = workerDriver(script, { data: { mode: 'fail' } })
  const broken = failure.acquire(deadline())
  try {
    const status = await broken.wait(deadline())
    assert.match(status.error?.message, /Fixture Worker failed/)
    assert.deepEqual(await broken.receive(deadline()), { kind: 'exit', status })
    assert.throws(() => broken.postMessage(null), /has exited/)
  } finally {
    await failure.release(broken)
  }

  const natural = workerDriver(script, { data: { mode: 'exit' } })
  const finishing = natural.acquire(deadline())
  try {
    const status = await finishing.wait(deadline())
    assert.equal(status.code, 0)
    assert.deepEqual(await finishing.receive(deadline()), message(undefined))
    assert.deepEqual(await finishing.receive(deadline()), message(null))
    assert.deepEqual(await finishing.receive(deadline()), { kind: 'exit', status })
  } finally {
    await natural.release(finishing)
  }
})

test('the Worker driver rejects malformed options and a cancelled acquisition', () => {
  const reason = new Error('there is no live owner')
  const driver = workerDriver(script)
  assert.throws(
    () => driver.acquire(AbortSignal.abort(reason)),
    (error) => error === reason,
  )
  assert.throws(() => workerDriver(''), /module path/)
  assert.throws(() => workerDriver(new URL('data:text/javascript,1')), /file/)
  const badOptions = new Proxy(
    {},
    {
      ownKeys() {
        throw new Error('unexpected proxy trap')
      },
    },
  )
  assert.throws(() => workerDriver(script, badOptions), /Worker options/)
  assert.throws(() => workerDriver(script, { eval: true }), /Unsupported Worker option/)
})

test('an admitted call can use an activation-owned Worker through provider retirement', async () => {
  const routes = defineService('Worker test routes', { run: callback() })
  const router = defineComponent({ name: 'test router', exports: [routes] }, (ctx) =>
    ctx.provide(routes),
  )
  const reached = Promise.withResolvers()
  const resume = Promise.withResolvers()
  const provider = defineComponent({ name: 'worker provider', requires: [routes] }, (ctx) => {
    const worker = ctx.acquire(workerDriver(script))
    ctx.use(routes).run(async (input, scope) => {
      await worker.receive(scope.signal)
      reached.resolve()
      await resume.promise
      worker.postMessage(input)
      return worker.receive(scope.signal)
    })
  })
  const runtime = createLifecycleRuntime({ roots: [router, provider] })
  const installedRouter = runtime.install(router)
  const installed = runtime.install(provider)
  const call = runtime.bind(routes).run({ request: 4 })
  try {
    await reached.promise
    const retired = runtime.dispose(installed)
    assert.deepEqual(await runtime.bind(routes).run({ request: 5 }), { kind: 'absent' })
    resume.resolve()
    assert.deepEqual(await call, { kind: 'value', value: message({ request: 4 }) })
    await retired
    assert.deepEqual(runtime.inspect().cleanupFailures, [])
  } finally {
    resume.resolve()
    await runtime.dispose(installed)
    await runtime.dispose(installedRouter)
  }
})

test('an invocation acquires the typed WorkerResource facade', async () => {
  const routes = defineService('temporary Worker routes', { run: callback() })
  const router = defineComponent({ name: 'test router', exports: [routes] }, (ctx) =>
    ctx.provide(routes),
  )
  const task = defineComponent(
    { name: 'worker task', requires: [routes], resources: [WorkerResource] },
    (ctx) => {
      ctx.use(routes).run(async (input, scope) => {
        const worker = await scope.acquire(WorkerResource, workerDriver(script))
        await worker.receive(scope.signal)
        worker.postMessage(input)
        return worker.receive(scope.signal)
      })
    },
  )
  const runtime = createLifecycleRuntime({ roots: [router, task] })
  const installedRouter = runtime.install(router)
  const installed = runtime.install(task)
  try {
    assert.deepEqual(await runtime.bind(routes).run(6), { kind: 'value', value: message(6) })
    assert.deepEqual(runtime.inspect().cleanupFailures, [])
  } finally {
    await runtime.dispose(installed)
    await runtime.dispose(installedRouter)
  }
})
