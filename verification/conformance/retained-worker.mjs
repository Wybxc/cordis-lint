import assert from 'node:assert/strict'
import { setImmediate as turn, setTimeout as delay } from 'node:timers/promises'
import { WorkerResource, workerDriver } from 'cordis-safe/worker'
import { checkReplay, wireDirectLifecycle } from './direct-lifecycle.mjs'
import { verifyWorkerExit } from './managed-worker.mjs'

const script = new URL('./fixtures/managed-worker-thread.mjs', import.meta.url)

function bounded(promise, label) {
  return Promise.race([
    promise,
    delay(10_000, undefined, { ref: false }).then(() => {
      throw new Error('Timed out waiting for ' + label + '.')
    }),
  ])
}

const resourceActions = new Set(['reserve', 'acquired', 'refused', 'claim', 'released', 'leaked'])

export async function runRetainedWorkerEvidence(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService } = api
  const routes = defineService('retained Worker routes', { run: callback() })
  const router = defineComponent({ name: 'retained Worker router', exports: [routes] }, (ctx) =>
    ctx.provide(routes),
  )
  const worker = workerDriver(script)
  const started = Promise.withResolvers()
  const handoff = Promise.withResolvers()
  const body = Promise.withResolvers()
  const claiming = Promise.withResolvers()
  const finish = Promise.withResolvers()
  const trace = []
  const result = {}
  let facade
  let acquisitionFailure
  let acquisitionOutcome
  let callSettled = false
  let releaseCount = 0

  function checkpoint() {
    trace.push(...runtime.takeLifecycleTrace())
    return trace.length
  }

  const driver = {
    async acquire(signal) {
      const lease = worker.acquire(signal)
      const reserved = trace[checkpoint() - 1]
      assert.equal(reserved?.kind, 'invocation')
      assert.equal(reserved.action.kind, 'reserve')
      result.owner = reserved.call
      result.ticket = reserved.action.ticket
      result.acquiredWorker = lease
      started.resolve({ lease, signal })
      await handoff.promise
      return lease
    },
    async release(lease) {
      releaseCount++
      assert.equal(lease, result.acquiredWorker)
      result.claimed = checkpoint()
      claiming.resolve()
      await finish.promise
      const observedExit = lease.wait(AbortSignal.timeout(10_000))
      const terminated = worker.release(lease)
      try {
        result.exitStatus = await observedExit
        result.exitedWorker = lease
        result.physicalExit = checkpoint()
      } finally {
        await terminated
      }
    },
  }

  const task = defineComponent(
    { name: 'retained Worker invocation', requires: [routes], resources: [WorkerResource] },
    (ctx) => {
      ctx.use(routes).run((_input, scope) => {
        acquisitionOutcome = scope.acquire(WorkerResource, driver).then(
          (value) => {
            facade = value
          },
          (error) => {
            acquisitionFailure = error
          },
        )
        return body.promise
      })
    },
  )
  const runtime = createLifecycleRuntime({ roots: [router, task], traceLifecycle: true })
  const routerHandle = runtime.install(router)
  const taskHandle = runtime.install(task)
  const controller = new AbortController()
  const cancelled = new Error('cancel before Worker ownership transfer')
  const dispatch = runtime.bind(routes, { signal: controller.signal }).run(undefined)
  const rejected = assert
    .rejects(dispatch, (error) => error === cancelled)
    .finally(() => {
      callSettled = true
    })
  void rejected.catch(() => {})

  const callEvents = () =>
    trace.filter(({ kind, call }) => kind === 'invocation' && call === result.owner)
  const acknowledged = () => trace.some(({ kind, call }) => kind === 'ack' && call === result.owner)
  try {
    const { lease, signal } = await bounded(started.promise, 'Worker reservation')
    const ready = await lease.receive(AbortSignal.timeout(10_000))
    assert.equal(ready.kind, 'message')
    assert.equal(ready.value.thread, lease.threadId())

    controller.abort(cancelled)
    body.resolve()
    await turn()
    assert.equal(signal.aborted, true)
    assert.equal(signal.reason, cancelled)
    result.awaiting = checkpoint()
    assert.deepEqual(
      callEvents().map(({ action }) => action.kind),
      ['reserve', 'signal', 'body-end'],
      'The body ended while the original reservation still awaits transfer.',
    )
    assert.equal(callSettled, false)
    assert.equal(acknowledged(), false)
    assert.equal(releaseCount, 0)
    assert.equal(facade, undefined)
    lease.postMessage('the raw Worker remains alive before handoff')
    assert.deepEqual(await lease.receive(AbortSignal.timeout(10_000)), {
      kind: 'message',
      value: 'the raw Worker remains alive before handoff',
    })

    handoff.resolve()
    await bounded(claiming.promise, 'late Worker compensation claim')
    assert.deepEqual(callEvents().at(-1).action, {
      kind: 'claim',
      ticket: result.ticket,
      reason: 'signal',
    })
    assert.ok(callEvents().some(({ action }) => action.kind === 'acquired'))
    assert.equal(facade, undefined)
    assert.equal(callSettled, false)
    assert.equal(acknowledged(), false)
    finish.resolve()
    await bounded(Promise.all([rejected, acquisitionOutcome]), 'late Worker compensation')
    assert.equal(acquisitionFailure, cancelled)
    assert.equal(facade, undefined, 'A late acquisition cannot publish a usable capability.')
    assert.equal(releaseCount, 1)
  } finally {
    controller.abort(cancelled)
    body.resolve()
    handoff.resolve()
    finish.resolve()
    if (result.acquiredWorker && !result.exitedWorker) {
      await worker.release(result.acquiredWorker)
    }
    await bounded(
      rejected.catch(() => {}),
      'Worker invocation cleanup',
    )
    await runtime.dispose(taskHandle)
    await runtime.dispose(routerHandle)
    checkpoint()
  }

  assert.deepEqual(runtime.inspect().cleanupFailures, [])
  assert.deepEqual(
    callEvents()
      .map(({ action }) => action)
      .filter(({ kind }) => resourceActions.has(kind))
      .map(({ kind, ticket }) => [kind, ticket]),
    ['reserve', 'acquired', 'claim', 'released'].map((kind) => [kind, result.ticket]),
    'The exact ticket transfers late and receives one compensation, with no leak.',
  )
  return { trace, result }
}

export function verifyRetainedWorker(replay, { trace, result }) {
  const summary = verifyWorkerExit(replay, trace, result, 'invocation')
  const local = (action) => ({ kind: 'invocation', call: result.owner, action })
  const probe = (event, reason) => ({ command: wireDirectLifecycle(event), probe: reason })
  const scopeClosed = local({ kind: 'scope-closed' })
  const ack = { kind: 'ack', call: result.owner }
  const commands = trace.flatMap((event, index) => {
    const command = { command: wireDirectLifecycle(event) }
    if (index === result.awaiting) {
      return [
        probe(scopeClosed, 'close scope with a revoked reservation still awaiting handoff'),
        probe(ack, 'acknowledge before late Worker handoff'),
        probe(local({ kind: 'released', ticket: result.ticket }), 'release a still-awaited lease'),
        command,
      ]
    }
    if (index === result.claimed) {
      return [
        probe(scopeClosed, 'close scope before exact late compensation finishes'),
        probe(ack, 'acknowledge before late Worker physical exit'),
        command,
      ]
    }
    return [command]
  })
  commands.push({ command: 'joint-complete' })
  checkReplay(replay, commands, 'retained Worker late handoff after cancellation')
  return { ...summary, refused: summary.refused + commands.filter(({ probe }) => probe).length }
}
