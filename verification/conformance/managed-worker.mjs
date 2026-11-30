import assert from 'node:assert/strict'
import { setTimeout as delay } from 'node:timers/promises'
import { WorkerResource, workerDriver } from 'cordis-safe/worker'
import { checkReplay, wireDirectLifecycle } from './direct-lifecycle.mjs'

const script = new URL('./fixtures/managed-worker-thread.mjs', import.meta.url)

function bounded(promise, label) {
  return Promise.race([
    promise,
    delay(10_000, undefined, { ref: false }).then(() => {
      throw new Error('Timed out waiting for ' + label + '.')
    }),
  ])
}

function only(trace, predicate, label) {
  const matches = trace.flatMap((event, index) => (predicate(event) ? [index] : []))
  assert.equal(matches.length, 1, label)
  return matches[0]
}

export async function runManagedWorkerInvocationEvidence(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService } = api
  const routes = defineService('managed Worker routes', { run: callback() })
  const router = defineComponent({ name: 'Worker router', exports: [routes] }, (ctx) =>
    ctx.provide(routes),
  )
  const reading = Promise.withResolvers()
  const claiming = Promise.withResolvers()
  const resume = Promise.withResolvers()
  const trace = []
  const result = {}
  const worker = workerDriver(script, { data: { mode: 'server' } })
  let facade
  function checkpoint() {
    trace.push(...runtime.takeLifecycleTrace())
    return trace.length
  }

  const driver = {
    acquire(signal) {
      const lease = worker.acquire(signal)
      const reserved = trace[checkpoint() - 1]
      assert.equal(reserved?.kind, 'invocation')
      assert.equal(reserved.action.kind, 'reserve')
      result.owner = reserved.call
      result.ticket = reserved.action.ticket
      result.acquiredWorker = lease
      result.thread = lease.threadId()
      return lease
    },
    async release(lease) {
      result.claimed = checkpoint()
      claiming.resolve()
      await resume.promise
      const physicalExit = lease.wait(AbortSignal.timeout(10000))
      const termination = worker.release(lease)
      assert.throws(() => lease.postMessage('after retirement'), /lease is closed/)
      await assert.rejects(lease.receive(AbortSignal.timeout(1000)), /lease is closed/)
      result.exitStatus = await physicalExit
      result.exitedWorker = lease
      result.physicalExit = checkpoint()
      await termination
    },
  }
  const task = defineComponent(
    { name: 'Worker invocation', requires: [routes], resources: [WorkerResource] },
    (ctx) => {
      ctx.use(routes).run(async (_input, scope) => {
        facade = await scope.acquire(WorkerResource, driver)
        const ready = await facade.receive(scope.signal)
        assert.equal(ready.kind, 'message')
        const pending = facade.receive(scope.signal)
        reading.resolve(ready.value)
        return pending
      })
    },
  )
  const runtime = createLifecycleRuntime({ roots: [router, task], traceLifecycle: true })
  const routerHandle = runtime.install(router)
  const installed = runtime.install(task)
  const controller = new AbortController()
  const cancelled = new Error('cancel the Worker invocation')
  const dispatched = runtime.bind(routes, { signal: controller.signal }).run(undefined)
  const outcome = assert.rejects(dispatched, (error) => error === cancelled)
  // Observe a failed assertion even if a preceding checkpoint fails first.
  void outcome.catch(() => {})
  try {
    const { thread, port } = await bounded(reading.promise, 'Worker readiness')
    assert.equal(thread, result.thread)
    const loopback = 'http://127.0.0.1:' + port
    controller.abort(cancelled)
    await bounded(claiming.promise, 'Worker release claim')
    await assert.rejects(async () => facade.postMessage('from revoked scope'), /closed|cancel/)
    assert.equal(
      await (await fetch(loopback, { signal: AbortSignal.timeout(5000) })).text(),
      String(thread),
    )
    assert.ok(!trace.some(({ kind }) => kind === 'ack'))
    resume.resolve()
    await bounded(outcome, 'cancelled Worker call')
    await assert.rejects(fetch(loopback, { signal: AbortSignal.timeout(5000) }), TypeError)
  } finally {
    controller.abort(cancelled)
    resume.resolve()
    await outcome.catch(() => {})
    await runtime.dispose(installed)
    await runtime.dispose(routerHandle)
    checkpoint()
  }
  assert.deepEqual(runtime.inspect().cleanupFailures, [])
  return { trace, result }
}

export function verifyWorkerExit(replay, trace, witness, phase) {
  const { ticket, acquiredWorker, exitedWorker, exitStatus, physicalExit } = witness
  const owner = phase === 'invocation' ? witness.owner : witness.generation
  assert.ok(Number.isSafeInteger(owner) && Number.isSafeInteger(ticket))
  assert.equal(acquiredWorker, exitedWorker, 'Observed exit belongs to the exact acquired lease.')
  assert.ok(Number.isInteger(exitStatus.code))
  const eventAt = (action) =>
    only(
      trace,
      (event) =>
        phase === 'invocation'
          ? event.kind === 'invocation' &&
            event.call === owner &&
            event.action.ticket === ticket &&
            event.action.kind === action
          : event.kind === 'startup' &&
            event.generation === owner &&
            event.ticket === ticket &&
            event.action === action,
      phase + ' Worker ' + action,
    )
  const acquired = eventAt('acquired')
  const released = eventAt('released')
  assert.ok(Number.isSafeInteger(physicalExit) && acquired < physicalExit && physicalExit <= released)
  if (phase === 'invocation') {
    const claimed = eventAt('claim')
    const ack = only(trace, (event) => event.kind === 'ack' && event.call === owner, 'Worker ACK')
    assert.ok(acquired < claimed && claimed < witness.claimed && witness.claimed <= physicalExit)
    assert.ok(released < ack, 'Invocation ACK follows the physical Worker release.')
  }

  // An external observation at prefix k precedes ordinary lifecycle event k.
  const exitAt = physicalExit * 2
  const finishAt = released * 2 + 1
  const gate = ({ acquiredOwner = owner, acquiredTicket = ticket, exited = 0, exit = exitAt } = {}) =>
    `worker-${phase}-release ${owner} ${ticket} ${acquiredOwner} ${acquiredTicket} 0 ${exited} ${exit} ${finishAt}`
  const commands = trace.flatMap((event, index) => {
    const command = { command: wireDirectLifecycle(event) }
    if (index === acquired + 1 && index < released) {
      return [{ command: gate({ exit: 0 }), probe: 'success before the exact cleanup claim' }, command]
    }
    if (index !== released) return [command]
    return [
      { command: gate({ acquiredOwner: owner + 1 }), probe: 'another owner' },
      { command: gate({ acquiredTicket: ticket + 1 }), probe: 'another ticket' },
      { command: gate({ exited: 1 }), probe: 'another Worker' },
      { command: gate({ exit: finishAt }), probe: 'release coincides with the observed exit' },
      { command: gate({ exit: finishAt + 1 }), probe: 'release precedes the observed exit' },
      { command: gate() },
      command,
    ]
  })
  commands.push({ command: 'joint-complete' })
  checkReplay(replay, commands, phase + ' Worker physical exit')
  return { receipts: trace.length, refused: commands.filter(({ probe }) => probe).length }
}
