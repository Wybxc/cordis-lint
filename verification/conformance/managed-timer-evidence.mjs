import assert from 'node:assert/strict'
import { createHook } from 'node:async_hooks'
import { once } from 'node:events'
import { mkdtempSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { setTimeout as delay } from 'node:timers/promises'

/** Capture an actual native notification already selected for delivery before Close. */
export async function runManagedTimerFenceEvidence(api) {
  const { createLifecycleRuntime, defineComponent } = api
  const ledger = []
  const ready = Promise.withResolvers()
  const selected = Promise.withResolvers()
  const Worker = defineComponent({ name: 'timer worker' }, (ctx, config) => {
    ctx.acquire({
      acquire: () => config.name,
      release: (name) => void ledger.push(['release', name]),
    })
    ctx.timeout(1, (scope) => {
      ledger.push(['body', config.name])
      assert.equal(scope.signal.aborted, false)
      if (config.name === 'peer') ready.resolve()
    })
    if (config.fail) throw new Error('startup rejected after recording a timer')
  })
  const runtime = createLifecycleRuntime({ roots: [Worker], traceLifecycle: true })
  let fenced, peer, failed
  let tracking = false
  const selectedTimers = []
  const refusedTimers = []
  const hook = createHook({
    init(id, type) {
      if (type === 'Timeout' && tracking) tracking.push(id)
    },
    before(id) {
      if (id !== selectedTimers[0]) return
      try {
        runtime.requestDispose(fenced)
        selected.resolve()
      } catch (error) {
        selected.reject(error)
      }
    },
  })
  try {
    hook.enable()
    tracking = selectedTimers
    fenced = runtime.install(Worker, { name: 'retiring' })
    tracking = refusedTimers
    failed = runtime.install(Worker, { name: 'failed', fail: true })
    tracking = false
    peer = runtime.install(Worker, { name: 'peer' })
    assert.equal(selectedTimers.length, 1)
    assert.deepEqual(refusedTimers, [], 'an unpublished timer may never arm its native handle')

    const deadline = new AbortController()
    try {
      await Promise.race([
        Promise.all([selected.promise, ready.promise]),
        delay(5_000, undefined, { signal: deadline.signal }).then(() => {
          throw new Error('Timed out waiting for both native timer notifications')
        }),
      ])
    } finally {
      deadline.abort()
    }
    assert.equal(
      runtime.inspect().instances.find(({ phase }) => phase === 'failed').failure.message,
      'startup rejected after recording a timer',
    )
    await Promise.all([runtime.dispose(fenced), runtime.dispose(failed)])
    assert.deepEqual(
      ledger.filter(([action]) => action === 'body'),
      [['body', 'peer']],
    )
  } finally {
    hook.disable()
    await Promise.all([fenced, peer, failed].filter(Boolean).map((handle) => runtime.dispose(handle)))
  }
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  assert.deepEqual(
    ledger
      .filter(([action]) => action === 'release')
      .map(([, name]) => name)
      .sort(),
    ['failed', 'peer', 'retiring'],
  )
  const trace = runtime.takeLifecycleTrace()
  const timers = trace.filter(({ kind, timer }) => kind === 'own' && timer)
  const calls = trace.filter(({ kind }) => kind === 'timer-call')
  assert.equal(timers.length, 3)
  assert.equal(calls.length, 1)
  const [retired, unpublished, live] = timers
  for (const timer of timers) assert.deepEqual(timer.timer, { mode: 'timeout', delay: 1 })
  const [call] = calls
  assert.equal(call.timer, live.token)
  assert.equal(call.owner, live.generation)
  assert.ok(call.pins.includes(live.generation))
  assert.equal(trace.filter(({ kind, call: id }) => kind === 'ack' && id === call.call).length, 1)

  const close = trace.findIndex(
    ({ kind, generation }) => kind === 'close' && generation === retired.generation,
  )
  const clean = trace.findIndex(
    ({ kind, generation }) => kind === 'clean' && generation === retired.generation,
  )
  const fault = trace.findIndex(
    ({ kind, generation }) => kind === 'fault' && generation === unpublished.generation,
  )
  assert.ok(close >= 0 && close < clean && fault >= 0)
  assert.ok(
    !trace.some(({ kind, generation }) => kind === 'publish' && generation === unpublished.generation),
  )
  return {
    trace,
    ledger,
    probes: [
      {
        index: close + 1,
        event: {
          ...call,
          timer: retired.token,
          owner: retired.generation,
          registry: retired.generation,
          pins: [retired.generation],
          providers: [],
          ancestors: [],
          resources: [],
        },
        reason: 'admit a native timer notification after Close',
      },
      {
        index: fault,
        event: {
          ...call,
          timer: unpublished.token,
          owner: unpublished.generation,
          registry: unpublished.generation,
          pins: [unpublished.generation],
          providers: [],
          ancestors: [],
          resources: [],
        },
        reason: 'admit a timer owned by unpublished activation',
      },
    ],
  }
}

/** Real Notebook restart across one admitted periodic batch with another note waiting. */
export async function runManagedNotebookTimerEvidence(createNotesApplication) {
  const directory = mkdtempSync(join(tmpdir(), 'cordis-notebook-timer-'))
  const entered = Promise.withResolvers()
  const leave = Promise.withResolvers()
  const abort = Promise.withResolvers()
  const resumed = Promise.withResolvers()
  const listener = () => {}
  const ownsListener = () => process.listeners('beforeExit').filter((item) => item === listener).length
  const activity = []
  const batches = []
  const plan = createNotesApplication({
    filename: join(directory, 'notes.sqlite'),
    notebooks: [{ path: '/alpha/notes', tenant: 'alpha' }],
    traceLifecycle: true,
    onOpen: (generation) => activity.push(['db-open', generation]),
    onClose: (generation) => activity.push(['db-close', generation]),
    observer: {
      beforeExit: listener,
      onEvent() {},
      flushEveryMs: 1,
      onWorkerState: (phase) => activity.push(['worker', phase]),
      async onFlush(notes, batch) {
        const ids = notes.map(({ id }) => id)
        batches.push([batch.source, ids])
        if (batch.source === 'timer' && batch.generation === 1) {
          batch.signal.addEventListener('abort', () => abort.resolve(), { once: true })
          entered.resolve({ ids, generation: batch.generation })
          await leave.promise
          activity.push(['old-batch-done', batch.generation])
        } else if (batch.source === 'timer' && batch.generation === 2) {
          resumed.resolve({ ids, generation: batch.generation })
        }
      },
    },
  })
  const { runtime, server, database, observer } = plan
  let oldDatabase, oldObserver, currentObserver
  let restarting
  try {
    await runtime.settle()
    const instances = runtime.inspect().instances
    oldDatabase = instances.find(({ component }) => component === 'SQLite notes')
    oldObserver = instances.find(({ component }) => component === 'notes observer')
    assert.equal(ownsListener(), 1)
    server.listen(0, '127.0.0.1')
    await once(server, 'listening')
    const origin = `http://127.0.0.1:${server.address().port}/alpha/notes`
    async function request(text) {
      const response = await fetch(
        origin,
        text === undefined
          ? undefined
          : {
              method: 'POST',
              headers: { 'Content-Type': 'application/json' },
              body: JSON.stringify({ text }),
            },
      )
      return { status: response.status, body: await response.json() }
    }
    assert.equal((await request('first batch enters')).status, 201)
    assert.deepEqual(await entered.promise, { ids: [1], generation: 1 })
    assert.equal((await request('second note waits')).status, 201)
    // A separate real host timer crosses many periods while the first callback is held.
    await delay(20)
    assert.deepEqual(batches, [['timer', [1]]])

    restarting = runtime.restart(database)
    await abort.promise
    assert.equal(ownsListener(), 1)
    assert.equal((await request()).status, 404)
    assert.ok(activity.some(([kind, phase]) => kind === 'worker' && phase === 'draining'))
    assert.ok(!activity.some(([kind]) => kind === 'db-close'))
    leave.resolve()
    await restarting
    currentObserver = runtime
      .inspect()
      .instances.find(({ component }) => component === 'notes observer')
    assert.equal(currentObserver.instance, oldObserver.instance)
    assert.notEqual(currentObserver.generation, oldObserver.generation)
    assert.equal(ownsListener(), 1)
    assert.deepEqual(batches, [
      ['timer', [1]],
      ['shutdown', [2]],
    ])
    assert.ok(
      activity.findIndex(([kind]) => kind === 'old-batch-done') <
        activity.findIndex(([kind]) => kind === 'db-close'),
    )
    assert.equal((await request('third note reaches the new timer')).status, 201)
    assert.deepEqual(await resumed.promise, { ids: [3], generation: 2 })
    const result = await request()
    assert.equal(result.body.generation, 2)
    assert.deepEqual(
      result.body.notes.map(({ id }) => id),
      [1, 2, 3],
    )
  } finally {
    leave.resolve()
    await restarting?.catch(() => {})
    try {
      if (server.listening) {
        const closed = once(server, 'close')
        server.close()
        await closed
      }
      for (const handle of [observer, ...plan.notebooks, database, plan.http].filter(Boolean)) {
        await runtime.dispose(handle)
      }
    } finally {
      rmSync(directory, { recursive: true, force: true })
    }
  }
  assert.equal(ownsListener(), 0)
  assert.deepEqual(
    activity.filter(([kind]) => kind === 'db-close'),
    [
      ['db-close', 1],
      ['db-close', 2],
    ],
  )
  assert.deepEqual(batches, [
    ['timer', [1]],
    ['shutdown', [2]],
    ['timer', [3]],
  ])
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })

  const trace = runtime.takeLifecycleTrace()
  const oldCall = trace.findLast(
    ({ kind, owner }) => kind === 'timer-call' && owner === oldObserver.generation,
  )
  const oldTimer = trace.find(
    ({ kind, generation, timer }) => kind === 'own' && generation === oldObserver.generation && timer,
  )
  assert.deepEqual(oldTimer.timer, { mode: 'interval', delay: 1 })
  assert.equal(oldCall.timer, oldTimer.token)
  assert.ok(oldCall.pins.includes(oldDatabase.generation))
  assert.ok(oldCall.pins.includes(oldObserver.generation))
  const newCall = trace.find(
    ({ kind, owner }) => kind === 'timer-call' && owner === currentObserver.generation,
  )
  assert.notEqual(newCall.timer, oldTimer.token)
  const timerCall = trace.indexOf(oldCall)
  const close = trace.findIndex(
    ({ kind, generations }) => kind === 'close' && generations.includes(oldObserver.generation),
  )
  const ack = trace.findIndex(({ kind, call }) => kind === 'ack' && call === oldCall.call)
  const observerCleanup = trace.findIndex(
    ({ kind, generation }) => kind === 'clean' && generation === oldObserver.generation,
  )
  const providerCleanup = trace.findIndex(
    ({ kind, generation }) => kind === 'clean' && generation === oldDatabase.generation,
  )
  assert.ok(
    timerCall < close && close < ack && ack < observerCleanup && observerCleanup < providerCleanup,
  )
  const probes = [
    {
      index: timerCall,
      event: { ...oldCall, pins: oldCall.pins.filter((id) => id !== oldDatabase.generation) },
      reason: 'admit a timer without pinning its captured SQLite generation',
    },
    {
      index: close,
      event: { ...oldCall, call: Number.MAX_SAFE_INTEGER },
      reason: 'admit a second firing while the first callback remains in flight',
    },
    {
      index: close + 1,
      event: { kind: 'finish', generation: oldDatabase.generation },
      reason: 'finish retiring the old SQLite generation before its admitted timer acknowledges',
    },
  ]
  return {
    trace,
    batches,
    probes,
    checkpoints: { timerCall, close, ack, observerCleanup, providerCleanup },
  }
}
