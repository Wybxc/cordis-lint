import assert from 'node:assert/strict'
import { mkdtempSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { DatabaseSync } from 'node:sqlite'
import { wireChronological } from './chronological-managed.mjs'
import { createPublicationFixture, oldPublication } from './publication-lease-evidence.mjs'

function gate() {
  return { entered: Promise.withResolvers(), resume: Promise.withResolvers() }
}

async function completes(promise, step) {
  let timer
  try {
    return await Promise.race([
      promise,
      new Promise((_resolve, reject) => {
        timer = setTimeout(() => reject(new Error(step + ' did not complete.')), 4000)
      }),
    ])
  } finally {
    clearTimeout(timer)
  }
}

export async function runRetirementSchedulingEvidence(api) {
  const rig = createPublicationFixture(api, {
    holdNextAcquisition: true,
    traceRetirementScheduling: true,
  })
  const { runtime, late } = rig
  const reader = rig.pause()
  const slowRelease = gate()
  const startupAcquire = gate()
  const startupRelease = gate()
  const directory = mkdtempSync(join(tmpdir(), 'cordis-retirement-scheduling-'))
  const actions = []
  const trace = []
  const open = []
  let held, slowRetired, peerRetired, startupRetired, publisherRetired
  let slowFinished = false
  let startupFinished = false
  let publisherFinished = false

  function acquire(name) {
    const database = new DatabaseSync(join(directory, name + '.sqlite'))
    database.exec('create table evidence (name TEXT)')
    database.prepare('insert into evidence values (?)').run(name)
    actions.push('open ' + name)
    return database
  }

  function release(name, database) {
    assert.equal(database.prepare('select name from evidence').get().name, name)
    database.close()
    actions.push('close ' + name)
  }

  async function heldRelease(name, barrier, database) {
    barrier.entered.resolve()
    await barrier.resume.promise
    release(name, database)
  }

  const Slow = api.defineComponent({ name: 'slow release' }, (ctx) => {
    ctx.acquire({
      acquire: () => acquire('slow'),
      release: (database) => heldRelease('slow', slowRelease, database),
    })
  })
  const Peer = api.defineComponent({ name: 'ready peer' }, (ctx) => {
    ctx.acquire({ acquire: () => acquire('peer'), release: (database) => release('peer', database) })
  })
  const Startup = api.defineComponent({ name: 'retiring startup' }, (ctx) => {
    ctx.start({
      async acquire(signal) {
        startupAcquire.entered.resolve(signal)
        await startupAcquire.resume.promise
        return acquire('startup')
      },
      release: (database) => heldRelease('startup', startupRelease, database),
    })
  })
  const realm = api.defineRealm('independent retirements')
  runtime.admit({ realm, roots: [Slow, Peer, Startup] })

  function install(component) {
    const handle = runtime.install(component, undefined, { realm })
    open.push(handle)
    return handle
  }

  function checkpoint() {
    trace.push(...runtime.takeChronologicalTrace())
    return trace.length
  }

  let ids
  let startupPending
  let publisherBlocked
  try {
    await runtime.settle()
    held = rig.run({ mode: 'publication', pause: reader })
    const captured = await completes(reader.entered.promise, 'Old publication admission')
    assert.deepEqual(captured.summary, oldPublication.summary)
    rig.update()
    const managedSignal = await completes(late.acquire.entered.promise, 'Managed acquisition')
    const slow = install(Slow)
    const peer = install(Peer)
    const startup = install(Startup)
    const startupSignal = await completes(startupAcquire.entered.promise, 'Startup acquisition')
    ids = Object.fromEntries(
      runtime.inspect().instances.map(({ component, generation }) => [component, generation]),
    )

    slowRetired = runtime.dispose(slow).then(() => {
      slowFinished = true
    })
    publisherRetired = rig.retirePublisher().then(() => {
      publisherFinished = true
    })
    startupRetired = runtime.dispose(startup).then(() => {
      startupFinished = true
    })
    peerRetired = runtime.dispose(peer)
    await completes(slowRelease.entered.promise, 'Slow cleanup admission')
    await completes(peerRetired, 'Ready peer retirement during slow cleanup')
    assert.ok(!slowFinished && !publisherFinished && !startupFinished)
    assert.ok(managedSignal.aborted && startupSignal.aborted)
    assert.deepEqual(actions, ['open slow', 'open peer', 'close peer'])
    startupPending = checkpoint()

    reader.resume.resolve()
    assert.deepEqual(await completes(held, 'Held publication invocation'), {
      kind: 'value',
      value: oldPublication,
    })
    await completes(rig.retireReader(), 'Reader retirement')
    assert.ok(!slowFinished && !publisherFinished && !startupFinished)
    publisherBlocked = checkpoint()

    startupAcquire.resume.resolve()
    await completes(startupRelease.entered.promise, 'Startup compensation')
    assert.ok(!slowFinished && !publisherFinished && !startupFinished)
    late.acquire.resume.resolve()
    await completes(late.release.entered.promise, 'Managed compensation')
    assert.equal(late.prepared, false)
    late.release.resume.resolve()
    await completes(publisherRetired, 'Publisher retirement after managed settlement')
    assert.ok(!slowFinished && !startupFinished)
    assert.deepEqual(rig.actions, ['open:0', 'close:0', 'open:1', 'close:1'])

    startupRelease.resume.resolve()
    await completes(startupRetired, 'Startup retirement during slow cleanup')
    assert.equal(slowFinished, false)
    slowRelease.resume.resolve()
    await completes(slowRetired, 'Slow retirement')
  } finally {
    for (const barrier of [
      reader,
      late.acquire,
      late.release,
      startupAcquire,
      startupRelease,
      slowRelease,
    ]) {
      barrier.resume.resolve()
    }
    await Promise.allSettled([held, slowRetired, peerRetired, startupRetired, publisherRetired])
    try {
      await rig.close()
      for (const handle of open.reverse()) await runtime.dispose(handle)
    } finally {
      rmSync(directory, { recursive: true, force: true })
    }
  }
  checkpoint()
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  const generations = {
    publisher: ids.publisher,
    startup: ids['retiring startup'],
    slow: ids['slow release'],
    peer: ids['ready peer'],
  }
  assert.ok(Object.values(generations).every(Number.isSafeInteger))
  const started = (generation, kind) =>
    trace.findIndex(
      (row) =>
        row.kind === 'lifecycle' && row.event.kind === kind && row.event.generation === generation,
    )
  assert.ok(started(generations.slow, 'claim') < started(generations.peer, 'finish'))
  assert.ok(started(generations.peer, 'finish') < started(generations.startup, 'startup-done'))
  assert.ok(started(generations.startup, 'claim') < started(generations.publisher, 'finish'))
  assert.ok(started(generations.publisher, 'finish') < started(generations.startup, 'finish'))
  assert.ok(started(generations.startup, 'finish') < started(generations.slow, 'finish'))
  return { trace, generations, startupPending, publisherBlocked }
}

function checkTape(replay, tape, refused = -1) {
  const rows = replay(tape.join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(rows.length, tape.length)
  for (const [index, { accepted }] of rows.entries()) {
    assert.equal(accepted, index !== refused, `Retirement receipt ${index + 1}: ${tape[index]}`)
  }
  return rows
}

export function verifyObservedRetirement(replay, trace) {
  checkTape(replay, [...trace.map(wireChronological), 'joint-complete'])
  return trace.length
}

export function verifyRetirementScheduling(replay, chronologicalReplay, evidence) {
  const { trace, generations, startupPending, publisherBlocked } = evidence
  const { slow, peer, publisher, startup } = generations
  const tape = [...trace.map(wireChronological), 'joint-complete']
  const ordinary = (words) =>
    words.filter((word) => word !== 'retirement-pump-end' && !word.startsWith('cleanup-queued '))
  const rows = checkTape(replay, tape)
  checkTape(chronologicalReplay, ordinary(tape))
  assert.equal(rows[startupPending].queuePending, false, 'The observed checkpoint has an empty queue.')
  const pendingAfter = rows.slice(startupPending).filter(({ queuePending }) => queuePending)
  assert.ok(pendingAfter.length > 0)
  assert.ok(
    pendingAfter.every(({ drainProfile }) => drainProfile === true),
    'Every observed step with a pending queue after the checkpoint is classified as a drain receipt.',
  )

  const queued = (g) => 'cleanup-queued ' + g
  const clean = (g) => 'clean ' + g
  const queueAt = tape.indexOf(queued(slow))
  const startAt = tape.indexOf(clean(slow))
  assert.ok(
    queueAt >= 0 && queueAt < tape.indexOf(queued(peer)) && tape.indexOf(queued(peer)) < startAt,
  )
  checkTape(chronologicalReplay, [...ordinary(tape.slice(0, startAt)), clean(peer)])

  const probes = [
    [queueAt, 'retirement-pump-end'],
    [queueAt, clean(slow)],
    [queueAt + 1, queued(slow)],
    [startAt, clean(peer)],
    [startupPending, queued(startup)],
    [publisherBlocked, queued(publisher)],
  ]
  for (const [at, word] of probes) {
    checkTape(replay, [...tape.slice(0, at), word, ...tape.slice(at)], at)
  }
  return { receipts: trace.length, probes: probes.length, protectedReceipts: pendingAfter.length }
}

export async function runRoutingCleanupQueueEvidence(api) {
  const slowRelease = gate()
  const releases = []
  let duringProjector
  let oldestRetirement
  const Routes = api.defineService('reentrant route', {
    get: api.callback({
      key(path) {
        const action = duringProjector
        duringProjector = undefined
        action?.()
        return path
      },
    }),
  })
  const Router = api.defineComponent({ name: 'reentrant router', exports: [Routes] }, (ctx) =>
    ctx.provide(Routes),
  )
  const Handler = api.defineComponent({ name: 'reentrant handler', requires: [Routes] }, (ctx) => {
    ctx.use(Routes).get('/queue', () => 'handled')
  })
  const worker = (name, release) =>
    api.defineComponent({ name }, (ctx) => {
      ctx.acquire({ acquire: () => name, release })
    })
  let newest
  const Oldest = worker('oldest cleanup', async () => {
    releases.push('oldest starts')
    runtime.requestDispose(newest)
    slowRelease.entered.resolve()
    await slowRelease.resume.promise
    releases.push('oldest finishes')
  })
  const Peer = worker('queued peer', () => {
    releases.push('peer finishes')
  })
  const Newest = worker('reentrantly queued cleanup', () => {
    releases.push('newest finishes')
  })
  const runtime = api.createLifecycleRuntime({
    roots: [Router, Handler, Oldest, Peer, Newest],
    traceRetirementScheduling: true,
  })
  const router = runtime.install(Router, undefined)
  const handler = runtime.install(Handler, undefined)
  const oldest = runtime.install(Oldest, undefined)
  const peer = runtime.install(Peer, undefined)
  newest = runtime.install(Newest, undefined)
  const ids = Object.fromEntries(
    runtime.inspect().instances.map(({ component, generation }) => [component, generation]),
  )
  await runtime.settle()
  duringProjector = () => {
    oldestRetirement = runtime.dispose(oldest)
  }
  try {
    const response = runtime.bind(Routes).get('/queue', null)
    runtime.requestDispose(peer)
    await completes(slowRelease.entered.promise, 'Oldest cleanup start')
    await completes(runtime.dispose(peer), 'Previously queued peer')
    await completes(runtime.dispose(newest), 'Reentrantly queued cleanup')
    assert.deepEqual(releases, ['oldest starts', 'peer finishes', 'newest finishes'])
    assert.deepEqual(await completes(response, 'Reentrant route'), { kind: 'value', value: 'handled' })
    assert.ok(oldestRetirement)
  } finally {
    slowRelease.resume.resolve()
    await Promise.all([oldest, peer, newest, handler, router].map((handle) => runtime.dispose(handle)))
  }
  await oldestRetirement
  assert.deepEqual(releases, ['oldest starts', 'peer finishes', 'newest finishes', 'oldest finishes'])
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })

  const trace = runtime.takeChronologicalTrace()
  const first = (kind) => trace.findIndex((row) => row.kind === 'lifecycle' && row.event.kind === kind)
  const queued = (generation) =>
    trace.findIndex((row) => row.kind === 'cleanup-queued' && row.generation === generation)
  const physical = (kind, generation) =>
    trace.findIndex(
      (row) =>
        row.kind === 'lifecycle' && row.event.kind === kind && row.event.generation === generation,
    )
  const firstGeneration = ids['oldest cleanup']
  const peerGeneration = ids['queued peer']
  const lastGeneration = ids['reentrantly queued cleanup']
  const route = first('route')
  const select = first('select')
  const call = first('call')
  const routeEnd = first('route-end')
  assert.ok(route >= 0 && route < queued(firstGeneration) && queued(firstGeneration) < select)
  assert.ok(trace.slice(route + 1, select).some(({ kind }) => kind === 'retirement-pump-end'))
  assert.equal(call, select + 1)
  assert.equal(routeEnd - call, trace[select].event.registrations.length)
  assert.equal(trace[call].event.request, trace[select].event.request)
  assert.equal(trace[routeEnd].event.request, trace[select].event.request)
  assert.equal(trace[routeEnd].event.successful, true)
  assert.ok(queued(peerGeneration) < physical('clean', firstGeneration))
  assert.ok(physical('clean', firstGeneration) < queued(lastGeneration))
  assert.ok(queued(lastGeneration) < physical('clean', peerGeneration))
  assert.ok(physical('clean', peerGeneration) < physical('clean', lastGeneration))
  assert.ok(physical('finish', lastGeneration) < physical('finish', firstGeneration))
  return { trace, call, routeEnd, firstGeneration }
}

export function verifyRoutingCleanupQueue(replay, { trace, call, routeEnd, firstGeneration }) {
  const tape = [...trace.map(wireChronological), 'joint-complete']
  const rows = checkTape(replay, tape)
  assert.equal(rows[call - 1].queuePending, true)
  assert.equal(rows[call - 1].drainProfile, false, 'The accepted Select is outside the drain profile.')
  for (const at of [call, routeEnd]) {
    checkTape(replay, [...tape.slice(0, at), 'retirement-pump-end', ...tape.slice(at)], at)
  }
  const start = 'clean ' + firstGeneration
  // Its exact offer is enabled immediately before and after the successful route batch.
  checkTape(replay, [...tape.slice(0, call - 1), start])
  checkTape(replay, [...tape.slice(0, routeEnd + 1), start])
  checkTape(replay, [...tape.slice(0, call), start, ...tape.slice(call)], call)
  return { receipts: trace.length, probes: 3 }
}
