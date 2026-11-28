import assert from 'node:assert/strict'
import { EventEmitter } from 'node:events'
import { mkdtemp, open, readFile, rm } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { DatabaseSync } from 'node:sqlite'
import { health, healthy, openBlueGreenRouter } from './report-blue-green.mjs'

const gate = () => Promise.withResolvers()

function at(trace, predicate, description) {
  const index = trace.findIndex(predicate)
  assert.ok(index >= 0, `Missing ${description}.`)
  return index
}

export async function runStructuredStartupEvidence(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService, operation } = api
  const Catalog = defineService('private catalog source', { read: operation() })
  const Index = defineService('public index status', { summary: operation() })
  const Dispatch = defineService('public indexed search', { revision: operation() })
  const Routes = defineService('unrelated active route registry', {
    get: callback({ key: (path, priority) => ({ key: path, priority }) }),
  })
  const Metrics = defineService('independent workspace metrics', { count: operation() })
  const directory = await mkdtemp(join(tmpdir(), 'cordis-index-bundle-'))
  const oldEntered = gate()
  const oldResume = gate()
  const lateEntered = gate()
  const releaseLateAcquire = gate()
  const lateReleasing = gate()
  const releaseLateCleanup = gate()
  const preparingFinal = gate()
  const publishFinal = gate()
  const trace = []
  const checkpoints = {}
  const actions = []
  const sockets = new EventEmitter()
  const failure = new Error('index projection refused after file acquisition')
  const actualFiles = new Map()
  let greenEpoch = 0
  let obsoleteScopeAborted = false

  const Healthy = defineComponent({ name: 'unrelated health', exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
    ctx.use(Routes).get(health, 0, () => healthy.body)
  })
  const Unrelated = defineComponent(
    { name: 'independent metrics', requires: [Routes], exports: [Metrics] },
    (ctx) => {
      ctx.provide(Metrics, { count: () => 17 })
      ctx.use(Routes).get('/metrics', 0, (_, scope) => ({ count: scope.use(Metrics).count() }))
    },
  )
  function bundle(name, priority) {
    const Worker = defineComponent(
      {
        name: name + ' search bundle',
        requires: [Routes],
        provides: [Catalog],
        exports: [
          { service: Index, priority },
          { service: Dispatch, priority },
        ],
      },
      (ctx, id) => {
        ctx.start(async (startup) => {
          if (id === 'green-2') {
            startup.signal.addEventListener(
              'abort',
              () => {
                obsoleteScopeAborted = true
              },
              { once: true },
            )
          }
          const filePath = join(directory, id + '.json')
          const db = await startup.acquire({
            async acquire(signal) {
              await Promise.resolve()
              signal.throwIfAborted()
              const connection = new DatabaseSync(':memory:')
              try {
                connection.exec('CREATE TABLE docs (revision TEXT NOT NULL)')
                connection.prepare('INSERT INTO docs VALUES (?)').run(id)
                actions.push([id, 'open db'])
                return connection
              } catch (error) {
                connection.close()
                throw error
              }
            },
            release(connection) {
              connection.close()
              actions.push([id, 'close db'])
            },
          })
          const version = () => db.prepare('SELECT revision FROM docs').get().revision
          startup.provide(Catalog, { read: version })

          const indexFile = await startup.acquire({
            async acquire(signal) {
              assert.equal(version(), id)
              if (id === 'green-2') {
                lateEntered.resolve(signal)
                await releaseLateAcquire.promise
              }
              const file = await open(filePath, 'wx+')
              try {
                await file.writeFile(JSON.stringify({ revision: version(), records: 1 }))
                actualFiles.set(id, file)
                actions.push([id, 'open index'])
                return file
              } catch (error) {
                await file.close()
                await rm(filePath, { force: true })
                throw error
              }
            },
            async release(file) {
              if (id === 'green-2') {
                lateReleasing.resolve(file)
                await releaseLateCleanup.promise
              }
              await file.close()
              await rm(filePath)
              actions.push([id, 'close index'])
            },
          })
          const index = JSON.parse(await readFile(filePath, 'utf8'))
          actions.push([id, 'project index'])
          startup.provide(Index, {
            summary() {
              assert.ok(indexFile.fd >= 0)
              return index
            },
          })
          if (id === 'green-1') throw failure

          const dispatch = await startup.acquire({
            async acquire(signal) {
              const indexed = JSON.parse(await readFile(filePath, 'utf8'))
              assert.deepEqual(indexed, { revision: id, records: 1 })
              if (id === 'green-3') {
                preparingFinal.resolve(signal)
                await publishFinal.promise
              }
              const work = () => indexed
              sockets.on('dispatch', work)
              actions.push([id, 'open dispatch'])
              return { work, indexed }
            },
            release({ work }) {
              sockets.off('dispatch', work)
              actions.push([id, 'close dispatch'])
            },
          })
          startup.provide(Dispatch, {
            revision() {
              assert.ok(sockets.listeners('dispatch').includes(dispatch.work))
              return dispatch.indexed.revision
            },
          })
        })
        const routes = ctx.use(Routes)
        routes.get('/index-info', priority, (_, scope) => scope.use(Index).summary())
        routes.get('/search', priority, async (hold, scope) => {
          const read = () => ({
            sql: scope.use(Catalog).read(),
            index: scope.use(Index).summary().revision,
            dispatch: scope.use(Dispatch).revision(),
          })
          const before = read()
          if (hold) {
            oldEntered.resolve(before)
            await oldResume.promise
          }
          return { before, after: read() }
        })
      },
    )
    return defineComponent(
      { name: name + ' coordinator', requires: [Routes], children: [Worker] },
      (ctx) => {
        ctx.spawn(Worker, name === 'blue' ? 'blue-1' : 'green-' + ++greenEpoch)
      },
    )
  }

  const Blue = bundle('blue', 1)
  const Green = bundle('green', 9)
  const runtime = createLifecycleRuntime({
    roots: [Healthy, Blue, Green, Unrelated],
    traceLifecycle: true,
  })
  const routes = runtime.bind(Routes)
  const http = await openBlueGreenRouter((path, hold) => routes.get(path, 0, hold))
  const live = []
  const pending = []
  function install(component, instance) {
    const handle = runtime.install(component, undefined, { instance })
    live.push(handle)
    return handle
  }
  const row = (id) => ({ sql: id, index: id, dispatch: id })
  const serving = (id) => ({ status: 200, body: { before: row(id), after: row(id) } })
  async function observe(label, id) {
    assert.deepEqual(await http.get(health), healthy)
    assert.deepEqual(await http.get('/index-info'), { status: 200, body: { revision: id, records: 1 } })
    assert.deepEqual(await http.get('/search'), serving(id))
    trace.push(...runtime.takeLifecycleTrace())
    const { instances, cleanupFailures } = runtime.inspect()
    assert.deepEqual(cleanupFailures, [])
    checkpoints[label] = { after: trace.length, revision: id, instances }
  }
  function operations(id) {
    return actions.filter(([generation]) => generation === id).map(([, action]) => action)
  }
  try {
    install(Healthy, 251)
    const blue = install(Blue, 252)
    await runtime.settle()
    await observe('blue', 'blue-1')
    const old = http.get('/search?hold')
    pending.push(old)
    assert.deepEqual(await Promise.race([oldEntered.promise, old]), row('blue-1'))

    const green = install(Green, 253)
    await runtime.settle()
    assert.equal(
      runtime.inspect().instances.find(({ component }) => component === 'green search bundle').failure,
      failure,
    )
    assert.deepEqual(operations('green-1'), [
      'open db',
      'open index',
      'project index',
      'close index',
      'close db',
    ])
    assert.equal(actualFiles.get('green-1').fd, -1)
    await observe('middle projection failed', 'blue-1')

    let firstRestartDone = false
    const restart = runtime.restart(green).finally(() => {
      firstRestartDone = true
    })
    pending.push(restart)
    const signal = await Promise.race([lateEntered.promise, restart.then(() => null)])
    assert.ok(signal)
    await observe('child index pending', 'blue-1')
    assert.equal((await http.get('/metrics')).status, 404)
    install(Unrelated, 254)
    assert.deepEqual(await http.get('/metrics'), { status: 200, body: { count: 17 } })
    assert.ok(
      runtime
        .inspect()
        .instances.some(
          ({ component, phase }) => component === 'green search bundle' && phase === 'starting',
        ),
    )
    let supersedingRestartDone = false
    const supersede = runtime.restart(green).finally(() => {
      supersedingRestartDone = true
    })
    pending.push(supersede)
    assert.equal(signal.aborted, true)
    assert.equal(obsoleteScopeAborted, true)
    assert.equal(greenEpoch, 2)
    releaseLateAcquire.resolve()
    const lateFile = await Promise.race([lateReleasing.promise, supersede.then(() => null)])
    assert.equal(lateFile, actualFiles.get('green-2'))
    assert.ok(lateFile.fd >= 0)
    assert.deepEqual(operations('green-2'), ['open db', 'open index'])
    assert.equal(greenEpoch, 2)
    await observe('compensating obsolete index', 'blue-1')
    assert.equal(firstRestartDone, false)
    assert.equal(supersedingRestartDone, false)
    releaseLateCleanup.resolve()

    assert.ok(await Promise.race([preparingFinal.promise, supersede.then(() => null)]))
    assert.equal(lateFile.fd, -1)
    assert.deepEqual(operations('green-2'), ['open db', 'open index', 'close index', 'close db'])
    assert.deepEqual(operations('green-3'), ['open db', 'open index', 'project index'])
    await observe('both public services still staged', 'blue-1')
    assert.equal(firstRestartDone, false)
    assert.equal(supersedingRestartDone, false)
    publishFinal.resolve()
    await Promise.all([restart, supersede])
    await observe('both public services replaced', 'green-3')
    assert.deepEqual(await http.get('/metrics'), { status: 200, body: { count: 17 } })
    assert.deepEqual(operations('green-3'), ['open db', 'open index', 'project index', 'open dispatch'])

    const retireBlue = runtime.dispose(blue)
    pending.push(retireBlue)
    assert.deepEqual(operations('blue-1'), ['open db', 'open index', 'project index', 'open dispatch'])
    await observe('old route pin retained', 'green-3')
    oldResume.resolve()
    assert.deepEqual(await old, serving('blue-1'))
    await retireBlue
    assert.deepEqual(operations('blue-1').slice(-3), ['close dispatch', 'close index', 'close db'])
    for (const handle of live.toReversed()) await runtime.dispose(handle)
    trace.push(...runtime.takeLifecycleTrace())
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
    assert.deepEqual(operations('green-3').slice(-3), ['close dispatch', 'close index', 'close db'])
    assert.equal(sockets.listenerCount('dispatch'), 0)
    const initial = checkpoints.blue
    const lookup = (checkpoint, name) => {
      const found = checkpoint.instances.find(({ component }) => component === name)
      assert.ok(found, `Missing ${name}.`)
      return found.generation
    }
    const expectedBlue = lookup(initial, 'blue search bundle')
    const heldCall = at(
      trace,
      (event, offset) =>
        event.kind === 'call' && event.owner === expectedBlue && offset >= initial.after,
      'held Blue call',
    )
    const held = trace[heldCall]
    assert.deepEqual(
      new Set(held.pins),
      new Set([expectedBlue, lookup(initial, 'blue coordinator'), lookup(initial, 'unrelated health')]),
    )
    const ack = at(trace, (event) => event.kind === 'ack' && event.call === held.call, 'held Blue ack')
    const blueFinish = at(
      trace,
      (event) => event.kind === 'finish' && event.generation === expectedBlue,
      'Blue finish',
    )
    assert.ok(checkpoints['old route pin retained'].after <= ack && ack < blueFinish)

    const stage = (checkpoint) => lookup(checkpoints[checkpoint], 'green search bundle')
    const fault = trace[at(trace, ({ kind }) => kind === 'fault', 'actual middle failure')]
    const stages = {
      blue: expectedBlue,
      failed: fault.generation,
      obsolete: stage('child index pending'),
      replacement: stage('both public services still staged'),
    }
    assert.equal(trace.filter(({ kind }) => kind === 'fault').length, 1)
    assert.ok(
      !trace.some(
        ({ kind, generation }) =>
          kind === 'publish' && [stages.failed, stages.obsolete].includes(generation),
      ),
    )
    const close = at(
      trace,
      (event) => event.kind === 'close' && event.generations.includes(stages.obsolete),
      'obsolete child close',
    )
    const leaseAction = (generation, ticket, action) => (event) =>
      event.kind === 'startup' &&
      event.generation === generation &&
      event.ticket === ticket &&
      event.action === action
    const firstPending = at(trace, leaseAction(stages.obsolete, 0, 'start'), 'first acquisition start')
    const finalPending = at(
      trace,
      leaseAction(stages.replacement, 2, 'start'),
      'final acquisition start',
    )
    const reserve =
      trace[
        at(
          trace,
          (event) =>
            event.kind === 'startup-lease' &&
            event.generation === stages.obsolete &&
            event.ticket === 1,
          'index acquisition reservation',
        )
      ]
    const late = at(trace, leaseAction(stages.obsolete, 1, 'acquired'), 'obsolete late lease')
    assert.ok(close < late)
    assert.ok(!trace.some(leaseAction(stages.obsolete, 1, 'prepared')))
    const currentRefusal = at(
      trace,
      (event) =>
        event.kind === 'startup-job-end' && event.generation === stages.failed && !event.successful,
      'current scoped startup failure',
    )
    const prepared =
      trace[
        at(
          trace,
          (event) =>
            event.kind === 'startup-job-end' &&
            event.generation === stages.replacement &&
            event.successful,
          'final startup readiness',
        )
      ]
    const replacementPublish = at(
      trace,
      (event) => event.kind === 'publish' && event.generation === stages.replacement,
      'final bundle publication',
    )
    assert.ok(finalPending < replacementPublish)
    const freshToken =
      Math.max(...trace.flatMap((event) => ('token' in event ? [event.token] : []))) + 1
    const probes = [
      {
        index: currentRefusal + 1,
        event: { ...reserve, generation: stages.failed, ticket: 2, token: freshToken },
        reason: 'reserve dispatch work after the current startup job has failed',
      },
      {
        index: firstPending + 1,
        event: reserve,
        reason: 'reserve a dependent index lease while the database acquire is pending',
      },
      {
        index: close + 1,
        event: { ...reserve, ticket: 2, token: freshToken },
        reason: 'reserve another startup lease after closing the obsolete child',
      },
      {
        index: late + 1,
        event: { ...trace[late], action: 'prepared' },
        reason: 'prepare the index lease that arrived after cancellation',
      },
      {
        index: finalPending + 1,
        event: prepared,
        reason: 'finish startup readiness while its last acquisition is pending',
      },
      {
        index: finalPending + 1,
        event: { kind: 'publish', generation: stages.replacement },
        reason: 'publish the bundle before its dispatch lease and final provision',
      },
    ]
    return { trace, checkpoints, stages, held, actions, probes }
  } finally {
    oldResume.resolve()
    releaseLateAcquire.resolve()
    releaseLateCleanup.resolve()
    publishFinal.resolve()
    try {
      await Promise.allSettled(pending)
      for (const handle of live.toReversed()) await runtime.dispose(handle)
    } finally {
      await http.close()
      await rm(directory, { recursive: true, force: true })
    }
  }
}

export async function runMixedStructuredStartupEvidence(api) {
  const { createLifecycleRuntime, defineComponent, defineService, operation } = api
  const Status = defineService('mixed FIFO status', { count: operation() })
  const listeners = new EventEmitter()
  const scopeEntered = gate()
  const allowScope = gate()
  const actions = []
  let scopedLease
  function driver(name) {
    return {
      async acquire() {
        if (name === 'legacy-last') assert.ok(listeners.listeners('live').includes(scopedLease))
        const listener = () => name
        listeners.on('live', listener)
        actions.push(`open:${name}`)
        return listener
      },
      release(listener) {
        assert.ok(listeners.listeners('live').includes(listener))
        const prerequisiteIsLive = listeners.listeners('live').includes(scopedLease)
        listeners.off('live', listener)
        actions.push(`close:${name}`)
        if (name === 'legacy-last')
          assert.ok(prerequisiteIsLive, 'The trailing driver borrows the scoped lease through release.')
      },
    }
  }
  const Mixed = defineComponent({ name: 'mixed FIFO bundle', exports: [Status] }, (ctx) => {
    ctx.start(driver('legacy-first'))
    ctx.start(async (startup) => {
      scopedLease = await startup.acquire(driver('scoped'))
      scopeEntered.resolve()
      await allowScope.promise
      startup.provide(Status, { count: () => listeners.listenerCount('live') })
    })
    ctx.start(driver('legacy-last'))
  })
  const runtime = createLifecycleRuntime({ roots: [Mixed], traceLifecycle: true })
  const handle = runtime.install(Mixed, undefined)
  try {
    const joining = runtime.settle()
    const result = await Promise.race([
      scopeEntered.promise.then(() => 'started'),
      joining.then(() => 'settled'),
    ])
    assert.equal(result, 'started')
    assert.deepEqual(actions, ['open:legacy-first', 'open:scoped'])
    assert.equal(runtime.inspect().instances[0].phase, 'starting')
    allowScope.resolve()
    await joining
    assert.equal(runtime.inspect().instances[0].phase, 'active')
    assert.deepEqual(actions, ['open:legacy-first', 'open:scoped', 'open:legacy-last'])
    await runtime.dispose(handle)
    assert.deepEqual(actions, [
      'open:legacy-first',
      'open:scoped',
      'open:legacy-last',
      'close:legacy-last',
      'close:scoped',
      'close:legacy-first',
    ])
    assert.equal(listeners.listenerCount('live'), 0)
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
    const trace = runtime.takeLifecycleTrace()
    const starts = trace.filter((event) => event.kind === 'startup-job-start')
    assert.equal(starts.length, 3)
    assert.deepEqual(
      starts.map(({ job }) => job),
      [0, 1, 2],
    )
    const [first, scoped, last] = starts
    assert.ok(
      trace.indexOf(first) < trace.indexOf(scoped) && trace.indexOf(scoped) < trace.indexOf(last),
    )
    const probes = [
      {
        index: trace.indexOf(scoped) + 1,
        event: last,
        reason: 'start the trailing legacy driver while the scoped job is running',
      },
    ]
    return { trace, actions, probes }
  } finally {
    allowScope.resolve()
    await runtime.dispose(handle)
  }
}

export async function runLeaseFreeStructuredStartupEvidence(api) {
  const { createLifecycleRuntime, defineComponent, defineService } = api
  const Config = defineService('lease-free config', {})
  const Index = defineService('lease-free index', {})
  const betweenTasks = gate()
  const resume = gate()

  const Loader = defineComponent(
    { name: 'lease-free startup', exports: [Config, Index] },
    (ctx, complete) => {
      ctx.start(async (startup) => {
        await Promise.resolve()
        startup.provide(Config)
      })
      ctx.start(async (startup) => {
        if (!complete) return
        betweenTasks.resolve()
        await resume.promise
        startup.provide(Index)
      })
    },
  )
  const runtime = createLifecycleRuntime({ roots: [Loader], traceLifecycle: true })
  const incomplete = runtime.install(Loader, false)
  let complete
  try {
    await runtime.settle()
    const failed = runtime.inspect().instances[0]
    assert.equal(failed.phase, 'failed')
    assert.match(failed.failure.message, /omitted a provision/)
    await runtime.dispose(incomplete)

    complete = runtime.install(Loader, true)
    const settling = runtime.settle()
    assert.equal(
      await Promise.race([betweenTasks.promise.then(() => 'staged'), settling.then(() => 'settled')]),
      'staged',
    )
    const staging = runtime.inspect().instances[0]
    assert.equal(staging.phase, 'starting')
    resume.resolve()
    await settling
    assert.equal(runtime.inspect().instances[0].phase, 'active')
    await runtime.dispose(complete)

    const trace = runtime.takeLifecycleTrace()
    assert.ok(trace.every(({ kind }) => kind !== 'startup-lease' && kind !== 'startup'))
    const fault = at(
      trace,
      (event) => event.kind === 'fault',
      'completed queue missing a declared provision',
    )
    const second = at(
      trace,
      (event) =>
        event.kind === 'startup-job-start' &&
        event.generation === staging.generation &&
        event.job === 1,
      'second lease-free startup scope starts',
    )
    const probes = [
      {
        index: fault,
        event: { kind: 'startup-done', generation: trace[fault].generation },
        reason: 'finish a successful startup queue with a missing declared provision',
      },
      {
        index: second + 1,
        event: { kind: 'publish', generation: staging.generation },
        reason: 'publish the first staged service before a later startup scope returns',
      },
    ]
    return { trace, probes }
  } finally {
    resume.resolve()
    await runtime.dispose(incomplete)
    if (complete) await runtime.dispose(complete)
  }
}
