import assert from 'node:assert/strict'
import { EventEmitter } from 'node:events'

const absent = { kind: 'absent' }

function at(trace, predicate) {
  const offset = trace.findIndex(predicate)
  assert.ok(offset >= 0, 'Missing failure lifecycle event.')
  return offset
}

export async function runScopedFailureEvidence(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService, operation } = api
  const First = defineService('failure catalog', { read: operation() })
  const Second = defineService('failure index', { read: operation() })
  const DraftFirst = defineService('failure catalog draft', { read: callback() })
  const DraftSecond = defineService('failure index draft', { read: callback() })
  const providerName = 'failure dependency'
  const preferredName = 'preferred failure dependency'
  const consumerName = 'partially initialized consumer'
  const oldSlot = 101
  const consumerSlot = 102
  const preferredSlot = 103
  const fault = new Error('fixed rejection after provisioning both drafts')

  function defineProvider(name, priority) {
    return defineComponent(
      {
        name,
        exports: [
          { service: First, priority },
          { service: Second, priority },
        ],
      },
      (ctx) => {
        ctx.provide(First, { read: () => name })
        ctx.provide(Second, { read: () => name })
      },
    )
  }

  const Provider = defineProvider(providerName, 0)
  const Preferred = defineProvider(preferredName, 9)
  const Consumer = defineComponent(
    { name: consumerName, requires: [First, Second], exports: [DraftFirst, DraftSecond] },
    (ctx, audit) => {
      assert.ok(ctx.has(First))
      assert.ok(ctx.has(Second))
      ctx.acquire({
        acquire() {
          const listener = () => {}
          audit.listeners.on('refresh', listener)
          audit.acquired.push(listener)
          return listener
        },
        release(listener) {
          assert.ok(audit.listeners.listeners('refresh').includes(listener))
          audit.listeners.off('refresh', listener)
          audit.released.push(listener)
        },
      })
      ctx.provide(DraftFirst)
      ctx.use(DraftFirst).read(() => {
        audit.calls.push('catalog')
        return 'catalog draft'
      })
      ctx.provide(DraftSecond)
      ctx.use(DraftSecond).read(() => {
        audit.calls.push('index')
        return 'index draft'
      })
      throw fault
    },
  )
  const newRuntime = () =>
    createLifecycleRuntime({ roots: [Provider, Consumer, Preferred], traceLifecycle: true })

  async function run(mode) {
    const runtime = newRuntime()
    const audit = { listeners: new EventEmitter(), acquired: [], released: [], calls: [] }
    const unrelated = () => {}
    audit.listeners.on('refresh', unrelated)
    const first = runtime.bind(DraftFirst)
    const second = runtime.bind(DraftSecond)
    const trace = []
    const handles = new Set()
    function install(component, config, instance) {
      const handle = runtime.install(component, config, { instance })
      handles.add(handle)
      return handle
    }
    async function dispose(handle) {
      await runtime.dispose(handle)
      handles.delete(handle)
    }
    function checkpoint() {
      trace.push(...runtime.takeLifecycleTrace())
      const { instances, cleanupFailures } = runtime.inspect()
      assert.deepEqual(cleanupFailures, [])
      return { after: trace.length, instances }
    }
    async function draftsWithdrawn(count) {
      assert.deepEqual(await first.read(undefined), absent)
      assert.deepEqual(await second.read(undefined), absent)
      assert.deepEqual(audit.calls, [])
      assert.equal(audit.acquired.length, count)
      assert.equal(new Set(audit.acquired).size, count)
      assert.deepEqual(audit.released, audit.acquired)
      assert.deepEqual(audit.listeners.listeners('refresh'), [unrelated])
    }

    try {
      const dependency = install(Provider, undefined, oldSlot)
      const consumerHandle = install(Consumer, audit, consumerSlot)
      await runtime.settle()
      await draftsWithdrawn(1)
      const initial = checkpoint()
      const [oldProvider, failed] = initial.instances
      assert.equal(oldProvider.phase, 'active')
      assert.equal(failed.phase, 'failed')
      assert.equal(failed.failure, fault)

      await runtime.settle()
      await runtime.settle()
      await draftsWithdrawn(1)
      const unchanged = checkpoint()
      assert.deepEqual(unchanged.instances, initial.instances)
      assert.ok(!trace.slice(initial.after, unchanged.after).some(({ kind }) => kind === 'begin'))

      if (mode === 'priority') {
        install(Preferred, undefined, preferredSlot)
        await runtime.settle()
      } else {
        await runtime.restart(mode === 'explicit' ? consumerHandle : dependency)
      }
      await draftsWithdrawn(2)
      const retried = checkpoint()
      const nextFailure = retried.instances.find(({ component }) => component === consumerName)
      assert.equal(nextFailure.instance, failed.instance)
      assert.equal(nextFailure.phase, 'failed')
      assert.equal(nextFailure.failure, fault)
      const chosenProvider = retried.instances.find(
        ({ component }) => component === (mode === 'priority' ? preferredName : providerName),
      )
      assert.equal(chosenProvider.phase, 'active')
      const incumbent = retried.instances.find(({ instance }) => instance === oldProvider.instance)
      if (mode === 'restart') {
        assert.equal(chosenProvider.instance, oldProvider.instance)
        assert.deepEqual(chosenProvider.scope, oldProvider.scope)
        assert.notEqual(chosenProvider.generation, oldProvider.generation)
      } else {
        assert.deepEqual(incumbent, oldProvider)
        assert.ok(
          !trace.some(
            (event) => event.kind === 'close' && event.generations.includes(oldProvider.generation),
          ),
        )
      }

      await runtime.settle()
      await dispose(consumerHandle)
      const recovered = checkpoint()
      assert.deepEqual(
        recovered.instances,
        retried.instances.filter(({ instance }) => instance !== failed.instance),
      )
      for (const handle of [...handles].reverse()) await dispose(handle)
      await draftsWithdrawn(2)
      const finished = checkpoint()
      assert.deepEqual(finished.instances, [])
      const captured = trace.filter(
        (event) => event.kind === 'begin' && event.instance === failed.instance,
      )
      assert.equal(captured.length, 2)
      const dependencyServices = trace
        .filter((event) => event.kind === 'provide' && event.generation === oldProvider.generation)
        .map(({ service }) => service)
      assert.equal(new Set(dependencyServices).size, 2)
      assert.deepEqual(
        captured.map(({ view }) => view),
        [oldProvider, chosenProvider].map(({ generation }) =>
          dependencyServices.map((service) => [service, generation]),
        ),
      )
      const attempts = captured.map(({ generation, view }) => {
        const begin = at(trace, (event) => event.kind === 'begin' && event.generation === generation)
        const fault = at(trace, (event) => event.kind === 'fault' && event.generation === generation)
        const close = at(trace, (event) => event.kind === 'close' && event.generation === generation)
        const finish = at(trace, (event) => event.kind === 'finish' && event.generation === generation)
        assert.ok(begin < fault && fault < close && close < finish)
        assert.deepEqual(trace[close].generations, [generation])
        const episode = trace.filter((event) => event.generation === generation)
        const provisions = episode
          .filter(({ kind }) => kind === 'provide')
          .map(({ service }) => service)
        const ownership = episode.filter(({ kind }) => kind === 'own')
        assert.deepEqual(
          ownership.map(({ resource }) => resource),
          ['sync-resource', 'registry', 'registry'],
        )
        assert.deepEqual(
          ownership.slice(1).map(({ binding }) => binding),
          provisions.map((service) => [service, generation]),
        )
        const tokens = ownership.map(({ token }) => token)
        assert.deepEqual(
          episode.filter(({ kind }) => kind === 'undo').map(({ token }) => token),
          tokens.toReversed(),
        )
        assert.ok(!episode.some(({ kind }) => kind === 'publish'))
        return { generation, view, begin, fault, close, finish, provisions, tokens }
      })
      const drafts = attempts[0].provisions
      assert.equal(new Set(drafts).size, 2)
      assert.deepEqual(attempts[1].provisions, drafts)
      assert.equal(trace.filter(({ kind }) => kind === 'fault').length, 2)
      const trigger = at(trace, (event) =>
        mode === 'priority'
          ? event.kind === 'root' && event.root === preferredSlot
          : event.kind === 'request' &&
            event.action === 'restart' &&
            event.instance === (mode === 'explicit' ? failed.instance : oldProvider.instance),
      )
      assert.ok(unchanged.after <= trigger && trigger < attempts[1].begin)
      return {
        trace,
        consumer: failed.instance,
        oldProvider,
        chosenProvider,
        drafts,
        attempts,
        trigger,
        checkpoints: { initial, unchanged, retried, recovered, finished },
      }
    } finally {
      for (const handle of [...handles].reverse()) await dispose(handle)
      audit.listeners.off('refresh', unrelated)
    }
  }

  async function assembleProvider() {
    const runtime = newRuntime()
    const handle = runtime.install(Provider, undefined, { instance: oldSlot })
    try {
      await runtime.settle()
      const { instances, cleanupFailures } = runtime.inspect()
      assert.deepEqual(cleanupFailures, [])
      assert.equal(instances.length, 1)
      assert.equal(instances[0].phase, 'active')
      const prefix = runtime.takeLifecycleTrace()
      await runtime.dispose(handle)
      assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
      return { trace: [...prefix, ...runtime.takeLifecycleTrace()], settled: prefix.length, instances }
    } finally {
      await runtime.dispose(handle)
    }
  }

  const restart = await run('restart')
  const assembly = await assembleProvider()
  assert.deepEqual(assembly.trace[0], restart.trace[0])
  assert.deepEqual(assembly.instances[0].scope, restart.checkpoints.recovered.instances[0].scope)
  return {
    restart: { ...restart, assembly },
    priority: await run('priority'),
    explicit: await run('explicit'),
  }
}

export async function runScopedSupersededFailureEvidence(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService, operation } = api
  const Catalog = defineService('async failure catalog', { read: operation() })
  const Index = defineService('async failure index', { read: operation() })
  const Draft = defineService('async catalog draft', { read: callback() })
  const Preview = defineService('async index draft', { read: callback() })
  const names = {
    old: 'incumbent async catalog',
    stable: 'stable async index',
    preferred: 'preferred async catalog',
    consumer: 'async failed consumer',
  }
  const Old = defineComponent({ name: names.old, exports: [Catalog] }, (ctx) => {
    ctx.provide(Catalog, { read: () => 'incumbent' })
  })
  const Stable = defineComponent({ name: names.stable, exports: [Index] }, (ctx) => {
    ctx.provide(Index, { read: () => 'stable' })
  })
  const Preferred = defineComponent(
    { name: names.preferred, exports: [{ service: Catalog, priority: 9 }] },
    (ctx) => ctx.provide(Catalog, { read: () => 'preferred' }),
  )
  const gates = Array.from({ length: 2 }, () => ({
    entered: Promise.withResolvers(),
    result: Promise.withResolvers(),
  }))
  const obsoleteError = new Error('obsolete catalog startup rejected')
  const currentError = new Error('current catalog startup rejected')
  const listeners = new EventEmitter()
  const baseline = () => {}
  listeners.on('update', baseline)
  const acquired = []
  const released = []
  let activations = 0
  let rejectedDriverReleases = 0
  const Consumer = defineComponent(
    { name: names.consumer, requires: [Catalog, Index], exports: [Draft, Preview] },
    (ctx) => {
      const attempt = activations++
      const gate = gates[attempt]
      assert.ok(gate, 'The saved failure must suppress another activation.')
      ctx.provide(Draft)
      ctx.use(Draft).read(() => 'catalog draft')
      ctx.provide(Preview)
      ctx.use(Preview).read(() => 'index draft')
      ctx.start({
        async acquire() {
          const listener = () => {}
          listeners.on('update', listener)
          acquired.push(listener)
          return listener
        },
        release(listener) {
          assert.ok(listeners.listeners('update').includes(listener))
          listeners.off('update', listener)
          released.push(listener)
        },
      })
      ctx.start({
        acquire(signal) {
          gate.entered.resolve(signal)
          return gate.result.promise
        },
        release() {
          rejectedDriverReleases++
        },
      })
    },
  )
  const runtime = createLifecycleRuntime({
    roots: [Old, Stable, Consumer, Preferred],
    traceLifecycle: true,
  })
  const trace = []
  const live = new Set()
  function install(component, instance) {
    const handle = runtime.install(component, undefined, { instance })
    live.add(handle)
    return handle
  }
  async function dispose(handle) {
    await runtime.dispose(handle)
    live.delete(handle)
  }
  function checkpoint() {
    trace.push(...runtime.takeLifecycleTrace())
    const { instances, cleanupFailures } = runtime.inspect()
    assert.deepEqual(cleanupFailures, [])
    return { after: trace.length, instances }
  }
  function find(checkpoint, name) {
    const instance = checkpoint.instances.find(({ component }) => component === name)
    assert.ok(instance)
    return instance
  }
  async function driverStarted(index) {
    const signal = await Promise.race([gates[index].entered.promise, runtime.settle().then(() => null)])
    assert.ok(signal, 'Startup must reach its terminal driver before settling.')
    assert.equal(signal.aborted, false)
    return signal
  }
  async function stagedDraftsAbsent() {
    assert.deepEqual(await runtime.bind(Draft).read(undefined), absent)
    assert.deepEqual(await runtime.bind(Preview).read(undefined), absent)
  }

  let consumerHandle
  try {
    install(Old, 111)
    install(Stable, 112)
    consumerHandle = install(Consumer, 113)
    const oldSignal = await driverStarted(0)
    await stagedDraftsAbsent()
    const starting = checkpoint()
    const oldProvider = find(starting, names.old)
    const stableProvider = find(starting, names.stable)
    const first = find(starting, names.consumer)
    assert.equal(first.phase, 'starting')
    assert.deepEqual(listeners.listeners('update'), [baseline, acquired[0]])

    install(Preferred, 114)
    const superseded = checkpoint()
    const preferred = find(superseded, names.preferred)
    const draining = find(superseded, names.consumer)
    assert.equal(preferred.phase, 'active')
    assert.equal(draining.generation, first.generation)
    assert.equal(draining.phase, 'draining')
    assert.equal(draining.failure, undefined)
    assert.equal(oldSignal.aborted, true)
    assert.equal(activations, 1)
    assert.deepEqual(listeners.listeners('update'), [baseline, acquired[0]])
    await stagedDraftsAbsent()

    gates[0].result.reject(obsoleteError)
    const currentSignal = await driverStarted(1)
    await stagedDraftsAbsent()
    const replacement = checkpoint()
    const second = find(replacement, names.consumer)
    assert.equal(second.instance, first.instance)
    assert.notEqual(second.generation, first.generation)
    assert.equal(second.phase, 'starting')
    assert.equal(second.failure, undefined)
    assert.deepEqual(released, [acquired[0]])
    assert.notEqual(acquired[0], acquired[1])
    assert.deepEqual(listeners.listeners('update'), [baseline, acquired[1]])

    gates[1].result.reject(currentError)
    await runtime.settle()
    assert.equal(currentSignal.aborted, true)
    await stagedDraftsAbsent()
    const failed = checkpoint()
    const failure = find(failed, names.consumer)
    assert.equal(failure.phase, 'failed')
    assert.equal(failure.failure, currentError)
    assert.equal(find(failed, names.old).phase, 'active')
    assert.equal(find(failed, names.stable).generation, stableProvider.generation)
    assert.equal(find(failed, names.stable).phase, 'active')
    assert.equal(find(failed, names.preferred).generation, preferred.generation)
    assert.deepEqual(released, acquired)
    assert.deepEqual(listeners.listeners('update'), [baseline])
    assert.equal(rejectedDriverReleases, 0)

    await runtime.settle()
    const unchanged = checkpoint()
    assert.deepEqual(unchanged.instances, failed.instances)
    assert.equal(activations, 2)
    await dispose(consumerHandle)
    for (const handle of [...live].reverse()) await dispose(handle)
    const finished = checkpoint()
    assert.deepEqual(finished.instances, [])

    const service = (provider) =>
      trace[at(trace, (event) => event.kind === 'provide' && event.generation === provider.generation)]
        .service
    const ticket = 1
    const preparedTicket = 0
    const attempts = [first, second].map(({ generation }) => {
      const is = (kind) => (event) => event.kind === kind && event.generation === generation
      const begin = at(trace, is('begin'))
      const started = at(trace, is('starting'))
      const driverRefused = at(
        trace,
        (event) => is('startup')(event) && event.action === 'refused' && event.ticket === ticket,
      )
      const close = at(trace, is('close'))
      const finish = at(trace, is('finish'))
      const fault = trace.findIndex(is('fault'))
      const episode = trace.filter((event) => event.generation === generation)
      const provisions = episode.filter(({ kind }) => kind === 'provide').map(({ service }) => service)
      assert.deepEqual(
        episode.filter(({ kind }) => kind === 'startup').map(({ ticket, action }) => [ticket, action]),
        [
          [preparedTicket, 'start'],
          [preparedTicket, 'acquired'],
          [preparedTicket, 'prepared'],
          [ticket, 'start'],
          [ticket, 'refused'],
          [preparedTicket, 'claim'],
          [preparedTicket, 'released'],
        ],
      )
      const ownership = episode.filter(({ kind }) => kind === 'own' || kind === 'startup-lease')
      assert.deepEqual(
        ownership.map(({ kind, resource }) => (kind === 'startup-lease' ? 'startup' : resource)),
        ['registry', 'registry', 'startup', 'startup'],
      )
      const tokens = ownership.map(({ token }) => token)
      assert.deepEqual(
        episode.filter(({ kind }) => kind === 'undo').map(({ token }) => token),
        tokens.toReversed(),
      )
      assert.ok(!episode.some(({ kind }) => kind === 'publish'))
      assert.ok(begin < started && started < driverRefused && driverRefused < finish)
      return {
        generation,
        view: trace[begin].view,
        begin,
        started,
        driverRefused,
        fault,
        close,
        finish,
        provisions,
        tokens,
      }
    })
    const [obsolete, current] = attempts
    assert.equal(obsolete.fault, -1)
    assert.ok(obsolete.close < obsolete.driverRefused)
    assert.ok(current.driverRefused < current.fault && current.fault < current.close)
    assert.deepEqual(
      attempts.map(({ view }) => view),
      [
        [
          [service(oldProvider), oldProvider.generation],
          [service(stableProvider), stableProvider.generation],
        ],
        [
          [service(oldProvider), preferred.generation],
          [service(stableProvider), stableProvider.generation],
        ],
      ],
    )
    const drafts = obsolete.provisions
    assert.equal(new Set(drafts).size, 2)
    assert.deepEqual(current.provisions, drafts)
    assert.equal(trace.filter(({ kind }) => kind === 'fault').length, 1)
    const trigger = at(
      trace,
      (event) => event.kind === 'publish' && event.generation === preferred.generation,
    )
    assert.ok(obsolete.started < trigger && trigger < obsolete.close && obsolete.finish < current.begin)
    return {
      trace,
      consumer: first.instance,
      oldProvider,
      stableProvider,
      preferred,
      attempts,
      trigger,
      drafts,
      ticket,
      preparedTicket,
      checkpoints: { starting, superseded, replacement, failed, unchanged, finished },
    }
  } finally {
    try {
      const stopping = consumerHandle && runtime.dispose(consumerHandle)
      for (const gate of gates) gate.result.resolve()
      await stopping
      for (const handle of [...live].reverse()) await dispose(handle)
    } finally {
      listeners.off('update', baseline)
    }
  }
}

export async function runScopedPendingFailureRestartEvidence(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService } = api
  const Draft = defineService('pending failure draft route', { read: callback() })
  const firstCleanup = Promise.withResolvers()
  const finishCleanup = Promise.withResolvers()
  const listeners = new EventEmitter()
  const baseline = () => {}
  listeners.on('refresh', baseline)
  const fault = new Error('fixed rejection during pending-restart fixture')
  const acquired = []
  const released = []
  const releaseStarted = []
  const Worker = defineComponent({ name: 'pending failure restart', exports: [Draft] }, (ctx) => {
    ctx.acquire({
      acquire() {
        assert.deepEqual(listeners.listeners('refresh'), [baseline])
        const listener = () => {}
        const attempt = acquired.length
        listeners.on('refresh', listener)
        acquired.push(listener)
        return { listener, attempt }
      },
      async release({ listener, attempt }) {
        releaseStarted.push(attempt)
        if (attempt === 0) {
          firstCleanup.resolve(true)
          await finishCleanup.promise
        }
        assert.deepEqual(listeners.listeners('refresh'), [baseline, listener])
        listeners.off('refresh', listener)
        released.push(listener)
      },
    })
    ctx.provide(Draft)
    ctx.use(Draft).read(() => 'unpublished')
    throw fault
  })

  const runtime = createLifecycleRuntime({ roots: [Worker], traceLifecycle: true })
  const handle = runtime.install(Worker, undefined, { instance: 129 })
  const { read } = runtime.bind(Draft)
  try {
    assert.equal(await Promise.race([firstCleanup.promise, runtime.settle().then(() => false)]), true)
    const [old] = runtime.inspect().instances
    assert.equal(old.phase, 'draining')
    assert.equal(old.failure, fault)
    assert.deepEqual(await read(undefined), absent)
    assert.deepEqual(listeners.listeners('refresh'), [baseline, acquired[0]])

    let restartSettled = false
    const restarting = runtime.restart(handle).then(() => {
      restartSettled = true
    })
    const [pendingState] = runtime.inspect().instances
    assert.equal(pendingState.generation, old.generation)
    assert.equal(pendingState.phase, 'draining')
    assert.equal(pendingState.failure, undefined)
    await Promise.resolve()
    assert.equal(restartSettled, false)
    assert.equal(acquired.length, 1)
    assert.deepEqual(released, [])
    assert.deepEqual(releaseStarted, [0])
    assert.deepEqual(listeners.listeners('refresh'), [baseline, acquired[0]])

    finishCleanup.resolve()
    await restarting
    const [failedAgain] = runtime.inspect().instances
    assert.equal(failedAgain.phase, 'failed')
    assert.equal(failedAgain.instance, old.instance)
    assert.equal(failedAgain.failure, fault)
    assert.deepEqual(await read(undefined), absent)
    assert.deepEqual(listeners.listeners('refresh'), [baseline])
    assert.deepEqual(releaseStarted, [0, 1])
    assert.equal(new Set(acquired).size, 2)
    assert.deepEqual(released, acquired)
    await runtime.dispose(handle)
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })

    const trace = runtime.takeLifecycleTrace()
    const pending = at(
      trace,
      (event) =>
        event.kind === 'request' && event.action === 'restart' && event.instance === old.instance,
    )
    const firstFinish = at(
      trace,
      (event) => event.kind === 'finish' && event.generation === old.generation,
    )
    const begins = trace.filter((event) => event.kind === 'begin' && event.instance === old.instance)
    assert.equal(begins.length, 2)
    const [first, second] = begins
    assert.deepEqual(second.view, first.view)
    assert.notEqual(first.generation, second.generation)
    const secondBegin = trace.indexOf(second)
    const resource = trace.find(
      (event) =>
        event.kind === 'own' &&
        event.resource === 'sync-resource' &&
        event.generation === old.generation,
    )
    assert.ok(resource)
    const firstClaim = at(
      trace,
      (event) =>
        event.kind === 'claim' && event.generation === old.generation && event.token === resource.token,
    )
    const firstUndo = at(
      trace,
      (event) =>
        event.kind === 'undo' && event.generation === old.generation && event.token === resource.token,
    )
    assert.ok(
      firstClaim < pending &&
        pending < firstUndo &&
        firstUndo < firstFinish &&
        firstFinish < secondBegin,
    )
    const projected = ({ generation }) =>
      trace
        .filter((event) => event.generation === generation)
        .flatMap((event) => {
          if (event.kind === 'provide') return [['stage', event.service]]
          if (event.kind === 'fault') return [['fail']]
          return []
        })
    const tape = projected(first)
    assert.deepEqual(
      tape.map(([op]) => op),
      ['stage', 'fail'],
    )
    assert.deepEqual(projected(second), tape)
    assert.ok(!trace.some(({ kind }) => kind === 'publish'))
    return { trace, pending, firstFinish, secondBegin, firstClaim, firstUndo, begins, tape }
  } finally {
    finishCleanup.resolve()
    try {
      await runtime.dispose(handle)
    } finally {
      listeners.off('refresh', baseline)
    }
  }
}
