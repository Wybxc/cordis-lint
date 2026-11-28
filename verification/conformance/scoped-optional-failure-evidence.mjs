import assert from 'node:assert/strict'
import { EventEmitter } from 'node:events'

export async function runScopedOptionalFailureEvidence(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService, operation } = api

  const Routes = defineService('failure HTTP router', { get: callback() })
  const Search = defineService('failure optional index', { search: operation(), lookup: callback() })
  const Draft = defineService('unpublished draft status', { read: callback() })
  const Router = defineComponent({ name: 'stable router', exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
    ctx.use(Routes).get('/healthz', () => 'healthy')
  })
  function index(name, priority) {
    return defineComponent({ name, exports: [{ service: Search, priority }] }, (ctx, label) => {
      ctx.provide(Search, { search: () => label })
      ctx.use(Search).lookup((_, scope) => scope.use(Search).search())
    })
  }
  const Local = index('local index', 1)
  const Preferred = index('preferred index', 9)
  const error = new Error('fixed failure after staging search draft')
  const events = new EventEmitter()
  const baseline = () => {}
  const acquired = []
  const released = []
  const appearances = []
  let routeCalls = 0
  events.on('change', baseline)
  const Failing = defineComponent(
    { name: 'failing search route', requires: [Routes], optional: [Search], exports: [Draft] },
    (ctx) => {
      const indexed = ctx.has(Search)
      appearances.push(indexed)
      ctx.acquire({
        acquire() {
          assert.deepEqual(events.listeners('change'), [baseline])
          const listener = () => {}
          events.on('change', listener)
          acquired.push(listener)
          return listener
        },
        release(listener) {
          assert.deepEqual(events.listeners('change'), [baseline, listener])
          events.off('change', listener)
          released.push(listener)
        },
      })
      ctx.provide(Draft)
      const inspect = (_, scope) => {
        routeCalls++
        return indexed ? scope.use(Search).search() : 'scan'
      }
      ctx.use(Routes).get('/search', inspect)
      ctx.use(Draft).read(inspect)
      throw error
    },
  )
  const runtime = createLifecycleRuntime({
    roots: [Router, Failing, Local, Preferred],
    traceLifecycle: true,
  })
  const live = new Set()
  const trace = []
  const checkpoints = {}
  function mount(component, config, instance) {
    const handle = runtime.install(component, config, { instance })
    live.add(handle)
    return handle
  }
  async function dispose(handle) {
    await runtime.dispose(handle)
    live.delete(handle)
  }
  const { get } = runtime.bind(Routes)
  const { read } = runtime.bind(Draft)
  const { lookup } = runtime.bind(Search)
  function find(point, component) {
    const instance = point.instances.find((item) => item.component === component)
    assert.ok(instance, `Missing ${component} at checkpoint ${point.after}.`)
    return instance
  }
  async function checkpoint(name, attempts, expectedSelection) {
    await runtime.settle()
    await runtime.settle()
    assert.deepEqual(await get('/healthz', undefined), { kind: 'value', value: 'healthy' })
    assert.deepEqual(await get('/search', undefined), { kind: 'absent' })
    assert.deepEqual(await read(undefined), { kind: 'absent' })
    const selected = await lookup(undefined)
    assert.deepEqual(selected, expectedSelection)
    assert.deepEqual(events.listeners('change'), [baseline])
    assert.equal(routeCalls, 0)
    assert.equal(acquired.length, attempts)
    assert.deepEqual(released, acquired)
    trace.push(...runtime.takeLifecycleTrace())
    const { instances, cleanupFailures } = runtime.inspect()
    const failed = instances.find(({ component }) => component === 'failing search route')
    assert.equal(failed.phase, 'failed')
    assert.equal(failed.failure, error)
    assert.deepEqual(cleanupFailures, [])
    const lastBegin = trace.findLast(
      (event) => event.kind === 'begin' && event.instance === failed.instance,
    )
    assert.ok(lastBegin)
    const state = {
      after: trace.length,
      instances,
      attempts,
      selected,
      captured: lastBegin.view,
      generation: lastBegin.generation,
    }
    checkpoints[name] = state
    return state
  }
  const absent = { kind: 'absent' }
  const conflict = { kind: 'conflict' }
  const local = { kind: 'value', value: 'local' }
  const preferred = { kind: 'value', value: 'preferred' }
  try {
    mount(Router, undefined, 221)
    const consumer = mount(Failing, undefined, 222)
    const missing = await checkpoint('missing', 1, absent)
    const router = find(missing, 'stable router')
    const instance = find(missing, 'failing search route').instance
    await checkpoint('unchangedMissing', 1, absent)
    const lower = mount(Local, 'local', 223)
    const low = await checkpoint('local', 2, local)
    const higher = mount(Preferred, 'preferred', 224)
    const high = await checkpoint('preferred', 3, preferred)
    const extraLower = mount(Local, 'redundant lower', 225)
    const loserAdded = await checkpoint('unchangedByLowerPublish', 3, preferred)
    assert.equal(
      loserAdded.instances.filter(
        ({ component, phase }) => component === 'local index' && phase === 'active',
      ).length,
      2,
    )
    await dispose(extraLower)
    await checkpoint('unchangedByLowerRetirement', 3, preferred)
    const extraHigher = mount(Preferred, 'equal preferred', 226)
    const tied = await checkpoint('tie', 4, conflict)
    assert.equal(
      tied.instances.filter(
        ({ component, phase }) => component === 'preferred index' && phase === 'active',
      ).length,
      2,
    )
    await checkpoint('unchangedTie', 4, conflict)
    await dispose(extraHigher)
    const resolved = await checkpoint('resolvedTie', 5, preferred)
    await dispose(higher)
    const fallback = await checkpoint('localFallback', 6, local)
    await dispose(lower)
    const gone = await checkpoint('gone', 7, absent)
    assert.deepEqual(appearances, [false, true, true, false, true, true, false])
    assert.equal(new Set(acquired).size, 7)

    const [required] = missing.captured
    const [searchKey] = low.captured[1]
    const requiredOnly = [required]
    const forProvider = (provider) => [required, [searchKey, provider.generation]]
    assert.equal(required[1], router.generation)
    assert.deepEqual(
      [missing, low, high, tied, resolved, fallback, gone].map(({ captured }) => captured),
      [
        requiredOnly,
        forProvider(find(low, 'local index')),
        forProvider(find(high, 'preferred index')),
        requiredOnly,
        forProvider(find(high, 'preferred index')),
        forProvider(find(low, 'local index')),
        requiredOnly,
      ],
    )
    assert.deepEqual(loserAdded.captured, high.captured)
    assert.ok(
      Object.values(checkpoints).every(
        (point) => find(point, 'stable router').generation === router.generation,
      ),
    )

    const attempts = trace.filter((event) => event.kind === 'begin' && event.instance === instance)
    assert.equal(attempts.length, 7)
    const structural = attempts.map(({ generation }) =>
      trace
        .filter((event) => event.generation === generation)
        .flatMap((event) => {
          if (event.kind === 'provide') return [['stage', event.service]]
          if (event.kind === 'own') return [['own', event.resource, event.binding?.[0]]]
          if (event.kind === 'fault') return [['fail']]
          return []
        }),
    )
    assert.deepEqual(
      structural,
      attempts.map(() => structural[0]),
    )
    assert.deepEqual(
      structural[0].map(([kind]) => kind),
      ['own', 'stage', 'own', 'own', 'fail'],
    )
    const failures = attempts.map(({ generation }) => {
      const episode = trace.filter((event) => event.generation === generation)
      const tokens = episode.filter(({ kind }) => kind === 'own').map(({ token }) => token)
      assert.deepEqual(
        episode.filter(({ kind }) => kind === 'undo').map(({ token }) => token),
        tokens.toReversed(),
      )
      assert.ok(!episode.some(({ kind }) => kind === 'publish'))
      const at = (kind) =>
        trace.findIndex((event) => event.kind === kind && event.generation === generation)
      const fault = at('fault')
      const close = at('close')
      const finish = at('finish')
      const begin = at('begin')
      assert.ok(0 <= begin && begin < fault && fault < close && close < finish)
      return { generation, begin, fault, close, finish, tokens }
    })
    await dispose(consumer)
    for (const handle of [...live].reverse()) await dispose(handle)
    trace.push(...runtime.takeLifecycleTrace())
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
    return {
      trace,
      checkpoints,
      attempts,
      failures,
      required,
      searchKey,
      consumer: instance,
      structuralTape: structural[0],
    }
  } finally {
    for (const handle of [...live].reverse()) await dispose(handle)
    events.off('change', baseline)
  }
}

export async function runScopedOptionalSupersededFailureEvidence(api) {
  const { callback, operation, defineService, defineComponent, createLifecycleRuntime } = api
  const Routes = defineService('optional startup route', { get: callback() })
  const Search = defineService('optional startup Search', { search: operation() })
  const Draft = defineService('optional startup draft', { status: callback() })
  const Router = defineComponent({ name: 'router', exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
    ctx.use(Routes).get('/healthz', () => 'healthy')
  })
  const Index = defineComponent({ name: 'optional index', exports: [Search] }, (ctx) => {
    ctx.provide(Search, { search: () => 'index' })
  })
  const gates = [0, 1].map(() => ({
    started: Promise.withResolvers(),
    result: Promise.withResolvers(),
  }))
  const obsoleteError = new Error('obsolete Search startup rejected')
  const currentError = new Error('current Search startup rejected')
  const event = new EventEmitter()
  const acquired = []
  const released = []
  const presence = []
  let unexpectedRelease = 0
  const Worker = defineComponent(
    { name: 'worker', requires: [Routes], optional: [Search], exports: [Draft] },
    (ctx) => {
      const gate = gates[presence.length]
      assert.ok(gate, 'The current failure should prevent an extra startup.')
      presence.push(ctx.has(Search))
      ctx.acquire({
        acquire() {
          assert.equal(event.listenerCount('open'), 0)
          const listener = () => {}
          event.on('open', listener)
          acquired.push(listener)
          return listener
        },
        release(listener) {
          event.off('open', listener)
          released.push(listener)
        },
      })
      ctx.provide(Draft)
      ctx.use(Routes).get('/draft', () => 'unpublished')
      ctx.start({
        acquire(signal) {
          gate.started.resolve(signal)
          return gate.result.promise
        },
        release() {
          unexpectedRelease++
        },
      })
    },
  )
  const runtime = createLifecycleRuntime({ roots: [Router, Index, Worker], traceLifecycle: true })
  const routes = runtime.bind(Routes)
  const draft = runtime.bind(Draft)
  const handles = []
  function install(component, slot) {
    const handle = runtime.install(component, undefined, { instance: slot })
    handles.push(handle)
    return handle
  }
  const trace = []
  function flush() {
    trace.push(...runtime.takeLifecycleTrace())
    return trace.length
  }
  function worker() {
    return runtime.inspect().instances.find(({ component }) => component === 'worker')
  }

  const checkpoints = {}
  let owner
  async function started(index) {
    const signal = await Promise.race([gates[index].started.promise, runtime.settle().then(() => null)])
    assert.ok(signal, 'The terminal startup driver must begin.')
    assert.equal(signal.aborted, false)
    return signal
  }

  try {
    install(Router, 231)
    owner = install(Worker, 232)
    const instance = worker().instance
    const old = await started(0)
    assert.equal(worker().phase, 'starting')
    assert.deepEqual(await routes.get('/draft', undefined), { kind: 'absent' })
    checkpoints.starting = flush()

    install(Index, 233)
    assert.equal(old.aborted, true)
    assert.equal(worker().phase, 'draining')
    assert.equal(worker().failure, undefined)
    assert.equal(event.listenerCount('open'), 1)
    checkpoints.superseded = flush()
    gates[0].result.reject(obsoleteError)

    const replacement = await started(1)
    assert.equal(worker().phase, 'starting')
    assert.equal(worker().failure, undefined)
    assert.equal(event.listenerCount('open'), 1)
    assert.deepEqual(released, [acquired[0]])
    checkpoints.replacement = flush()
    gates[1].result.reject(currentError)

    await runtime.settle()
    assert.equal(replacement.aborted, true)
    assert.equal(worker().phase, 'failed')
    assert.equal(worker().failure, currentError)
    assert.deepEqual(presence, [false, true])
    assert.equal(event.listenerCount('open'), 0)
    assert.deepEqual(released, acquired)
    assert.equal(unexpectedRelease, 0)
    assert.deepEqual(await routes.get('/draft', undefined), { kind: 'absent' })
    assert.deepEqual(await routes.get('/healthz', undefined), { kind: 'value', value: 'healthy' })
    assert.deepEqual(await draft.status(undefined), { kind: 'absent' })
    checkpoints.failed = flush()
    await runtime.dispose(owner)
    handles.splice(handles.indexOf(owner), 1)
    while (handles.length) await runtime.dispose(handles.pop())
    flush()
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })

    const begins = trace.filter((event) => event.kind === 'begin' && event.instance === instance)
    assert.equal(begins.length, 2)
    const [required] = begins[0].view
    const [searchKey, searchGeneration] = begins[1].view[1]
    assert.deepEqual(
      begins.map(({ view }) => view),
      [[required], [required, [searchKey, searchGeneration]]],
    )
    const attempts = begins.map(({ generation }) => {
      const at = (kind, action) => {
        const index = trace.findIndex(
          (event) =>
            event.kind === kind &&
            event.generation === generation &&
            (action === undefined || event.action === action),
        )
        assert.ok(index >= 0, `Missing ${kind} for optional generation ${generation}.`)
        return index
      }
      const provisions = trace.filter(
        (event) => event.kind === 'provide' && event.generation === generation,
      )
      assert.equal(provisions.length, 1)
      assert.ok(!trace.some((event) => event.kind === 'publish' && event.generation === generation))
      return {
        generation,
        begin: at('begin'),
        close: at('close'),
        refusal: at('startup', 'refused'),
        finish: at('finish'),
        stage: provisions[0].service,
      }
    })
    const [obsolete, current] = attempts
    const faults = trace.flatMap((event, index) =>
      event.kind === 'fault' ? [[event.generation, index]] : [],
    )
    assert.equal(faults.length, 1)
    const [[failedGeneration, fault]] = faults
    assert.equal(failedGeneration, current.generation)
    assert.equal(obsolete.stage, current.stage)
    assert.ok(obsolete.close < obsolete.refusal && obsolete.refusal < obsolete.finish)
    assert.ok(obsolete.finish < current.begin && current.refusal < fault && fault < current.close)
    return {
      trace,
      obsolete,
      current: { ...current, fault },
      checkpoints,
      required,
      searchKey,
      consumer: instance,
    }
  } finally {
    const retiring = owner && runtime.dispose(owner)
    for (const gate of gates) gate.result.resolve()
    await retiring
    while (handles.length) await runtime.dispose(handles.pop())
  }
}
