import assert from 'node:assert/strict'

const absent = { kind: 'absent' }
const conflict = { kind: 'conflict' }
const value = (value) => ({ kind: 'value', value })

export async function runDispatchEvidence(api) {
  let onProjection
  let projections = 0
  const Services = api.defineService('routing and notifications', {
    choose: api.callback({
      key(left, right, priority) {
        projections++
        onProjection?.()
        return { key: [left, right], priority }
      },
    }),
    announce: api.multicast(),
    nested: api.callback(),
    handover: api.callback(),
  })
  const Other = api.defineService('an unrelated binding', {
    choose: api.callback(),
  })
  const calls = []
  const Clock = api.defineService('retiring clock', {})
  let onAbort
  const Time = api.defineComponent({ name: 'clock', exports: [Clock] }, (ctx) => {
    ctx.provide(Clock)
    ctx.signal.addEventListener('abort', () => onAbort?.(), { once: true })
  })
  const Guarded = api.defineComponent(
    { name: 'clock-dependent subscriber', requires: [Services, Clock] },
    (ctx) => {
      const service = ctx.use(Services)
      service.choose('a:b', 'c', 3, () => 'clock-dependent')
      service.announce(() => calls.push('clock-dependent'))
    },
  )
  const release = Promise.withResolvers()
  const entered = Promise.withResolvers()

  function provider(name, priority) {
    return api.defineComponent(
      {
        name,
        exports: [{ service: Services, priority }, Other],
      },
      (ctx, label) => {
        ctx.provide(Services)
        ctx.provide(Other)
        ctx.use(Services).choose('a:b', 'c', 0, () => label)
        ctx.use(Other).choose('lookup', () => label)
      },
    )
  }
  const Base = provider('base publisher', 0)
  const Preferred = provider('preferred publisher', 1)
  const Subscriber = api.defineComponent(
    { name: 'subscriber', requires: [Services], optional: [Other] },
    (ctx, { label, priority, duplicate, fails }) => {
      const service = ctx.use(Services)
      service.choose('a:b', 'c', priority, () => label)
      service.choose('a', 'b:c', priority, () => label + ' distinct')
      const listener = async (hold) => {
        calls.push(label)
        if (duplicate && hold) {
          entered.resolve()
          await release.promise
        }
        if (fails) throw new Error(label)
      }
      service.announce(listener)
      if (duplicate) service.announce(listener)
    },
  )
  const Client = api.defineComponent({ name: 'nested caller', requires: [Services, Other] }, (ctx) => {
    ctx.use(Services).nested(async (hold, scope) => {
      const service = scope.use(Services)
      const selected = await service.choose('a:b', 'c', 0, undefined)
      const separate = await scope.use(Other).choose('lookup', undefined)
      return { selected, separate, broadcast: await service.announce(hold) }
    })
  })
  const running = Promise.withResolvers()
  const handover = Promise.withResolvers()
  const Pinned = api.defineComponent({ name: 'pinned caller', requires: [Services] }, (ctx) => {
    ctx.use(Services).handover(async (_, scope) => {
      running.resolve()
      await handover.promise
      return scope.use(Services).choose('a:b', 'c', 0, undefined)
    })
  })
  const runtime = api.createLifecycleRuntime({
    roots: [Base, Preferred, Subscriber, Client, Pinned, Time, Guarded],
    traceLifecycle: true,
  })
  const host = runtime.bind(Services)
  const other = runtime.bind(Other)
  const choose = (left = 'a:b', right = 'c') => host.choose(left, right, 0, undefined)

  assert.deepEqual(await choose(), absent)
  assert.equal(projections, 0, 'an absent export never invokes the key projector')
  const base = runtime.install(Base, 'base')
  await runtime.settle()
  assert.deepEqual(await choose(), value('base'))
  assert.deepEqual(await choose('a', 'b:c'), absent)
  const baseGeneration = runtime
    .inspect()
    .instances.find(({ component }) => component === 'base publisher').generation

  // A nested host request can select a new export while the first projector is running.
  let preferred
  let reentered
  onProjection = () => {
    onProjection = undefined
    preferred = runtime.install(Preferred, 'preferred')
    reentered = choose()
  }
  const beforeReentry = projections
  assert.deepEqual(await choose(), value('base'))
  assert.deepEqual(await reentered, value('preferred'))
  // The new provider registered one callback, and each request projected once.
  assert.equal(projections - beforeReentry, 3)
  const preferredGeneration = runtime
    .inspect()
    .instances.find(({ component }) => component === 'preferred publisher').generation
  // An equal-priority competing export of Other is exposed as a conflict before registry lookup.
  assert.deepEqual(await other.choose('lookup', undefined), conflict)
  await runtime.dispose(preferred)
  assert.deepEqual(await other.choose('lookup', undefined), value('base'))

  const beforeInvalid = projections
  onProjection = () => {
    onProjection = undefined
    throw new Error('invalid domain position')
  }
  await assert.rejects(choose(), /invalid domain position/)
  assert.equal(projections - beforeInvalid, 1)
  assert.deepEqual(await choose(), value('base'))

  const low = runtime.install(Subscriber, { label: 'low', priority: 1, fails: true })
  const high = runtime.install(Subscriber, { label: 'high', priority: 2, duplicate: true })
  const tie = runtime.install(Subscriber, { label: 'tie', priority: 2 })
  await runtime.settle()
  assert.deepEqual(await choose(), conflict)
  assert.deepEqual(await choose('a', 'b:c'), conflict)
  await runtime.dispose(tie)
  assert.deepEqual(await choose(), value('high'))
  assert.deepEqual(await choose('a', 'b:c'), value('high distinct'))

  const clock = runtime.install(Time, undefined)
  const guarded1 = runtime.install(Guarded, undefined)
  const guarded2 = runtime.install(Guarded, undefined)
  await runtime.settle()
  assert.deepEqual(await choose(), conflict)
  let duringRetirement
  let duringBroadcast
  let clockRetirement
  onAbort = () => {
    duringRetirement = choose()
    duringBroadcast = host.announce(false)
  }
  onProjection = () => {
    onProjection = undefined
    clockRetirement = runtime.dispose(clock)
  }
  assert.deepEqual(await choose(), value('high'))
  assert.deepEqual(await duringRetirement, value('high'))
  const activeDelivery = await duringBroadcast
  assert.equal(activeDelivery.kind, 'delivered')
  assert.equal(activeDelivery.fulfilled, 2)
  assert.deepEqual(
    activeDelivery.rejected.map(({ message }) => message),
    ['low'],
  )
  assert.deepEqual(calls.splice(0), ['low', 'high', 'high'])
  await clockRetirement
  await runtime.dispose(guarded1)
  await runtime.dispose(guarded2)
  const client = runtime.install(Client, undefined)
  await runtime.settle()

  const emission = host.nested(true)
  let retiring
  try {
    await Promise.race([
      entered.promise,
      emission.then(() => assert.fail('the nested multicast did not hold its listener')),
    ])
    assert.deepEqual(calls, ['low', 'high', 'high'])
    retiring = runtime.dispose(high)
    assert.deepEqual(await choose(), value('low'))
    const delivery = await host.announce(false)
    assert.equal(delivery.kind, 'delivered')
    assert.equal(delivery.fulfilled, 0)
    assert.deepEqual(
      delivery.rejected.map(({ message }) => message),
      ['low'],
    )
    assert.deepEqual(calls, ['low', 'high', 'high', 'low'])
  } finally {
    release.resolve()
    await Promise.allSettled([emission, retiring])
  }

  const nested = await emission
  assert.equal(nested.kind, 'value')
  assert.deepEqual(nested.value.selected, value('high'))
  assert.deepEqual(nested.value.separate, value('base'))
  assert.equal(nested.value.broadcast.kind, 'delivered')
  assert.equal(nested.value.broadcast.fulfilled, 2)
  assert.deepEqual(
    nested.value.broadcast.rejected.map(({ message }) => message),
    ['low'],
  )
  await runtime.dispose(client)
  await runtime.dispose(low)
  assert.deepEqual(await host.announce(false), absent)
  const pinned = runtime.install(Pinned, undefined)
  const previousRequest = host.handover(undefined)
  let withdrawing
  let replacement
  let replacementGeneration
  try {
    await Promise.race([
      running.promise,
      previousRequest.then(() => assert.fail('the old invocation did not retain its view')),
    ])
    withdrawing = runtime.dispose(base)
    replacement = runtime.install(Preferred, 'replacement')
    assert.deepEqual(await choose(), value('replacement'))
    replacementGeneration = runtime
      .inspect()
      .instances.find(({ component }) => component === 'preferred publisher').generation
  } finally {
    handover.resolve()
    await Promise.allSettled([previousRequest, withdrawing])
  }
  assert.deepEqual(await previousRequest, value(absent))
  await runtime.dispose(pinned)
  await runtime.dispose(replacement)
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  const events = runtime.takeLifecycleTrace()
  return { events, baseGeneration, preferredGeneration, replacementGeneration }
}

export async function runNamedCallbackEvidence(api) {
  const Routes = api.defineCallbackService()('legacy named routing', {
    read(key) {
      if (typeof key !== 'string') throw new TypeError('expected a named key')
      return key
    },
  })
  const Provider = api.defineComponent({ name: 'named routes', exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
    ctx.use(Routes).read('name', (input) => input)
  })
  const runtime = api.createLifecycleRuntime({ roots: [Provider], traceLifecycle: true })
  const current = runtime.install(Provider, undefined)
  await runtime.settle()
  const call = (key) => runtime.dispatchCallback(Routes, 'read', [key], 'found')
  assert.deepEqual(await call('name'), value('found'))
  assert.deepEqual(await call('other'), absent)
  await assert.rejects(call(0), /expected a named key/)
  await runtime.dispose(current)
  assert.deepEqual(await call('name'), absent)
  return runtime.takeLifecycleTrace()
}

export async function runDispatchSignalEvidence(api) {
  const Routes = api.defineService('abort-aware routing', {
    select: api.callback(),
    announce: api.multicast(),
  })
  let callbacks = 0
  const Provider = api.defineComponent({ name: 'abort-aware provider', exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
    const routes = ctx.use(Routes)
    const handler = () => ++callbacks
    routes.select('registered', handler)
    routes.select('tied', handler)
    routes.select('tied', handler)
  })
  const Listener = api.defineComponent({ name: 'abort-aware listener', requires: [Routes] }, (ctx) => {
    ctx.use(Routes).announce(() => ++callbacks)
    ctx.use(Routes).announce(() => ++callbacks)
  })
  const runtime = api.createLifecycleRuntime({ roots: [Provider, Listener], traceLifecycle: true })
  const invalid = runtime.bind(Routes, { signal: 123 })
  assert.deepEqual(await invalid.select('registered', null), absent)
  assert.deepEqual(await invalid.announce(null), absent)
  const provider = runtime.install(Provider, undefined)
  assert.deepEqual(await invalid.select('missing', null), absent)
  assert.deepEqual(await invalid.select('tied', null), conflict)
  assert.deepEqual(await invalid.announce(null), absent)
  await assert.rejects(invalid.select('registered', null), /AbortSignal/)
  const listener = runtime.install(Listener, undefined)
  await assert.rejects(invalid.announce(null), /AbortSignal/)
  assert.equal(callbacks, 0)

  const failure = new Error('caller cancelled')
  const aborted = runtime.bind(Routes, { signal: AbortSignal.abort(failure) })
  await assert.rejects(aborted.select('registered', null), (error) => error === failure)
  assert.deepEqual(await aborted.announce(null), {
    kind: 'delivered',
    fulfilled: 0,
    rejected: [failure, failure],
  })
  assert.equal(callbacks, 0)

  const live = runtime.bind(Routes, { signal: new AbortController().signal })
  assert.deepEqual(await live.select('registered', null), value(1))
  assert.deepEqual(await live.announce(null), { kind: 'delivered', fulfilled: 2, rejected: [] })
  await runtime.dispose(listener)
  await runtime.dispose(provider)
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })

  const trace = runtime.takeLifecycleTrace()
  const refused = trace.filter(({ kind, successful }) => kind === 'route-end' && !successful)
  assert.equal(refused.length, 2)
  const requests = new Set(refused.map(({ request }) => request))
  assert.ok(
    !trace.some(({ kind, request }) => (kind === 'call' || kind === 'select') && requests.has(request)),
  )
  return trace
}
