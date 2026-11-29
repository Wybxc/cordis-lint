import assert from 'node:assert/strict'

function onAbort(ctx, notify) {
  ctx.acquire({
    acquire() {
      ctx.signal.addEventListener('abort', notify, { once: true })
      return notify
    },
    release(owned) {
      ctx.signal.removeEventListener('abort', owned)
    },
  })
}

export async function runSchedulerOriginEvidence(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService, operation } = api
  const Gate = defineService('peer eligibility', {})
  const Value = defineService('optional peer', { read: operation() })
  const Router = defineService('optional peer endpoint', { read: callback() })
  let gateAbort
  const GateOwner = defineComponent({ name: 'peer gate', exports: [Gate] }, (ctx) => {
    ctx.provide(Gate)
    onAbort(ctx, () => gateAbort?.())
  })
  const RouterOwner = defineComponent({ name: 'optional router', exports: [Router] }, (ctx) =>
    ctx.provide(Router),
  )
  const Bystander = defineComponent({ name: 'reentry target' }, () => {})
  let firstAbort
  let secondSignal
  const Peer = defineComponent(
    { name: 'equal peer', requires: [Gate], exports: [Value] },
    (ctx, peer) => {
      ctx.provide(Value, { read: () => peer })
      if (peer === 'first') {
        onAbort(ctx, () => firstAbort?.())
      } else {
        secondSignal = ctx.signal
      }
    },
  )
  const Observer = defineComponent(
    { name: 'optional peer observer', requires: [Router], optional: [Value] },
    (ctx) => {
      const selected = ctx.has(Value)
      ctx.use(Router).read((_request, scope) => (selected ? scope.use(Value).read() : 'fallback'))
    },
  )
  const runtime = createLifecycleRuntime({
    roots: [RouterOwner, GateOwner, Peer, Observer, Bystander],
    traceChronological: true,
  })
  const host = runtime.bind(Router)
  const live = new Set()
  function install(component, slot, config) {
    const handle = runtime.install(component, config, { instance: slot })
    live.add(handle)
    return handle
  }
  function dispose(handle) {
    live.delete(handle)
    return runtime.dispose(handle)
  }
  function at(slot) {
    const row = runtime.inspect().instances.find(({ scope }) => scope[0][1] === slot)
    assert.ok(row)
    return row
  }
  async function answer(result) {
    await runtime.settle()
    assert.deepEqual(await host.read(undefined), { kind: 'value', value: result })
  }

  let gateGeneration
  let targetInstance
  let observerGeneration
  let expired
  let beforeSweep
  let reentry
  try {
    install(RouterOwner, 100)
    const gate = install(GateOwner, 101)
    install(Peer, 102, 'first')
    install(Observer, 103)
    await answer('first')

    install(Peer, 104, 'second')
    const target = install(Bystander, 105)
    await answer('fallback')
    const before = [at(102), at(103), at(104)]
    const observer = before[1]
    assert.deepEqual(observer.dependencies, [
      {
        service: 'optional peer endpoint',
        generation: at(100).generation,
      },
    ])
    expired = before.map(({ generation }) => generation)
    gateGeneration = at(101).generation
    targetInstance = at(105).instance
    observerGeneration = observer.generation

    gateAbort = () => {
      beforeSweep = {
        gate: at(101),
        stale: [at(102), at(103), at(104)],
        secondAborted: secondSignal.aborted,
        read: host.read(undefined),
      }
    }
    firstAbort = () => {
      const draining = [at(102), at(103), at(104)]
      assert.deepEqual(
        draining.map(({ generation }) => generation),
        expired,
      )
      assert.ok(draining.every(({ phase }) => phase === 'draining'))
      assert.equal(secondSignal.aborted, false)
      reentry = { close: dispose(target), route: host.read(undefined) }
    }
    const closedGate = dispose(gate)
    assert.ok(beforeSweep, 'The explicitly retired Gate notifies before the stale-view sweep.')
    assert.equal(beforeSweep.gate.phase, 'draining')
    assert.deepEqual(beforeSweep.stale, before)
    assert.ok(beforeSweep.stale.every(({ phase }) => phase === 'active'))
    assert.equal(beforeSweep.secondAborted, false)
    assert.ok(reentry, 'The first stale peer notifies before returning from the scheduler pump.')
    assert.deepEqual(await beforeSweep.read, { kind: 'value', value: 'fallback' })
    assert.deepEqual(await reentry.route, { kind: 'absent' })
    await Promise.all([closedGate, reentry.close])
    await answer('fallback')
    const rebuilt = at(103)
    assert.equal(rebuilt.instance, observer.instance)
    assert.notEqual(rebuilt.generation, observerGeneration)
    assert.deepEqual(rebuilt.dependencies, observer.dependencies)
  } finally {
    gateAbort = undefined
    firstAbort = undefined
    for (const handle of [...live].reverse()) await dispose(handle)
  }
  assert.deepEqual(runtime.inspect().cleanupFailures, [])
  assert.deepEqual(runtime.inspect().instances, [])
  const chronologicalTrace = runtime.takeChronologicalTrace()
  const cut = chronologicalTrace.findIndex(
    ({ kind, action, generations }) =>
      kind === 'visibility-cut' &&
      action === 'close' &&
      generations.length === expired.length &&
      generations.every((generation, index) => generation === expired[index]),
  )
  assert.ok(cut >= 0)
  const origin = cut - expired.length - 1
  assert.deepEqual(chronologicalTrace[origin], { kind: 'close-origin', mode: 'sweep' })
  const gateCut = chronologicalTrace.findIndex(
    ({ kind, action, generations }) =>
      kind === 'visibility-cut' &&
      action === 'close' &&
      generations.length === 1 &&
      generations[0] === gateGeneration,
  )
  assert.ok(gateCut >= 2 && gateCut < origin)
  const gateRequest = gateCut - 2
  assert.equal(chronologicalTrace[gateRequest]?.event?.kind, 'request')
  assert.equal(chronologicalTrace[gateRequest].event.action, 'dispose')
  assert.deepEqual(chronologicalTrace[gateRequest + 1]?.event, {
    kind: 'close',
    generation: gateGeneration,
    generations: [gateGeneration],
  })
  assert.equal(chronologicalTrace[gateCut + 1].kind, 'visibility-end')
  const preSweep = chronologicalTrace.slice(gateCut + 2, origin)
  const start = preSweep[0]?.event
  const call = preSweep.find(({ event }) => event?.kind === 'call')?.event
  const done = preSweep.find(({ event }) => event?.kind === 'route-end')?.event
  assert.equal(start?.kind, 'route')
  assert.equal(call?.owner, observerGeneration)
  assert.equal(call.request, start.request)
  assert.equal(done?.kind, 'route-end')
  assert.equal(done.request, start.request)
  for (const [index, generation] of expired.entries()) {
    assert.deepEqual(chronologicalTrace[origin + 1 + index], {
      kind: 'lifecycle',
      event: { kind: 'close', generation, generations: [generation] },
    })
  }
  const end = cut + 1
  assert.equal(chronologicalTrace[end].kind, 'visibility-end')
  const reentryRequest = end + 1
  assert.deepEqual(chronologicalTrace[reentryRequest], {
    kind: 'lifecycle',
    event: { kind: 'request', instance: targetInstance, action: 'dispose' },
  })
  assert.equal(chronologicalTrace[reentryRequest + 1]?.event?.kind, 'close')
  return { chronologicalTrace, gateRequest, origin, cut, end, observerGeneration, reentryRequest }
}

export async function runReentrantSweepEvidence(api) {
  const { createLifecycleRuntime, defineComponent, defineService, operation } = api
  const Trigger = defineService('trigger gate', {})
  const Gate = defineService('provider gate', { read: operation() })
  const Value = defineService('gated value', { read: operation() })
  const TriggerOwner = defineComponent({ name: 'trigger owner', exports: [Trigger] }, (ctx) =>
    ctx.provide(Trigger),
  )
  const GateOwner = defineComponent({ name: 'gate owner', exports: [Gate] }, (ctx, value) =>
    ctx.provide(Gate, { read: () => value }),
  )
  const Provider = defineComponent(
    { name: 'gated provider', requires: [Gate], exports: [Value] },
    (ctx) => ctx.provide(Value, { read: () => 'ready' }),
  )
  const Listener = defineComponent(
    { name: 'retirement listener', requires: [Trigger] },
    (ctx, onClose) => onAbort(ctx, onClose),
  )
  const resources = []
  const Consumer = defineComponent({ name: 'gated consumer', requires: [Value] }, (ctx) => {
    ctx.acquire({
      acquire() {
        resources.push('acquire')
      },
      release() {
        resources.push('release')
      },
    })
  })
  const runtime = createLifecycleRuntime({
    roots: [TriggerOwner, GateOwner, Provider, Listener, Consumer],
    traceChronological: true,
  })
  const trigger = runtime.install(TriggerOwner, undefined)
  const oldGate = runtime.install(GateOwner, 'old')
  const provider = runtime.install(Provider, undefined)
  const row = (component) => runtime.inspect().instances.find((entry) => entry.component === component)
  const old = row('gated provider').generation
  let consumer
  const listener = runtime.install(Listener, () => {
    runtime.requestDispose(oldGate)
    consumer = runtime.install(Consumer, undefined)
  })
  await runtime.dispose(trigger)
  await runtime.settle()
  assert.ok(consumer)
  const target = row('gated consumer')
  assert.equal(target.phase, 'waiting')
  assert.equal(target.generation, undefined)
  assert.deepEqual(resources, [], 'The stale provider must never start the new consumer.')

  const newGate = runtime.install(GateOwner, 'replacement')
  await runtime.settle()
  const replacement = row('gated provider').generation
  assert.notEqual(replacement, old)
  assert.equal(row('gated consumer').phase, 'active')
  assert.deepEqual(resources, ['acquire'])
  for (const handle of [consumer, listener, provider, newGate]) await runtime.dispose(handle)
  assert.deepEqual(resources, ['acquire', 'release'])
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })

  const trace = runtime.takeChronologicalTrace()
  const isLifecycle = (kind) => (entry) => entry.kind === 'lifecycle' && entry.event.kind === kind
  const installedAt = trace.findIndex(
    (entry) => isLifecycle('root')(entry) && entry.event.instance === target.instance,
  )
  const sweepAt = trace.findIndex(
    (entry, index) => index > installedAt && entry.kind === 'close-origin' && entry.mode === 'sweep',
  )
  const started = trace.filter(
    (entry) => isLifecycle('begin')(entry) && entry.event.instance === target.instance,
  )
  assert.ok(installedAt >= 0)
  assert.equal(sweepAt, installedAt + 1)
  assert.equal(trace[sweepAt + 1]?.event?.generation, old)
  assert.equal(started.length, 1)
  const [begin] = started
  assert.equal(begin.event.view.length, 1)
  const [[lane, generation]] = begin.event.view
  assert.equal(generation, replacement)
  const premature = { ...begin, event: { ...begin.event, view: [[lane, old]] } }
  return { trace, sweepAt, premature }
}
