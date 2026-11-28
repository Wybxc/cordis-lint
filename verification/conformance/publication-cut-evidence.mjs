import assert from 'node:assert/strict'

export async function runPublicationCutEvidence(api, { throughRelay }) {
  const { callback, createLifecycleRuntime, defineComponent, defineService, operation } = api
  const Clock = defineService('clock', { version: operation() })
  const RelayLane = defineService('relay', { version: operation() })
  const Router = defineService('router', { get: callback() })
  const Primary = defineComponent(
    { name: 'clock 1', exports: [{ service: Clock, priority: 1 }] },
    (ctx) => ctx.provide(Clock, { version: () => 1 }),
  )
  const Replacement = defineComponent(
    { name: 'clock 2', exports: [{ service: Clock, priority: 2 }] },
    (ctx) => ctx.provide(Clock, { version: () => 2 }),
  )
  const RouterOwner = defineComponent({ name: 'router', exports: [Router] }, (ctx) =>
    ctx.provide(Router),
  )
  let revision = 0
  const Relay = defineComponent({ name: 'relay', requires: [Clock], exports: [RelayLane] }, (ctx) => {
    const closedOver = ++revision
    ctx.provide(RelayLane, { version: () => closedOver })
  })
  const lane = throughRelay ? RelayLane : Clock
  const entered = Promise.withResolvers()
  const release = Promise.withResolvers()
  const Client = defineComponent({ name: 'consumer', requires: [Router, lane] }, (ctx) => {
    ctx.use(Router).get(async (hold, scope) => {
      const pinned = scope.use(lane)
      if (hold) {
        entered.resolve()
        await release.promise
      }
      return pinned.version()
    })
  })
  let host
  let armed = true
  let reentered
  const Trigger = defineComponent({ name: 'trigger', requires: [Clock] }, (ctx) => {
    const { signal } = ctx
    ctx.acquire({
      acquire() {
        const run = () => {
          if (armed) reentered = host.get(false)
        }
        signal.addEventListener('abort', run, { once: true })
        return run
      },
      release(run) {
        signal.removeEventListener('abort', run)
      },
    })
  })
  const runtime = createLifecycleRuntime({
    roots: [Primary, Replacement, RouterOwner, Relay, Client, Trigger],
    traceLifecycle: true,
  })
  host = runtime.bind(Router)
  // Install the consumer before the relay, while its dependency is unresolved.
  const roots = [Primary, RouterOwner, Client, Trigger, ...(throughRelay ? [Relay] : [])].map(
    (definition) => runtime.install(definition),
  )
  let beforeCleanup = []
  try {
    const old = host.get(true)
    await entered.promise
    const generation = runtime
      .inspect()
      .instances.find(({ component }) => component === 'consumer').generation
    roots.push(runtime.install(Replacement))
    armed = false
    assert.ok(reentered, 'the stale observer must reenter synchronously during restart notification')
    assert.deepEqual(await reentered, { kind: 'absent' })
    release.resolve()
    assert.deepEqual(await old, { kind: 'value', value: 1 })
    await runtime.settle()
    assert.deepEqual(await host.get(false), { kind: 'value', value: 2 })
    beforeCleanup = runtime.takeLifecycleTrace()
    const close = beforeCleanup.findIndex(
      (event) => event.kind === 'close' && event.generation === generation,
    )
    const deniedRoute = beforeCleanup.findIndex(
      (event) => event.kind === 'select' && event.result === 'absent',
    )
    assert.ok(close !== -1 && close < deniedRoute)
  } finally {
    armed = false
    release.resolve()
    await Promise.all(roots.map((root) => runtime.dispose(root)))
  }
  return [...beforeCleanup, ...runtime.takeLifecycleTrace()]
}
