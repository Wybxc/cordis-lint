import assert from 'node:assert/strict'

/** The last await in the local scope leaves a microtask gap before the runtime drops holds. */
export async function runInvocationAckGap(api) {
  const Routes = api.defineService('ack gap routes', { read: api.callback() })
  const Router = api.defineComponent({ name: 'ack gap router', exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
  })
  const Owner = api.defineComponent({ name: 'ack gap owner', requires: [Routes] }, (ctx) => {
    ctx.use(Routes).read(() => 'complete')
  })
  const runtime = api.createLifecycleRuntime({ roots: [Router, Owner], traceLifecycle: true })
  const router = runtime.install(Router, undefined)
  const owner = runtime.install(Owner, undefined)
  await runtime.settle()
  const initial = runtime.takeLifecycleTrace()
  const request = runtime.bind(Routes).read(undefined)
  const { retiring, during } = await new Promise((resolve) => {
    queueMicrotask(() => {
      const retiring = runtime.dispose(owner)
      resolve({ retiring, during: runtime.takeLifecycleTrace() })
    })
  })
  const call = during.find((event) => event.kind === 'call')
  assert.ok(call, 'the handler was admitted')
  assert.ok(
    during.some(
      ({ kind, call: id, action }) =>
        kind === 'invocation' && id === call.call && action.kind === 'scope-closed',
    ),
    'the local scope had acknowledged closure',
  )
  assert.ok(
    during.some(({ kind, generations }) => kind === 'close' && generations.includes(call.owner)),
  )
  assert.ok(!during.some(({ kind }) => kind === 'ack' || kind === 'clean'))

  assert.deepEqual(await request, { kind: 'value', value: 'complete' })
  await retiring
  const drained = runtime.takeLifecycleTrace()
  const ackIndex = drained.findIndex((event) => event.kind === 'ack' && event.call === call.call)
  const cleanIndex = drained.findIndex(
    (event) => event.kind === 'clean' && event.generation === call.owner,
  )
  assert.ok(0 <= ackIndex && ackIndex < cleanIndex)
  await runtime.dispose(router)
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  const prefix = [...initial, ...during]
  return { prefix, trace: [...prefix, ...drained, ...runtime.takeLifecycleTrace()], call }
}
