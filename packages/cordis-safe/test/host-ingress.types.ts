import {
  callback,
  defineService,
  multicast,
  type CallbackIngress,
  type LifecycleRuntime,
} from 'cordis-safe'

const Protocol = defineService('typed host callback', {
  request: callback<[key: string], { title: string }, number>(),
  changed: multicast<number>(),
})
declare const runtime: LifecycleRuntime

const selection = runtime.captureCallback(Protocol, 'request', ['key'])
if (selection.kind === 'value') {
  const ingress: CallbackIngress<{ title: string }, number> = selection.value
  await ingress.invoke({ title: 'example' })
  // @ts-expect-error The captured method retains its request type.
  await ingress.invoke({ raw: 'example' })
}
// @ts-expect-error The callback owns a string key.
runtime.captureCallback(Protocol, 'request', [123])
// @ts-expect-error Multicast has no single selected registration to capture.
runtime.captureCallback(Protocol, 'changed', [])
