import {
  createLifecycleRuntime,
  defineComponent,
  defineService,
  executable,
  operation,
  orderedContinuations,
} from '../lib/index.js'

type Request = { readonly text: string }
type Reply = { readonly bytes: number }
const Http = defineService('http', {
  request: executable<[route: string], Request, Reply>(orderedContinuations()),
})
const Log = defineService('log', { write: operation<(message: string) => void>() })
const Admin = defineService('admin', { allow: operation<() => void>() })

const App = defineComponent({ name: 'http', exports: [Http], requires: [Log] }, (ctx) => {
  ctx.provide(Http)
  ctx.use(Http).request('/notes', { key: 'router' }, async (input, next, scope) => {
    scope.use(Log).write(input.text)
    // @ts-expect-error The executable body cannot acquire undeclared provider authority.
    scope.use(Admin)
    // @ts-expect-error The continuation preserves the request shape.
    void next('untyped')
    // @ts-expect-error Explicit undefined is different from forwarding the current request.
    void next(undefined)
    const delegated = await next({ text: input.text.trim() })
    if (delegated.kind === 'value') return delegated
    await next()
    return { kind: 'value', value: { bytes: input.text.length } }
  })
})
const runtime = createLifecycleRuntime({ roots: [App] })
const result = await runtime.bind(Http).request('/notes', { text: 'a' })
if (result.kind === 'value') {
  const bytes: number = result.value.bytes
  void bytes
  // @ts-expect-error Invokers see the declared reply shape.
  void result.value.notPresent
}
