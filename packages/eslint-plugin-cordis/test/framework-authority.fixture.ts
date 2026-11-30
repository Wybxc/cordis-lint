import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  local,
  multicast,
  operation,
  select,
} from 'cordis-safe'
const Data = defineService('data', {
  access: operation<() => Promise<number>>(),
  ping: multicast<number>(),
})
const Allowed = select(Data, { invoke: ['access'] })
const Other = select(Data, { invoke: ['access'] })
const Alias = Allowed
const API = defineService('api', { read: callback<[], boolean, number>(), note: multicast<number>() })
const Host = select(API, { invoke: ['read'] })
const Provider = defineComponent({ name: 'provider', exports: [Data] }, (ctx) => {
  ctx.provide(Data, {
    access: ctx.implement(async (scope) => {
      const delivered = await scope.self(Data).ping(1)
      return delivered.kind === 'delivered' ? delivered.fulfilled : 0
    }),
  })
  ctx.use(Data).ping(() => {})
})
const Consumer = defineComponent({ name: 'consumer', requires: [Allowed], exports: [API] }, (ctx) => {
  ctx.provide(API)
  ctx.use(API).note(() => {})
  ctx.use(API).read(async (allowed, scope) => {
    await scope.use(API).note(2)
    if (allowed) return scope.use(Alias).access()
    return scope.use(Other).access()
  })
})
const LocalConsumer = defineComponent(
  { name: 'local consumer', optional: [local(Allowed)], exports: [API] },
  (ctx) => {
    ctx.provide(API)
    ctx.use(API).read((_input, localScope) => localScope.use(Allowed).access())
  },
)
const opaque = { name: 'opaque consumer', requires: [Allowed], exports: [API] }
const OpaqueConsumer = defineComponent(opaque, (ctx) => {
  ctx.provide(API)
  ctx.use(API).read((_input, opaqueScope) => opaqueScope.use(Allowed).access())
})
export const runtime = createLifecycleRuntime({ roots: [Provider, Consumer] })
export const provider = runtime.install(Provider, undefined)
export const consumer = runtime.install(Consumer, undefined)
export const host = runtime.bind(Host)
