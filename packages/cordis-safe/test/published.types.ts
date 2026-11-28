import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  operation,
  published,
  select,
} from 'cordis-safe'

interface PolicySnapshot {
  grants: Array<{ permission: string }>
}

const Policy = defineService('policy', {
  snapshot: published<PolicySnapshot>(),
  secret: published<string>(),
  refresh: operation<() => number>(),
})
const Startup = select(Policy, { startup: ['snapshot'], invoke: ['refresh'] })
const Ordinary = select(Policy, { invoke: ['refresh'] })
// @ts-expect-error ordinary operations cannot be used as startup snapshots
select(Policy, { startup: ['refresh'] })
// @ts-expect-error snapshot data is not a business effect
select(Policy, { invoke: ['snapshot'] })
// @ts-expect-error snapshots are staged at provide, not activation contribution members
select(Policy, { activate: ['snapshot'] })

const Router = defineService('router', { read: callback<[], string, number>() })
void defineComponent({ name: 'consumer', requires: [Startup, Ordinary], exports: [Router] }, (ctx) => {
  ctx.start((startup) => {
    const read = startup.read(Startup)
    const grant: string = read.snapshot.grants[0].permission
    void grant
    // @ts-expect-error recursive data is readonly
    read.snapshot.grants[0].permission = 'write'
    // @ts-expect-error field was not selected
    void read.secret
    // @ts-expect-error regular method was never a startup member
    read.refresh()
    // @ts-expect-error projection has no startup rights
    startup.read(Ordinary)
    // @ts-expect-error full service authority was not declared
    startup.read(Policy)
  })
  ctx.provide(Router)
  ctx.use(Router).read((_req, scope) => {
    const ops = scope.use(Startup)
    // @ts-expect-error startup fields are not invocation operations
    void ops.snapshot
    return ops.refresh()
  })
})

void defineComponent({ name: 'provider', exports: [Policy] }, (ctx) => {
  const snapshot: PolicySnapshot = { grants: [{ permission: 'read' }] }
  // @ts-expect-error staged providers must supply published fields
  ctx.provide(Policy, { refresh: () => 1 })
  ctx.provide(Policy, { snapshot, secret: '', refresh: () => 1 })
  ctx.start((startup) => {
    // @ts-expect-error own newly staged provision is not a declared startup dependency
    startup.read(Policy)
  })
})

const host = createLifecycleRuntime({ roots: [] }).bind(Policy)
// @ts-expect-error startup fields never enter the host façade
void host.snapshot
