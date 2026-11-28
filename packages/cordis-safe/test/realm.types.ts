import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineRealm,
  defineService,
  operation,
  select,
} from 'cordis-safe'
import type { LifecycleTraceIdentityProbe, Realm, RealmAdmission, RealmPlacement } from 'cordis-safe'

const Shared = defineRealm('shared')
const Model = defineService('model', {
  read: operation<() => string>(),
  mutate: operation<() => number>(),
})
const Read = select(Model, { invoke: ['read'] })
const Tenant: Realm = defineRealm('tenant', {
  imports: [{ service: Model, from: Shared, allow: [Read] }],
})
const Service = defineService('service', {
  compare: operation<() => Promise<readonly [string, number]>>(),
  listen: callback<[], string, number>(),
})

const Plugin = defineComponent(
  { name: 'plugin', requires: [Read], provides: [Model], exports: [Service] },
  (ctx, config: string) => {
    ctx.provide(Model, { read: () => config, mutate: () => 1 })
    ctx.provide(Service, {
      compare: ctx.implement(async (scope) => {
        void scope.use(Read).read()
        // @ts-expect-error an imported read projection grants no mutation
        scope.use(Read).mutate()
        // @ts-expect-error own service is only available with provider self
        scope.use(Model)
        // @ts-expect-error an imported projection is not an owned provision
        scope.self(Read)
        return scope.withScope(
          async (child) => [child.use(Read).read(), child.self(Model).mutate()] as const,
        )
      }),
    })
  },
)

const placement: RealmPlacement = { component: Plugin, realm: Tenant }
const runtime = createLifecycleRuntime({ roots: [placement] })
const proposed: RealmAdmission = { realm: Tenant, roots: [Plugin] }
runtime.admit(proposed)
runtime.install(Plugin, 'private', { realm: Tenant })
// @ts-expect-error regional install preserves the original component config
runtime.install(Plugin, 42, { realm: Tenant })
// @ts-expect-error realm objects are branded and cannot be forged structurally
runtime.bind(Service, { realm: {} })
void runtime.bind(Service, { realm: Tenant }).listen('request')

const probe: LifecycleTraceIdentityProbe = { kind: 'placement', realm: Tenant, component: Plugin }
const emittedPlacement: number | undefined = runtime.lifecycleTraceIdentity(probe)
void emittedPlacement
// @ts-expect-error the lane lookup requires the exact service reference
runtime.lifecycleTraceIdentity({ kind: 'lane', realm: Tenant, service: 'model' })
