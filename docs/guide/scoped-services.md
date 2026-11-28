# Scoped services

Use a scoped plan when instances need private services or several providers can offer the same
public service. A component declares its private names, exported names and dependencies. The
plan's roots are the component names that the application may install directly. Child-only
components are allocated by startup or reaction.

```ts
import { createScopedComponentAuthoring, createScopedRuntime, defineRenderService } from 'cordis-safe'

const cache = defineRenderService('cache', {
  index: (key: string, value: string) => ({ slot: key, value }),
})
const { defineComponent, elaboratePlan } = createScopedComponentAuthoring({ cache })
const plugin = defineComponent({ private: ['cache'] }, (ctx) => {
  ctx.provide('cache')
  ctx.spawn('indexer')
})
const indexer = defineComponent({ requires: [{ kind: 'local', key: 'cache' }] }, (ctx) => {
  ctx.use('cache').index('index', 'ready')
})
const plan = elaboratePlan(
  { roots: ['plugin'], config: null, components: { plugin, indexer } },
  { trust: 'execute-render-callbacks' },
)
const runtime = createScopedRuntime(plan)
runtime.install('plugin')
runtime.install('plugin')
runtime.settle()
```

Each installation has its own private `cache`. The nearest ancestor that declares a
private name shadows more distant ancestors. Admission checks that every reachable
parent path provides the declared local name. During teardown, a parent waits for a
child holding its provision.

An export declares a name and a nonnegative integer priority, for example
`exports: { remote: 10 }`. A consumer declares `{ kind: 'global', key: 'remote' }`.
Among active providers, the unique highest-priority provider wins. A tie reports the
contenders through `selectExport('remote')`; `read('remote', slot)` returns
`{ kind: 'conflict' }` while the tie persists. Ordinarily a host uses unique winners
from `snapshot().services`. When the winner changes, a root consumer drains its previous
episode and binds to the new provider. Provision and operation tokens distinguish
generations and exact contributions.

A startup or reaction child inherits the physical provider choices committed by its
parent, projected onto the child's own global dependencies. Declare each such dependency
as global on every parent that can start the child. A parent can declare a dependency
solely for a child to inherit. `CL1033` points to the spawn or reaction edge with a
missing declaration. When an inherited choice becomes stale, the child waits and the
parent's reconciliation retires the old child before starting a replacement episode.

Each startup spawn has a scope within its parent. Each reaction firing has its own
scope, so concurrent calls to the same handler can independently provide and retract
identically named private services. The scoped profile
supports core startup instructions and static reactions. The guarantee matrix records
the conditions of the upstream theorems and the scope of differential verification.

Run the public service handover example and check its declaration from the repository root.

```sh
pnpm build
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check --scoped --strict examples/plugin-system/scoped.json
pnpm --filter @cordis-lint/example-plugin-system start:scoped
```

[Guarantee matrix](../guarantees/theorem-mapping.md) · [HTTP integration](../../tests/integration/scoped-services.test.mjs)

## Write scoped components in TypeScript

Use `createScopedComponentAuthoring` to give components typed capability methods.
The scoped authoring instance takes the same service menu as the core authoring
instance. Its component declaration names private keys, exports and local or global
dependencies. Its render function uses `ctx.use`, `ctx.provide`, `ctx.spawn` and
`ctx.fail`, and the plan fixes its permitted roots. Compile it with `cordis-lint
compile` and admit the resulting scoped IR with `defineScopedPlan`.

[Scoped TypeScript deployment](../../examples/basic/README.md#compile-deployment-settings-into-a-scoped-plan)

## Check the upstream liveness premise

`describeScopedPlan(plan).liveness` records whether the declaration supplies the rank
required by upstream scoped termination and progress. That rank compares every
provider and consumer that mention the same name, including unrelated private scopes,
as well as every child and handler edge. A legal isolated use of a private name can
therefore have structural admission and an unmet liveness premise. Inspect the same
result with `cordis-lint inspect --scoped`.

`describeScopedPlan(plan).controlConfluence` adds the declaration check for the
upstream control and selection theorem. It requires the liveness rank and a startup
program without spawn sites. Compare lifecycle-only runs from the same reachable
state, at quiet and failure-free endpoints. The theorem concerns active fibers,
binding owners and export selection. Reactions can be part of the common starting
state.

For the theorem that includes startup spawns, `describeScopedPlan(plan).spawnConfluence`
reports whether the declaration meets the liveness rank. Admission already enforces
`kSub`, the child-global subset condition. The erased Rocq service instance discharges
the service algebra laws. The theorem also requires the common starting invariants and quiet, failure-free
endpoints. The runtime is checked on replayed schedules, including two HTTP runs that
settle to the same export tie despite allocating different child identifiers.
[Scoped verification](../../verification/README.md)
