# cordis-safe

Run TypeScript components directly with `defineService`, `defineComponent` and
`createLifecycleRuntime`. A protocol combines business methods, owned callback registrations and
multicast listeners in one provider generation. Its interfaces are inferred for providers,
activation and business calls.
[Notebook tutorial](../../docs/tutorials/getting-started.md) · [API reference](../../docs/reference/api.md)

## Recorded-plan authoring and reference runtime

The reference runtime exposes the admitted instruction model used in verification.

Write effects with `defineRenderService` and `createComponentAuthoring`. Component functions
use typed domain capabilities and ordinary TypeScript helpers, and an explicit elaboration
call turns their effects into an admitted plan.
[Component functions](../../docs/guide/component-functions.md)

A component plan declares the services it can resolve, the services it may provide, and a
finite startup program. The runtime checks the whole plan, reserves provision names at
installation, and tracks the inverse for every contribution. TypeScript code can host components,
dispatch inputs and read their observations through the public API.

```ts
import { createRuntime, definePlan, describePlan } from 'cordis-safe'

const plan = definePlan({
  components: {
    web: {
      requires: [],
      provides: ['routes'],
      program: [{ op: 'provide', key: 'routes' }],
    },
    docs: {
      requires: ['routes'],
      provides: [],
      program: [{ op: 'put', key: 'routes', slot: '/docs', value: { page: 'Documentation' } }],
    },
  },
})

const runtime = createRuntime(plan)
runtime.install('web')
const docs = runtime.install('docs')
runtime.settle()
runtime.read('routes', '/docs') // { kind: 'value', value: { page: 'Documentation' } }

runtime.dispose(docs)
runtime.settle()
runtime.read('routes', '/docs') // { kind: 'absent' }
console.log(describePlan(plan).ranks)
```

## Author and admit a plan

- `requires` fixes a generation of every declared service during a load episode.
  A `put` can address a required service or one provided earlier by the same program.
- `provides` reserves keys for the entire lifetime of an allocated fiber. Every successful
  program issues one `provide` for each reserved key.
- `optional` names services the component can use when present. At the start of a load episode,
  the exact set of currently visible optional services selects a matching `variants[].when`.
  The base `program` serves every unlisted presence set. Each variant is checked on its own.
  A change in presence makes the runtime unwind before choosing a new variant.
- `spawn` gives the parent responsibility for retiring a child. `reactions` maps event names
  to components, or to finite `{ cases: { payload: component } }` families. When a reaction's
  child requires an agent's entry key, its effects end when either the parent or the resolved
  provider ends. A new provider generation can cause an existing child to activate again.
- `fail` ends a program and starts rollback on the current episode. Reaching the end of the
  list completes startup.
- `put` contributes immutable JSON under one slot and priority. Highest priority wins, equal
  top payloads resolve to that payload, and distinct top payloads produce `conflict`. If the
  slot has no contribution, the provider's `initial` value is its fallback.

`checkPlan(data)` returns structured diagnostic paths for untrusted JSON. `definePlan(data)`
validates and copies the declaration before constructing an opaque plan. For TS authoring,
scope the [strict ESLint rule](../eslint-plugin-cordis/README.md)
to plan files. The [CLI](../eslint-plugin-cordis) can check the same declaration in a TS
project or JSON file. `describePlan` exposes the computed finite program and rank bounds and
whether child declarations meet the optional-confluence and queued-admission restrictions.

A component can take a snapshot of external data as a fixed `world`. A declaration such as
`world: { config: { kind: 'value', value: 'blue' } }` answers
`{ op: 'read', request: 'config', as: 'selected' }`. A later
`{ op: 'put-read', key: 'routes', slot: '/theme', from: 'selected' }` contributes the
sealed value. `{ kind: 'refused' }` lowers to a startup failure at that point and rolls back
the previous contributions. The host acquires input data before calling `definePlan`.
Runtime retries reuse the sealed snapshot. Admit a new plan to use different answers.

## Run a plan

Inputs `install`, `dispose`, `restart`, `reset` and `react` each submit one orchestration
transition. Follow them with `settle` to serve an application at quiescence. `enabled` and
`advance` support deterministic scheduling and diagnostic replay. An accepted input commits
synchronously. A disabled input throws `TransitionRejected` and leaves the state unchanged.
Fiber identities belong to one runtime instance.

Public service observations come from `read` and `snapshot`. They include contributions from
a loading fiber if its target service is already visible. A host that exposes only settled
configurations should finish `settle` before publishing a response or notifying observers.
`inspect` exposes provision generations, undo records and operation tokens for test and audit
traces. It carries stricter identity information than service equivalence under confluence.

The default profile keeps failed fibers inactive until reset. The `superseded` profile
discards a failure if its load was already superseded. The `view-scoped-failures` profile
automatically clears a failure after the committed target view changes and permits the fiber
to load again. These two profiles use core declarations. A persistent failure with an
unchanged view needs an explicit reset.

For provider replacement, `createQueuedRuntime(plan)` exposes `enqueue`, `cancel` and
`admit`. A request can wait for a conflicting provider that is already disposed and still
unwinding. The queue assigns no fiber identity until the head is admitted. Conflicts with
live providers or other queued claims are rejected. This profile requires core declarations
with no child that provides a key, which is the Rocq premise for an empty queue at quiescence.

Use `confluent-failures` for the restricted startup profile in the upstream failure
confluence model. It uses view-scoped failure clearing, accepts only root orchestration
inputs, and admits core plans whose startup children provide no keys. `describePlan`
reports profile eligibility and the declaration paths that prevent it. The
[guarantee matrix](../../docs/guarantees/theorem-mapping.md) gives the theorem conditions
and the scope of the TypeScript replay.

Use `createResourceRuntime` for owned resources such as process listeners and
background tasks. An `acquire` instruction publishes a managed contribution and names a
driver. The driver receives an immutable request and returns that instance's release
function. Installation, teardown, and other mutating operations are asynchronous and
serialized within the runtime. A release failure still retracts the managed contribution
and appears in `inspect().leaked` and `inspect().resourceFailures`. See the
[recorded-plan resource guide](../../docs/guide/lifecycle.md#own-external-resources) for the host contract.

Use `defineScopedPlan` and `createScopedRuntime` for private per-instance keys and public
exports. Local dependencies select the nearest private ancestor. Global dependencies
select a unique highest-priority active export and rebind when selection changes.
See the [scoped services guide](../../docs/guide/scoped-services.md).

To migrate a host, move lifecycle-owned configuration writes into contributions and turn
startup or teardown callbacks into declarative service and child operations. Read the resolved
service in the host adapter. [The managed HTTP example](../../examples/http-server) shows this at an
actual request boundary. The [native Cordis example](../../examples/existing-cordis) integrates a service through public APIs. Host I/O has its own lifetime contract.

The [verification guide](../../verification) links the package's behavior to theorem premises,
records the verified service model and describes how to replay the runtime.
