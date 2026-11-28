# Lifecycle and hot reload

Inputs such as `install` and `dispose` make one state change. Use `settle` before serving a
configuration to external clients. `advance` and `enabled` are useful for deterministic
control and tests. A snapshot taken between those steps may contain contributions from a fiber
still loading.

An installed fiber holds the same provider generations throughout its episode. During
teardown, a provider waits for consumers to release its generations. Undo is newest first.
The parent only passes a child undo record after the child has been removed.

Use `restart` to unload and reload the current provider. Use `createQueuedRuntime` for
replacement by a different component. Dispose the old provider, call `enqueue`, then
`settle`. The queue resolves after that provider has fully left. The queue's theorem
premise requires that children have no provisions.

The default runtime records failure until `reset`. The `superseded` profile discards
failures belonging to an obsolete startup view. `view-scoped-failures` clears failure
marks when their dependency view changes. Each profile has its own Rocq model and
supported component language.

The `confluent-failures` profile uses the same view-scoped transition rules and restricts
orchestration to roots. Admission rules out optional programs, reaction declarations and
startup children that provide services for this profile. The formal agreement concerns
quiet endpoints, the Active and failed bits, and managed service observations.

## Own external resources

Use `acquire` in a closed plan. Its `value` becomes the managed contribution and the
immutable input to its named host driver. A driver acquires one resource and returns a
release function for that exact instance. Use the asynchronous resource runtime to
install and settle the plan.

```ts
import { createResourceRuntime, definePlan } from 'cordis-safe'

const plan = definePlan({
  components: {
    hooks: {
      requires: [],
      provides: ['hooks'],
      program: [
        { op: 'provide', key: 'hooks' },
        { op: 'acquire', key: 'hooks', slot: 'report', driver: 'listener', value: null },
      ],
    },
  },
})

const runtime = createResourceRuntime(plan, {
  listener() {
    const report = () => console.log('reporting')
    process.on('beforeExit', report)
    return () => {
      process.off('beforeExit', report)
    }
  },
})

const instance = await runtime.install('hooks')
await runtime.settle()
await runtime.dispose(instance)
await runtime.settle()
```

The driver table comes from trusted host code. A rejected acquire must leave the host
unchanged or finish its own cleanup before rejecting. Both acquire and release must
eventually settle. A driver can read runtime observations and must not wait for a
mutation on the same runtime while a step is pending. Synchronous reads and inspection
show the last committed managed state until the driver settles.

A rejected acquire marks startup failed and starts managed rollback. Failed native
release is visible in `resourceFailures` as `leaked`, with its token, driver, fiber
and error message. The ledger records the driver’s release outcome. Later teardown still runs. The managed state retracts the
contribution in either release outcome. The runtime's ledger lasts for the lifetime
of the instance. Persist its outcomes separately if they must survive process exit.

The resource profile uses core startup programs and static reaction targets. See the
[report regression](../../tests/integration/report-resources.test.mjs) for process
listener counts across multiple real provider reloads.
