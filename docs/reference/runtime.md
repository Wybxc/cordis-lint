# Runtime

`createLifecycleRuntime(options)` creates the direct TypeScript runtime.
`LifecycleOptions.roots` lists admitted component definitions, either
plain `ComponentRef` values or [Realm placements](realms.md). Call `install`
to create an instance of an admitted root. The runtime checks the finite
declaration graph, including spawn edges and possible providers for optional
global dependencies. Cycles and invalid inherited dependencies are rejected.

## Install, restart, and dispose

| Method                                 | Contract                                                                                                                                                              |
| -------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `install(component, config, options?)` | Creates an instance of a root admitted in the chosen Realm and returns a `ComponentHandle` synchronously. A missing required provider can leave the instance waiting. |
| `requestDispose(handle)`               | Requests retirement synchronously. Admitted business code can use it without waiting on work it may hold.                                                             |
| `dispose(handle)`                      | Requests retirement and waits for that instance to finish teardown.                                                                                                   |
| `restart(handle)`                      | Clears the instance's saved activation failure and retires its current generation if present. Returns a promise for current lifecycle settlement.                     |
| `admit({ realm, roots })`              | Validates and appends definitions to the Realm's root catalog. See [incremental admission](realms.md#incremental-admission).                                          |

Pass `undefined` as configuration for a no-config component.
`InstallOptions.realm` selects an explicit Realm.
`InstallOptions.instance` optionally assigns a nonnegative safe-integer
root slot. Live root slots are unique across the runtime. Handles belong
to the runtime that issued them. A disposed instance cannot be restarted.

Each activation creates a generation. A changed captured view retires the
current generation before the instance reactivates. Closing removes its
availability for fresh work and retains holds for admitted calls, dependents
and cleanup. Activation failures are available through `inspect()`. A failed
instance can remain stable with the same view.

## Wait for lifecycle work

`settle()` waits for current lifecycle work, including pending startup,
generation teardown and the current derivation build of a live component.
It can resolve with a waiting or failed instance. Calls in an active
generation and obsolete drafts of a live owner can still be in flight.

`drainRetired()` also waits for outstanding obsolete drafts across the
runtime. The current publication remains available. Its calls become part
of the drain if that publication retires while the barrier is pending.
Both waits depend on admitted work and external drivers eventually settling.
A new wait requested during the resolution of an earlier wait checks the
newly pending lifecycle work. With retirement tracing enabled, a
`retirement-drained` receipt records a resolved drain barrier.

Lifecycle waits are refused inside business callbacks and awaited release
drivers. Managed activation and startup code use their own scopes. Use
`requestDispose` inside business code and wait for teardown at the host.

## Host service access

`runtime.bind(protocolOrProjection, options?)` builds a host facade for
managed protocol members such as callbacks, multicast, middleware and data
observations. Each invocation selects the current public provider at call
time. Its surface consists of managed members. An invocation inside managed business code uses
`scope.use` with an exact declared dependency.

A selected callback or middleware returns a `DispatchResult<T>` with
`kind: 'value'` and a value, `kind: 'absent'`, or `kind: 'conflict'`.
For other member results, see [service protocols](service-protocols.md).

The runtime also supports `dispatch(service, key, input, options?)` for a
legacy registry, `dispatchCallback(service, method, args, input, options?)`
for legacy named callbacks, and `emit(service, topic, payload, options?)`
for a legacy event service. `DispatchOptions` accepts `realm` for
selection and `signal` for cancellation. Host dispatch and binding
are guarded against use from managed code, including across runtime instances.

## Inspection and tracing

`inspect(): LifecycleInspection` returns current instances, their diagnostic
component names and scope paths, phase, generation ID where present,
dependency generations, and outstanding call and dependent holds. The
phases are `waiting`, `activating`, `starting`, `active`, `draining` and
`failed`. The result also reports cleanup failures and available
activation or derivation failures.

Set the appropriate `LifecycleOptions` flag at construction. Each
`take*Trace()` returns the buffered events for that stream and clears
its buffer. Trace identities are consistent across batches of the same
runtime.

| Option               | Reader                     | Records                                                                                                                                 |
| -------------------- | -------------------------- | --------------------------------------------------------------------------------------------------------------------------------------- |
| `traceInvocations`   | `takeInvocationTrace()`    | Invocation admission, pins, managed work and resource cleanup                                                                           |
| `traceStartup`       | `takeStartupTrace()`       | Standalone driver reservation, acquisition, publication and cleanup                                                                     |
| `traceLifecycle`     | `takeLifecycleTrace()`     | Ordered lifecycle, authority, routing, startup and invocation events                                                                    |
| `traceReactive`      | `takeReactiveTrace()`      | Derivation revisions, attempts, draft leases and publications                                                                           |
| `traceChronological` | `takeChronologicalTrace()` | Lifecycle and reactive events in emission order, including visibility cuts, normalized contribution data and publication-lease receipts |

`lifecycleTraceIdentity(probe)` reads an already-issued trace ID using an
original Realm, component placement or service-lane reference. See
[Realm trace identities](realms.md#trace-identities).
[Replay and verification](../../verification/README.md)
