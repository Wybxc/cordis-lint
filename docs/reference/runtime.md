# Runtime

`createLifecycleRuntime(options)` creates the direct TypeScript runtime.
`LifecycleOptions.roots` lists admitted component definitions, either
plain `ComponentRef` values or [Realm placements](realms.md). Call `install`
to create an instance of an admitted root. The runtime checks the finite
declaration graph, including spawn and reaction edges and possible providers for optional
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
and cleanup. Visibility changes are complete before abort listeners or native
microtask hooks can reenter through host orchestration. Activation failures are available through `inspect()`. A failed
instance can remain stable with the same view.

## Attach an effect to a live subject

`runtime.react(owner, component, subject, config)` takes two live handles and
a reaction component declared by the owner's definition. The subject must
provide the exact exported service lane declared for the reaction. Both
generations and all required captures are checked before the runtime admits the
attachment. Pass `undefined` for an effect with no configuration.

The returned handle identifies the reaction instance. Disposing it removes
its own effects. Disposing or restarting either endpoint also removes those
effects. If both endpoints retire together, the attachment retires once.
Neither endpoint releases its owned effects until the attachment is removed.
A cleanup driver that has yet to finish can delay both endpoints.

Call this operation from the host, outside activation, startup, invocation
and managed retirement. When the subject wraps a native host resource, arrange
for the resource's native disposal to happen during managed teardown. A
notification received after native disposal arrives too late to order the
cleanup. [Declaration and authority](components.md#effects-owned-by-two-components) ·
[DSH scope example](../../examples/dsh-free-search-settings/README.md#two-ended-withdrawal-of-a-dsh-tool-restriction)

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

### Capture a callback for a host registration

Use `runtime.captureCallback(protocol, member, keys, { realm })` when a native
host will keep a callback in its own registry. Capture selects the current
public provider and one callback registration at the supplied key. It
returns a `DispatchResult<CallbackIngress<Input, Output>>`. A successful
capture snapshots the key and binds the returned ingress to the exact
registration.

Pass the host request and its signal to `ingress.invoke(input, signal)`.
Each call rechecks selection. A replacement, conflict, or closed ingress
returns `absent`; a signal that has already been aborted rejects before call
admission. A temporarily shadowed registration can accept calls again if
the same registration becomes selected. Withdrawing that registration
retires its identity.

Call `ingress.close()` from the host to fence new calls immediately and
await existing invocations and their cleanup. The host owns its native
registry withdrawal and supplies any cancellation signal. Already admitted
work holds its captured generations until it finishes.
[Native DSH tool comparison](../../examples/dsh-free-search-settings#native-tool-ingress)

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
| `traceIngress`       | `takeIngressTrace()`       | Host capture identities, dispatch request IDs, close and drain receipts                                                                 |
| `traceReactive`      | `takeReactiveTrace()`      | Derivation revisions, attempts, draft leases and publications                                                                           |
| `traceChronological` | `takeChronologicalTrace()` | Lifecycle and reactive events in emission order, including visibility cuts, normalized contribution data and publication-lease receipts |

`traceIngress` also enables the ordinary lifecycle stream. Each ingress receipt
has an absolute `before` offset in that stream, even when you retrieve the
two streams in batches. A dispatch receipt follows its route event. A drain
receipt follows acknowledgement of every call admitted through the ingress.

`lifecycleTraceIdentity(probe)` reads an already-issued trace ID using an
original Realm, component placement or service-lane reference. See
[Realm trace identities](realms.md#trace-identities).
[Replay and verification](../../verification/README.md)
