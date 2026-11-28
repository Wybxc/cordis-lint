# Run TypeScript lifecycle effects

Build components with `defineComponent` and give the runtime the allowed root references.
Calling `install` allocates an instance. Its synchronous activation runs when its dependencies
are ready. Configuration, named services, and component references are ordinary TypeScript values.

| API                                                                 | Responsibility                                                                                                                                        |
| ------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------- |
| `defineCallbackService<Request, Response>()`                        | Defines typed domain registration methods whose arguments project to owned callback keys.                                                             |
| `defineRegistryService<Request, Response>`                          | Defines an identity for a keyed collection of executable callbacks. Activation uses `ctx.use(registry).register(key, handler, priority)`.             |
| `defineEventService<Events>`                                        | Defines a typed subscription service with one payload type per topic.                                                                                 |
| `defineOperationalService<Operations>`                              | Defines a service identity with declared method names. An activation provides its implementation and invocation scopes expose checked method facades. |
| `defineComponent(declaration, activate)`                            | Declares required and optional services, private provisions, public exports, possible children, invocation resources, and an effect bound.            |
| `createLifecycleRuntime({ roots })`                                 | Admits the dependency and child graph, controls generations, and runs activated components.                                                           |
| `runtime.install(component, config, options)`                       | Creates an independent configured instance. An optional `instance` sets the orchestrator's root identity.                                             |
| `runtime.dispatchCallback(service, method, args, request, options)` | Selects a callback using the same domain projector as activation.                                                                                     |
| `runtime.dispatch(registry, key, request, options)`                 | Dispatches a selected callback, returning `value`, `absent`, or `conflict`. Optional `signal` cancels the call cooperatively.                         |
| `runtime.emit(events, topic, payload, options)`                     | Delivers to all admitted subscriptions in the selected generation and reports outcomes.                                                               |
| `runtime.restart(handle)` and `runtime.dispose(handle)`             | Close an activation and drain its children and accepted calls. Restart keeps the configured instance and resolves its dependencies again.             |
| `runtime.inspect()`                                                 | Shows instance scope, phase, generation, committed dependencies, activation failures and cleanup failures.                                            |

A service lives privately when listed in `provides`. Its descendants can declare `local(Service)`
and resolve it from the nearest private ancestor. `exports` publishes a service, optionally with
an explicit priority. Public selection picks the unique highest active provider. A child inherits
its parent's global service view, restricted to the child's declarations. Declare the child's
possible global requirements on its parent and include its reference in `children`.

Use `ctx.has(service)` or `ctx.optional(registry)` to branch on the active view. When provider
identity or optional presence changes, the runtime closes the old activation and reruns the same
TypeScript function after cleanup. A malformed activation, thrown exception, omitted provision,
or effect bound violation withdraws its registrations and releases its acquired resources.
A change of dependency view can make a failed activation eligible again.

## Domain callback services

Use `defineCallbackService` when a service should expose domain operations such as `get` and
`post`. In the HTTP example, the service defines a projector from each method's arguments to
one registration key. A projector can return a string or `{ key, priority }`. The last argument
to the resulting registration method is the business callback.

```ts
const routes = defineCallbackService<Request, Response>()('routes', {
  get: (path: string) => `GET ${path}`,
})

const dashboard = defineComponent({ name: 'dashboard', requires: [routes] }, (ctx) => {
  ctx.use(routes).get('/status', async () => new Response('ready'))
})
```

The host can use `runtime.dispatchCallback(routes, 'get', [path], request)` to share that projector.
The runtime performs priority selection and ties through the callback registry, and withdraws the
entry through its exact inverse. Projectors are synchronous key computations and have their own
static-analysis boundary. The [HTTP example](../../examples/lifecycle-effects) uses both named
HTTP registrations and a separate multicast service.

## Multicast events

Declare a payload type per topic. Each `on` call owns a subscription for the current activation.

```ts
const Notes = defineEventService<{ 'note.created': { id: number; body: string } }>('note events')

const events = defineComponent({ name: 'events', exports: [Notes] }, (ctx) => {
  ctx.provide(Notes)
})

const audit = defineComponent({ name: 'audit', requires: [Notes] }, (ctx) => {
  ctx.use(Notes).on('note.created', async (note, scope) => {
    await writeAuditEntry(note.id, scope.signal)
  })
})
```

Use `runtime.emit(Notes, 'note.created', note)` from a host or `scope.emit(Notes, 'note.created', note)`
from a business callback with the event service in its declared view. An emission reserves each
eligible listener's invocation before running listener bodies. Closing an activation prevents its
subscriptions from taking part in later emissions. Pending listeners retain their service generations
until their calls and cleanup finish, including when the enclosing handler starts an emission without
awaiting it. Registration of the same function twice produces two independently owned subscriptions.

A delivered emission reports a `fulfilled` count and a `rejected` array. Each rejection belongs to
one invocation, so an error in a listener leaves the other listeners' deliveries intact. `absent`
means there was no eligible subscription or no active export. `conflict` means public provider
selection found multiple highest-priority exports. Treat payloads as shared business data and
avoid depending on callback order. Order-independent subscription membership places no constraints
on the external results of arbitrary listener code.

## Calls and resource ownership

A registry entry can hold an ordinary async function. `scope.use(Service)` finds the implementation
from the handler's pinned view. An accepted invocation can finish against the old generation after
that provider stops accepting new calls. The runtime checks the scope each time a method facade is
used. A facade can be captured in a closure and becomes unusable after the call finishes. A signal
revokes further method calls while already-started work retains ownership. Disposal waits until the
callback and tracked host operations finish. A provider that still has a caller remains pinned. Nested `scope.dispatch` uses the registry in the
committed view, propagates cancellation and counts its work toward the enclosing call's drain.

`ctx.acquire` owns a synchronous startup resource with a driver-supplied release. Drivers should
return a resource or task handle and account for read, use and cleanup of that handle. An async
business handler can declare a service identity under `resources` and call `scope.acquire` to obtain
its checked temporary facade. The driver is responsible for the external cleanup contract. The
runtime records cleanup failure and attempts the remaining releases.

Method names supplied to `defineOperationalService` define the callable facade. Provide implementations
with those own methods. Operations should return ordinary business results and retain private external
handles behind their interfaces. A database write can persist after unload, while the connection and
callback follow their lifetime. The same highest priority for multiple executable entries produces a
conflict regardless of function reference equality.

Pass `traceInvocations: true` to `createLifecycleRuntime` to record ownership events. Pull a
batch with `runtime.takeInvocationTrace()`. Recordings contain numeric generations, service
identities, tickets and transitions. Pulling a batch clears its buffer and preserves IDs across
subsequent batches. The example verifier consumes a complete concatenated trace from startup.
[Invocation verification](../../verification/README.md)

The direct runtime enforces ownership and authority at its API boundary. Arbitrary activation
termination, external effects, capability escape away from guarded facades, driver behavior and
semantic equivalence of functions each need their own evidence. The direct API executes the callback
on activation. [Architecture and refinement obligations](../architecture/lifecycle-effects.md)

[HTTP and SQLite application](../../examples/lifecycle-effects) · [Concurrent integration tests](../../tests/integration/lifecycle-effects.test.mjs)
