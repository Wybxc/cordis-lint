# Run TypeScript lifecycle effects

Define services with `defineProtocol` and components with `defineComponent`. A protocol has
one identity and one provider generation. Its members can have different execution semantics.

| Member                                | Provider              | Activation scope            | Invocation scope                           |
| ------------------------------------- | --------------------- | --------------------------- | ------------------------------------------ |
| `operation<Signature>()`              | Implements the method |                             | Calls the implementation                   |
| `callback<Keys, Request, Response>()` |                       | Registers an owned callback | Calls the unique highest-priority callback |
| `multicast<Payload>()`                |                       | Registers an owned listener | Delivers to all eligible listeners         |

`ProviderOf<S>`, `ActivationOf<S>`, `InvocationOf<S>`, and `OperationsOf<S>` expose the
inferred types. A provider supplies its operational implementations through `ctx.provide`.
The runtime creates storage for callback and multicast members when the provider activates.

```ts
const Workspace = defineProtocol('workspace', {
  save: operation<(document: string) => void>(),
  changed: multicast<string>(),
  render: callback<[format: string], string, string>(),
})

const provider = defineComponent({ name: 'provider', exports: [Workspace] }, (ctx) => {
  ctx.provide(Workspace, { save: persistDocument })
})

const markdown = defineComponent({ name: 'markdown', requires: [Workspace] }, (ctx) => {
  const workspace = ctx.use(Workspace)
  workspace.render('markdown', (document) => toMarkdown(document))
  workspace.changed((document) => updatePreview(document))
})

const runtime = createLifecycleRuntime({ roots: [provider, markdown] })
runtime.install(provider, undefined)
const plugin = runtime.install(markdown, undefined)
const workspace = runtime.bind(Workspace)
const result = await workspace.render('markdown', 'An example')
await runtime.dispose(plugin)
```

Within a business callback, `scope.use(Workspace).save(document)` calls the implementation in
its pinned generation. `scope.use(Workspace).changed(document)` and `scope.use(Workspace).render(format, document)`
also use that generation and participate in the enclosing call's drain. A host can create a
dispatch facade with `runtime.bind(Workspace, { signal })`. Every call on a bound host facade
selects the current export. Host dispatch is refused when called from a managed business callback,
including its ordinary asynchronous continuations.

## Identity and keys

A service or component reference is an opaque object identity. Its diagnostic name has no role
in binding. Use `const WorkspaceId = Symbol()` and `withIdentity(WorkspaceId, Workspace)` when
TypeScript must distinguish otherwise identical declarations. The runtime always checks the
actual reference. Two same-shaped references with no explicit symbol can have the same TypeScript type.

Callback members each have their own namespace. The default key is the tuple of domain arguments.
A projector supplied as `callback({ key: (...args) => ... })` may normalize the domain arguments,
and can return a key or a `{ key, priority }` registration descriptor. Use one explicit
`callbackNamespace<Request, Response>(name)` on two members when they should compete in the same
key space. The namespace requires matching request and response types.

A third-party module can use `extendProtocol(Base, name, extraMembers)` to add typed operations
without editing the original declaration. The resulting protocol has its own service identity.
Its provider and consumers declare it explicitly. Inherited members keep their operation
definitions, and a duplicate member name is rejected.

Structural keys support strings, finite numbers, booleans, bigints, null and dense, nested tuples.
`-0` and `0` identify the same number. `defineIdentityKey(name)` creates a reference key that
can also occur inside a tuple. Arrays compare structurally. Registration records the canonical
key at the time of insertion, so later array mutation leaves the contribution in its original
position. Cycles, sparse or accessor-bearing arrays, proxies and nonfinite numbers are refused.
Domain equivalence such as URL normalization belongs in the projector or the application's types.

A legacy homogeneous registry remains available with `defineRegistryService<Key, Request, Response>`.
For legacy named callbacks, two methods share a namespace only with `inCallbackNamespace`.
Raw registry calls have a separate namespace from named callback members.

## Visibility and multicast

A service listed in `provides` is private. Descendants can declare `local(Service)` to resolve the
nearest private ancestor. `exports` publishes a service, optionally with a priority. Public selection
picks the unique highest active provider. A child inherits its parent's global service view, restricted
to its own declarations. Declare the child's possible global requirements on its parent and include its
reference in `children`.

Use `ctx.has(service)` or `ctx.optional(service)` to branch on the active view. A changed dependency
view closes the old activation and reruns its TypeScript function after cleanup. A failed or
over-budget activation withdraws its owned effects.

An emission reserves all eligible listener invocations before running their bodies. Closing an
activation excludes its subscriptions from later emissions. Accepted listeners hold the necessary
generations until their calls and cleanup complete. Registering the same function twice creates
two independently owned effects. Delivery reports a fulfilled count and the rejected invocations;
one listener's failure leaves the other deliveries intact. `absent` means no eligible listener
or provider. `conflict` means the public provider selection tied at the highest priority.
Listeners share the application-supplied payload. Subscription membership has an order-independent
observation, and arbitrary listener side effects follow the business code's own semantics.

## Calls and resource ownership

A registry entry can hold an ordinary async function. `scope.use(Service)` finds the implementation
from the handler's pinned view. An accepted invocation can finish against the old generation after
that provider stops accepting new calls. The runtime checks the scope each time a method facade is
used. A facade can be captured in a closure and becomes unusable after the call finishes. A signal
revokes further method calls while already-started work retains ownership. Disposal waits until the
callback and tracked operations finish. Nested protocol calls use the committed view, propagate
cancellation and count their work toward the enclosing call's drain.

`ctx.acquire` owns a synchronous startup resource with a driver-supplied release. Drivers should
return a resource or task handle and account for read, use and cleanup of that handle. An async
business handler can declare a service identity under `resources` and call `scope.acquire` to obtain
its checked temporary facade. The driver is responsible for the external cleanup contract. The
runtime records cleanup failure and attempts the remaining releases.

Operational descriptors determine the methods that providers and resource drivers must implement.
Operations should return ordinary business results and retain private external handles behind their interfaces. A database write can persist after unload, while the connection and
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
