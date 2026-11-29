# Components

Import `defineComponent`, `local` and `withIdentity` from `cordis-safe`.
A declaration gives the runtime the dependency and ownership information it
needs before it calls the activation function.

## `defineComponent(declaration, activate)`

The activation function receives `(ctx, config)`. It must return synchronously.
Use `ctx.start` for asynchronous preparation. The constructor returns an
opaque `ComponentRef<Config>`. Supply per-instance configuration as the
second argument to `runtime.install` or `ctx.spawn`. Use `undefined`
for a component with no configuration.

| Declaration field | Contract                                                                                                                                                     |
| ----------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `name`            | A nonempty name for diagnostics. The reference identifies the definition.                                                                                    |
| `requires`        | Exact service or projection references whose providers must be present for activation.                                                                       |
| `optional`        | Exact references to include when their providers are available.                                                                                              |
| `provides`        | Service references to stage for lexical descendants.                                                                                                         |
| `exports`         | Service references to stage for public selection. Use `{ service, priority }` to set a nonnegative safe-integer priority. A bare reference has priority `0`. |
| `children`        | Component references that this activation can pass to `ctx.spawn`.                                                                                           |
| `resources`       | Operational service or protocol references that this component's invocations can pass to `scope.acquire`.                                                    |
| `maxEffects`      | A nonnegative safe-integer effect limit. The default is `DEFAULT_ACTIVATION_EFFECT_LIMIT` (`4096`).                                                          |

Each declared provision must be established once on a successful activation,
including startup if used. The runtime publishes them together after preparation
succeeds and the captured dependencies are still current. An activation that
throws or exceeds its budget retires its staged effects. The runtime records a
failure for the captured view. It can try again when that view changes or the
host requests a [restart](runtime.md#install-restart-and-dispose).

`provide`, registration, contribution, spawn, acquisition and startup job
registration are managed effects. Startup acquisitions and provisions share the
activation budget. Each [derivation attempt](service-protocols.md#derived-operations)
has a fresh acquisition budget using the same limit.

## Dependency resolution

A root resolves each global dependency against public exports in its
[Realm](realms.md). A unique highest-priority active export provides the
binding. Missing exports and highest-priority ties leave a required binding
unresolved. Activation waits for every required binding.

Wrap a dependency in `local(Service)` or `local(Projection)` to resolve it
lexically. The runtime looks for the nearest ancestor provision of that
service. A child inherits globals from its parent's captured dependency view.
Its parent must declare every global dependency the child can use. A child
begins only while its parent generation is active.

Use `ctx.has(Reference)` to test whether a declared reference is present.
`ctx.optional(Reference)` returns an activation facade or `undefined` for an
absent binding. `ctx.use(Reference)` requires a present binding. A change in an
optional binding can retire and reactivate a component just like a change in a
required binding.

A component can declare several projections of the same physical service.
They share the provider binding and retain their individual member grants.
If both a required and an optional projection of that service are declared,
the physical binding is required. Declare a given reference once and choose
one resolution mode, global or lexical, for each physical dependency.
See [member projections](service-protocols.md#member-projections).

## Definition identity

Two definitions with the same name are distinct references. The same definition
can be installed multiple times, with separate configurations and owned effects.
Pass `withIdentity` a symbol stored in a `const` and the reference when
TypeScript needs to distinguish otherwise structurally identical component,
service or projection types. The runtime checks the reference itself. Each
symbol is associated with one reference.

See [scopes](scopes.md) for the activation methods and [runtime](runtime.md)
for the host operations.
