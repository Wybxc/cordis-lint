# Package API

- `defineComponent`, `defineCallbackService`, `defineRegistryService`, `defineEventService`,
  `defineOperationalService`, `local` and `createLifecycleRuntime` define and run direct TypeScript effects. The declared graph
  constrains typed capabilities and ordinary callback registration. Business calls pin
  the selected generations until tracked work and resources finish. `EventService` uses
  `EventCapability.on` for subscriptions and `CallScope.emit` or `runtime.emit` for delivery.
  `EmissionResult` reports successful and rejected listener invocations.
  [Direct effects API](../guide/direct-effects.md)
- `defineService` defines typed contribution methods. `createComponentAuthoring` exposes
  `defineComponent` and `elaboratePlan` for declaring and compiling component functions.
  Use `createScopedComponentAuthoring` to render scoped effects. `configurationInput`
  selects a typed JSON value supplied by the compiler.
  [Component functions](../guide/component-functions.md)
- `cordis-safe` exports `definePlan`, `checkPlan`, `describePlan`, `componentsOf`,
  `createRuntime`, `createQueuedRuntime` and `createResourceRuntime`. For [scoped services](../guide/scoped-services.md),
  it exports `checkScopedPlan`, `defineScopedPlan`, `describeScopedPlan` and `createScopedRuntime`. It also exports
  declaration, diagnostic, lifecycle, resource driver, transition and inspection types.
- `eslint-plugin-cordis` exports the ESLint flat config and plan rule. Its
  `eslint-plugin-cordis/analyzer` subpath exports independent plan, source and project
  analysis entry points and report types. `compileProject` and `compileSource` interpret
  a selected authored plan and return admitted IR or source diagnostics. The package
  ships the `cordis-lint` binary.
  See [CLI](cli.md).

The [runtime package guide](../../packages/cordis-safe/README.md) details input rejection,
immutable data, prepared reads, optional presence and service observations.
