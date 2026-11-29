# API reference

## Direct TypeScript runtime

The direct execution API is exported from `cordis-safe`.

| Reference                                 | Main interfaces                                                                    |
| ----------------------------------------- | ---------------------------------------------------------------------------------- |
| [Components](components.md)               | `defineComponent`, `local`, `withIdentity`, `ComponentRef`                         |
| [Service protocols](service-protocols.md) | `defineService`, `extendProtocol`, member descriptors, keys and `select`           |
| [Scopes](scopes.md)                       | `ActivationScope`, `StartupScope`, `CallScope`, `ProviderScope`, `DerivationScope` |
| [Runtime](runtime.md)                     | `createLifecycleRuntime`, installation, retirement, host calls and traces          |
| [Realms](realms.md)                       | `defineRealm`, `RealmPlacement`, incremental admission and lane identities         |

## Finite plans and component authoring

`cordis-safe` also exposes finite declarations and interpreters.

- `definePlan`, `checkPlan`, `describePlan` and `componentsOf` work with
  finite plan declarations. `createRuntime`, `createQueuedRuntime` and
  `createResourceRuntime` execute admitted plans with the corresponding
  runtime interfaces. See the [package guide](../../packages/cordis-safe/README.md)
  for input validation, prepared reads, optional presence and inspections.
- `defineScopedPlan`, `checkScopedPlan`, `describeScopedPlan`,
  `scopedDeclarationOf` and `createScopedRuntime` support finite plans
  with lexical services and exported selection. See
  [Scoped services](../guide/scoped-services.md).
- `defineRenderService`, `createComponentAuthoring` and
  `createScopedComponentAuthoring` construct component render interfaces.
  `configurationInput` reads typed JSON supplied to the compiler. See
  [Component functions](../guide/component-functions.md).

## Analyzer and ESLint

`eslint-plugin-cordis` exports plans and effects linting presets. The
`eslint-plugin-cordis/analyzer` subpath exports standalone analysis of plans,
source files and projects, including `analyzePlan`, `analyzeScopedPlan`,
`analyzeSource`, `analyzeProject`, `analyzeEffectsSource` and
`inspectEffectsAssembly`. Use `compileProject` or `compileSource` to
interpret a selected authored plan and obtain admitted IR or source
diagnostics. See the [analyzer package guide](../../packages/eslint-plugin-cordis/README.md)
and [`cordis-lint` CLI](cli.md).
