# Package API

- `cordis-safe` exports `definePlan`, `checkPlan`, `describePlan`, `componentsOf`,
  `createRuntime` and `createQueuedRuntime`. It also exports declaration, diagnostic,
  lifecycle, transition and inspection types.
- `eslint-plugin-cordis` exports the ESLint flat config and plan rule. Its
  `eslint-plugin-cordis/analyzer` subpath exports independent plan, source and project
  analysis entry points and report types. The package ships the `cordis-lint` binary.
  See [CLI](cli.md).

The [runtime package guide](../../packages/cordis-safe/README.md) details input rejection,
immutable data, optional presence and service observations.
