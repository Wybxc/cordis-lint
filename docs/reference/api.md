# Package API

- `@cordis-lint/model` exports `definePlan`, `checkPlan`, `describePlan`, `componentsOf`,
  program/declaration types and diagnostic metadata.
- `@cordis-lint/runtime` exports `createRuntime`, `createQueuedRuntime` and documented
  lifecycle, transition and inspection types.
- `@cordis-lint/analyzer` exports the plan, source and project analysis entry points and
  report types.
- `eslint-plugin-cordis-lint` exports flat configuration and the plan rule.
- `@cordis-lint/cli` exports the `cordis-lint` executable. See [CLI](cli.md).

The [runtime package guide](../../packages/runtime/README.md) details input rejection,
immutable data, optional presence and service observations.
