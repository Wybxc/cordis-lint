# Architecture

| Package                     | Responsibility                                                                  |
| --------------------------- | ------------------------------------------------------------------------------- |
| `@cordis-lint/model`        | Closed program types, plan validation, diagnostic codes and computed bounds.    |
| `@cordis-lint/runtime`      | Lifecycle transitions, provision generations, contribution bags and extensions. |
| `@cordis-lint/analyzer`     | TypeScript frontend, provenance, diagnostics, obligations and coverage.         |
| `eslint-plugin-cordis-lint` | Parser services, per-program analyzer reuse and ESLint problems.                |
| `@cordis-lint/cli`          | Plan and project checks, inspection, diagnostics explanation and reports.       |

Model has no dependency on a TypeScript parser or an execution engine. Runtime and analyzer
depend on model. ESLint and the CLI depend on analyzer. The library packages export built ESM entry points and type declarations. The CLI ships an
ESM executable.

The Rocq submodule defines the reference transition relations and theorem premises.
[Verification](verification.md) instantiates those relations for the project's service
algebra and checks the runtime's labeled steps.
