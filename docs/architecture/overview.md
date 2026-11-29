# Architecture

The [direct-execution lifecycle architecture](lifecycle-effects.md) describes the application-facing
runtime, its analysis boundary and the remaining refinement obligations.

| Package                | Responsibility                                                                                                         |
| ---------------------- | ---------------------------------------------------------------------------------------------------------------------- |
| `cordis-safe`          | Typed component and service references, admission, owned effects, runtime lifecycle, and reference-plan compatibility. |
| `eslint-plugin-cordis` | TypeScript analysis, ESLint integration and the `cordis-lint` CLI.                                                     |

The runtime admits a component catalog and executes each activation against a captured dependency
view. Protocol members implement their observation and withdrawal behavior. The scheduler owns
publication, retirement, resource holds and dependency ordering. Analysis and tooling reuse the
plan admission implementation where they operate on recorded plans. The standalone
`eslint-plugin-cordis/analyzer` entry runs independently of ESLint.

The pinned Rocq submodule defines reference transition relations and theorem premises.
Product proofs instantiate those relations and connect selected runtime receipts with the model.
[Verification architecture](verification.md) · [Documentation index](../README.md)
