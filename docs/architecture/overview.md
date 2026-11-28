# Architecture

The [direct-execution lifecycle effect system](lifecycle-effects.md) specifies the
application-facing architecture and the obligations for its runtime and analyzer. The
current Rocq-aligned implementation below provides executable reference evidence.

| Package                | Responsibility                                                                                                                      |
| ---------------------- | ----------------------------------------------------------------------------------------------------------------------------------- |
| `cordis-safe`          | Closed program types, shared plan admission, diagnostic codes, lifecycle transitions, contribution services and runtime extensions. |
| `eslint-plugin-cordis` | TypeScript analyzer, ESLint adapter, and the `cordis-lint` CLI.                                                                     |

The model and runtime are separate modules within `cordis-safe`. Model checks have no
dependency on TypeScript's parser or the execution engine. Runtime and tooling call the
same admission implementation. The standalone `eslint-plugin-cordis/analyzer` entry can
run independently of ESLint. The plugin and CLI adapt its reports for their consumers.

The Rocq submodule defines the reference transition relations and theorem premises.
[Verification](verification.md) instantiates those relations for the project's service
algebra and checks the runtime's labeled steps.
