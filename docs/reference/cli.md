# cordis-lint

`eslint-plugin-cordis` installs the `cordis-lint` executable. It checks whether a closed lifecycle plan meets the Cordis model's admission conditions.
Its TypeScript mode reads compiler bindings and inline declarations without executing the project's modules.

```sh
cordis-lint init
cordis-lint check --effects --project tsconfig.json --format json
cordis-lint compile --project tsconfig.json --entry src/plan.ts --export plan --output plan.json
cordis-lint check cordis.plan.json --strict
cordis-lint check a.plan.json b.plan.json --strict --format json
cordis-lint check scoped.plan.json --scoped --strict
cordis-lint inspect scoped.plan.json --scoped
cordis-lint check --project tsconfig.json --strict --format sarif
cordis-lint check --project tsconfig.json --native --format sarif
cordis-lint explain CL1012
cordis-lint inspect cordis.plan.json --format json
```

`check` takes one or more explicit JSON plan files or a single TypeScript configuration. With no
explicit input it checks `tsconfig.json` if present, then `cordis.plan.json`. In a TypeScript plan
declaration, import `definePlan` or `defineScopedPlan` directly from `cordis-safe` and call it with inline data in
a top-level `const`. A project scope that includes sources without a recognized plan can produce
unknown coverage. Pass a TypeScript configuration scoped to plan declarations for a strict plan check. For JSON, pass `--scoped` to check or inspect a scoped declaration
with its roots, dependency kinds and exports. TypeScript checking selects the model from
the constructor binding. `CL1033` identifies a spawn or reaction edge whose parent is missing a
global dependency that its child must inherit. A component function requires its own elaboration evidence.
The checker reports CL5001 when that evidence is missing, and reports CL5002 or CL5003
for recognized ambient operations in the render source.

With `--effects`, analyze TypeScript components written against the direct `defineComponent`
API. Reports contain the recognized component count and obligations for synchronous activation,
scope lifetime and managed effects, with source positions. `--strict` rejects `Unknown` coverage.
Use the typed ESLint `cordis.configs.effects` preset to report definite refusals while editing.

| Obligation             | Recognized evidence                                                                                                                             | Remaining coverage                                                                                            |
| ---------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------- |
| Synchronous activation | Direct async and generator activations, known promise returns and deferred work at recognized sites.                                            | Termination and execution bounds across dynamic or opaque code.                                               |
| Scope lifetime         | Recognized local aliases, escaped contexts and deferred captures of activation authority.                                                       | Interprocedural propagation of unknown aliases, reflection and arbitrary callbacks.                           |
| Managed effects        | Recognizable unmanaged activation effects and persistent unowned registrations. Model service and driver boundaries use their typed provenance. | Host behavior through unknown calls, method contracts, persistence of business writes and driver correctness. |

With `--native`, run a migration audit on a TypeScript project. The audit uses its
own scope and reports exact ranges for supported service and resource findings. Its
report has `mode: "native"`, and the coverage obligation remains unknown, even in
the absence of findings. Findings exit 1. An audit with no findings exits 0 unless
`--strict` is enabled.

| Exit | Meaning                                              |
| ---- | ---------------------------------------------------- |
| 0    | Admitted, or unknown without `--strict`              |
| 1    | Refused, native findings, or unknown with `--strict` |
| 2    | Invalid invocation or an input could not be opened   |

`--format json` writes a report to stdout with format version, verdict, whether strict mode was
requested, plan count, analyzer coverage, admission obligations with evidence, and diagnostics. The
diagnostic `code` is a stable `CL` identifier and `rule` names its underlying checker rule. The
`category` distinguishes a refusal, a native finding and unknown coverage. `--format sarif` writes SARIF 2.1.0 with
rule identifiers and source locations. A JSON plan diagnosis without a source coordinate links to
the document's first line and carries the semantic key path in its properties.
[SARIF 2.1.0 standard](https://docs.oasis-open.org/sarif/sarif/v2.1.0/os/sarif-v2.1.0-os.html)

`compile` interprets a named export from a TypeScript project and admits the recorded IR.
The default export name to look up is `plan`. Its JSON report contains the verdict,
diagnostics, and the IR and elaboration evidence on success. `--config` supplies UTF-8
JSON to `configurationInput<Settings>()`. Compilation checks the supported TypeScript
configuration shape, requires the selected graph to read the supplied file, and
includes its byte digest in the report. Scoped output supplies the permitted roots,
`liveness`, `controlConfluence` and `spawnConfluence` in the report. The raw IR contains roots and
components. `--output` writes just the IR
and replaces the destination only after successful compilation. The destination can
be a previous artifact and must be outside the compilation inputs. Unknown or refused
input exits 1 and leaves the destination untouched. JSON diagnostics use the same
stable `code` and underlying `rule` fields as `check`. The paths supplied to
`--project`, `--entry`, `--config` and `--output` resolve from the current directory.

`explain` prints a diagnostic's meaning and remedy. With no code it lists the catalog. `inspect`
reports startup bounds, per-component ranks and extension eligibility for an admitted JSON plan. It also lists
prepared read outcomes and required host drivers with their declaration paths. Both accept `--format json`. `init` writes a starter JSON plan to
`cordis.plan.json` or the supplied file path, using exclusive creation to preserve existing files.
