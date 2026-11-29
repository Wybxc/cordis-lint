# Analyzer corpus and performance measurements

The direct-effects audit emitted 31 obligations for the Notebook application, 69 for Lifecycle
Effects, and 237 for the expanded Agent Harness. All three projects exited successfully in ordinary
CLI mode and returned Unknown. All three exited 1 under strict mode. The expanded Agent Harness
had 89 Verified and 148 Unknown obligations, with no Refused obligations. Its 63 function bodies
with an obligation starting at the function's position are a minority of the 754 bodies in the
program. These measurements concern the source audit. The projects have separate execution and
replay evidence.

The measured source and tooling commit is
[21c67073a7ecb70422e464a9f4c82c782a04dee6](https://github.com/Wybxc/cordis-lint/commit/21c67073a7ecb70422e464a9f4c82c782a04dee6).
The machine was an Apple M4 on arm64 macOS with Node 24.22.3, TypeScript 5.9.3,
ESLint 9.39.5, and typescript-eslint parser 8.73.0. The CLI and the independent measurements
resolved the same installation of TypeScript. The [raw index] records every project, exact CLI
arguments, TypeScript diagnostic, per-file inventory, and timing sample. The [raw reports] preserve
the CLI's JSON fields, and three representative cases also have SARIF.

## Corpus and denominators

Stock tsconfigs cover the full Notebook tutorial, the Agent Harness TypeScript files, and
Lifecycle Effects. Separate configs select the end-of-tutorial Notebook module and include the
Agent Harness JavaScript evidence modules. The four older JavaScript application examples run as
mixed-language inputs, with separate JSON plan admission where the example ships a plan. The
native cohort includes the existing-Cordis bridge, both Agent Harness native adapters, and the
unchanged audit controls extracted from the repository's integration test. The DSH cohort includes
both managed migrations, raw published plugin implementation files, and the ConfigEditor source
shipped with the pinned DSH release. These selections overlap. Project counts should be read
individually. [Corpus manifest] · [Exact tsconfigs] · [Native integration controls]

In the next table, **F** is the count of non-declaration and non-external source files in the
TypeScript program. **C** counts analyzer-recognized component declarations for the direct mode,
and **W** counts the emitted structural words marked exact or unknown. **Fn** counts function-like
syntax nodes with bodies across all F files. The number in parentheses counts bodies whose
starting coordinates match a direct-effects obligation. **Sites** counts all call expressions,
followed in parentheses by an intentionally lexical inventory of calls whose final identifier is
one of the lifecycle names in the measurement script. This inventory includes unrelated methods
with those names and misses aliases, computed member names, and domain-specific registrations.
The counts therefore describe observable source and report surfaces. [Counting code]

| Direct project                                |   F |   C | W exact/unknown | Fn (matched) | Sites (named) |    V/R/U | CLI normal/strict |
| --------------------------------------------- | --: | --: | --------------: | -----------: | ------------: | -------: | ----------------: |
| Notebook application                          |   1 |   4 |             4/0 |       10 (9) |        24 (6) |  17/0/14 |               0/1 |
| Notebook full tutorial                        |  13 |  20 |            15/5 |      47 (34) |     318 (104) |  67/1/54 |               1/1 |
| Agent Harness stock                           |  15 |  29 |           12/17 |     543 (50) |   2,121 (190) | 70/0/119 |               0/1 |
| Agent Harness expanded                        |  18 |  38 |           14/24 |     754 (63) |   2,817 (253) | 89/0/148 |               0/1 |
| Lifecycle Effects                             |   2 |   9 |             3/6 |      50 (20) |      170 (28) |  16/0/53 |               0/1 |
| DSH cache comparison                          |   5 |   3 |             2/1 |       71 (4) |      295 (25) |    9/0/6 |               0/1 |
| DSH settings managed adapters                 |   2 |   8 |             3/5 |      33 (17) |       81 (23) |  17/0/43 |               0/1 |
| DSH settings full comparison and replay entry |  15 |   8 |             3/5 |     548 (17) |   2,185 (194) |  17/0/43 |               0/1 |
| Async Resources                               |   1 |   0 |             0/0 |        4 (0) |        20 (4) |    0/0/0 |               0/1 |
| Hot Reload                                    |   1 |   0 |             0/0 |        2 (0) |        16 (1) |    0/0/0 |               0/1 |
| HTTP Server host                              |   2 |   0 |             0/0 |        4 (0) |        30 (1) |    0/0/0 |               0/1 |
| Plugin System hosts                           |   2 |   0 |             0/0 |        1 (0) |        33 (6) |    0/0/0 |               0/1 |

All direct rows above had zero TypeScript errors under their recorded configs. JavaScript counts
come from programs with `allowJs` and `checkJs: false`. The analyzer visits those files with compiler bindings while JavaScript body diagnostics are disabled. TypeScript declaration
files were excluded from the source audit, with counts for each project in the raw index.

The notebook-tutorial refusal comes from the deliberate unmanaged process-effect example at
`lint/refused.ts`. The notebook application row uses the actual application module without any
tutorial exercises. It still has 14 Unknown obligations, including 6 on its two ordinary operations.
An exact structural word reports a normally returning activation's recognized structural actions.
When the four Notebook words were exact, only 17 of its 31 obligations were Verified. The four
older JavaScript examples emit the project-level “no direct Cordis component definition” Unknown
diagnostic in direct mode. They contribute zero enumerated direct obligations, a gap a percentage
over the emitted obligations would hide. [Tutorial JSON] · [Notebook JSON] · [HTTP Server host JSON]

The source inventory records fewer files with positioned diagnostics or obligations than files
visited. The expanded Agent Harness has 8 of 18 such files, and Lifecycle Effects has 1 of 2.
A function that lacks a matching start may still be visited, contribute to a summary, or have a
diagnostic anchored at a call site. In the 15-file DSH settings case, the 2 files with positioned
obligations are the two managed adapters. There are 29 additional calls with the name or compiler
symbol `defineComponent` from the imported replay harness. None has a matched structural word,
consistent with fixture components built through an injected API object. Scope and
positional evidence should be recorded independently. [Raw index] · [Full settings JSON]

The following table groups emitted direct obligations by check across all of their phases. Cells
contain Verified / Refused / Unknown. A dash means zero obligations of this check. The raw index
preserves every check × phase breakdown, including authority checks inside startup and derivation
scopes, and obligations in operation, handler, local, and publication scopes.

| Project                        | Synchronous activation | Scope lifetime | Managed effects | Bounded effects | Startup authority | Derivation authority | Ordered continuation |
| ------------------------------ | ---------------------- | -------------- | --------------- | --------------- | ----------------- | -------------------- | -------------------- |
| Notebook application           | 4/0/0                  | 3/0/6          | 5/0/4           | 5/0/4           | —                 | —                    | —                    |
| Notebook full tutorial         | 20/0/0                 | 11/0/23        | 18/1/15         | 18/0/16         | —                 | —                    | —                    |
| Agent Harness stock            | 28/0/1                 | 7/0/43         | 13/0/37         | 13/0/37         | 1/0/0             | 4/0/0                | 4/0/1                |
| Agent Harness expanded         | 36/0/2                 | 10/0/53        | 17/0/46         | 17/0/46         | 1/0/0             | 4/0/0                | 4/0/1                |
| Lifecycle Effects              | 9/0/0                  | 1/0/19         | 3/0/17          | 3/0/17          | —                 | —                    | —                    |
| DSH cache comparison           | 3/0/0                  | 2/0/2          | 2/0/2           | 2/0/2           | —                 | —                    | —                    |
| DSH settings, either selection | 8/0/0                  | 2/0/15         | 3/0/14          | 3/0/14          | —                 | 1/0/0                | —                    |

The expanded Agent Harness includes the ordinary file tools and policy middleware, authority
components, versioned startup, Realm isolation, lexical and catalog changes, grouped observation,
grouped settlement, and owned and reactive prompt publication. The per-file result includes
71 obligations for `app.ts` (30 Verified), 46 for grouped observation (12 Verified), 37 for lexical
assembly (14 Verified), 31 for startup policy (8 Verified), 27 for prompt publication
(12 Verified), 11 for prompt ownership (5 Verified), 7 for authority (1 Verified), and 7 for the
Realm benchmark component (7 Verified). Grouped-settlement and Realm drivers and the catalog
script use components defined in other measured files. They do not introduce additional
positioned obligations. This captures both runners and declarations without counting overlapping
imports twice in the same project. [Expanded Agent JSON] · [Agent source]

## Native migration and plan results

| Native project                            | Files | Function bodies | All call sites | Findings | Native scope obligations | TS errors | CLI normal/strict |
| ----------------------------------------- | ----: | --------------: | -------------: | -------: | -----------------------: | --------: | ----------------: |
| Existing Cordis bridge                    |     1 |               8 |             35 |        0 |                1 Unknown |         0 |               0/1 |
| Agent Harness native adapters and imports |     4 |             161 |            392 |        0 |                1 Unknown |         0 |               0/1 |
| Existing integration controls             |     3 |              13 |             19 |        2 |                1 Unknown |         0 |               1/1 |
| Published dsh-free-search implementation  |    72 |           1,862 |          7,617 |        0 |                1 Unknown |         0 |               0/1 |
| Published DSH ConfigEditor source         |     1 |              25 |             91 |        0 |                1 Unknown |         3 |               1/1 |

The full direct audit ran over the repository's managed DSH adapters after installing the exact
releases from their fixture lockfiles. The native audit of published `dsh-free-search@0.9.82`
visited all 72 JavaScript source roots explicitly, with zero external implementation files
excluded by the program filter. The zero findings leave the real plugin's restart behavior unassessed. The compare fixture exercises the original plugin against
`@deepseek-ai/cordis@4.1.0` and records a registration loss after a provider restart. The pinned
plugin uses `appliedContexts.has(ctx)` in `lib/index.js:1546`. The current native detector
targets a literal undeclared startup lookup and unowned process listener on recognized
`cordis` 4.x objects. The package provenance requires the unscoped package name, and the WeakSet restart
guard is outside both detected patterns. A controlled source variation could isolate the effect
of matching the vendor package name.
[Native provenance] · [DSH cache fixture] · [Published-plugin JSON]

The ConfigEditor package `@deepseek-ai/dsh-config-editor@0.2.2-rc.5` ships the measured
TypeScript file. Its source received TS7016 for the missing `js-yaml` declaration at line 7,
TS2307 for `@deepseek-ai/dsh-hmr` at line 9, and TS2748 for an ambient const enum with
`isolatedModules` at line 102 under the recorded config. The native tool's aggregate Refused
comes from compiler errors. Its sole lifecycle coverage obligation is still Unknown. We kept the
same package without introducing replacement declarations or changing the project options to
suppress those errors. The two actual native findings in the integration controls are CL4001 on
`legacy.ts:11:50–72` and CL4002 on `legacy.ts:14:5–41`. The former identifies the missing service
dependency. The latter identifies the listener whose removal requires lifecycle ownership.
The owned and lookalike controls produce neither finding. [ConfigEditor JSON] · [Native control JSON]

These samples do not represent all 55 plugins in the prior DSH report. That work used a different
checker and host replay for a wider ecosystem corpus. The present experiment used the repository's
native migration samples and the two pinned upstream packages available through its real DSH fixture
lockfile. No independent third-party application shipping its own `cordis-safe` integration was
identified in the checked-in corpus. The DSH rows measure published code and repository-maintained
migration adapters as distinct samples. [DSH settings fixture] · [Corpus manifest]

The small Basic source project gave one Verified closed-plan obligation and one Unknown for the
other source file. Both shipped JSON plans, the HTTP Server and scoped Plugin System samples, were
admitted with one Verified plan-admission obligation each. The bounded `compile` entry point
admitted the Basic page app plus both scoped deployment configurations, all with zero TS errors.
Those artifacts are data interpreted by the closed-plan engine. The three direct application
entries, Notebook, Lifecycle Effects, and Agent Harness, each returned Unknown before graph
inspection in `inspect --effects --lexical`. They have no immutable exported `roots` list at
the chosen source entry. A separately authored static assembly of a component subset would
require its own inspection.
[Basic JSON] · [Compile and inspection executions]

## Performance and development workflows

Five measured rounds followed one unreported warm-up per workload. Each command-line sample
starts a new Node process. We alternated the order of `tsc --noEmit` and
`cordis-lint check --effects --format json`. This adds CLI startup, reporting, and output
serialization to the tool's wall time. The in-process experiment separately measures
`ts.createProgram`, `getPreEmitDiagnostics`, the first effects pass over all project sources,
and a first pass over a selected file of another already checked program. Repeated measurements
query the same Program and sources 50 times per round, which exercises the analyzer's report
cache. [Performance code] · [All timing samples]

| Fresh and unchanged-program measurements (median ms) | Notebook (1 file) | Lifecycle Effects (2 files) | Agent expanded (18 files) |
| ---------------------------------------------------- | ----------------: | --------------------------: | ------------------------: |
| Fresh process, tsc                                   |               269 |                         360 |                       580 |
| Fresh process, Cordis CLI                            |               417 |                         517 |                       823 |
| TypeScript Program creation in-process               |              93.0 |                        92.6 |                     124.0 |
| TS diagnostics after creation                        |              45.4 |                        92.1 |                     239.1 |
| Analyzer over all modules after TS diagnostics       |               4.5 |                        12.4 |                      68.6 |
| Analyzer over one file after TS diagnostics          |               4.1 |                        12.2 |                      14.0 |
| Same Program and sources, per analyzer query         |             0.003 |                       0.004 |                     0.019 |

The one-file sample for each app uses the same imports and compiler options as the full project,
and only changes which source reports are requested. The multi-module time includes traversal
and checks across the observed modules. This workload combines cross-file symbol resolution with
the other source checks. The median differences between full CLI processes
also include the Node process and output handling. Analyzer time should be read from the
in-process stages.

An in-memory TypeScript language service changed one actual function body per workload by adding
a harmless `void 0` statement. This gave a new Program in all rounds. The unaffected Lifecycle
file and all 17 unaffected Agent files retained their SourceFile identities. Cordis' report cache
is keyed by Program and SourceFile, so the whole-project query recomputed reports in that new
Program. The two real application rows below illustrate that cache boundary. [Analyzer cache] ·
[All timing samples]

| After one edit (median ms)                            | Notebook | Lifecycle Effects | Agent expanded |
| ----------------------------------------------------- | -------: | ----------------: | -------------: |
| TypeScript language-service Program refresh           |      2.7 |               3.5 |            3.8 |
| TS diagnostics of refreshed Program                   |     18.3 |              52.4 |          186.9 |
| Cordis full-project source query after TS diagnostics |      4.1 |              12.1 |           65.7 |

For an editor proxy we ran ESLint's `lintText` on the real Notebook file, using the normal
tsconfig, the TypeScript parser's `projectService`, and `cordis/direct-effects`. The first typed
lint invocation took 251 ms before the rule was enabled, and the first enabled invocation with
the warmed service took 23 ms. Median representative requests took 1.2 ms for syntax-only,
4.1 ms for typed parsing, 23.9 ms for typed parsing and the rule, and 21.5 ms with the rule and
one function edit. These measurements include ESLint's own setup and project service. Editor
process scheduling, extension IPC, formatting, and keystroke cadence are outside this proxy.
The rule emitted no messages for the Notebook file in any run, as expected
for a rule that shows Refused diagnostics only. The CLI reported 14 Unknown obligations for the
same application module. [ESLint rule] · [All timing samples]

The checked-in corpus index records one independent measurement process per TypeScript case
including compiler setup, diagnostics, the analysis pass, repeats, and inventory. The peak
resident working sets were 276 MiB for Notebook, 298 MiB for Lifecycle Effects, 391 MiB for
expanded Agent, and 431 MiB for the published JavaScript DSH plugin. Those peaks include the
compiler and Node. The peaks measure combined high-water usage for each process. The larger native DSH case had a first native pass of 545 ms after diagnostics. The
scale benchmark below measures the direct mode instead.

| Virtual Notebook modules | Program creation (median ms) | TypeScript diagnostics (ms) | First direct pass (ms) |
| -----------------------: | ---------------------------: | --------------------------: | ---------------------: |
|                        1 |                         89.4 |                        41.7 |                    3.6 |
|                        4 |                         90.6 |                        55.5 |                   13.0 |
|                       16 |                         90.6 |                       113.5 |                   52.6 |
|                       64 |                         92.8 |                       329.8 |                  198.6 |

The benchmark repeats the actual Notebook source in virtual files with the same imports and
library set. It asserts 4 components and 31 obligations per copy. This tests scaling in independent
modules, with no growing inter-module dependency graph. The shared benchmark process peaked at
2,119 MiB across all rounds and program sizes. No per-edit peak RSS or extension-process memory
was measured. [All timing samples]

The enabled ESLint direct-effects rule shows Refused diagnostics only. Strict CLI runs expose the
substantial coverage gap at project scope. A typical direct Unknown diagnostic points at the
enclosing source construct and supplies a general explanation. The same
source position may have multiple separate Unknown obligations, as shown by the Notebook's
two diagnostic rows and 14 Unknown obligations. The JSON preserves phases, evidence, and
ranges. Tracing each affected obligation back to the unresolved helper and verifying a repair
still require a separate investigation. Native control findings give more specific source
ranges and actions. [Notebook JSON] · [Native control JSON]

## Reproduction

Create this report at the measured revision or a descendant containing identical analyzer/runtime
sources, example inputs, and workspace lockfile. From the workspace root, install the workspace,
build the JavaScript packages, and opt into the two locked DSH fixture installs. This experiment
runs static analysis on local files.

```sh
pnpm install --frozen-lockfile
pnpm build
npm ci --prefix examples/dsh-free-search-cache/fixture
npm ci --prefix examples/dsh-free-search-settings/fixture
results="$(mktemp -d)"
node evaluation/linter-status/measure.mjs "$results"
node evaluation/linter-status/entrypoints.mjs "$results"
node evaluation/linter-status/performance.mjs 5 "$results/performance.json"
```

The optional fixtures are marked omitted in the index when their required package versions are
absent. All optional cases ran for this report. Measurements use the local dependency installs.
The raw JSON/SARIF fields match CLI output except for the temporary native-control directory and
the workspace prefix in diagnostic or SARIF strings, which are normalized to portable paths.
Timing values vary with the machine and run. Output reflects the active compiler's decisions.
The raw index records the command to rerun each case. To rerun the expanded Agent audit, use this command.

```sh
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check --effects \
  --project evaluation/linter-status/configs/agent-all.json --format json
```

[raw index]: ../../evaluation/linter-status/raw/summary.json
[raw reports]: ../../evaluation/linter-status/raw/
[Corpus manifest]: ../../evaluation/linter-status/corpus.mjs
[Exact tsconfigs]: ../../evaluation/linter-status/configs/
[Native integration controls]: ../../tests/integration/native-migration.test.mjs
[Counting code]: ../../evaluation/linter-status/measure.mjs
[Tutorial JSON]: ../../evaluation/linter-status/raw/notebook-tutorial.json
[Notebook JSON]: ../../evaluation/linter-status/raw/notebook-app.json
[HTTP Server host JSON]: ../../evaluation/linter-status/raw/http-server-source.json
[Full settings JSON]: ../../evaluation/linter-status/raw/dsh-settings.json
[Expanded Agent JSON]: ../../evaluation/linter-status/raw/agent-all.json
[Agent source]: ../../examples/agent-harness/
[Native provenance]: ../../packages/eslint-plugin-cordis/src/analyzer/native-provenance.ts
[DSH cache fixture]: ../../examples/dsh-free-search-cache/
[Published-plugin JSON]: ../../evaluation/linter-status/raw/dsh-published-plugin.json
[ConfigEditor JSON]: ../../evaluation/linter-status/raw/dsh-published-config-editor.json
[Native control JSON]: ../../evaluation/linter-status/raw/native-controls.json
[DSH settings fixture]: ../../examples/dsh-free-search-settings/
[Basic JSON]: ../../evaluation/linter-status/raw/basic-plan.json
[Compile and inspection executions]: ../../evaluation/linter-status/raw/entrypoints.json
[Performance code]: ../../evaluation/linter-status/performance.mjs
[All timing samples]: ../../evaluation/linter-status/raw/performance.json
[Analyzer cache]: ../../packages/eslint-plugin-cordis/src/analyzer/effects-source.ts
[ESLint rule]: ../../packages/eslint-plugin-cordis/src/eslint/index.ts
