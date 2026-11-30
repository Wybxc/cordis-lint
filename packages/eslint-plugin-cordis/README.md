# eslint-plugin-cordis

For direct TypeScript components, use `cordis.configs.effects` with TypeScript parser
services, or run `cordis-lint check --effects --project tsconfig.json`. The standalone
analyzer exports `analyzeEffectsSource`. Direct analysis keeps unsupported proof obligations
unknown. [Analysis coverage](../../docs/reference/cli.md)

This package provides the ESLint integration, the standalone analyzer, and
the `cordis-lint` executable.

## ESLint

Enable the effects flat config on TypeScript component files. Configure the
TypeScript parser with a project that includes those files.

```js
import parser from '@typescript-eslint/parser'
import cordis from 'eslint-plugin-cordis'

export default [
  {
    ...cordis.configs.effects,
    files: ['src/components/**/*.ts'],
    languageOptions: { parser, parserOptions: { projectService: true } },
  },
]
```

### `direct-effects`

Use `cordis.configs.effects` on TypeScript source that calls the direct
`defineComponent` API from `cordis-safe`. Supply the TypeScript parser services
shown above. The rule reports asynchronous activation, recognizable escapes of
closed effect authority, and ambient host operations such as direct process
listeners or activation-time global writes. Registered handlers may use ordinary
asynchronous business I/O and receive their own invocation scope. Persistent
unowned registrations and storage that leaks this scope are reported separately.

For a source report with separate activation and handler obligations, call
`analyzeEffectsSource(program, source)` or run `cordis-lint check --effects --project tsconfig.json`.
The audit reads TypeScript symbols and source ranges. Coverage of arbitrary
callbacks and host effects is unknown, so a direct audit with no refusals exits
successfully by default and fails closed under `--strict`.

### Jelly project checks

Use the async flat-config factory to run the same project analysis as
`cordis-lint check --effects --jelly`. It prepares the TypeScript Program and
runs the pinned Jelly engine once while loading the config. Each selected
file receives the diagnostics at its own locations.

```js
import parser from '@typescript-eslint/parser'
import { createJellyEffectsConfig } from 'eslint-plugin-cordis'

export default [
  await createJellyEffectsConfig({
    project: './tsconfig.json',
    entry: 'src/main.ts',
    engineDir: '/absolute/path/to/jelly',
    parser,
    files: ['src/**/*.ts'],
  }),
]
```

The project and engine paths are relative to the working directory unless
absolute. The entry is relative to the tsconfig directory by default. Use
`baseDir` to share a root with the CLI. Optional properties
`publications`, `reactions`, `startups`, `timers`, and `middleware` select the same
additional checks as the CLI. Strict mode reports refusals and outstanding
obligations. Set `strict: false` for refusal diagnostics only.

Candidate coverage applies to the saved project snapshot. Edits to a source,
declaration, or observed resolution input invalidate the snapshot, including
when the file being linted is unchanged. Unsaved buffers are parsed as supplied
and get CL6019 until the saved snapshot is refreshed. A fresh factory result
changes ESLint's cache key when dependency inputs change. For a long-lived
ESLint session, reload the config after a saved project change and keep the
file-result cache off while using that session. Coverage diagnostics apply to
the files ESLint visits. Use the project CLI to check all sources.
[Build pinned Jelly](../../evaluation/jelly-lifecycle/README.md)

### `closed-plan`

Use `cordis.configs.strict` for files that declare plans. Declare each plan as a top-level `const` initialized by `definePlan` or `defineScopedPlan` from
`cordis-safe`. A renamed direct import is supported. Inline objects and
arrays can contain strings, finite numbers, booleans, and null. Properties
use explicit keys. The strict config reports model admission diagnostics,
unresolved constructor bindings, syntax outside the closed declaration
grammar, and missing parser services. A selected file without a recognized
plan reports unknown. For authored-plan render callbacks, the rule reports an unknown
elaboration obligation (CL5001) or a recognized ambient process operation or global
write (CL5002 or CL5003). An admitted lifecycle plan and a verified component
elaboration are separate obligations.

### `compiled-plan`

Use `cordis.configs.compiled` on TypeScript files that export an authored plan. This rule
uses the same bounded interpreter as `cordis-lint compile` and reports refused or unknown
elaboration. It looks up the export `plan` by default. Configure the rule with
`{ exportName: 'sitePlan' }` to select a different export. The optional `config` setting
supplies a JSON file relative to the ESLint working directory. Supply the TypeScript parser
services as for `closed-plan`.

### `native-lifecycle`

For native Cordis plugin files, use `cordis.configs.native` with the same TypeScript
parser configuration. This migration rule reports source ranges for literal startup
service reads outside the declared injection set (CL4001) and recognizable Node
process listener registrations without recognized fiber cleanup (CL4002).

The audit recognizes typed Cordis 4.x setup functions with finite injection declarations,
as shown in the real-project regression. It follows simple immutable aliases. Nested
callbacks, dynamic setup and cleanup contracts require separate review. Findings are
warnings in the native preset and can be promoted to errors by the consumer.

## Standalone analyzer

```js
import { analyzePlan, analyzeProject } from 'eslint-plugin-cordis/analyzer'

const inputReport = analyzePlan(rawJsonPlan)
const sourceReport = analyzeProject('./tsconfig.plans.json')
```

The analyzer reads TypeScript source without running project modules. It
uses the admission checker from `cordis-safe` and reports typed admission
obligations, coverage, and stable diagnostics. A `verified` obligation
records successful admission of its declaration. Imported TypeScript project
files without a recognized plan can make the project result unknown. For scoped JSON
declarations, call `analyzeScopedPlan(rawJsonPlan)` or use `cordis-lint check --scoped`. Scope
the project configuration to plan declarations when checking them in CI.

Tools with a compiler program can call `analyzeSource(program, source)`.
The source must belong to that program. Results cache by program and source
identity. Use `analyzeNativeSource(program, source)` for migration findings or
`analyzeProject('./tsconfig.json', { mode: 'native' })` for a coverage-aware project audit.
Native coverage receives an unknown verdict and contributes zero verified obligations.

The effects audit also checks code that runs when a source module is loaded.
It follows direct project helper calls and visits class static blocks, static
fields, and computed keys. A recognized ambient effect or an unresolved
project call can add a CL6006 obligation even when every component callback
is verified. Project constructors and decorator execution also require
separate evidence. Strict mode rejects these unknown obligations. External
package and host behavior still requires its own ownership evidence.

## Inspecting direct reaction declarations

Pass an exported frozen root array to `cordis-lint inspect --effects --project tsconfig.json --entry src/app.ts --format json`.
The report lists each literal reaction target with its resolved subject lane and
exact projection, when present. `reactionCatalog` checks the selected placement
graph, including dormant declared descendants. It reports the ranks when the
subject grants, inheritance, and ownership constraints can all be established.

A verified declaration catalog is independent of checking activation bodies and
attached generations at runtime. Reaction-bearing selections keep the existing
source certificate unknown. The inspection command exits with status 1 in this case.

## CLI

```sh
cordis-lint init
cordis-lint check cordis.plan.json --strict
cordis-lint check --project tsconfig.plans.json --format sarif
cordis-lint check --project tsconfig.json --effects --format json
cordis-lint check --project tsconfig.json --native --format json
cordis-lint compile --project tsconfig.json --entry src/plan.ts --output plan.json
cordis-lint explain CL1012
```

The executable and analyzer subpath use no ESLint configuration. The ESLint
peer is needed when adding the plugin to a lint run.
