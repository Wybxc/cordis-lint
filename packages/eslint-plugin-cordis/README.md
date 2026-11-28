# eslint-plugin-cordis

This package provides the ESLint integration, the standalone analyzer, and
the `cordis-lint` executable.

## ESLint

Enable the strict flat config on TypeScript plan files. Configure the
TypeScript parser with a project that includes those files.

```js
import parser from '@typescript-eslint/parser'
import cordis from 'eslint-plugin-cordis'

export default [
  {
    ...cordis.configs.strict,
    files: ['src/**/*.plan.ts'],
    languageOptions: { parser, parserOptions: { projectService: true } },
  },
]
```

### `closed-plan`

Declare each plan as a top-level `const` initialized by `definePlan` from
`cordis-safe`. A renamed direct import is supported. Inline objects and
arrays can contain strings, finite numbers, booleans, and null. Properties
use explicit keys. The strict config reports model admission diagnostics,
unresolved constructor bindings, syntax outside the closed declaration
grammar, and missing parser services. A selected file without a recognized
plan reports unknown.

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
files without a recognized plan can make the project result unknown. Scope
the project configuration to plan declarations when checking them in CI.

Tools with a compiler program can call `analyzeSource(program, source)`.
The source must belong to that program. Results cache by program and source
identity.

## CLI

```sh
cordis-lint init
cordis-lint check cordis.plan.json --strict
cordis-lint check --project tsconfig.plans.json --format sarif
cordis-lint explain CL1012
```

The executable and analyzer subpath use no ESLint configuration. The ESLint
peer is needed when adding the plugin to a lint run.
