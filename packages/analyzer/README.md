# Cordis plan analyzer

The analyzer uses the model's admission checker to inspect raw declarations and
the closed plan declarations recognized in TypeScript source. It reads source
through the TypeScript compiler and does not run application modules.

```js
import { analyzePlan, analyzeProject } from '@cordis-lint/analyzer'

const inputReport = analyzePlan(rawJsonPlan)
const sourceReport = analyzeProject('./tsconfig.plans.json')
```

Each report includes an admission verdict, diagnostics with stable codes,
admission obligations, and the checked declaration count. An obligation
marked `verified` records successful model admission for that declaration.
An unsupported source receives `unknown`. Whole-project analysis includes
compiled local source files and aggregates compiler errors and unknown
sources. Use a dedicated TypeScript configuration to scope the project scan
to your closed plan declarations.

Tools with an existing compiler program can call `analyzeSource(program, source)`.
The source must be the `SourceFile` attached to that program. The analyzer caches
results by program and source identity. A new compiler program gets a new result.
