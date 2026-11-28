# Analyzer

The TypeScript frontend authenticates the imported `definePlan` against the built `cordis-safe` package. It lowers supported literal declarations to immutable data and invokes the same
checker used by the runtime. Source ranges are retained for diagnostics.

The public report includes typed obligations, evidence, and coverage. A verified admission
is a result about the model checker. A candidate plan outside the closed declaration grammar produces a refusal. Source with
no analyzable plan receives an unknown result. The report assesses declarations and leaves
host callbacks to their own contracts. ESLint and the CLI adapt those results.
