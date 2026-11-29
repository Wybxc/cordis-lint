# Independent lifecycle evaluation corpus

These labels target application behavior under the public `cordis-safe` API.
They were fixed against `f79a1c0` before running the baseline analyzer. The
manifest lists source loci independently of reported obligations. Each literal
anchor is unique in its file and starts at the recorded subject. A real
registration remains a subject when an analyzer cannot recognize it.

## Properties and labels

An ordered callback satisfies the continuation property when a reachable
invocation attempts to call its own continuation at most once. Rejection by
the runtime confirms a repeated attempt in an executed witness. A second
successful downstream call is unnecessary. Labels for positive examples
come from source review of control flow and aliasing. The Node oracle checks
their representative branches. Numeric inputs and standard ECMAScript
intrinsics give the closed continuation cases their stated domain.

The asynchronous-work labels concern the promise that represents application
work. The runtime owns accepted child scopes and admitted timer calls.
An application can still start host work that escapes its returned promise.
The scope-lifetime labels concern whether application code attempts to use
borrowed authority after the invocation returns. Runtime revocation prevents
that attempted use from succeeding.

Contract-dependent labels identify open host callbacks with two independently
checked completions. Call sites with no genuine ordered continuation and
callbacks that cannot publish are outside the corresponding evaluation
denominator. The always-rollback case may retain a useful conditional
diagnostic about the isolated callback body.

## Partitions and replay

The development set contains paired continuation transformations, feasible
violations, infeasible paths, and external contracts. The targeted control-flow
group contains regressions found during preliminary review and belongs only
to development. The holdout set labels the unchanged Agent Harness and
Notebook source. Their paired Cordis/SQLite and HTTP/SQLite experiments review
behavior beyond the transformed toy programs. The holdout contains correct
and contract-dependent subjects. Defect recall for its absent violation
class cannot be estimated.

Run the oracle without importing either analyzer.

```sh
pnpm build
pnpm exec tsc -p benchmarks/corpora/lifecycle/tsconfig.json
node benchmarks/corpora/lifecycle/oracle.mjs
```

Pass `--development-only` to omit held-out application execution. Keep
holdout labels and source loci fixed across analyzer rounds. Report per-property
coverage and errors separately for both partitions. The oracle checks
representative native executions and concrete counterexamples. The label
rationales supply the separate source argument for correct cases.
