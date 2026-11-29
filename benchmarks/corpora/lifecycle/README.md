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

## Evaluate the analyzer

From the workspace root, run the following commands. Each TypeScript project is
loaded in a separate process. The evaluator emits machine-readable JSON with
denominators, verdicts, source anchors, transformation pairs and timing.

```sh
pnpm build
node benchmarks/lifecycle-accuracy.mjs > /tmp/cordis-lifecycle-development.json
node benchmarks/lifecycle-accuracy.mjs --split holdout > /tmp/cordis-lifecycle-holdout.json
```

For a two-engine comparison, build the older revision separately. Copy its
complete `packages/eslint-plugin-cordis/lib` directory into
`packages/eslint-plugin-cordis/node_modules/.lifecycle-eval-baseline` in the
current checkout. Place a `package.json` with `{"type":"module"}` in the
copied directory so Node loads the compiled JavaScript as ESM. This location
lets both analyzers resolve the same TypeScript and runtime packages. The evaluator
checks the shared runtime package identity.

```sh
node benchmarks/lifecycle-accuracy.mjs --split all \
  --baseline packages/eslint-plugin-cordis/node_modules/.lifecycle-eval-baseline/analyzer/index.js \
  > /tmp/cordis-lifecycle-comparison.json
```

The [first comparison](completion-comparison.json) records the baseline
`f79a1c0`, the two analyzer digests, per-case transitions and the worker samples.
The [shared-record follow-up](record-comparison.json) uses the same baseline
and labels. It records the changed subjects and both partition denominators.
The [analysis design](../../../docs/research/lifecycle-analysis-design.md) explains
what each verdict and accuracy measure can establish.

## Observe a deployed violation

Enable runtime tracing on the existing corpus harness and run the controlled
deployments. The application uses the same handlers, provider and terminal as
the independent corpus oracle.

```sh
node benchmarks/corpora/lifecycle/deployment-oracle.mjs
node benchmarks/corpora/lifecycle/deployment-oracle.mjs --traces
```

The checked receipts identify the exact selected invocation and its first
forwarding ticket. They describe a particular run and are reported separately
from static accuracy. The failed-activation, caught-error, spoofed-message,
foreign-owner and rejected-first-use controls test the evidence boundary.

For a joined report, use the same frozen manifest and source files.

```sh
node benchmarks/lifecycle-accuracy.mjs --split all --deployment
```

The separate `deployment` section binds the original case and callback span
to the registration selected by the controlled runner. Each run records the
owner and provider generations, owned registration and exact invocation and
work ticket. The async cases require completion of the first forward before
the duplicate refusal and acknowledgment of that invocation after the
refusal. The two synchronous cases record the different ordering separately.
Input-zero short circuits and a registration that was rolled back supply
controls. Static verdicts and recall retain their original definitions. An
optional static candidate path describes source flow, while the deployment
receipt identifies the callback whose continuation reached the guard. This
experiment covers development cases and requires fresh in-process captures.

### Observe the executed call expressions

```sh
node benchmarks/lifecycle-accuracy.mjs --split all --deployment-expressions
```

This mode starts a local V8 Inspector session in a fresh Node process. At the
existing runtime recorder, it reads the exact request, index, call and work
ticket along with the synchronous or asynchronous caller frames. The loaded
runtime and position-preserving TypeScript output must match the checked
scripts. The report resolves the program counters to authored call ranges,
matches both event tuples against the physical trace in order, and compares
the resulting call paths with the analyzer's candidate paths.

The development experiment records ten complete pairs across 19 executions.
Nine pairs exactly match an Unknown static candidate. In the async-wrapper
case, the same helper expression appears twice and different awaited caller
frames distinguish the two attempts. Short circuits and the rolled-back
registration produce no marked attempts. These are observed executions with
the debugger attached. Static verdicts retain their existing accuracy metrics.
The project verification gate replays the nine exact pairs against the
extracted source-mark checker and exercises path, ticket and acknowledgment
mutations.
[Measured results](expression-comparison.json)
