# Cordis Lint static analysis research report

Measured analyzer and application revision `21c67073a7ecb70422e464a9f4c82c782a04dee6`.
The Rocq baseline is the original upstream revision `4c4726c4976ad8b6399b82e594d6a8b07803112d`.
The study examines the TypeScript implementation, runs the public analyzer and its CLI and
ESLint adapters, and compares selected source conclusions with concrete runtime observations.
[Analyzer revision](https://github.com/Wybxc/cordis-lint/commit/21c67073a7ecb70422e464a9f4c82c782a04dee6) · [Rocq lock](../../verification/rocq.lock.json)

## Executive summary

The current tool delivers several different claims. Closed plans can reach the same finite
admission checker that the runtime uses. Recorded render compilation adds a fuel-bounded
source interpreter and records the source and plan digests. Direct TypeScript audit proves
local facts for supported fragments and finds specific scope escapes, ambient effects,
and activation mistakes. Native Cordis audit provides migration findings. Treating the verdicts
from those modes as one quality metric obscures what each can establish.

The practical value is visible in a small example that type-checks and runs. A direct component
installs a process listener outside an owner. The listener survives disposal. The typed ESLint
rule points at the registration and the CLI emits a `CL6003` refusal. Moving the resource into
a registered acquire-and-release pair removes the leak in the exercised run. That repair still
leaves the arbitrary driver's contract open to static analysis.
[Public entry points and engineering controls](linter-architecture.md#diagnostics-and-engineering-use)

The largest gap is the connection between local source evidence and system-wide correctness.
The audit can admit a direct project whose closed callback never supplies an advertised
service. The explicit assembly check and runtime activation have independent reasons to reject
that configuration. A checked trace provides evidence for the recorded execution. Obtaining
an upstream theorem for arbitrary direct TypeScript requires an abstraction and a justified
composition argument across both boundaries.
[The formal property matrix and evidence chain](linter-formal-evidence.md)

## Scope and meaning of results

| Result         | Interpret it at this boundary                                                                                                                                                                   |
| -------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Verified       | The selected checker emitted positive evidence for the named obligation and recognized input fragment. Source evidence is computed by the TypeScript implementation.                            |
| Refused        | The relevant mode emitted evidence of a failed rule or admission condition, or reported a TypeScript error. A refusal can enforce a declared source policy before the runtime ever executes it. |
| Unknown        | The selected audit lacks positive or negative evidence. Its inference may be incomplete, a dependency or contract may be opaque, or the claim may lie outside its supported model.              |
| Native Finding | An authenticated native Cordis source pattern merits migration review. A finding can fail the CLI and coexist with an Unknown audit verdict.                                                    |
| Admitted       | The aggregate result for the selected mode and its emitted obligations. The input profile determines the strength of the result.                                                                |

Program admission, an observable lifetime error, and eligibility for a Rocq theorem are
separate questions. The runtime can reject an invalid capability or too many effects as
they are attempted. Static analysis adds value when it establishes that an execution never
needs those guards, detects unmanaged effects that the runtime cannot own, or supplies
side conditions for a conditional proof. Opaque drivers still have to establish physical
release and settlement, and arbitrary TypeScript termination and observational equivalence
are undecidable in general.
[Property definitions, premises, and responsible enforcement layers](linter-formal-evidence.md#correctness-matrix)

### How the analysis works

A TypeScript `Program` is built for a configured project, including its project references.
Typed ESLint supplies its own `Program` and maps the ESTree Program to the TypeScript
source. Installed-package identity and compiler symbols authenticate the operations.
Closed plans decode submitted data to the shared model checker. The direct audit combines
symbol-aware syntax checks with a restricted, fuel-bounded interpreter over values,
capability origins, and structural effects. Selected assembly reads a specific root
catalog and constructs an admission graph. Render compilation interprets an explicitly
selected entry under its own limits. Native checks use authenticated migration patterns.

These are several analysis engines with different abstract states. There is no shared
general-purpose CFG, heap model, imported effect-summary format, or across-edit cache.
The architecture supplement identifies the current path, flow, context and field sensitivity
of each engine and provides executable examples for all requested language features.
[Module graph, intermediate representations, and language subset](linter-architecture.md)

## Real applications and denominators

The complete corpus includes distinct TypeScript and JavaScript configurations as well as
finite plans. Stock and expanded configurations intentionally overlap. Each row below stands
for a project run and elapsed times are for that run. Counts by phase, obligation, diagnostic
code, and source inclusion are in the raw artifacts.

| Project and mode                                       | Sources | Recognized declarations | Verified | Refused | Unknown |
| ------------------------------------------------------ | ------: | ----------------------: | -------: | ------: | ------: |
| Notebook application, effects                          |       1 |                       4 |       17 |       0 |      14 |
| Notebook tutorial including negative controls, effects |      13 |                      20 |       67 |       1 |      54 |
| Agent Harness stock, effects                           |      15 |                      29 |       70 |       0 |     119 |
| Agent Harness expanded JavaScript scenarios, effects   |      18 |                      38 |       89 |       0 |     148 |
| HTTP and SQLite application, effects                   |       2 |                       9 |       16 |       0 |      53 |
| Released DSH tool migration, effects                   |       5 |                       3 |        9 |       0 |       6 |
| Released DSH settings and publication fixture, effects |      15 |                       8 |       17 |       0 |      43 |
| Stock DSH Free Search `0.9.82`, native                 |      72 |                       0 |        0 |       0 |       1 |

The Notebook refusal comes from a deliberate bad fixture. Its first strict checkpoint has
11 Verified obligations and zero model-checked declarations. The full Notebook is a materially
different program. Four runnable examples that still use a recorded plan or an adapter produce
zero direct-effect obligations and a project Unknown. Source coverage counts those files.
Native migration controls report two expected findings, including the unowned listener.
The stock DSH plugin has zero findings under this audit. The earlier DSH runtime report needs
different evidence for registration conflicts, reload order, and ownership of effects across
actual unload. The published ConfigEditor run also illustrates that TypeScript diagnostics can
refuse a native audit without finding a native lifecycle issue.
[Workload inventory, recognition gaps, and measured commands](linter-measurements.md) ·
[Raw corpus and per-obligation counts](../../evaluation/linter-status/raw/summary.json) ·
[DSH report acceptance scenarios](../guarantees/limitations.md#practical-acceptance-from-the-dsh-report)

## Unknown root causes

A project report can place several Unknown obligations on one callback and emit a single
`CL6000` at a different source expression. Counting diagnostics as proof failures therefore
gives the wrong denominator. We replay the stock reports and compare them for exact equality
with reports from a disposable copy of the built analyzer. A research observer in that copy
records the actual branch that withheld a positive proof and the interpreter's first
obstruction where one exists. It leaves the stock code and emitted verdicts unchanged.
Separate authority and continuation checks that expose no narrower failing witness remain
explicitly coarse. For an opaque higher-order call, the first missing proof may be a callee
summary. It does not establish that the call actually escapes its capability.

The raw classification lists all 480 emitted direct Unknown rows across 12 effects
configurations, with each obligation location, classification, and observed root.
The configurations overlap and can report the same site more than once. Multiple checks
can share a root.
An unrecognized component has no per-callback row, so omission and TypeScript coverage are
reported separately. In native mode the project-level Unknown is a coverage boundary rather
than a statement about one source expression. Closed-plan Unknown likewise refers to coverage
or an unsupported declaration path. The study retains these original mode-specific results.
[Observer and classification](../../evaluation/linter-status/unknown.mjs) ·
[Per-obligation root observations](../../evaluation/linter-status/raw/unknown-causes.json) ·
[Untouched mode reports](../../evaluation/linter-status/raw/summary.json)

| First blocking category in Agent Harness       |   Stock | Expanded | What could address it                                                                                             |
| ---------------------------------------------- | ------: | -------: | ----------------------------------------------------------------------------------------------------------------- |
| Property, object, or service value abstraction |      32 |       38 | Track a small set of record fields and provenance of returned service values.                                     |
| Missing positive callback context              |      15 |       21 | Let authenticated callbacks enter the positive engine with phase-specific context or a verified contract.         |
| Ordered invocation or continuation             |      19 |       19 | Verify handler-body summaries separately from direct one-shot continuation bounds.                                |
| Resource, startup, or derivation contract      |      15 |       15 | Track structured task and lease protocols. Provide explicit evidence about external acquire and release behavior. |
| Constant, mutable state, or configuration      |      15 |       25 | Distinguish frozen read-only configuration and aliases from opaque shared or mutable state.                       |
| Receiver or service identity                   |       7 |        7 | Preserve authentic service and projection identities through helper parameters and returned values.               |
| Scoped asynchronous work                       |       3 |        3 | Distinguish joined work, outstanding handles, and work that outlives its owner.                                   |
| Control flow, return convention, or bound      |       1 |        2 | Use a CFG and prove entry or progress contracts where relevant.                                                   |
| Additional or unexposed proof boundary         |      12 |       18 | Instrument or emit a narrower failed premise before estimating an improvement.                                    |
| **Emitted Unknown**                            | **119** |  **148** |                                                                                                                   |

The stock 119 Unknowns map to 42 distinct location-and-reason pairs. The expanded run maps
148 to 52. The entries measure present barriers rather than possible gains. A change that
allows configuration fields can expose a later external driver contract, for example.
The private observer cannot count unanalyzed components or identify a unique causal chain
through arbitrary third-party code.

### Representative barriers

| Actual site and minimal shape                                                                            | Blocking evidence                                                                                                           | Independent evidence for safety and missing premise                                                                                                                                                                                                                                                                                                                                                              |
| -------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Agent `SharedModel` passes an implementation function in `provide(Model, { infer })`.                    | The activation interpreter rejects the implementation field as neither closed data nor a closed method with a known body.   | The harness exercises the configured model under native and managed adapters. A general proof needs provenance and a contract for the function selected at installation. [Source](../../examples/agent-harness/app.ts#L81-L85)                                                                                                                                                                                   |
| Agent `Rules` contributes `{ value: config.policy, priority: config.priority }` under a configured name. | General parameter fields and the resulting validated registry inputs have no precise abstract values.                       | The runtime checks supported contribution data and the harness exercises policy changes. A small record-and-contract domain could prove properties of closed, validated configurations. Arbitrary numeric or mutable input still needs a premise. [Source](../../examples/agent-harness/app.ts#L100-L111)                                                                                                        |
| The Agent `Driver` passes closures capturing `turn` to `performTurn` inside `withScope`.                 | Scope-local work has no positive body profile, including the higher-order calls and joins.                                  | File and SQLite scenarios check representative draining and resource order. A proof must say which closure is called, under which scope, how often, and when it or its scheduled work completes. [Source](../../examples/agent-harness/app.ts#L192-L219) · [Runtime acceptance](../../tests/integration/agent-harness.test.mjs)                                                                                  |
| Agent startup policy passes `next` to `enforce(scope.use(...), job, next, ...)`.                         | The direct continuation proof declines forwarding. Here the helper's source is visible and its forwarding site can be read. | The harness tests real policy dispatch. A summary would have to bind the forwarded capability to the callee's single awaited call, branch conditions, and non-escape. A passing invocation is evidence for that input. [Helper and call](../../examples/agent-harness/policy-startup-evidence.ts#L156-L168) · [Registration](../../examples/agent-harness/policy-startup-evidence.ts#L230-L235)                  |
| HTTP SQLite startup awaits acquisition, compensates initialization failure, then publishes operations.   | The startup obligation has no positive proof for arbitrary termination, lease transfer, and host release contracts.         | Tests use SQLite and observe release and replacement order. Announcing a function summary from syntax alone would leave the file open and close operations unproved. Ownership and host settlement need separate evidence. [Source](../../examples/lifecycle-effects/app.ts#L92-L129) · [Runtime tests](../../tests/integration/lifecycle-effects.test.mjs)                                                      |
| The DSH adapters take configuration and wrapper closures crossing the local host boundary.               | The abstract interpreter lacks positive context for some wrapper callbacks and concrete business/property behavior.         | The published fixture supplies observed lifecycle evidence and native parity through real HTTP and SQLite. The dependency contracts for arbitrary DSH settings, prompt assembly, and query failures still need explicit scope. [Managed tool adapter](../../examples/dsh-free-search-settings/fixture/managed-tools.ts) · [Coupled replay](../../examples/dsh-free-search-settings#replay-the-coupled-lifecycle) |

Local variable and alias inference, better handling of simple frozen fields, and certain
phase-specific summaries are implementation opportunities. Driver correctness, module
effects, initial invariants and eventual completion require evidence from the surrounding
system. Unrestricted termination, aliasing and observational equivalence still require
conservative behavior even with a stronger analyzer.

## Soundness and false-refusal experiments

The experiments use actual compiler bindings and the four ESLint rules, their CLI counterparts,
and runtime controls where execution is a relevant oracle. The valid, invalid and opaque
controls are separate. A type or runtime failure can test an admission guard. It cannot serve
as ground truth for unrelated source properties. The repository regression suite additionally
covers mutable aliases, invalid authority and ordering, detached continuations, escapes through
objects and helpers, optional and revoked capabilities, exception paths and typed lookalikes.
[Minimal mutation runner and inputs](../../evaluation/linter-status/soundness.mjs) ·
[Full outputs](../../evaluation/linter-status/raw/soundness.json) ·
[Feature probes and runtimes](linter-architecture.md#observed-language-subset)

| Control            | Positive case                                                                               | Negative case                                                                                  | Withheld or profile-specific evidence                                                                                                                              |
| ------------------ | ------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `closed-plan`      | Closed finite declaration admitted.                                                         | Undeclared service access gives `CL1012`.                                                      | A file with no plan is Unknown. An inline-plan call using a helper for declaration data is refused by the frontend profile with `CL2003`.                          |
| `compiled-plan`    | A bounded authored provider emits its declared provision and gets finite plan evidence.     | The same provider omits its provision and receives `CL1013`.                                   | Mutation of captured storage is Unknown with `CL5101`. The compile command fails without treating that gap as a semantic counterexample.                           |
| `direct-effects`   | A known provider emits managed and bounded activation evidence.                             | Ambient listener registration produces `CL6003`, with a listener still present after disposal. | Asynchronous startup has independent body contracts and the control remains Unknown. Literal dead code exposes a conservative false refusal relative to execution. |
| `native-lifecycle` | A native-owned hook removes the same listener in the tested run. The audit remains Unknown. | Direct unowned registration emits `CL4002` in migration mode.                                  | A closure hides registration from the scan. An unrelated `scope.effect` can also silence the pattern while the listener survives disposal.                         |

### Direct obligations and negative controls

The targeted tests use the most specific evidence each obligation currently returns.
The budget and continuation negatives do not have an independent Refused classification
in the positive checker. Refusal of an authority escape is recorded by the scope check,
and the runtime independently protects the effect limit and one-shot continuation.

| Obligation             | Positive control                                                                | Negative or unresolved control                                                                                                     |
| ---------------------- | ------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------- |
| Synchronous activation | A closed activation falls through or returns void.                              | A known async activation is refused with `CL6001`. An opaque return can leave the convention Unknown.                              |
| Scope lifetime         | Local registration with a closed data-only handler.                             | Authority returned through an authenticated forwarder gives `CL6002`. A mutable or opaque forwarder cannot establish safety.       |
| Managed effects        | Registered closed effect under the active capability.                           | Direct process listener gives `CL6003`. An arbitrary startup driver contract stays Unknown.                                        |
| Bounded effects        | Exact bound from finite registration sites, checked against the declared limit. | A registration with limit zero leaves the proof Unknown. The actual runtime declines the effect.                                   |
| Startup read authority | Immutable alias to the exact declared startup projection.                       | A known different projection is refused with `CL6004`. Opaque provenance can be Unknown.                                           |
| Derivation authority   | The exact declared observation member at each input coordinate.                 | A known missing source or invalid member is refused with `CL6005`. A tuple with opaque identity can be Unknown.                    |
| Ordered continuation   | Bound of zero or one for a direct use or immutable alias.                       | Repetition and forwarding beyond the lexical checker leave the bound Unknown. Definite escape remains a separate `CL6002` finding. |

[Analyzer regression cases](../../packages/eslint-plugin-cordis/test/effects-source.test.mjs) ·
[Runtime application controls](linter-architecture.md#observed-language-subset)

### Confirmed boundaries

- **False refusal relative to execution.** An activation with literal
  `if (false) process.on('beforeExit', listener)` still gets `CL6003`.
  The program type-checks and the branch cannot run. Before and after disposal the probe
  sees zero new listeners. The syntactic policy explains the finding. A diagnostic claiming
  an actual reachable ambient effect would be too strong. The active-branch control leaves
  one listener. The manual acquire/remove-by-same-function control also leaves zero, yet
  executes operations that violate the ambient-source policy. These two zero-leak programs
  illustrate different reasons for reviewing the diagnostic.
- **Missed native issue.** The native listener rule treats the existence of a recognized
  cleanup-related operation as evidence to suppress that finding. An unrelated empty effect
  satisfies the heuristic. The probe shows one listener still installed after the native
  fiber disposes. This is a false negative for the migration finding and the overall
  report remains Unknown. The probe does not rely on an untyped `dispose` hook.
- **Project-level omission.** A module-level listener is outside the direct callback
  proof. A program with an empty component and a separate ambient module initializer
  receives an admitted callback audit, while the process listener survives disposal.
  The positive callback facts hold. Presenting `admitted` as assurance about the whole
  module would be false. The report needs an explicit coverage boundary before it can support
  that stronger claim.
- **Independent admission.** The closed callback with a missing declared provision
  still produces an admitted `check --effects` report. The explicit selected assembly
  check can inspect its structural word and reject the missing provision, and the actual
  runtime reports a failed instance. A verified bound of zero has the correct narrow meaning.
  Similar distinctions apply to a candidate assembly whose projection excludes callback
  register debits. The direct audit and runtime effect limit check have the additional duty.
  [Projected budget probe](linter-architecture.md#diagnostics-and-engineering-use)

No experiment here establishes soundness of the source interpreter. We looked for unjustified
local positive claims using forged descriptors, deferred `next`, multiple calls, mutable aliases,
opaque library targets, and effects outside the callback. The controls expose coverage and
aggregate-interpretation gaps. They support the checked local examples when their stated
environment assumptions hold. Tool output alone cannot settle whole-module safety, release
correctness, or all reachable lifetime properties.

## Performance and developer experience

On the measured Node 24.22.3 and Apple M4 setup, the median cold effects CLI times were
417 ms for Notebook, 517 ms for HTTP/SQLite, and 823 ms for the expanded Agent Harness.
Separate `tsc` processes ran in 269, 360, and 580 ms respectively. A lower-level analyzer scan
after a typed Program took 4.5, 12.4, and 68.6 ms. These measurements have different process
and setup boundaries and should be read with the compiler and archive samples.

A repeated query for the same Program and SourceFile benefits from the existing cache.
A one-function edit can produce a new Program even when TypeScript preserves the unchanged
files. The Agent edit retained 17 unchanged SourceFile identities and still ran a new
full analyzer pass at a 65.7 ms median. The Notebook Node-API ESLint proxy measured about
251 ms for the initial typed parse, 24 ms for warm typed editing with the rule, and 21 ms
for the one-function edit. This is an editor-like proxy with parser-service overhead, not
an end-to-end IDE measurement. Scale sweeps, per-phase timings, RSS and all five samples
are available separately.
[Timing methods and memory](linter-measurements.md#performance-and-development-workflows) ·
[Raw timing samples](../../evaluation/linter-status/raw/performance.json)

For routine ESLint use, the direct preset opens on definite diagnostic candidates and
suppresses project coverage Unknowns. That keeps regular feedback manageable. Exact locations
for stale capture and ambient registration help developers make targeted changes. The simpler
diagnostics can describe a syntactic violation well, but a project-level generic `CL6000`
does not explain every unresolved obligation or show its dependency path. Strict CLI checks
are useful for deliberately small source profiles or certification boundaries that actually
require every emitted premise. A large direct project can be valid and valuable with an
Unknown certification result.
[Rule behavior, diagnostics, and repair examples](linter-architecture.md#diagnostics-and-engineering-use)

## The Rocq boundary

The evidence chain for direct code has distinct stages. Local return, authority, and effect
facts describe the selected source fragment. Structural words cover selected managed effects
on normal return. A declared closed catalog and its rank can establish conditional assembly
premises. Actual runtime admission and the accepted chronological trace then demonstrate
what a particular run did. An applicable upstream theorem needs all of its additional
algebraic, lifetime and host premises, including the relation between an observation and
its operational interpretation.

The trusted boundary includes TypeScript parsing and symbol resolution, installed-package
identity, handwritten abstract values and effect recognition, module instantiation assumptions,
runtime witnesses and their encoders, and the reference model extraction. The Rocq proofs
check the named model and replay connections. The direct TypeScript analyzer and JS module
loader are not themselves verified against a semantics of unrestricted TypeScript. Scope
counts from strict direct checks and finite plan compilation cannot by themselves justify that
missing simulation. We found no tested direct TypeScript application with a complete static
certificate from the analyzer to the upstream whole-system properties. Some recorded finite
plans have stronger admission evidence under their own profiles.
[Formal sources, theorem premises, and trusted computing base](linter-formal-evidence.md#end-to-end-evidence-chain-and-trusted-boundaries)

## Candidate research directions

| Priority and direction                            | Observed problem and feasible design                                                                                                                                                                                                                                                                                                                                                               | Soundness obligation and acceptance                                                                                                                                                                                                                                                                                                                                                                                 |
| ------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| **1. Phase-aware compositional summaries**        | Genuine capabilities pass through visible helpers, callbacks, and typed wrappers. Use an explicit IR for authority, deferred calls, transferable results and required lifetime. Start with the existing proven fragments and immutable lexical calls, then give each verified summary a conservative join and an explicit opacity boundary. The current recognizers can supply the first frontend. | Define invocation and escape semantics for the IR, with an interpretation of aliasing and normal/exceptional exit. A summary may certify only authenticated origins with satisfied preconditions. Accept a forwarded `next` case only if the same summary rejects or withholds evidence from multiple, deferred and escaping calls. Compare matched source sites and retained findings across the unchanged corpus. |
| **2. Small CFG and property domain**              | Literal dead branches cause refusal, while immutable configuration fields and simple joins produce Unknown. Use a bounded CFG with unreachable edges, finite records with frozen or proven-local ownership, and a conservative join over allocation sites.                                                                                                                                         | Formalize observable reads and exceptional edges, including getters and mutation. Expect the literal-dead refusal and frozen-record controls to improve. Re-run alias writes, proxies, hostile getters and opaque inputs. Cap per-function state growth and measure both full and edited performance.                                                                                                               |
| **3. External resource and module contracts**     | Real SQLite, file and DSH drivers depend on termination, ownership, and physical release which declaration files cannot express. First establish a small vocabulary for acquire/release, owned children, joins and borrowing. Version a summary or contract at the exact source or build digest.                                                                                                   | Separate verified body facts, audited declared contracts, and opaque dependencies in evidence. Define how substitution preserves authority and outcome obligations. Test release failure, cancellation, delayed acquisition, and wrong-version summaries. General external completion remains a premise.                                                                                                            |
| **4. Projection and certificate composition**     | A valid local structural word and a ranked source catalog leave runtime identity and all-effect alignment open. Establish correspondence for a finite sealed fragment and link each system claim to its exact prerequisites.                                                                                                                                                                       | Prove the abstraction conservatively transports accepted source evidence to the runtime model. Differentially perturb emitted identity, order, and inferred bounds. Start with source cases where sealed runtime replay already has a witness. Avoid widening acceptance merely to increase certified counts.                                                                                                       |
| **5. Audit coverage and incremental engineering** | Generic CL6000 aggregates lose a causal path, and new Programs trigger new scans. Stabilize per-obligation witnesses and report deliberately unrecognized source. Reuse summaries keyed by semantic dependencies rather than file names.                                                                                                                                                           | Reuse only when origins, imported contracts and configuration fingerprints still match. Validate with one-function edits, cross-file alias changes, missing declarations, native heuristic negatives and an unchanged source-oracle corpus.                                                                                                                                                                         |

Adding isolated patterns remains economical when the semantic target is small and independent.
The one-shot continuation fact is a productive example. A sequence of similar patterns
would make activation capabilities, deferred phases, and imported summaries agree only by
convention. Build the shared summary semantics for those facts, and leave the finite-plan
interpreter and native heuristics in their profiles until a concrete use needs composition.
Replacing every frontend or adopting a general JavaScript heap abstraction would raise the
implementation and audit cost well beyond the observed blockers.

The evaluation criterion is preservation of evidence and negative cases under comparable
input. Match reports by obligation identity, keep omission and compiler-error counts, and
report new verified premises separately from changed diagnostics or newly emitted obligations.
Use runtime traces to falsify execution claims, and independent proof or contract review to
qualify source theorems. A larger percentage on a changed denominator is weak evidence.

## Answers and open questions

**What can the analyzer reliably establish today?** It checks supported closed plan
declarations through model admission and interprets a bounded recorded fragment. In direct
TypeScript it establishes named local facts about synchronous return, managed effect shape
and bounds, selected authority, and supported continuation use. It locates definite
syntactic and provenance-backed lifetime violations within its inspected fragment. Those
claims remain tied to their entry point and assumptions.

**What most limits its analysis?** Authority, async work, and resource evidence do not
compose across the functions and modules ordinary applications use. Several real examples
hit the callback or abstract record boundary before their host contract can even be stated.
A second independent limit is opaque behavior that source analysis cannot prove without a
contract. Path-insensitive refusals and incomplete recognition also limit day-to-day trust.

**Which foundational problem should come first?** Define sound, phase-aware and compositional
summaries for how code receives authority, uses it, defers it, and returns or transfers it.
This addresses the observed higher-order and module boundaries while giving future analyses
a single place to express escaped capabilities and joined work. It also offers a staged
formal target from bounded lexical functions to verified module contracts, with explicit
Unknowns when an effect or lifetime precondition remains open.

Open questions include the exact observational meaning of direct `managed-effects`,
trust in module initialization and opaque callbacks, a complete source-to-runtime
refinement, termination of jointly managed TypeScript and host work, and performance and
diagnostic fidelity on independently maintained projects. A verified lifetime theorem for
the full direct framework still depends on solving those problems.

## Reproduce the study

From the study checkout, install the workspace and build the packages. The raw directory
preserves Project JSON, selected SARIF, observation cases and timing samples. Optional DSH
workloads use their existing lockfiles and record omissions if their released packages are
absent. Use an output other than the archived raw directory when collecting independent runs.

```sh
pnpm install --frozen-lockfile
pnpm build
node evaluation/linter-status/measure.mjs /tmp/cordis-linter-corpus
node evaluation/linter-status/performance.mjs /tmp/cordis-linter-performance.json
node evaluation/linter-status/unknown.mjs > /tmp/cordis-linter-unknown.json
node evaluation/linter-status/soundness.mjs > /tmp/cordis-linter-soundness.json
node evaluation/linter-status/features/probe.mjs > /tmp/cordis-linter-features.json
```

[Exact environment, switches and optional dependencies](linter-measurements.md) ·
[Raw evidence and executable study sources](../../evaluation/linter-status)
