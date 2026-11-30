# Shared control semantics for the lifecycle analyzer

The analyzer needs to know whether a call returned, threw or suspended before
it can reason about resources or permissions. This study tests which parts of
that reasoning can be reused. It compares the exact analyzer at
[`e596ca1`](https://github.com/Wybxc/cordis-lint/commit/e596ca14f2dfa6165af918995b57479791fdf54e)
with the shared completion implementation and runs external tools on the same
two TypeScript modules.

## One program, four obligations

[`execute`](fixture/workflow.ts) awaits a file, starts preparation in an
imported helper, joins its promise and checks cancellation. A closure returned
from a second helper calls the continuation through an object field. The
protected body can return or throw. The finalizer awaits the exact handle's
close. `repeated` calls the continuation in a loop without a cancellation
fence and starts the same close without awaiting it.

[`observe.mjs`](observe.mjs) executes TypeScript's ordinary ES2022 output on
Node. It instruments one real FileHandle per scenario, schedules cancellation
before preparation returns, and holds close settlement on a barrier. The
instrumented host checks the handle identity. The following observations are
lower evidence for those executions. They contribute no static certifications.

| Execution                                     | Continuation attempts | Cleanup joined on exit | Work after the cancellation fence |
| --------------------------------------------- | --------------------: | ---------------------- | --------------------------------- |
| Successful `execute`                          |                     1 | Yes                    | No cancellation delivered         |
| Preparation throws                            |                     0 | Yes                    | No cancellation delivered         |
| Cancel while preparing                        |                     0 | Yes                    | None                              |
| `repeated`, two iterations after cancellation |                     2 | No                     | Both continuation calls           |

In every execution the observer eventually lets the exact handle close and
checks its physical descriptor. The last row can settle the outer promise
while the descriptor is still open, even though the later release succeeds.
The observer also checks that the host work in preparation settles before the
close starts. These facts distinguish close invocation, physical settlement,
and whether the caller waits for settlement. The example covers the
obligation before ownership transfer. Transfer to a managed driver is
covered separately in the existing handoff tests.
[FileHandle transfer cases](../../packages/eslint-plugin-cordis/test/native-file-handoff.test.mjs)
[Observed events](results/observed.json)

## Candidate tools

| Candidate                           | Result on the shared input                                                                                                                                                                                                 | Evidence still required                                                                                                                                                                                                                                |
| ----------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| Jelly 0.13.0 at `62e60eb`           | Resolves all four authored local call edges from the original TypeScript, including the returned closure. Twelve call sites map to authenticated ranges.                                                                   | Feasible abrupt paths, Promise settlement, host cancellation and exact resource ownership.                                                                                                                                                             |
| ArkAnalyzer 1.0.96 and 2.0.0-beta.2 | Produces CFG blocks, explicit await, captures and traps. The unmodified NodeNext input loses the `./prepare.js` to `prepare.ts` links. Standard ES2022 emission and source maps recover four local edges on both versions. | Even on emitted JavaScript, the normal graph includes a successor after an explicit throw in `prepare`. The explicit exceptional-successor API exposes fewer protected edges than the trap table. No suspension or resumption distinction was exposed. |
| Google JSIR at `3647ea7`            | The native CLI rejects both raw TypeScript modules. Both emitted ESM modules lower and round-trip. The 37 checked pairs of endpoints map back to the authored TypeScript.                                                  | The constant-propagation result marks the `execute` catch region unreachable, although the independently executed failure enters it. Await nodes expose no settlement branches. These dataflow results cannot supply exception coverage.               |
| Gillian at `9f4297c`                | The JS frontend is explicitly an ES5 instantiation. Its Flow AST adapter rejects `await`. The module adapter models CommonJS.                                                                                              | Running the shared ESM fixture requires a frontend and proof for async/ESM preservation. This is a source-level compatibility check. The tool was not built for this study.                                                                            |

Jelly remains the candidate source. The TypeScript compiler already supplies
authored symbol identity, NodeNext resolution and locations. Keep that frontend
for the shared completion layer. ArkIR and JSIR are useful representations for
exploratory queries. Both would require independently checked exception and
suspension coverage before providing certification evidence. Gillian's
separation of concrete, symbolic and abstract semantics informs the evidence
interface. Its current JS frontend does not meet this input requirement.

The measurements used Node 24.22.3 and workspace TypeScript 5.9.3. ArkAnalyzer
installed in a separate directory with its own lockfile. Its stable raw probe
ran in about 0.32 s and used a peak of 156 MiB. The beta raw probe ran in 0.77 s
and used about 163 MiB. The official JSIR Docker image took about 514 s to build
on Linux ARM64 and occupied 224 MB. These are environment-specific observations
with distinct work scopes. ArkAnalyzer and JSIR use Apache-2.0. Jelly and
Gillian use BSD-3-Clause. Gillian-JS depends on OCaml, Dune and a pinned Flow
parser. The core implementation adds no engine dependency.
[ArkAnalyzer measurements](results/ark.json) · [JSIR measurements](results/jsir.json) ·
[Jelly observations](results/jelly.json) ·
[JSIR implementation](https://github.com/google/jsir/blob/3647ea7b49fb37daab24ae887e3030ada1bbb35f/maldoca/js/ir/analyses/dataflow_analysis.h#L1475-L1500) ·
[Gillian JavaScript lowering](https://github.com/GillianPlatform/Gillian/blob/9f4297c6fc9b4abb8f92d74308bb543bf392f642/Gillian-JS/JS_Parser/src/OfFlow.ml#L285-L298)

The Agent Harness probes repeat the comparison on unmodified application
modules. Both ArkAnalyzer releases resolve the authored cross-module
`withGroupedPrompt` call. Their CFG records a normal return and an
exceptional rethrow around the same authored finalizer, with duplicate
source spans for the two lowered paths. The possible `.then` callback
edge is indirect and carries no settlement or scheduling fact. JSIR again
requires ordinary TypeScript emission. On the startup module, it preserves
eight protected regions and 66 await expressions. Its constant propagation
marks all three catch entries non-executable, including a cleanup region
that ArkAnalyzer represents with a protected edge and a rethrow. The two
tools provide structural observations. TypeScript and shared source semantics
continue to supply identity and coverage in the production analyzer.
[Agent Harness probe results](results/agent-harness.json)

## Production migration

[`structured-control.ts`](../../packages/eslint-plugin-cordis/src/analyzer/structured-control.ts)
now handles two pieces of control semantics.

- Sequential evaluation advances normal paths and keeps pending returns and
  throws. A normal finalizer resumes the pending completion with the new
  state. A return or throw from the finalizer replaces the pending completion.
  The affine continuation client delegates both operations to the shared code.
- A finite completion query recognizes nested blocks, literal branches and
  locally checked abrupt expressions. File release uses it to determine
  whether a candidate failure reaches cleanup. Async work uses it to establish
  a join in the finalizer. Cancellation uses the same query to recognize a
  guard with a provable nested return.

The clients retain separate facts about token use, file identity, task
ownership and cancellation cells. In the new source regressions, a nested
finite return makes a previously open FileHandle work site report a joined
promise and lets the release checker refute a detached close. The opaque
protected-body control stays Unknown. Two real DSH cancellation tests pass
and the original unfenced paths stay Unknown.

Continuation, async work and native file release now share confined own-data
record construction and projection. A destructure resolves every selected
field against the same record before installing any aliases. The clients
still establish the meaning of the leaves, including the exact initialized
lexical slot, the native allocation site and the continuation's defining
frame.

The same authored test runs these checks through the production analyzer.
A native open Promise stored in a nested record can be joined through a
destructured alias. The corresponding close Promise can be joined through
the same syntax. Both cases were Unknown at the previous revision. Optional
access, an absent field, a getter and a write through another alias stay
open. A same-name inner declaration still points to its own allocation.
[Shared regression](../../packages/eslint-plugin-cordis/test/shared-own-values.test.mjs)

The verification gate independently authenticates the open Promise, close
receiver and close Promise at the original source positions. Rocq checks their
projections and rejects substituted Promise or handle identities. Its model
takes successful native operation semantics and physical settlement as
separate host premises.
[Source gate](../../verification/conformance/own-path-evidence.mjs) ·
[Projection proof](../../verification/rocq/AnalysisEvidence.v)

The same local reader now feeds a shared async source summary. The summary
connects the selected formal to the wrapper result when the source must
await that formal before exiting or adopt it through a checked return.
Native open, native close and source-owned callback work consume this
shared summary. A regression follows the distinct wrapper through a local
binding. It checks both `return await` before a finalizer overrides the
return and the open case where a bare return is overridden. Dropping the
wrapper still exposes the detached call.
[Call completion regression](../../packages/eslint-plugin-cordis/test/shared-call-joins.test.mjs)

The independent grouped-settlement probe runs the actual HTTP and SQLite
Agent Harness with V8 Promise hooks. The two original Promises, two
`.then()` results and the aggregate have five distinct identities. The
aggregate reads both derived fields and, on the observed success path,
settles after their completion. The rejection control settles the
aggregate before the held second operand completes. This establishes an
observed success order and a counterexample to unconditional joining
through `Promise.all`.
[Grouped Promise probe](grouped-promises.mjs)

The rejection control feeds the same two derived objects to both aggregate
operations. When `all` rejects, the second branch still owns an open
FileHandle and `allSettled` is pending. Releasing the second branch closes
that handle and lets `allSettled` return the original error and the exact
release receipt in input order.

The static regression exercises direct open, source close, private
driver release and scoped asynchronous work with the shared outcome model. The analyzer follows own
fields to an exact native receiver and accepts only authenticated
intrinsics with inert arguments. Aggregate inputs are fixed dense
Array literals. The host premise covers the standard constructor,
resolution, species and native `.then`, and the standard Array iterator.
An independent possible rejection keeps `all` open. When all rejecting
inputs already depend on the same work, or peers are proved unable to
reject, the same model can establish the join. A joined close records
settlement and makes physical closure conditional on successful close.
[Promise outcome regression](../../packages/eslint-plugin-cordis/test/shared-promise-outcomes.test.mjs)

The clients still use distinct abstract domains for closure, file and task
identities. The cancellation matcher resolves its mutable cell and identifies
suspension locally. The generic resource handoff contracts and
the FileHandle analyzer have separate protected-region checks. Jelly coverage
can corroborate exact caller slots, as in the Agent Harness handoff, while
the ordinary source analysis determines the obligation. On the baseline
Agent Harness both modes returned 74 Verified and 148 Unknown out of 222.
DSH's native cancellation report returned three Unknowns, including its two
unfenced slices. These results identify where replacing source logic would
matter. [Continuation walker](../../packages/eslint-plugin-cordis/src/analyzer/effects-continuation.ts) ·
[Async ownership](../../packages/eslint-plugin-cordis/src/analyzer/effects-async.ts) ·
[Generic handoff](../../packages/eslint-plugin-cordis/src/analyzer/resource-handoff-source.ts) ·
[Jelly coverage](../../packages/eslint-plugin-cordis/src/analyzer/jelly-coverage.ts)

| Frozen corpus             | Satisfying cases verified, baseline and candidate | Violating cases refuted, baseline and candidate |
| ------------------------- | ------------------------------------------------: | ----------------------------------------------: |
| Continuation relevance    |                                               7/8 |                                             3/8 |
| Async ownership           |                                               6/6 |                                             1/5 |
| Native FileHandle release |                                               0/3 |                                             0/3 |

No false certifications or false refutations were measured in those corpus
runs. Across three continuation workers per variant, median analysis time
was 777 ms on the baseline and 791 ms on the candidate. Peak RSS medians were
307 MiB and 306 MiB. A single native release worker on each version took
769 ms and 739 ms, with 295 MiB and 293 MiB peak RSS. These samples establish a
cost baseline and are too small for a performance conclusion. The observed
precision gains are in the added source regressions. The frozen corpus labels
were left intact.

The [Rocq evidence model](../../verification/rocq/AnalysisEvidence.v) proves
that feasible lower and covered upper relations compose through the same
midpoint with compatible resumption guards. It also proves that a normal
finalizer retains the pending completion and that an abrupt finalizer
replaces it. Verified and Refuted cannot both hold under the stated
inclusions. Constructing the inclusions from arbitrary source, including
unknown calls and arbitrary Promise thenables, remains open. A candidate edge
or successful runtime execution alone cannot establish an upper relation.

## Shared protected regions

A protected region now uses the same control transfer for an affine
continuation state and for a finite source query. A throw selects the catch
and carries its error into that handler. The finalizer sees the
post-handler state. A normal finalizer leaves the pending completion in
place. A return or throw from the finalizer replaces it. The finite-source
checks use these rules when each relevant operation is known to finish.
An opaque operation or a destructuring catch leaves that query open.

| Client                 | Use of the shared semantics                                                      | Property-specific evidence                                      |
| ---------------------- | -------------------------------------------------------------------------------- | --------------------------------------------------------------- |
| Affine continuation    | Propagate normal, return and throw states through the catch and finalizer        | Exact continuation identity, call history and feasible guards   |
| Native async work      | Establish entry to a finalizer that awaits the original work                     | Exact Promise and outcome dependency                            |
| Native file release    | Establish a feasible path to a detached close or a reachable repair              | Handle identity, matched inverse and host settlement            |
| Resource handoff       | Retain the exact escaping throw after protected setup and finalization           | Authenticated allocation, lease ownership and resource contract |
| Cancellation           | Establish that the selected guard exits, including across a finalizer            | Exact mutable phase cell and selected suspension                |
| Async source summaries | Resolve a statically selected catch and test whether its pending return survives | Exact formal, alias or callback identity                        |

One regression uses a normal catch and finalizer to adopt the original
FileHandle Promise. Early return from a finalizer or opaque evaluation
leaves adoption open. Another identifies an omitted await on the same
FileHandle after an explicit caught throw. The cancellation regression
requires the cancelled path to leave the callback before it can resume the
selected work. The shared semantic lemmas compile and pass the Rocq kernel
check with no axioms. The checker still needs source coverage evidence to
lift these laws to arbitrary JavaScript.
[Async source regression](../../packages/eslint-plugin-cordis/test/shared-call-joins.test.mjs) ·
[File release regression](../../packages/eslint-plugin-cordis/test/native-file-release.test.mjs) ·
[Cancellation regression](../../packages/eslint-plugin-cordis/test/native-cancellation.test.mjs)

The combined middleware regression checks the exact two attempts at the
continuation and the open and close of the same FileHandle in one invocation.
The native execution independently observes the second-attempt failure and
the physically closed descriptor. The analyzer derives its source verdicts
from the authored callback.
[Combined middleware regression](../../packages/eslint-plugin-cordis/test/affine-continuation.test.mjs)

The production changes replace the continuation-specific finalizer transfer
and the native work and release restrictions to catch-free regions. A
repair to the shared completion rules applies to all their consumers.
Continuation guards, resource identities, cancellation cells and host
contracts retain distinct domains. FileHandle and SQLite already use the
same record-lease handoff contract. Both now use the shared finite
completion query to locate the throw that leaves a resource unowned
before transfer. An overriding finalizer reports the replacement site.
Process and Worker settlement still require their own lifecycle contracts
and currently use separate source paths.
[Record resource contracts](../../packages/eslint-plugin-cordis/src/analyzer/resource-handoff-source.ts)

Five frozen comparisons against `e596ca1` used the same installed runtime
and TypeScript 5.9.3. Across 51 labeled rows, both analyzers verified 20 and
refuted seven, with no changed verdict or observed false result. The new
protected-region regression sites previously returned Unknown. A real
application comparison includes the Agent Harness and DSH. The application
runtime oracle supplies case labels and observations. Only source verdicts
enter the static counts.
[Frozen application corpus](../../benchmarks/corpora/application-lifetime)

## Call exit and Promise resumption

The same inspected middleware helper calls the continuation and then
rejects with a literal reason. A synchronous forwarding function can
return that Promise from inside a try block. Its local catch is
unreachable for that rejection and the analysis certifies a single use.
An awaiting caller can catch the exact reason and attempt a second use.
The analyzer reports both call locations with the standard Promise
intrinsics premise. The runtime observes the one-shot refusal at the
second call. A mismatched reason does not justify a repeat and an opaque
reason remains Unknown. The previous analyzer classified the forwarding,
awaiting and opaque variants as Unknown.
[Authored middleware controls](../../packages/eslint-plugin-cordis/test/affine-continuation.test.mjs)

Native file work and release reuse the call summary when a synchronous
helper returns the original Promise or an async helper adopts or awaits it.
A finalizer that replaces the forwarded value prevents that summary.
The shared settlement representation supports exact rejection payloads in
the continuation domain and dependency sets in the file domain. The Rocq
lemmas model the two boundaries for already admitted calls and observed
settlement. They use an explicit host contract for adoption.
[Exact file completion controls](../../packages/eslint-plugin-cordis/test/shared-call-joins.test.mjs) ·
[Promise outcome lemmas](../../verification/rocq/AnalysisEvidence.v)

The helper summary and local consumption now share the same walk over
authored protected control flow. An exact wait in a finalizer is recognized
for native open, native close, managed release and scoped async work.
Tests still leave an opaque prefix, unrelated Promise and a retained
callback open. An explicit discarded close followed by a checked literal
exit supplies a source witness.

The runtime probe holds an actual FileHandle open and records when the
outer async function enters its finalizer. A normal finalizer preserves
the saved return and the wrapper stays pending. Returning a replacement
or rejecting from the finalizer lets the wrapper settle first. An
explicit await in the protected body delays entry to the finalizer until
the file closes. Awaiting the same Promise inside the finalizer delays
the wrapper's settlement, even when the finalizer then rejects. The
probe checks the exact fulfillment or rejection value. Source verdicts
are measured separately.
[Shared source regressions](../../packages/eslint-plugin-cordis/test/shared-call-joins.test.mjs) ·
[Five FileHandle controls](grouped-promises.mjs)

## Managed release completion

The Agent Harness grouped prompt derivation reads a manifest while relinquishing a SQLite
index, then waits for the index cleanup in a finalizer. The probe holds
the exact cleanup operation and checks the live manifest descriptor and
SQLite file. The original driver waits on both fulfilled and rejected
manifest reads. A scratch copy with a detached close can retire before
the index file is removed and closes the manifest first.

The source analyzer now identifies the derivation’s second acquire callback,
its returned index record and the authored async close. It verifies that
the original finalizer joins that result. The detached variant reports
CL6027 at the same call under a reachability premise. Changing the receiver
to the optional manifest, or guarding the close by the manifest’s presence,
keeps the index release obligation Unknown. Runtime observations remain
independent of these source results. The scoped release theorem links an
exact admitted driver invocation and the runtime’s completion observation
to settlement of the selected Promise. Fulfillment and rejection both
count as settlement.
[Grouped cleanup probe](grouped-cleanup.mjs)

`pnpm verify` also checks an evidence chain for the same source site. An
independent TypeScript check ties the analyzer report to the file digest,
the resource parameter and the exact close expression. The probe then
instruments a scratch copy and observes the Promise from that expression
and the separate Promise returned by the driver. With a failed manifest
read, the first fulfills and the latter rejects with the original error.
Both settle before retirement acknowledges the release. The detached
control retires while the SQLite file still exists. Rocq rejects its
claimed join and rejects substituted identities and premature receipts.
The uninstrumented probe separately checks the manifest descriptor and
SQLite file at the controlled barriers. The instrumented run records the
observed schedule and relies on the host to supply authentic receipts.
[Source checks](../../verification/conformance/managed-release-source.mjs) ·
[Receipt checks](../../verification/conformance/managed-release-observation.mjs)

## Reproduce

Run from the repository root with the workspace packages built.

```sh
pnpm build
node evaluation/shared-semantics/observe.mjs
node evaluation/shared-semantics/grouped-promises.mjs
node evaluation/shared-semantics/grouped-cleanup.mjs
CORDIS_JELLY_ROOT=/path/to/pinned/jelly node evaluation/shared-semantics/jelly-probe.mjs

ark_dir=$(mktemp -d)
npm --prefix "$ark_dir" install --save-exact --ignore-scripts arkanalyzer@1.0.96
node evaluation/shared-semantics/ark-probe.cjs --install "$ark_dir"
node evaluation/shared-semantics/ark-probe.cjs --install "$ark_dir" --agent-harness

node evaluation/shared-semantics/jsir.mjs /path/to/native/jsir_gen
node evaluation/shared-semantics/jsir.mjs /path/to/native/jsir_gen --agent-harness
```

Use the official `google/jsir` Dockerfile at the tested revision for the JSIR
build. The probe accepts a wrapper around `jsir_gen` when the binary runs
inside a container. The wrapper needs access to the scratch file paths used
by the probe.

To reproduce the frozen comparison with a single installed runtime and
TypeScript, build the baseline analyzer from Git and point the existing
corpus runners at it.

```sh
baseline=$(mktemp -d)
git archive e596ca1 packages/eslint-plugin-cordis tsconfig.base.json | tar xf - -C "$baseline"
ln -s "$PWD/node_modules" "$baseline/node_modules"
ln -s "$PWD/packages/eslint-plugin-cordis/node_modules" \
  "$baseline/packages/eslint-plugin-cordis/node_modules"
node node_modules/typescript/bin/tsc -p "$baseline/packages/eslint-plugin-cordis/tsconfig.json"
for corpus in continuation-relevance async-ownership native-file-work native-file-release application-lifetime; do
  node "benchmarks/corpora/$corpus/compare.mjs" \
    --baseline "$baseline/packages/eslint-plugin-cordis/lib/analyzer/index.js"
done
```

The next migration boundary is shared call, identity and suspension semantics
for functions containing both owned resources and escaped callbacks. That work
needs scoped concrete witnesses and a checked upper summary for external
behavior. The four-property fixture remains a joint test of the semantics.
