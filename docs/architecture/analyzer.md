# Analyzer

The source checks share structured completion rules for sequential statements
and protected regions. A throw enters the selected catch. The finalizer runs
with the resulting state. If it completes normally, the pending return or
throw survives. A return or throw from the finalizer replaces that result.
Continuation analysis uses these transfers on its states. Native file work,
file release and cancellation use the same rules to check finite regions.
Each property tracks its own domain facts, including continuation use, file
identity and task ownership. The adaptation study runs the same authored
TypeScript across the candidate frontends and records the coverage
requirements that remain.
[Shared semantics study](../../evaluation/shared-semantics/README.md)

Startup lease coverage and managed release discovery use the same summary
of successful returns. A normal finalizer preserves the returned allocation.
An unconditional return from the finalizer supplies the replacement.
Distinct possible results leave the source identity open. The startup
client checks lease confinement and delivery to the matching release
callback separately. Its result remains conditional on runtime admission.
[Startup regression](../../packages/eslint-plugin-cordis/test/jelly-startup-coverage.test.mjs) ·
[Managed release regression](../../packages/eslint-plugin-cordis/test/resource-release-completion.test.mjs)

Local field tracking accepts fresh own-data records after checking how their
aliases are used. Continuation, async work and native file release share the
record construction and field bindings. Each client supplies the identity of
the underlying leaf. This lets the file checks follow the same native Promise
through a record and pin its completion to the exact await.
[Own-field implementation](../../packages/eslint-plugin-cordis/src/analyzer/plain-record.ts)

The file-work, file-release and callback-wrapper checks share a source
summary. It follows exact formals and closed aliases up to the
first consuming operation. A checked await makes the result depend on the
input's settlement. A bare async return can adopt the input after a selected catch
and through a finalizer whose normal completion is established. An opaque or
overriding finalizer leaves adoption open. Awaiting the distinct wrapper then
supplies the corresponding completion dependency.
Successful native settlement remains a host premise.
[Source summary](../../packages/eslint-plugin-cordis/src/analyzer/source-join.ts)

Helper summaries and local Promise consumption now use the same source
walk for constant bindings, literal branches, catch and finally. The walk
carries a saved return through normal finalizers and uses the replacement
when a finalizer returns or throws. It can also establish an exact await
in a protected body, a selected catch or the finalizer itself. Once it
reaches that await, a later replacement cannot undo the observed
settlement. Unsupported evaluation before the wait or before a saved
return becomes effective leaves coverage open. Callback confinement and
the authentication of actual arguments remain separate checks.
[Shared control walk](../../packages/eslint-plugin-cordis/src/analyzer/structured-control.ts) ·
[Authored Promise regressions](../../packages/eslint-plugin-cordis/test/shared-call-joins.test.mjs)

An inspectable synchronous helper can return the original Promise through
the same checked control flow. The file-work and file-release checks follow
that exact result to the caller's await. The continuation check also
distinguishes an async body from its caller's synchronous completion.
Returning a rejected Promise leaves the caller's synchronous catch
unselected. Awaiting the Promise resumes with the original rejection value,
which can select the catch and its guard. When a proof or witness uses an
exact native Promise outcome, it reports the standard Promise intrinsics
premise. Opaque thenables keep their settlement open, and progress requires
separate host evidence.
[Continuation regression](../../packages/eslint-plugin-cordis/test/affine-continuation.test.mjs)

Native Promise composition records the exact work that must have settled
for each possible outcome. A derived `.then()` result retains the dependency
on its receiver. For a fixed dense array, `Promise.all` combines the facts
from every fulfilled input on success. On rejection it keeps only facts
shared by every possible rejecting input. `Promise.allSettled` combines
the settlement facts for all inputs. The file and scoped-work checks
require the original work on every possible outcome and record the
standard Promise intrinsics premise and exact wait boundary.
[Promise settlement implementation](../../packages/eslint-plugin-cordis/src/analyzer/promise-settlement.ts)

The TypeScript frontend authenticates imported plan constructors against the built `cordis-safe` package. It lowers supported literal declarations to immutable data and invokes the same
checker used by the runtime. Source ranges are retained for diagnostics.

The public report includes typed obligations, evidence, and coverage. A verified admission
is a result about the model checker. A candidate plan outside the closed declaration grammar produces a refusal. Source with
no analyzable plan receives an unknown result. The report assesses declarations and leaves
host callbacks to their own contracts. ESLint and the CLI adapt those results.
The analyzer also exposes `classifyLifecycleObligation` so a caller can distinguish
bug finding, runtime admission, and theorem premises without changing the original
verdict or diagnostic policy.
[Lifecycle property catalog](../research/lifecycle-properties.md)

The direct-effects analyzer authenticates protocol descriptors and phase-specific facades against
the installed package. Immutable aliases and inspectable helper parameters and returns preserve
known service provenance. When the base and added descriptors are inspectable, an explicit
protocol extension carries those member definitions into the analysis. A member can refer to a
descriptor through a local constant or an imported binding, including object shorthand.
Each recognized activation registration and provision counts toward the effect bound. The analyzer checks provider
implementations in the operation phase and registered callbacks in the handler phase.

| Input                                                                                                        | Evidence                                                                                  |
| ------------------------------------------------------------------------------------------------------------ | ----------------------------------------------------------------------------------------- |
| Closed descriptor table or extension, finite tuple keys, inspectable callbacks and closed JSON contributions | Verified phase, lifetime and effect bounds when the supported fragment covers every path. |
| Activation capability captured by a deferred handler or provider operation                                   | Refused with a source witness, including capture through inspected immutable helpers.     |
| Known host dispatch used inside an activation, handler or provider operation                                 | Refused when the runtime and facade provenance can be traced through immutable bindings.  |
| Opaque service choice, dynamic extension or projection, or unresolved provider and invocation behavior       | Unknown when the separate evidence for that operation is unavailable.                     |

Startup analysis recognizes reservations through `start` and `provideAsync`. It counts
each inspectable reservation as an activation effect and tracks activation authority
captured in acquire, projection, and release callbacks. An activation can pass a named local
function directly as `release` when its lexical uses resolve to calls and the driver property.
A reassigned or unresolved binding leaves the operation outside the verified fragment. Driver
termination and external effects retain separate Unknown obligations.

An authenticated `ctx.implement` site supplies the operation's scope parameter for
authority and escape checking. Constructing the descriptor consumes no activation effect.
The surrounding `provide` or `provideAsync` still contributes its structural step.
Unresolved provider calls and external behavior retain Unknown evidence.

An authenticated `withScope` callback has a separate scope lifetime. The analyzer follows
immutable callback aliases and reports child capabilities assigned outside that lifetime or
returned from the child. Closed-world evidence for arbitrary child computation and raw
detached promises remains Unknown.

The async-work ownership check follows the section of each call site that transfers or
retains authority. An authenticated `withScope` call reserves child work in the parent,
so successful admission is tracked even when the caller discards the returned promise.
Immutable scope and method aliases can carry that evidence through an inspected helper.
The registered child body still has its own execution and cleanup obligations.

The same check recognizes `withPublication` from an authenticated invocation
scope. It reports `framework-publication` when it can trace the call to the
owned method, including through a local alias or an inspected helper. The
claim applies after successful lease admission. The runtime holds the selected
draft during the leased work even if the caller discards its promise. The
callback's own scope and its host completion obligations are checked separately.
In the Free Search settings migration, an admitted tool call can continue to
use its English draft after a replacement has published the Chinese draft.
[Free Search tool](../../examples/dsh-free-search-settings/fixture/managed-tools.ts) ·
[Publication replacement and drain](../../tests/integration/publication-lease.test.mjs)

A call to the authentic `scope.acquire` method can establish
`framework-resource` ownership. The report identifies both the acquisition
and any inspected wrapper that joins the callback. The Agent Harness tool
returns `withWorkspaceOutcome`, a stable ESM function that directly invokes
and awaits its sole callback. Its error handler can change the result
after the callback settles. The analyzer checks that the wrapper has no other
use of that callback. An awaited or returned wrapper call can carry the scope
into the actual acquisition site.
[Tool callback](../../examples/agent-harness/app.ts) ·
[ESM wrapper](../../examples/agent-harness/domain.ts)

This evidence is conditional on admission of the invocation and its resource
work. The runtime owns a successful acquisition and waits for the matching
release outcome before acknowledging. The file driver's acquisition, physical
close, and eventual settlement have separate contracts. The held workspace test
observes each physical open and close and checks that a newer tool can finish
while the old file is still in use.
[Application resource observation](../../benchmarks/corpora/application-lifetime)

For selected standard schedulers, the checker distinguishes a directly returned or awaited
promise from raw scheduled work. A refusal requires a witnessed scheduling path that
retains invocation authority at synchronous exit. The native-scheduler evidence states its
standard-intrinsics assumption. Opaque helpers, uncertain completion and obligations about
host resource release retain their existing evidence boundaries.

The file-work analysis uses the same inspected callback and helper identities.
It recognizes the exact Node file-opening import and follows a completion
through simple local aliases, certified own fields, and an inspected async
helper that first awaits the corresponding parameter. Only previously
initialized, supported argument reads justify entering that helper. A
preceding managed call or opaque computation can leave ownership open
even if the later source appears to discard the job. Returning a separate
Promise that resolves an ordinary record field drops the exact job under
the reported intrinsic assumption. The result concerns the submitted
acquisition and the source completion path. Physical close and a complete
host ownership contract require their own evidence.
[Primary regression and runtime controls](../../benchmarks/corpora/native-file-work)

Release analysis begins at an authenticated allocation or the successful
return of an inspectable managed file driver. When a callback saves the
opening Promise, the shared completion rules follow its fulfilled payload
through supported local bindings and inspectable helper calls. A normal
finalizer preserves a pending return, and an abrupt finalizer can replace
it. A helper can discard its result while the caller still has the original
Promise and can retrieve the handle from it. The release check identifies
where the caller receives the exact handle, or where a checked path exits
with it unowned. If a checked finalizer rejects the helper's Promise after
allocation, awaiting that Promise enters the caller's catch. The caller
can still recover and close the handle through the original Promise. A bare
return preserves the Promise for adoption after the caller's finalizers.
An overriding return can discard that saved adoption. Unresolved calls or
writes leave an Unknown obligation. A resource-loss witness through a
helper requires an authenticated entry, including its caller's evaluation
of the arguments. Optional calls and unchecked argument computations
leave this premise open.
These results assume that the native opening fulfills and that standard
Promise and file intrinsics are in use.
[FileHandle delivery controls](../../packages/eslint-plugin-cordis/test/native-file-promise-carrier.test.mjs)
[Protected completion and rejection proof](../../verification/rocq/AnalysisEvidence.v)

Release uses a separate identity for each opening and follows initialized
const aliases and certified record fields. A direct wait or an immutable close
completion establishes a source join on that identity. A finally block
can establish the join on normal and throwing exits of its protected body
when the file stays within supported borrows. Before the protected region
and in the finalizer, an opaque operation may prevent entry to the close.
Escaped handles, uncertain earlier captures, and external closers remain
Unknown. A refusal through a finalizer also needs an established path to
it. The join is conditional on supported finite completion and the
standard file intrinsics. A fulfilled close supplies the physical boundary.
[Node FileHandle.close](https://nodejs.org/download/release/v24.22.2/docs/api/fs.html#filehandleclose)

Managed release completion starts at an authenticated acquisition in a call,
startup or derivation scope. It follows the paired acquire callback to the
factory’s returned record and identifies the exact own async method invoked
on the release parameter. The same local Promise analysis used for native
file work follows saved results through immutable aliases and own records.
A finalizer can join the result on both normal and throwing exits. The
analysis reports unresolved ownership, mutable receivers and uncovered
conditional cleanup as Unknown. The result depends on runtime admission,
the standard language and Promise intrinsics, and a stable lease method.
It establishes a settlement boundary. Physical cleanup and termination retain
their own host contracts.
[Managed release controls](../../packages/eslint-plugin-cordis/test/resource-release-completion.test.mjs)

The handoff analysis follows an authenticated acquire wrapper to a named
source factory and joins its returned lease to the release parameter. For
the covered shape, the native allocation is followed by protected setup.
A rejecting setup awaits close of the allocation, rethrows the setup
error on successful compensation, and retains both errors if compensation
rejects. Normal setup constructs a fresh lease. Its borrowing operations
keep the handle private in the inspected source, and its inverse awaits
the same handle's close. An opaque transfer or mismatching inverse leaves
the handoff uncertified. Source evidence is consumed separately from the
runtime ledger and physical completion observations.
[Exact Agent Harness file handoff](../../verification/conformance/agent-file-lifetime.mjs)

The resource-handoff checker also handles a direct startup driver that
allocates SQLite synchronously. Its allocation and close contract shares
the source checks for resource identity and inverse completion with the
FileHandle profile. The record-lease checker resolves the resource field
through the acquire return and the paired release parameter. It checks
which path compensates before transfer and which passes the lease to the
runtime. A supported finalizer must finish normally on both paths to
preserve these outcomes. Jelly supplies candidate addresses for these routes. The source
check derives the required coverage independently.
[SQLite and FileHandle comparison](../../evaluation/jelly-lifecycle/README.md#native-resource-handoff)

For a direct activation, the analyzer also joins the ordered structural words of normally
returning paths. Two branches can share one word even when they call the API at different
locations. They must preserve the same constructor occurrences and effect order. The
opt-in `inspectEffectsAssembly` API follows immutable exported roots and declared children,
checks finite source premises, and assigns references by project-local module and source offset.
The resulting candidate assumes a consistent module instantiation and normal return. Connecting
those source identities to runtime references and Rocq trace identities requires additional
evidence. [CLI reference](../reference/cli.md)

The activation analysis joins effect counts and the structural projection over the same paths.
It adds counts in sequence and takes the maximum over alternatives, keeping early returns
separate from paths that continue. For example, a helper registering a route on either side
of a branch can consume one effect even when both sites appear in the source. Each branch
may still project to an empty structural word. The assembly inspector's `bounds` check
compares the charged activation bound with `maxEffects`. Its `programBound` describes the
separate structural projection. Startup jobs and driver behavior still need their own evidence.

For ordered middleware, the analyzer follows one continuation through immutable aliases and
borrowed helper parameters and sealed own fields. It can verify use through inspectable helper
bodies, including supported awaited or returned async calls. Business branches that leave
equivalent continuation facts share their next transfer. It reports a repeat only when it
has a closed call sequence in an admitted body. Opaque forwarding, unsupported control flow and detached work with
access to the continuation can leave this obligation Unknown. The result concerns the
continuation's use and escape. Handler behavior and completion have separate obligations.
[Property-directed continuation analysis](../research/lifecycle-analysis-design.md#a-continuation-specific-control-flow-join)

The [Rocq summary model](../../verification/rocq/AffineEffectSummary.v) proves bounds and affine
safety for its finite internal semantics, with separate outcomes for normal, borrowed return
and abrupt exit. It is a target for a checked TypeScript frontend. Source lowering, JavaScript
scheduling and the correspondence to upstream lifecycle premises still need proofs.

Dynamic keys can share a business position. The runtime resolves that position using the declared
key semantics and reports a tie as a conflict. The analyzer certifies only the obligations it can
establish for the actual source.

The native migration audit shares the TypeScript Program and reporter. It authenticates
resolved Cordis and Node declarations, then locates supported startup operations with
source ranges. It emits review findings and an unknown native-lifecycle obligation.
Its rollback check follows the exact Set entry from insertion to deletion and
the selected setup path to the point where that deletion is enrolled.
A native host effect can interrupt that path before enrollment. The finding
records the conditions under which the entry remains. The ESLint rule projects
findings to source warnings. [Native audit reference](../reference/cli.md#audit-native-cordis-code)

The `staged-rollback` obligation connects an authentic managed registration
to a later synchronous acquisition in the same activation. It follows the
exact declared service and activation capability and identifies the driver
body. The result is conditional on admission of the registration, an actual
throw from the driver, and completion of the failed episode's cleanup.
A catch around the authentic acquisition does not clear the runtime's fault
latch. A throw while constructing the driver argument occurs before that
guard. The scoped source conclusion leaves other effects of the activation
open. [Managed rollback case](../../benchmarks/corpora/application-lifetime)

The opt-in `inspectReactionSourceAuthority` query starts from an exported host
entry and an exact `runtime.react` expression. It follows stable local install
wrappers and their own handle fields to the two endpoint definitions. It checks
the declared reaction, the subject's physical service and the exact projection
required by the child. A namespace supplied by an overridable default is an
explicit premise. The witness still needs the actual admitted endpoints and
their withdrawal order. The DSH migration checks three executed attachments
against that source candidate. [DSH source and runtime evidence](../../benchmarks/corpora/application-lifetime)

A resolved `ComponentAuthoring.defineComponent` call creates an elaboration obligation.
The frontend recognizes specific direct ambient effects in the callback and leaves other
elaboration results unknown. The TypeScript frontend reads the source without executing it.

The compile command interprets the selected export through an isolated TypeScript declaration
graph. Its construction imports are authenticated against the installed model. Approved
built-ins delegate to the same service, capability and plan construction code as the
runtime API. The interpreter ties writes to the current invocation and bounds computation.
The emitted artifact is the ordinary admitted lifecycle IR.

## Independently labeled properties

The [lifecycle accuracy study](../research/lifecycle-analysis-design.md) compares
source verdicts against independently labeled subjects and a separate Node oracle.
It measures false certifications, defect recall and recognition coverage, even
when no obligation is emitted at a labeled source location. The first property
is the number of attempts to use an admitted ordered continuation.

The application cohort binds individual source obligations to runtime receipts
from the Agent Harness and Free Search migrations. It reports missing coverage
separately and leaves host-dependent progress open even when a publication lease
or child scope has verified ownership.
[Application cases and reproduction](../../benchmarks/corpora/application-lifetime)

## Matched corpus recheck

The [baseline study](../research/linter-status.md) freezes the original reports. To compare
the current analyzer against those reports at the level of individual obligations, build
the packages and run the recheck from the workspace root.

```sh
pnpm build
node evaluation/linter-status/recheck-direct.mjs
```

The recheck matches by obligation, phase and source span and lists new and missing reports.
The DSH projects use the [locked fixtures](../research/linter-measurements.md#reproduction).
The first recheck after the summary changes found these differences.

| Project             | Verified change | Unknown change | Matched finding                                       |
| ------------------- | --------------: | -------------: | ----------------------------------------------------- |
| Notebook            |         17 → 17 |        14 → 14 | All prior verdicts matched.                           |
| Agent Harness       |         70 → 71 |      119 → 118 | A helper borrows and calls the ordered continuation.  |
| Agent Harness (all) |         89 → 90 |      148 → 147 | The same obligation in the expanded project.          |
| HTTP and SQLite     |         16 → 16 |        53 → 55 | Two shutdown listeners are installed at module scope. |
| DSH Tool migration  |           9 → 9 |          6 → 7 | Benchmark initialization schedules host work.         |
| DSH publication     |         17 → 17 |        43 → 43 | All prior verdicts matched.                           |

The Agent Harness result establishes at most one call through `enforce`. Business policy and
handler completion remain separate claims. All six projects retained their prior obligations,
with no refusals. The new module obligations identify coverage gaps in the host code.

The async-work check adds one conditional Verified obligation at the Agent Harness's
`withScope` call around `performTurn`. It appears in both Agent configurations and gives
72 Verified obligations in the stock configuration and 91 in the expanded one.
All previous obligations and verdicts are retained in the checked projects. The receipt
establishes ownership of the admitted child. The behavior of `performTurn` and the
driver's external resource contract require their own evidence.
[Agent Harness call](../../examples/agent-harness/app.ts)
