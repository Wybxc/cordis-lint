# Rocq conformance and native kernel

```sh
git submodule update --init formal/cordis-rocq
pnpm install --frozen-lockfile
pnpm build
node verification/verify.mjs
node verification/build-kernel.mjs
```

Full conformance uses Node.js 24, matching CI. The proof build uses Git, tar, Rocq 9.3
and OCaml with `ocamlc` and `ocamlopt`. The joint lifecycle driver uses
bytecode to keep its large extracted module out of native optimization.
The standalone kernel uses native code. The conformance gate
compares the submodule gitlink against [rocq.lock.json](rocq.lock.json) and checks the submodule's
checked-out revision. For reproduction, `CORDIS_ROCQ` can point at another checkout containing the
locked commit. Extraction always reads an archive of that commit. Each invocation builds in its
own temporary directory.

The coupled DSH migration can reuse the chronological checker built by this gate.
Install its pinned fixture dependencies first and run `CORDIS_VERIFY_DSH=1 pnpm verify`.
The gate checks the selected native fixture dependencies before starting Rocq compilation.
The run checks actual HTTP and tool publication receipts plus three altered receipts.
It also replays the DSH Scope and Tools fixture's actual reaction attachments.
[DSH fixture setup and scope](../examples/dsh-free-search-settings/README.md#replay-the-coupled-lifecycle)

| Directory      | Contents                                                                       |
| -------------- | ------------------------------------------------------------------------------ |
| `rocq/`        | Contribution-service proofs and typed adapters for the pinned calculi          |
| `extraction/`  | Lock validation, clean-room proof compilation, and the native build            |
| `conformance/` | Line-protocol drivers and tests for the runtime's actual lifecycle transitions |

The extraction reuses the source calculi for lifecycle decisions. A `Put` uses the calculus
operation token to give even two equal contributions independent inverses. The recovery service
satisfies `Revertible` for all pairs. The confluence interpretation erases dynamic tokens and
keeps the distinction between contributed and provider-initial values. Rocq checks the
token-erasure relation for insertion and live-token withdrawal, the absence of startup reads,
preservation of the program's ranking and total-provision obligations, and permutation invariance
of the host view. The host view picks the highest priority among current dynamic entries, reports
a conflict for distinct tied values, and uses the initial declaration when a slot has no
dynamic entries.

[TokenErasure.v](rocq/TokenErasure.v) proves one-step correspondence for the core lifecycle
labels, including refusal. Related states agree on allocator, fibers, committed views,
undo stacks, binding owners and generations, and ghost logs. Their managed binding states
agree as bags after erasure. The proof requires the concrete entries for still-live inverses
to be present in their matching provision generation. A stale-generation inverse skips in both
instances. [TokenErasureTrace.v](rocq/TokenErasureTrace.v) derives the live-token invariant
for every reachable core state under bounded bodies and complete provisioning. Its trace
theorem pairs acceptance and rejection and relates the final states for every core label list.

The service bridge projects the downstream store to a bag of fixed initializer entries
and upstream-owned dynamic contributions. A fresh token gives the same insertion.
An exact live inverse for a unique token agrees with upstream withdrawal and erasure.
The downstream observation combines upstream dynamic selection with the initializer
fallback. A computed reused-token case shows why freshness matters.
[Token contribution bridge](rocq/TokenContribBridge.v)

The conformance gate compares accepted and rejected actions with the extracted semantics.
It compares the allocator, fiber state, committed views, inverse stacks, invisible bindings,
contribution identities, slot resolutions, enabled lifecycle labels, and queue state. The
fixtures cover strict LIFO, provider replacement, independently disposable reactions, equal
contributions, load diversion, partial activation failure, reset, optional dependencies, and
payload reactions. The startup tests compare quiet states of dynamic and static assembly
across different schedules. The superseded-load, view-scoped failure, and admission-queue
profiles run against their corresponding Rocq transition functions.

## Dual-endpoint reaction replay

The direct checker validates the host's declared reaction edge, both live
generation IDs, the exported subject lane, and the exact member grant. The
attachment fixes one physical subject even when another live provider exports
the same lane. Ordinary descendants that inherit this binding must keep the
recorded grant and leave the captured lane free of an owned provision.
Closing either endpoint marks the attachment unwanted, including
before its first activation. An attachment row blocks cleanup of both endpoints
until the instance is removed. The checker applies the ordinary joint guards
to contribution, invocation and cleanup receipts.
[ReactionReplay.v](rocq/ReactionReplay.v)

In both the baseline and startup-enabled traces, accepting cleanup or finish
of either endpoint requires a prior accepted physical removal of that attachment.
Rejected receipts leave the recorded hold intact. These proofs establish ordering
without a progress assumption about host requests or cleanup.
[Baseline hold proof](rocq/ReactionLifetimeTrace.v) ·
[Startup hold proof](rocq/ReactionStartupLifetimeTrace.v)

The default gate records an attachment and a nested effect with a held async
release. The Realm case reads the imported captured subject beside an independent
private provision of the same protocol. Altered receipts redirect a capture,
widen an inherited grant, add a conflicting provision, omit a closure member,
or attempt early cleanup.
`CORDIS_VERIFY_DSH=1` runs the published registry and scope fixture in the same
reaction checker. That fixture owns the native scope's teardown and tests
plugin-first, scope-first, and overlapping closure.
[Receipt conformance](conformance/reaction-replay-evidence.mjs) ·
[DSH fixture](../examples/dsh-free-search-settings/README.md#two-ended-withdrawal-of-a-dsh-tool-restriction)

The sealed reaction fixture matches the ordered declaration edges and each
structural activation word to the pinned source. It checks the actual
owner and subject handles before each host call, then matches the accepted
attachment and its first Begin. The fixture keeps an equal-priority peer live
and installs a new subject generation at the same root slot. The raw and
chronological checkers both validate the history and reject a changed edge,
an ordinary spawn in place of the attachment, and a capture of the peer.
Two additional runs use the same sealed source. The host records the exact
owner or subject retirement request while the child is still waiting. The
source observer requires the corresponding Close and one later physical
Remove, with no Begin for that child. The trace checkers refuse a Remove
before Close and a Begin after Close. An observation that ends with the child
still pending is incomplete.
[Sealed reaction fixture](conformance/sealed-reaction-evidence.mjs)

For the same captures, the extracted Intersect checker uses the physical
coordinate `(source lane, provider generation)` as its native key. It
checks the actual native owner and provision ID for each coordinate, then
runs upstream `IReact` and `LBegin` against a frozen handler table.
Both providers can be chosen independently in that native state with
distinct provision IDs. A nominated peer with the original capture is
refused. The finite fixture constructs a separate native state at each
comparison. Extending this correspondence through arbitrary table changes,
Realm imports, and the rest of runtime scheduling requires further proof.
[Qualified capture proof](rocq/QualifiedIntersectCapture.v) ·
[Native comparison](conformance/qualified-intersect-evidence.mjs)

Two further runtime schedules check the interval between attachment and first
Begin. In one, the nominated subject closes while the child is still waiting.
The child never begins and is physically removed before subject cleanup enters
the queue. In the other, an unrelated root begins and publishes before the
attached child begins. Both exact endpoints remain live, and the child captures
the nominated provider even with an eligible peer on the same lane. Raw and
chronological replay check the receipts from both schedules. A separate native
comparison uses the qualified Intersect table for these two finite schedules.
[Pending attachment fixtures](conformance/reaction-pending-evidence.mjs) ·
[Native schedule examples](rocq/PendingIntersectExamples.v)

The native pending ledger records the exact owner, subject, provision ID, and
child at upstream `IReact`. Its hold protects both endpoints before an unbegun
child has a view. Accepted `LBegin` rechecks both endpoints and records the
nominated subject provision in the child's view. Under upstream
well-formedness this also establishes the native view hold. The ledger's hold
survives child cancellation and unload until an accepted `LRemove` proves
physical absence. The lifetime theorem covers accepted native ledger traces.
The two TypeScript schedules supply finite correspondence evidence.
[Native pending ledger](rocq/PendingIntersectAttachment.v)

For an already matched unbegun attachment, an accepted direct Remove can
be simulated by two accepted native steps, cancellation followed by physical
removal. The proof uses the exact child and generation maps, a valid native
ledger, and native well-formedness. The original native binding for the
subject remains unchanged. Maintaining the maps across arbitrary executions
is a separate proof obligation.
[Native cancellation and removal](rocq/UnbegunNativeRemove.v) ·
[Direct removal simulation](rocq/UnbegunDirectProjection.v)

A native Attach can be constructed from an accepted native history, an open
owner and subject, the selected handler declaration, and the upstream conflict
check. The fresh child gets its exact physical subject key and provision ID.
If accepted intervening receipts keep that child unbegun, the exact row remains
available. A later accepted direct removal yields a native run ending in
Cancel and Remove with the original subject binding still present. Given a
matching qualified dependency view at a later direct Begin, the other
continuation constructs a native Begin and establishes the subject hold. These
results use an explicit correspondence from direct generations to native
fibers and the nominated subject key.
[Native allocation](rocq/PendingNativeAttach.v) ·
[Pending prefix](rocq/PendingNativePrefix.v) ·
[Removal after a prefix](rocq/UnbegunAttachmentTrajectory.v) ·
[Begin after a prefix](rocq/UnbegunNativeBegin.v)

A same-slot restart keeps an admitted SQLite reader on its original
generation while the old provider drains. During that drain, a waiting
sibling never begins and is physically removed. The reader finishes before
the old connection closes and the replacement generation opens a new one.
An accepted PumpEnd leaves no enabled attachment Remove. The replay refuses
both a completion before the unbegun child is removed and a completion
between the begun child's Finish and Remove.
[Retirement boundary proof](rocq/ReactionRetirement.v) ·
[Same-slot SQLite regression](conformance/reaction-restart-evidence.mjs)

The same actual trace starts a standby provider's reaction while the old
generation still serves its admitted SQLite reader. Once the old reader
finishes, the original root slot opens a third generation. A single extracted
native session replays the structural receipts for all three generations.
Its adapter uses Root, Begin, Provide, and Publish to associate logical slots
and generation numbers with native fibers. Native queries check the physical
fiber, provision ID, and attachment capture separately. The session refuses
mixed generation coordinates and stale targets, premature cleanup or Begin,
and reuse of an occupied logical slot. Invocation acknowledgments and SQLite
results are checked in the direct and chronological replays of that tape.
[Qualified native schedule](conformance/qualified-intersect-evidence.mjs)

The startup checker reuses the joint reservation and release transitions. It
checks the attached actor's current view against its exact subject and restores
the parent's physical episode before committing. The SQLite fixture checks
atomic publication, compensation of a late acquisition without exposing it
to the obsolete startup body, and retry of the same attachment instance with
a new generation. A changed snapshot provider, premature publication, early
cleanup, and forged retry are among the rejected receipts.
[Startup checker](rocq/ReactionStartupReplay.v) ·
[SQLite conformance](conformance/reaction-startup-evidence.mjs)

Chronological replay plans stale roots in instance allocation order using
reaction-aware current views. Each accepted close must report the exact
augmented closure, including subject-owned attachments. The following
visibility cut accounts for every marked generation before host reentry.
An accepted sweep reaches exactly the planner's direct state and attachment
map, with no stale instance left in the scanned allocation order.
Reactive watches use the same current-view decision. The publication and
retirement checkers reuse the original lease guards and require cleanup at
the FIFO head. They check a live drain barrier even while an active
attachment continues serving its current publication.
[Chronological adapter](rocq/ReactionChronology.v) ·
[Exact sweep endpoint](rocq/ReactionSweepProjection.v) ·
[Publication leases](rocq/ReactionPublication.v) ·
[FIFO and drain](rocq/ReactionRetirement.v)

The fixtures exercise an optional dependency tie, nested reactions, a real
Node microtask hook, and a two-input SQLite publication with an old call held
across new publication and subject retirement. The same ordered checker
replays the DSH restrictions and the three asynchronous startup paths.
The scheduler submits reactive microtasks after each visibility cut, since
submitting a microtask can synchronously invoke an async hook.
[Sweep and reentry evidence](conformance/reaction-sweep-evidence.mjs) ·
[Publication evidence](conformance/publication-lease-evidence.mjs)

The pre-Begin SQLite regression uses a synchronous Node async hook during the
scheduler's cleanup enqueue to attach a child and retire a settings provider.
The fresh sweep can invalidate either a lexical ancestor of the owner or the
exact subject's optional view. In both cases the attachment stays unbegun,
opens no database, and disappears before the affected endpoint cleans up.
Chronological replay rejects a forged Begin in the interrupted sweep. With an
unrelated settings retirement, the attachment instead begins once, reads `42`
from SQLite, and releases its database exactly once. Subject-bound attachments wait for the fresh sweep after reentrant host
work. Ordinary startup spawns check the freshness of their inherited
public captures before Begin.
[SQLite pre-Begin fixture](conformance/reaction-pending-evidence.mjs) ·
[Runtime regression](../packages/cordis-safe/test/reaction-prebegin.test.mjs)

The separate `Intersect` lemma derives an exact captured subject PID from accepted
`IReact` and `LBegin` steps when the handler requires its visible provider key.
A general translation from Realm lanes, explicit endpoint choices, and physical
removal to that upstream model remains open.
[IntersectSubjectCapture.v](rocq/IntersectSubjectCapture.v)

[FailureConfluence.v](rocq/FailureConfluence.v) specializes the upstream view-scoped failure
theorem to the erased contribution service. It proves total managed operations and checks that a
provision consumes its declared key for the remainder of its path. The theorem assumes bounded,
ranked and provision-complete programs whose startup children provide no keys. Its conclusion
covers corresponding fibers, active and failed status, and managed observations at quiet
endpoints. The failure scenarios replay early failure with child rollback, late failure and
static assembly through the extracted transition function.

[EffectElaboration.v](rocq/EffectElaboration.v) proves the boundary between one completed
effect recording and the core program. The extracted native loader checks the instruction
sequence for each linear base program and optional presence case, then uses the proved
constructor fold. A successful certificate gives a finite program bound, the declared
one-shot provisions, and every declared provision on paths to successful completion. The
proof identifies exactly the managed contributions and child spawns in the lowered program.
Each contribution can use a required or present optional key, or a key provided earlier in
that recording. Acquisition keeps its accounting tag in the managed operation.

[AffineEffectSummary.v](rocq/AffineEffectSummary.v) proves summary soundness for a finite
analysis language parameterized by phase, effect metric and borrowed authority aliases.
An accepted affine check bounds the use of a designated continuation and excludes explicit
escape and outward borrowed return. For every reported maximum, the model has an internal
path with that cost. TypeScript lowering, source path feasibility and asynchronous scheduling
sit outside these theorems. The verification build compiles the module and audits its theorem
assumptions.

[PrimitiveGuardSummary.v](rocq/PrimitiveGuardSummary.v) models strict
primitive comparisons, immutable-slot numeric guards, and short-circuit
completion. Its numeric partition includes unordered NaN and normalizes
signed-zero threshold keys. Lowering preserves the order of operand effects
and abrupt exits. The existing affine checker then bounds the uses of a
borrowed continuation and excludes escape and borrowed return for an accepted
guarded term. An application must supply the correspondence from its
initialized slots and operand effects to this model.

[LexicalBindingFrames.v](rocq/LexicalBindingFrames.v) checks the initialized
slots used by a finite lexical trace. Closure invocation follows the frame at
definition, and an uninitialized declaration stops lookup. The checked
projection supplies an immutable valuation to the guarded affine theorem.
The executable gate checks source digests, authored spans, binding symbols,
selected closure targets and supported guards on two exercised callbacks. The
gate counts compound and other unvalidated guard reports separately.

A weather widget supplies a private service, spawns its child and registers a
route. A cached middleware body reads a Boolean from a completed factory call.
An independent Node process checks the actual captured values. The runtime trace
also covers exact rollback after a read before initialization and a duplicate
continuation attempt on the same work ticket. These checks exercise the
source adapter and the runtime on fixed inputs. The proof operates on supplied
lexical layouts and lowered operands, and a complete TypeScript source translation
remains open.
[Source adapter](conformance/lexical-binding-evidence.mjs) ·
[Runtime fixture](conformance/fixtures/lexical-guarded-program.ts)

[AnalysisEvidence.v](rocq/AnalysisEvidence.v) proves exact own-field projection
and the transport of initialized values through aliases and flat destructuring.
The source gate independently checks the authored FileHandle regression fixture
with the TypeScript checker. It builds exact source-occurrence and lexical-slot
identities for the open Promise, the close receiver and the close Promise. Rocq
checks the three paths and rejects four substitutions, including the inner
same-name handle as evidence about the outer one. The source gate covers this
finite callback structure. Successful native opening, Promise settlement and
physical release continue to depend on the corresponding host contracts.
[Own-field source gate](conformance/own-path-evidence.mjs) ·
[Authored fixture](../packages/eslint-plugin-cordis/test/shared-own-values.fixture.ts)

The checked call completion theorem in
[AnalysisEvidence.v](rocq/AnalysisEvidence.v) composes two directed facts.
The caller consumes the exact wrapper, and the wrapper settles after the
selected operand has settled. The second fact comes from a checked await
before the body exits or a return that survives the finalizer and adopts
the operand. The observed wrapper and origin have distinct identities.
Rejection and fulfillment satisfy the order premise in the same way.
Termination of the underlying work and physical resource release require
their own host evidence.
[Native Agent Harness observation](../evaluation/shared-semantics/grouped-promises.mjs) ·
[Async await semantics](https://tc39.es/ecma262/multipage/control-abstraction-objects.html#await) ·
[Try statement evaluation](https://tc39.es/ecma262/multipage/ecmascript-language-statements-and-declarations.html#sec-try-statement-runtime-semantics-evaluation)

`checked_protected_await_has_prior_settlement` lifts an authenticated
resumption through the exit of its selected protected region and the
settlement of the wrapper. It covers an await in a body, catch or
finalizer. For a saved return, `effective_protected_adopts_exact`
selects the Promise only after the enclosing finalizers finish.
`checked_effective_adoption_has_exact_prior_outcome` then relates
settlement of that exact Promise to the wrapper outcome under the
native resolution contract. One counterexample permits the wrapper to
settle while the overwritten return's operand remains pending.
These theorems assume region reachability, exact Promise identity and
host settlement. The source walk establishes region coverage and
identity for supported prefixes. Settlement retains its host premises.
The FileHandle probe independently measures five execution orders.
[Protected completion theorems](rocq/AnalysisEvidence.v) ·
[FileHandle probes](../evaluation/shared-semantics/grouped-promises.mjs)

`observed_finalizer_rejection_selects_awaiting_catch` shows that after a
protected return resumes with a fulfilled value, a throwing finalizer
determines the observed wrapper rejection. The caller that awaits the
wrapper receives the reason in its catch. A direct return of the wrapper
leaves that caller's catch unselected. Actual Node FileHandle tests
measure the corresponding control paths and check whether the original
handle was recovered and closed.
[Rocq theorem](rocq/AnalysisEvidence.v) ·
[FileHandle rejection fixtures](../packages/eslint-plugin-cordis/test/native-file-promise-carrier.test.mjs)

The native join results in [AnalysisEvidence.v](rocq/AnalysisEvidence.v)
require an observed completion of the exact derived or aggregate Promise.
A `.then()` edge preserves prior settlement of its receiver. With the
standard setup premise, successful `all` observes each input's fulfillment
and `allSettled` observes either outcome of each input. The stronger
`all` settlement theorem requires exact evidence of a rejecting input
and preserves a selected dependency when every possible rejecting input
carries it. A separate composition lemma transports directed settlement
through wrappers. Host contracts supply the observed outcomes.
[Runtime rejection and release control](../evaluation/shared-semantics/grouped-promises.mjs) ·
[ECMAScript all](https://tc39.es/ecma262/multipage/control-abstraction-objects.html#sec-performpromiseall) ·
[ECMAScript allSettled](https://tc39.es/ecma262/multipage/control-abstraction-objects.html#sec-performpromiseallsettled)

`CheckedDriverRelease` in [AnalysisEvidence.v](rocq/AnalysisEvidence.v)
checks that the scheduled resource, driver and invocation match the release
receipt and its result. The theorem relates an observed provider
acknowledgment to prior settlement of that result. The host supplies the
pairing between scheduling and invocation and the observation that
acknowledgment consumes the selected result. The checker covers a returned
result and a checked await or adoption of that result. The controls reject
substituted identities, a discarded result, an opaque path and a finalizer
that overrides adoption. Rejecting release still supplies a settlement.
Physical cleanup and eventual acknowledgment retain separate contracts.
[Grouped release source and runtime experiment](../evaluation/shared-semantics/README.md#managed-release-completion)

The managed release verification checks the selected await site in
the Agent Harness independently of the analyzer. It checks the report's
source digest, driver, lease parameter, release method and byte span.
The scratch run records the scheduled lease ticket, the exact
close Promise, the actual Promise returned by the driver and the owner
drain. `check_observed_release` checks the identities and the order of
these receipts. It allows the close Promise to fulfill while the
driver Promise rejects after a failed manifest read. It rejects a
detached close even when the chronological replay has reached a drained
state. That replay checks ledger transitions. The source linkage and
receipt authenticity rely on the independent source check and the
instrumented host run. File lifetime evidence comes from the physical
probe, and the results apply to the measured paths.
[Observed release verification](conformance/managed-release-observation.mjs) ·
[Checked release lemmas](rocq/AnalysisEvidence.v)

[OrderedContinuationHistory.v](rocq/OrderedContinuationHistory.v) proves that a
sealed request retains the exact work ticket of a successful continuation use
through all accepted later steps, including acknowledgment. Every further
`OrderedNext` for that request and index is rejected. The extracted
`ordered-next-refused` query checks the saved request, index, call and work
without advancing replay state. The runtime emits this physical observation
when execution has the owning context and tries an already used continuation.
Wrong work, wrong call and requests before the first use are rejected as
evidence. The checked corpus runs include an actual reuse after Ack.
[OrderedWitnessAuthority.v](rocq/OrderedWitnessAuthority.v) connects a
completed-forward cut and a later accepted acknowledgment to the exact
registration in the locked batch and its owning journal. It derives the
invocation's admission, work start and work finish from accepted steps. The
same physical call row holds through the refusal cut, where the observer
returns the original work ticket. The final physical acknowledgment removes
that row. The theorem takes an accepted model trace. Source expression
identity and JavaScript execution remain separate evidence.

[OrderedSourceMarks.v](rocq/OrderedSourceMarks.v) checks independently
supplied authored call paths against a common registration, selected token,
pending call and work ticket. Its first mark erases to the existing forward
step. Its accepted refusal leaves the state unchanged. Both synchronous
refusal before work completion and refusal after completion can be marked
while the call remains physically pending. Script authentication and
program-counter mapping are supplied by the controlled Node observer. The
gate runs that observer in a fresh child process and passes the nine
observed pairs to the extracted checker. Their expected source paths come
from the archived measurement, so verification can run as the analyzer's
verdicts evolve. Each replay also checks a different call path, a different
work ticket, and an attempt to attach the source mark after physical
acknowledgment.
[Controlled application trace runner](../benchmarks/corpora/lifecycle/deployment-oracle.mjs) ·
[HTTP and SQLite refusal probes](conformance/ordered-continuation-evidence.mjs)

[ReportRouteRecoveryBoundary.v](rocq/ReportRouteRecoveryBoundary.v) applies
the existing checked effect-word compiler to the two completed source projections
from report C2. Both provide the declared readiness marker. The first records
the route contribution and the second omits it. Exact `OpAt` correspondence
prevents one fixed checked Core body from representing both. The paired managed
schedule runs the same contribution on a fresh provider identity and withdraws
it on disposal. The [Core differential scenario](conformance/runtime.mjs)
compares that managed run with the extracted model.
[Independent native and managed observations](../benchmarks/corpora/recovery)

[MandatoryContribution.v](rocq/MandatoryContribution.v) derives the live token
from a mandatory contribution in the fixed Core body and an accepted owner
activation ending Active and quiet. The token in the owner's inverse journal is
the one in the selected provider binding. A sole dynamic candidate gives the
exact route result. [ReportRouteAuthority.v](rocq/ReportRouteAuthority.v)
discharges these premises in both recorded C2 epochs and identifies PID 2/token 3
and PID 4/token 5 on the same consumer.

The [constructed-effect scenarios](conformance/constructed-effects.mjs) replay a plan
from trusted public authoring and the checked IR produced by compiling the shipped TypeScript
example. They exercise optional presence changes, child teardown, and failure rollback. The
proof assumes a completed sequence of interned instructions. Source evaluation, finite
interpreter fuel, unknown analysis results, interning, and host resource callbacks have their
own boundaries.

The [prepared-read scenarios](conformance/prepared-reads.mjs) give the JavaScript admission
checker the source declaration and send the source instructions and each component's fixed world
separately to the Rocq oracle. The oracle constructs upstream `Async.EExt` continuations and
unfolds them using `Async.unfold` before replaying lifecycle transitions. The scenarios check
reused answers, the difference between an explicit null answer and a refusal, and rollback
of both contributions and provisional bindings after a refusal. These finite traces compare the
TypeScript lowering with Rocq. The lemmas `raunfold_read_value` and `raunfold_read_refused` state the
two lowering cases in the extracted reference.

The [resource scenarios](conformance/resources.mjs) replay the async runtime's successful
acquisitions and both cleanup outcomes through the extracted `Resource.rstep`. A throwing
release is observed as the model's `RFail` transition. The gate compares the held, released and
leaked token ledgers as well as the managed contribution state. Resource acquisition rejection
has its own runtime tests. The extracted resource scenario covers successful acquisition
followed by normal or failed cleanup. The reference instantiates upstream
`ResourceExactness`. Accepted prefixes have no duplicate outcome tokens.
After full unload, every tagged acquisition in the native journal has one
release outcome or one leak outcome. The host reports whether release succeeded.
[Exact outcomes in the resource reference](rocq/ResourceExactnessBridge.v)

### Managed timer invocation replay

The timer reducer delegates a firing's exact snapshot to the invocation
checker. Once a timer is canceled, the reducer refuses a queued proposal.
An interval can admit again after its preceding invocation acknowledges.
Timer release requires cancellation and acknowledgment of all admitted
firings. A terminal timer has one cleanup outcome. The proof uses the
recorded owner, captured dependencies and permitted resources. Native
timer delivery and the outcome of physical cleanup are host observations.
[Timer reducer and proofs](rocq/ManagedTimerReplay.v) ·
[Executable proof cases](rocq/ManagedTimerExamples.v)

The default gate consumes actual Node lifecycle receipts and a Notebook
HTTP and SQLite restart. It checks the runtime pin list against the captured
snapshot, projects the timer and invocation actions, and refuses altered
receipts for late admission, overlapping delivery, premature cleanup and
duplicate release. Separate execution of the pinned upstream timer runtime
checks its queued-notification fence and observes its async callback
lifetime. The direct timer's admitted callback holds its dependencies
through acknowledgment. The full direct lifecycle refinement of arbitrary
managed programs remains open.
[Runtime replay](conformance/managed-timer.mjs) ·
[Upstream comparison](conformance/upstream-timer-evidence.mjs)

[ContributionBuckets.v](rocq/ContributionBuckets.v) represents the shared runtime store
as ordered key buckets over upstream `Contrib`. A registration extends one bucket with
a fresh token. Withdrawal removes that token, including one of two equal values, and
preserves other positions. The erased observations preserve occurrence counts and
the policy's ties. Broadcast retains insertion order, and middleware applies its own
stable order. The differential gate reads the actual built store and compares token
order, cross-key behavior and stale withdrawal after reinsertion with the extracted
bucket observer. [Data and store conformance](conformance/data-members.mjs)

[DirectLifecycle.v](rocq/DirectLifecycle.v) checks the observed actions of the direct scheduler.
It recomputes required and optional dependencies using active exports, nearest private ancestry,
and inherited global views. It checks publication, effect budgets and nested effect frames, atomic
subtree closure, exact ownership, and journal cleanup when dependency, child, and invocation
holds have cleared.

The same checker derives callback routing from those lifecycle states. Each request checks its
public export or the enclosing invocation's captured binding before any user key projection.
Once the runtime reports the canonical position, the checker reconstructs eligible registration
tokens from the ownership journals and the active phases of all required pins. Selection takes
the unique maximum under the upstream ranking policy. Multicast takes the complete ordered
audience, admits the exact calls and pins as one batch, and requires that batch to end before
the next scheduler or routing action. The completed-trace check also rejects an open request.

[CapabilityProjection.v](rocq/CapabilityProjection.v) models phase-specific member
permissions on the same physical service. The joint checker derives a call's grants
from its actual owner, preserves that owner for local child scopes, and changes it
for provider-owned scopes. A stamped activation effect must target the authorized
binding. A projected route must consume the same member receipt as its real caller
work ticket and use its captured generation. The checker refuses an unstamped use
of a service that was declared only through projections. Member identifiers are
observations from the runtime's protocol table. The external effects and user
results of a permitted operation follow the operation's own contract.

The [publication cut fixtures](conformance/publication-cut-evidence.mjs) start
a call, publish a higher-priority provider, and attempt fresh routing from a
synchronous abort listener. They exercise direct and transitive stale bindings.
The runtime records each ordinary close before notifying listeners, preserving
the admitted call's old pins. The fixtures check absence during the handover
and replay the close and routing sequence until completion.

Two upstream label sequences use identical roots, provider generation, captured view
and final contribution bag. Reading the live bag during startup makes their quiet,
failure-free reader provisions differ. The read and contribution violate the `Covers`
premise. [Upstream live-read example](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/theories/Examples/LiveReadSchedules.v)

The upstream frozen algebra pairs a fixed initializer with a mutable contribution bag.
Reading the initializer commutes with insertion, and all runs and inverses preserve
the initializer. The product satisfies `ConfHyps` for its stated actions.
[Upstream frozen contribution algebra](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/theories/Services/FrozenContrib.v)

The downstream handover fixture instantiates that service with a version and a value.
Both orders read the same value within one generation. After the old provider retires,
both orders read the replacement's new value and capture its fresh PID.
[Startup handover](rocq/StartupReadBoundary.v)

[PublishedObservation.v](rocq/PublishedObservation.v) and the joint checker require an
exact staged provision for each seal and every declared member before publication.
An accepted read comes from the current scoped startup job, uses the captured
physical provider, and matches the committed member and value. Projected reads
carry the exact startup-phase grant. Accepted traces preserve each seal, even when
the provider retires. The executable checker compares recorder-supplied member IDs
and normalized UTF-16 JSON receipts. The JavaScript source that materialized those
values and the effect of arbitrary startup code remain implementation obligations.

The [paired Agent Harness fixture](../examples/agent-harness/policy-startup-evidence.ts)
uses SQLite and actual file leases to check revision capture, superseded startup
and drain. The joint gate rejects forged payloads, mismatched providers and
authorities, reads outside the scoped job, and a publication with its seal removed.

Realm replay records immutable import choices, an injective correspondence
between physical lanes and their Realm/protocol pairs, component placements,
and successful root admission batches. [RealmReplay.v](rocq/RealmReplay.v)
checks prospective global-provider and spawn edges, private capture, exact
imported grant stamps, and host routing against these records. The same
service and priority may have independent winners on two lanes.
[RealmLaneWitness.v](rocq/RealmLaneWitness.v) exercises this case in the
direct checker and the pinned upstream Scoped selector.

[RealmFlatten.v](rocq/RealmFlatten.v) shows that imports resolve to an owned
origin and that additional import hops preserve the lane while attenuating
the grant. [RealmRankBoundary.v](rocq/RealmRankBoundary.v) gives executable
upstream traces where private lexical branches resolve safely, but using
one unsplit name creates a cycle in the stronger `KAbove` relation. The
witness also checks a lexical key split preserving exact captures and
recovering an upstream rank. The Realm private-frame projection uses the upstream
nearest-provider lookup and its exact scope theorem. The downstream proof derives bounded
`KAbove` for valid contextual clones from an accepted prospective Realm catalog.
It connects local names to the nearest ancestor's exact Scoped key.
[Realm rank and scope](rocq/LexicalRealmRank.v) · [Upstream lexical lookup](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/keys/theories/ScopedLexicalRank.v)

The correspondence assumes valid contextual rows,
their membership in the fixed program, and translated spawn targets drawn
from the original declaration.

[The lexical HTTP and SQLite fixture](../examples/agent-harness/lexical-assembly-evidence.mjs)
uses a single Reader under different private owners. The joint checker refuses
farther and cross-branch bindings. The Scoped gate reindexes its admitted
catalog, then compares the quiet endpoint after replacing Alpha with one from
a reversed static assembly. It checks the supplied contextual rank and rejects
an invalid rank. The fixture uses a fixed catalog in both runs.

[CatalogRunTransport.v](rocq/CatalogRunTransport.v) proves equality of old
`Scoped.kstep` and `Scoped.krun` outputs in an immutable extension. Old rows
must agree exactly, every spawn target in an old structural word must already
belong to the old table, and the old prefix uses old inserts. A live-row-only
counterexample changes a future child's capture. The extracted extension
check refuses a modified old row or a missing reachable child.
[CatalogEndpointAgreement.v](rocq/CatalogEndpointAgreement.v) concatenates the
transported old prefix with a final-catalog suffix and derives endpoint
agreement for certified quiet, failure-free final assemblies with matching
root signatures. The transport theorem covers the upstream required-dependency shadow.

[CatalogOptionalEndpoint.v](rocq/CatalogOptionalEndpoint.v) checks complete
active captures after replay under the final manifest. It recomputes roots'
public choices and the optional keys inherited by children, verifies the
physical binding and PID for each capture, and compares the canonical owner
and lane at each position across the two normalized endpoints. A computed
witness shows why quiescence of the required shadow alone can leave an
optional capture stale. The certificate compares accepted endpoints under a
common manifest and the checked rank and provision premises. Progress under
arbitrary optional schedules and TypeScript refinement are separate proof obligations.

The [late admission fixture](../examples/agent-harness/catalog-assembly-evidence.mjs)
adds a root and its child definitions while an old HTTP request holds a
SQLite lease. The raw joint checker authenticates both runs, including
an attempted install before admission. The Scoped gate aligns their different
trace ordinals using the actual component, Realm and owned lane references,
checks the old prefix under both catalogs, and compares the quiet endpoint
with the reversed static assembly of the same final catalog. The two traces
supply observed structural words for the whole compared table. The optional
case installs Search after the catalog extension. The raw trace has a cut
immediately after Search publishes where the required shadow is quiet and the
old captures fail freshness. Parent and child close, the admitted HTTP request
drains, and then the components rebuild. The checker accepts the repaired full captures, compares them
with fresh assembly, and refuses proposed begins that omit the Search binding.

The [sealed source profile](conformance/sealed-source-catalog.mjs) proves a
different part of the catalog join. The compiler and analyzer read the same
fixed application and Cordis package snapshot. The verifier pins the
transitive module graph and expected emitted bytes, then reads runtime
ordinals from the exact exported reference objects. Replies from the raw
and Scoped checkers validate the resulting traces. Source words cover
catalog rows with no observed begin. The extracted extension checker refuses an
altered old dormant word, and the loader refuses altered JavaScript before
evaluating the module. This verification profile uses a trusted verifier
process and toolchain. It supports one explicit Realm and inline
synchronous activations containing only direct provisions and declared
spawns with undefined configuration. An unbegun body needs evidence for
normal return as well as its word. A capability access or startup job
before a provision now makes the profile refuse that source.
Applications continue to run directly through the public TypeScript API.
[Sealed-source fixtures](conformance/sealed-source-evidence.mjs)

The [prompt ownership fixture](../examples/agent-harness/prompt-ownership-evidence.mjs)
adapts the dsh-ops host scenario to a controlled native Cordis and direct
runtime comparison. The managed trace rolls back the failed prompt mode and
its subscription. Replay refuses a proposed delivery to that subscription.

The [rollback enrollment proof](rocq/RollbackEnrollment.v) derives the
exact token sequence from an accepted, uninterrupted cleanup of one failed
episode through `Finish`. If the host rows are keyed by exact operation
identity and every applied inverse performs the corresponding withdrawal,
a row enrolled before the failure is removed. A row inserted before the
failure whose inverse was never enrolled survives. Other owners' rows stay
present, including equal payloads under different tokens. The proof applies
to the direct replay semantics. Matching ordinary Cordis enrollment and
disposer execution to these hypotheses is a separate observation.
[Native source and runtime comparison](../benchmarks/corpora/application-lifetime)

The [staged registration theorem](rocq/StagedRegistrationRollback.v)
starts at the exact registration owned by a generation in an accepted
joint execution. Once that generation finishes, its exact claim and undo
must have occurred. The token stays allocated, stays absent from every
journal and cannot appear in later accepted callback, multicast or
ordered selections. An independent frame result preserves any other
journal entry until its own token is claimed. Reaching cleanup completion
is a premise. The managed application comparison matches the authored
registration and the throwing driver against a concrete execution of
that path.
[Managed source and runtime comparison](../benchmarks/corpora/application-lifetime)

The [managed prompt publication fixture](../examples/agent-harness/prompt-publication-evidence.ts)
exercises a same-provider A→B→A update with an admitted HTTP call. Each draft acquires a file,
then builds a separate SQLite index from that file. The latest A publishes while two obsolete
drafts still await their second acquisition. Those drafts compensate the index before releasing
the file. An index refusal releases the first lease, and duplicate prompt validation withdraws
both. The previous table continues to serve requests. The native adapter handles revisions and
each lease explicitly, and a fresh assembly returns the same final sections.

[ManagedUpdateRevision.v](rocq/ManagedUpdateRevision.v) exhibits the observation change and ABA
under a fixed physical PID in upstream Calculus. It proves an exact erasure for the revision
observer and shows that equivalent final observations can have different revision histories.
The product uses the more conservative eligible contribution membership as the watched input.
[ManagedUpdateReplay.v](rocq/ManagedUpdateReplay.v) checks revision, publication and call guards.
It projects each accepted draft's indexed actions to its own Startup ledger. A later start
reserves only the next ordinal, after every earlier lease is prepared. Draft completion waits
for all acquisitions to settle, and successful preparation requires every lease to be ready.
Cleanup observes that draft's call acknowledgments and processes higher ordinals first.
The proof establishes one-shot claim and one terminal release or leak for each acquired
ordinal in a finished draft.

The chronological gate joins lifecycle action, derive provision, contributed position and
draft receipts in emission order. [ChronologicalBucketCut.v](rocq/ChronologicalBucketCut.v)
derives the exact eligible membership from active ownership at the accepted physical
binding and position. At an atomic visibility cut it requires every expected watch, revision
and retirement announcement. Ordinary work can resume after the cut ends. At draft admission
it recomputes the priority observation from the bucket using upstream `Contrib.resolve` and
the canonical value codes supplied by the immutable data encoder. The same stream checks
projection grants, withdrawal and draft ownership. It also checks each started ticket against the
draft owner's physical `maxEffects` declaration. Replays reject a skipped ordinal, early completion,
an over-budget acquisition, early or duplicate release, and preparation of a late stale lease.

[Grouped prompt observations](../examples/agent-harness/grouped-observation-evidence.ts)
compare a route that joins independent publications with a route backed by one grouped draft.
After the same physical cut, the independent route can combine worktree sections with the old
disclosure policy. The grouped route keeps serving the coherent old result while SQLite prepares,
then publishes the redacted result in one revision. A held call keeps its old index, and the
eventual response agrees with a fresh assembly.

The same replay engine uses singleton tuples for scalar derivations. For grouped derivations it
checks every source's exact grant at enrollment, recomputes every ordered bucket from one
physical state, and requires at most one announcement for that watch at each cut. Admission checks
the complete vector of resolved values. Separate tuple slots can name the same coordinate.
The conformance gate rejects empty enrollment, projection substitution, reordered bindings or
values, missing slots and a vector assembled across different cuts.

`withPublication` records one attached member declaration and atomic open, member and close
receipts. [PublicationReplay](rocq/JointLifecycle.v) checks the declared watch output, the
parent's captured provider and grant, and the admitted draft. The accepted open holds both
the reactive call and a local invocation. Each accepted member names that exact lease and
must be allowed as a real operation and by the selected grant. Close requires the local
invocation body and tracked work to have drained before releasing the draft. The scope
tracker rejects a standalone acknowledgment that could drop the held draft early.
The real SQLite replay exercises multiple calls through replacement and provider retirement,
with forged scope, provider, projection, undeclared member and premature close receipts.
[Publication lease conformance](conformance/publication-lease-evidence.mjs)

[PublicationProjection.v](rocq/PublicationProjection.v) expands each accepted compound
receipt into the original chronological kernel's actual steps. Rejected receipts keep
the previous state and add no step. The projected word reaches the exact underlying
endpoint. [PublicationProjectionBounds.v](rocq/PublicationProjectionBounds.v) preserves
the accepted generation identifiers, root-input counts, visibility sources and cut markers,
and the list of attempt revisions for each watch. With the existing ranked catalog or
checked completion premises, the publication checker therefore inherits the same bounds
on generations and grouped derivation attempts.

[DirectInitializationBudget.v](rocq/DirectInitializationBudget.v) gives a fresh episode
seven units of initialization work per declared effect slot. Effect frames and queued
startup jobs account for the receipts that use those slots. [DirectLifecycleWorkBudget.v](rocq/DirectLifecycleWorkBudget.v)
gives each actual ownership receipt credit for its claim and undo. [DirectPhaseWorkBudget.v](rocq/DirectPhaseWorkBudget.v)
charges startup entry, publication, a close batch, cleanup entry, and final removal of
an episode to the advancing phase of a physical generation. The resulting checked
structural receipt bound is `(21E + 5) × B`, where `E` is the catalog's maximum effect
budget and `B` is its physical-generation bound. [PublicationLifecycleWorkBudget.v](rocq/PublicationLifecycleWorkBudget.v)
carries this count through the publication replay and proves accessibility of chronological
continuations that spend structural work, start a generation, or begin a listed watcher after
the last root installation or restart. Host work, calls, and other uncounted receipts have
separate obligations.

[DirectAdministrativeBudget.v](rocq/DirectAdministrativeBudget.v) accounts for failure
records, final startup settlement, and removal of dormant instances in direct replay.
Install and spawn create instance credit. A physical begin or an explicit restart can
restore fault-recording credit. Startup settlement spends the bit set at startup entry.
[RankedAdministrativeWork.v](rocq/RankedAdministrativeWork.v) bounds structural and
administrative work of accepted publication replay by `(23E + 7) × B + 2I`. Here `E` is the
catalog effect cap, `B` bounds physical generations, and `I` bounds admitted root
installations and restart requests. Chronological continuations spending those receipts,
starting a generation or building a selected watch are well-founded after those inputs end.

[DirectControlWork.v](rocq/DirectControlWork.v) shows that each accepted declaration extends
the catalog by one entry. [DirectDisposeBudget.v](rocq/DirectDisposeBudget.v) shows that root
disposal spends the wanted bit of that physical root. Only root installation adds that credit.
[RankedControlWork.v](rocq/RankedControlWork.v) adds both receipt counts to the well-founded
continuation relation and preserves them under publication expansion. The additional work is
at most the finite catalog size plus the root installation and restart budget.

`joint-complete` checks a full replay endpoint. [ReactiveFinalQuiet.v](rocq/ReactiveFinalQuiet.v)
checks current active captures and rejects pending starts, sweeps and removals. A dormant root
with no viable required view or a saved failure in the same view can stay dormant. The grouped
checker requires a terminal attempt for each open watch's latest revision, even when an earlier
publication can still serve. It also requires retired drafts, pending startup work, route windows
and invocation calls to have drained. A current failure can keep the last successful publication.

[The settlement fixture](../examples/agent-harness/grouped-settlement-evidence.ts) finds three
distinct boundaries in real HTTP and SQLite execution. `settle()` lets the host read the current
publication while an obsolete acquisition is outstanding. `drainRetired()` waits for the old
request and obsolete leases and can return while a current request still holds its own index.
Disposal of the owner waits for all remaining calls and leases. The replayer checks that valid
in-flight prefixes are refused as complete, then accepts the quiet endpoint.

[ReactiveRetiredRank.v](rocq/ReactiveRetiredRank.v) connects the release sequence to the existing
Startup transition system. Once body work and acquisitions have settled and calls acknowledge,
a ready retiring ledger can claim the newest pending lease. Each accepted claim or completion
spends one unit of the cleanup rank. Eventual physical drain assumes that the host operations
settle and that the scheduler continues to select enabled work.

[ReactiveCutJoint.v](rocq/ReactiveCutJoint.v) proves a bound directly over a chronological word
accepted by the actual combined checker. At an accepted `joint-complete`, the attempts of
each watch are bounded by completed visibility cuts, and those cuts are bounded by accepted
physical publish and close actions. The proof derives watch uniqueness, the matching of begin
with end markers, and the per-cut revision credit from accepted transitions. It also bounds
attempts in accepted prefixes by the cuts already opened.
[Trace counting proof](rocq/ReactiveCutAutomatic.v)

[DirectGenerationBudget.v](rocq/DirectGenerationBudget.v) accounts for two credits at each
accepted `Begin`. Each generation may publish once and close once. A checked close spends
the credit of every member of its tree, including an unpublished startup and spawned children.
[JointGenerationBudget.v](rocq/JointGenerationBudget.v) projects the actual chronological
replay to that accounting relation and matches its births to the recorded `Begin` commands.
In particular, a watch at a completed endpoint starts at most twice as many attempts as the
number of physical generations begun anywhere in that replay.

[The SQLite restart fixture](conformance/reactive-progress-evidence.mjs) keeps a stable source
and derived watch while an abort listener submits further restarts. Both bounded runs use a
real Realm admission and settle all acquisitions and releases. This establishes that a bound
on management requests must count requests issued by callbacks as well as direct host calls.
The `ranked-catalog` query and `joint-complete` use the extracted Realm topological order
for the declared public provider and spawn edges, including optional dependencies. A completed
tape must pass this check even when all of its declared participants are dormant. Placement
and lexical support have their own admission checks.

[The optional-cycle witness](rocq/CyclicOptionalCutWitness.v) exercises a pair in which one
provider optionally requires the other and the other requires the first. Compatibility
replay accepts a finite prefix of repeated activation. The runtime refuses the cycle at
admission, and the complete checker refuses it even when a missing external dependency
keeps both participants dormant. With a fixed catalog, [RankedRootViews.v](rocq/RankedRootViews.v)
proves that a root view depends only on lower-ranked candidates for its declared dependencies.
The projection includes losing and tied candidates so it can detect intermediate winner
changes. [JointDirectProjection.v](rocq/JointDirectProjection.v) preserves every accepted direct
state change, including declarations and route changes, while projecting from the actual
chronological checker. [DirectCatalogRank.v](rocq/DirectCatalogRank.v) transports one final
rank to all reachable prefixes. [JointSpawnBudget.v](rocq/JointSpawnBudget.v) then uses that
same rank for every accepted child edge. Each spawn spends a credit from its parent's checked
effect budget, including children subsequently removed before startup.

[DirectOwnership.v](rocq/DirectOwnership.v) shows that successive starts of the same instance
require the exact previous generation to finish after a close. The close of a root must be
headed by its own generation. [RootGenerationClose.v](rocq/RootGenerationClose.v) identifies
the allowed reasons, and for a stale close identifies the lower-ranked candidate set that
changed from an earlier view. [DirectStickyFailure.v](rocq/DirectStickyFailure.v) proves that
an accepted retry after a recorded failure requires a different capture or a restart of the
same instance.

[JointRootAttempt.v](rocq/JointRootAttempt.v) proves that two successive starts of the same
root in a completed joint chronology have a cause between them. The witness is an accepted
restart of that root or an actual publish or close receipt changing a candidate for one of
its declared dependencies. The affected provider has strictly lower rank in the final
catalog. A close can contain the provider as a descendant. The witness includes its exact
intermediate states, so equal captures at the two starts still allow a transient winner.
[RankedRootBudget.v](rocq/RankedRootBudget.v) uses the disjoint intervals between starts to
bound how often each root can start. The [catalog bound](rocq/RankedRootCatalogBudget.v)
charges one first start per installed root, each accepted restart once, and each physical
visibility cut once per root above an active source in that cut. The cut charge is
conservative about dependency lanes. Root allocations and causes are read from the joint
chronology's exact direct projection.

[The causal replay fixtures](conformance/causal-generation-evidence.mjs) exercise a temporary
winner in an optional tie and a SQLite startup failure followed by restart. The failed
startup allocates children that never begin. Both complete tapes pass, and replay refuses
the retry with its restart removed and a spawn with its frame budget reduced.

[The child capture comparison](conformance/child-capture-causality-evidence.mjs) uses a named
Realm and actual SQLite work. A withdrawal inside a cancellation notification leaves the
old parent active while its captured Index closes. The old child stays closed to retries.
Replay refuses the former empty Index view and retention of the withdrawn Index.
With a live standby, replay also refuses substituting it directly in the old child's
view. The new parent captures the standby and starts a new child. Withdrawal without
a standby rebuilds the parent and child with a genuinely absent Index.
The deeper configuration verifies the replacement child's nearest Workspace and
distinct grandparent Archive. The checker refuses a farther Workspace and a
nearer Archive substitution. The fixture checks the closure of each SQLite handle.

[DirectChildAncestry.v](rocq/DirectChildAncestry.v) keeps a live child's exact parent
present until the child is removed. [OrderedLexicalAncestry.v](rocq/OrderedLexicalAncestry.v)
keeps the same ordered chain of physical ancestors at sufficient lookup fuel. The nearest
private declaration determines the provider before its liveness is checked.
[DirectRetirementTopology.v](rocq/DirectRetirementTopology.v) proves that closing a marked
parent covers its still-open current lexical children and that every active generation
has active lexical ancestors. With a fixed active parent, an ordinary child's private
requirements therefore keep the same bindings or captured absences, at any lexical depth.
Together with the fixed public capture and the unchanged-capture retry rule, this bounds
one physical child's ordinary starts by one in accepted Direct and projected Joint traces.

[JointRankedGenerationBound.v](rocq/JointRankedGenerationBound.v) bounds the physical starts
and the attempts of each grouped watch in every accepted joint prefix with one fixed,
ranked declaration catalog. Let `I` bound the number of accepted root installations and
restart requests, `E` be the maximum declared effect budget, and `L` one plus the length
of the catalog's checked order. Each recorded ordinary spawn funds at most one child
start. The bound on starts is `I × (1 + 2I + E)^L`. It counts requests issued from callbacks.
The bound on a watch's attempts is twice that value and applies before completion.
[Per-rank child count](rocq/RankedChildLevelBudget.v)

[RankedComputationProgress.v](rocq/RankedComputationProgress.v) gives accessibility
for the accepted continuation relation that spends work on a physical start or a
build for a watcher in a fixed finite list. It holds within the ranked declaration
catalog after the last root install or explicit restart. With generation bound
`B` and `N` listed watches, the proof budgets at most `B + N × (2 × B)` such receipts.
A productive segment may include arbitrarily many other receipts.
[ProgressStutter.v](rocq/ProgressStutter.v) computes a reachable authenticated startup
read that leaves the exact chronological state unchanged. Any number of these reads
can follow the same prefix. Erasing them preserves the endpoint of an accepted trace.
Authentication of the original trace remains necessary.

[SweptRetirementProgress.v](rocq/SweptRetirementProgress.v) constructs an accepted
direct retirement step at a checked sweep fixed point. On a reachable prefix with
an idle route batch, no activating episode, and a nonempty retiring set, the
proof selects a generation whose captured dependents and begun children are
absent. It may remove a dormant unwanted child, finish a settled startup, begin
cleanup, claim the actual journal head, record the exact claimed undo, or
finish retirement. The host premises exclude invocation holds and supply
startup settlement or a matching cleanup outcome when required. The theorem
uses the actual `D.next` and establishes one-step availability at that
boundary. Eventual drain depends on fair scheduling and host settlement.
[DirectRetirementPotential.v](rocq/DirectRetirementPotential.v) assigns work to
live table rows, pending startup, retirement phase, and journal entries. Each
actual accepted retirement step decreases this measure. Any execution segment
consisting of these steps has length at most its initial measure. To conclude
that a mixed execution drains, the scheduler and the host must keep enabling
retirement across successive boundaries.

[SweptRetirementDrain.v](rocq/SweptRetirementDrain.v) proves that the six checked
retirement commands preserve this swept boundary. If every reachable state with a
retiring episode has at least one structurally ready frontier with its needed host
reports, the model constructs a finite accepted suffix with no draining or cleaning
episode. The suffix spends at most the initial retirement measure. Host fairness
and mixed lifecycle and invocation work remain separate.

[ConditionalSchedulerProgress.v](rocq/ConditionalSchedulerProgress.v) combines a finite
major-work budget with a decreasing minor rank. A finite readiness witness supplies an offer,
and weak fairness gives a finite witness that the offer is delivered or disabled.
[FairSweptRetirement.v](rocq/FairSweptRetirement.v) applies the result to a schedule of
accepted direct retirement commands and idle polls. If a structural frontier stays unchanged,
the host must supply the matching readiness by a finite deadline. A ready report stays
available through polls, and an offered command receives weak fairness. Every schedule
satisfying those premises eventually stays free of retiring episodes. The emitted prefix
replays exactly and its command count is bounded by the initial retirement potential.
There is no bound on idle ticks. Invocation completions and new application inputs are
outside this schedule, and the actual TypeScript scheduler and host contracts still
require separate evidence.

[SweptAcknowledgment.v](rocq/SweptAcknowledgment.v) preserves the swept boundary when a
physical acknowledgment removes its exact call row. Retirement and acknowledgment
decrease the retirement potential plus the number of remaining call rows.
[FairAcknowledgedRetirement.v](rocq/FairAcknowledgedRetirement.v) allows a finite checked
host word before each physical acknowledgment or retirement action in actual joint replay.
From a reachable swept state, finite host readiness, stable reports through polling and
weak delivery fairness imply permanent absence of outer calls and retiring episodes.
The proof bounds physical receipts and replays the selected suffix exactly. It leaves the
length of host words and idle polling to their own contracts.

[FairDrainCompletion.v](rocq/FairDrainCompletion.v) lifts that suffix to the chronological
interpreter precisely when the selected word passes each managed-watch cleanup gate.
It characterizes strict completion at the resulting drain boundary. A root still owing its
first start prevents completion, while a root blocked by a missing required dependency can
remain dormant. The theorem assumes the checked drain profile and establishes the residual
completion conditions independently of arbitrary runtime scheduling.

The checked mixed schedule connects the finite ranked productive segments to that drain on
one chronological state stream. An accepted sweep and visibility cut can witness the handoff,
provided no activation is underway. Once a schedule satisfying the selected drain profile
and host fairness assumptions has drained, all later blocks are empty and preserve the
entire chronological state. The residual endpoint predicate still governs strict completion.
[Checked handoff](rocq/ActualSweepBoundary.v) · [Productive tail](rocq/MixedScheduleProgress.v) · [Exact drain projection](rocq/MixedDrainProgress.v) · [Composed schedule](rocq/MixedFairSchedule.v)

The chronological checker also accepts interleaved managed settlement receipts. It
preserves the exact physical subsequence and checks each cleanup against the managed
state at that point. After new work stops, a finite budget covers already reserved
acquisition outcomes, draft transitions, and held call acknowledgments. A settled
publication on an open watch can keep unused retirement credit.
[Interleaved receipt projection](rocq/MixedDrainInterleaving.v) · [Managed cleanup budget](rocq/ManagedCleanupChronology.v)

The guarded fair drain charges the sum of physical and managed work. Finite host
readiness must yield an actual chronological offer, including the current `Clean`
guard. Subject to the swept idle handoff, stable host reports, and weak delivery
fairness, the observed schedule eventually keeps the whole state unchanged and
admits no further work in this drain profile. The word replays from its actual
history and has the exact Joint subsequence. The bound counts one per managed
settlement or physical batch. The host prefix inside a physical batch has its own
finite receipt contract. Strict completion still depends on the residual endpoint.
[Guarded fair drain](rocq/GuardedDrainProgress.v)

At a swept idle state, an unfinished drain has an outer call, a retiring structural
frontier, or incomplete managed work. The checker identifies the owning watch and
unfinished draft when managed work blocks physical cleanup. A work-conserving dispatcher
can poll only when no checked candidate is ready. The bounded drain rank then implies weak
fairness. If a poll persists, the local deadline contract requires a checked receipt for an
exact call, retiring generation or managed draft. This supplies the earlier readiness
premise. Drivers and application work still supply acquisition, cleanup and call outcomes.
[Local discharge theorem](rocq/GuardedLocalDischarge.v)

The ranked chronology theorem follows the same accepted receipt stream from its reachable
prefix through the drain. After the ranked productive work stops, the schedule must
exhibit a swept idle handoff in that stream and map its later blocks to the checked drain
jobs. Finite readiness, persistent host receipts and weak fairness then yield a permanent
stable suffix. The theorem replays the complete prefix exactly, bounds the drain work,
and characterizes strict completion throughout the stable suffix.
[Ranked guarded chronology](rocq/RankedGuardedChronology.v)

The same ranked theorem can take the local deadline and dispatch contracts for its
observed handoff. The adapter obtains readiness and weak fairness from checked
transitions in that same timeline.
[Ranked local discharge](rocq/RankedLocalDischarge.v)

The executable offer scan starts from the actual episode and child tables. It selects
eligible direct retirement steps with host reports indexed by generation and exact
claimed token. The checked wrapper adds acknowledgments for closed Joint scopes and
applies the chronological guard. A swept reachable state with retirement work supplies
an offer or an identified local wait. Future host outcomes remain premises.
[Physical offers](rocq/PhysicalRetirementOffers.v) · [Checked offers](rocq/CheckedRetirementOffers.v)

[Retirement receipt bridge](rocq/RetirementReceiptBridge.v) connects a recorded
cleanup enqueue to the executable `Clean` offer and an accepted FIFO start to the
exact guarded cleanup job when the host receipt profile admits an empty word. An accepted
scope-close receipt exposes the matching outer acknowledgment offer. Closing a publication
across its physical call and managed draft spends at least two units of the combined drain rank.

[Tracked retirement receipts](rocq/TrackedRetirementReceipts.v) show that `StartupDone`
consumes the pending marker for the exact episode. An accepted release or leak updates
the report for the exact generation and token, given the canonical token lookup. Once
the timeline is Idle, no routing batch is active, and the Cleaning episode is hold-free,
the retained outcome enables the checked `Undo` for the claimed token. Untracked cleanup
and future host settlement still need separate evidence.

Set `traceRetirementScheduling: true` when constructing the runtime to include its
cleanup enqueues and completed pump passes in the chronological trace. The extracted
`retirement-scheduling` profile checks that an enqueue has a current chronological
cleanup offer and that new cleanup jobs start in queue order. At an observed pump
boundary, every currently enabled cleanup has been queued. The audit preserves the
original publication trace and checks an empty queue at strict completion.

[Pump coverage](rocq/RetirementPumpCoverage.v) proves that at a reachable state,
a pump boundary is accepted exactly when the chronological frame is Idle, no routing
batch is locked, and every enabled `Clean` appears in the queue. A cleanup starts
exactly when it is the FIFO head and its checked offer is enabled. A computed execution reaches a ready head
and then accepts any finite number of identical pump boundaries without delivering
that job. An accepted boundary therefore supplies admission coverage. Event-loop
delivery and completion of asynchronous host work require their own contracts.

[Foreign retirement frames](rocq/ForeignRetirementFrame.v) show that accepted
cleanup for other generations, acknowledgments, and removals preserve a ready
target's physical guard. An accepted draft-local settlement also preserves the
target's closed and settled managed watches. [Queued cleanup persistence](rocq/QueuedCleanPersistence.v)
lifts these results through actual accepted chronology and FIFO enqueues. A queued
offer remains in the queue and enabled across a finite interlude of these receipts,
including an earlier job starting. The interlude excludes new admissions, visibility
cuts, and consumption of the target job itself. An already enabled FIFO head
remains at the head with an accepted start after such a word.
[FIFO head persistence](rocq/QueuedCleanHead.v)

[FIFO accounting](rocq/CleanupFIFO.v) identifies which original predecessors an
accepted trace has started while a target remains queued. At the target's first
start, all and only those predecessors have started, in their original order.
[Conditional head delivery](rocq/CleanupHeadDelivery.v) lifts a local host
contract for the current enabled head to delivery of a queued target in the
same observed schedule. An earlier empty checkpoint and accepted protected
intake establish the initial offers without separate assertions for each queue entry.
The result counts cleanup starts. Arbitrarily many polls or host receipts may
intervene, and actual JavaScript job delivery and driver settlement are separate
premises. [Ready intake](rocq/CleanupReadyIntake.v)

The extracted scheduling checker also reports whether the queue was nonempty
before each command and whether that command belongs to the drain profile.
[Checked retirement profile](rocq/CheckedRetirementProfile.v) proves that an
accepted classified command preserves all pending offers other than the one it
starts. From an observed empty checkpoint, classification while the queue is
nonempty and local weak head delivery yield the exact guarded cleanup job and
its preceding chronological replay. The SQLite evidence checks such a finite
classified window. The routing evidence also contains legitimate accepted
selection while the queue is nonempty, which falls outside the profile.
[Guarded queued delivery](rocq/QueuedGuardedDelivery.v)

With scheduling tracing enabled, the runtime emits `retirement-drained` each
time it resolves a host drain barrier, once for a simultaneous batch of waiters.
The checker treats this observation as a stutter and checks that the cleanup
queue is empty, the physical state is quiescent, current managed revisions are
settled, and all obsolete drafts are finished. A held request on the current
publication may continue. The test resolves both a deferred drain and an
immediate drain inside an unlocked route projector while a real SQLite current
lease is still held.
[Retirement barrier](rocq/RetirementBarrier.v) ·
[Live barrier regression](conformance/live-retirement-barrier-evidence.mjs)

A finite accepted history ending at that barrier also certifies delivery of
every target queued at an earlier reachable checkpoint. It identifies the
target's first actual cleanup start and its exact original FIFO predecessors.
This result uses the accepted barrier's empty queue and requires no future
host delivery premise. [FIFO barrier certificate](rocq/RetirementBarrierFIFO.v)

An accepted synchronous routing batch consists of a selection, its reported
admissions for the same request, and a successful close. Cleanup cannot start
under the routing lock. The completed batch leaves the FIFO queue unchanged and
restores every cleanup offer that was enabled before selection.
[Routing batch frame](rocq/RoutingBatchClean.v)

Delivery can be stated at boundaries between checked blocks. From an earlier empty
queue, accepted drain commands and route openings or pre-selection refusals preserve
queued offers. A completed selection and admission batch restores the same offers.
A reentrant route projector can execute separate lifecycle commands before the
locked batch. When work is already queued, those commands need their own checked
case. [Route boundary frame](rocq/RouteBoundaryClean.v)

The extracted block checker validates each proposed boundary against the original
command order. The fixture opens two routes after queue intake, rejects one key
projection, and completes the other selection. It replays the same queued offer
after each opening and refusal, and checks that four altered blocks are rejected
without consuming the valid block that follows. [Block checker](rocq/RoutingBlockParser.v)

If the host eventually starts a continuously enabled head at checked boundaries,
a queued target starts after exactly its original predecessors. The theorem
locates that first start in the actual accepted commands. Host delivery remains a
premise. Disposal requests with a nonempty queue still need a separate checked case. [Checkpoint delivery](rocq/CleanupCheckpointDelivery.v) ·
[Checked routing delivery](rocq/RoutedCleanupDelivery.v)

The routing fixture queues work through such a projector. Its receipt checks
accept the same head cleanup immediately before selection and after close, and
refuse it while the batch is locked. Pump boundaries are also refused under the
lock. The runtime starts subsequent cleanups in FIFO order even when a later
release finishes first. [Routing queue regression](conformance/retirement-scheduling-evidence.mjs)

The runtime also repeats its scan when a host callback reenters the pump and
requests retirement of an instance it has already visited. The observed pump
boundary now includes that instance's cleanup. Its cleanup can finish while an
independent earlier queued release is still waiting.
[Reentrant intake regression](conformance/reentrant-cleanup-intake.mjs)

A native promise resolution hook can also reenter while a host lifecycle wait
is being resolved. The runtime detaches the resolved batch from later waiters.
The `settle()` and `drainRetired()` cases check that a new waiter remains pending
until the newly requested retirement releases its resource.
[Reentrant waiter regression](conformance/reentrant-retirement-waiters-evidence.mjs)

The [Whale widget comparison](../examples/dsh-whale-widget) holds a real authenticated
request across route-owner replacement. Its recorded queue reaches strict completion,
and the checker refuses a cleanup enqueue while the old request still holds the owner.
After preparing both fixture installations, run it with `CORDIS_VERIFY_WHALE=1 pnpm verify`.

The SQLite fixture keeps a physical release, a startup acquisition, and a managed
draft outstanding in one runtime. An independent peer completes while the first
release waits, and each delayed subsystem advances when its own outcome arrives.
The audit rejects a skipped offer, a duplicate enqueue, an unqueued or out-of-order
cleanup start, and premature enqueues against the two pending ledgers. The audit
checks recorded boundaries. Delivery by the JavaScript host and completion of
application work still require their respective host assumptions.
[Queue audit](rocq/RetirementScheduling.v) · [SQLite retirement fixture](conformance/retirement-scheduling-evidence.mjs)

The SQLite publication fixture holds an old read lease while the publisher closes with a
replacement acquisition in flight. Once the reader acknowledges and its generation finishes,
the physical replay permits the publisher's `Clean`. Chronology refuses that same command
while acquisition is pending, while compensating release is pending, and after release until
the obsolete draft finishes. The runtime's late SQLite handle is closed once without being
given to the obsolete builder. The companion driver throws after physically closing the
handle. The runtime reports that error for the owning generation. Only the terminal
lease receipt changes from `Released` to `Leaked`, and both variants require `Finish`
before `Clean`. A `Leaked` receipt records a release error. The fixture observes the
SQLite close directly. Both replay modes accept strict completion.
[Managed cleanup conformance](conformance/managed-clean-evidence.mjs)

The HTTP and SQLite export fixture records nested acknowledgments during provider restart
and disposal. It checks release of a live file and compensation of a late acquisition.
Replaying one execution in the direct and chronological interpreters checks the closed local
scope, physical acknowledgment, cleanup and both observed completion points. Mutations
attempt early acknowledgment, cleanup or completion across these boundaries.
[Local scope conformance](conformance/local-scope-evidence.mjs)

The rank recurrence divides actual starts by placement. Roots at a given rank charge each
installation and restart once overall. Each lower-rank generation contributes at most two
visibility changes, each of which can affect every root at that rank. Children at a given
rank must come from a strictly lower-rank generation's effect budget. Each child has at most
`D + 1` starts. The proofs obtain the counts from the original accepted commands and the
lookups at the point of each start. They also bound unfinished prefixes with a catalog that
contains their declarations. These work bounds leave host settlement, scheduler fairness
and the refinement from arbitrary TypeScript execution as separate obligations.
[Root count](rocq/RankedRootLevelBudget.v) · [Child count](rocq/RankedChildLevelBudget.v) ·
[Ranked recurrence](rocq/RankedGenerationBound.v)

A nonempty scheduler sweep has a separate origin receipt. [SchedulerSweep.v](rocq/SchedulerSweep.v)
uses the instance allocation order and recomputes the remaining scan after each accepted close
tree. It proves that the sweep reaches a state with no stale candidates. The
[joint replay](rocq/JointLifecycle.v) requires every root in that order and verifies the members
of each tree before a cut can begin. Immediate closes after a dispose, restart or fault come
from their accepted physical event. Startup work that detects a stale capture uses the same
sweep as other stale episodes.

[The optional-tie fixture](conformance/scheduler-origin-evidence.mjs) shows why the scan order
matters. As two providers with the same priority close, their optional consumer sees a unique
winner briefly. It must retire even though its captured absence agrees with the final provider
set. The checker refuses omission of that close and a synthetic split that inserts a watched
revision between stale roots. The fixture also exercises abort callbacks that can reenter after
a visibility cut.

An abort listener can also make a second provider stale and install its consumer
while the first sweep is notifying listeners. The runtime sweeps again before
resolving new roots. Children can still inherit a live lexical owner's view.
The root consumer's resource is acquired only after the replacement provider
publishes. The chronological checker requires an idle state with an empty sweep
itinerary at a root `Begin`. The fixture inserts the old capture into
the same trace. The physical checker can accept it, while the chronological
checker rejects it and accepts the unmodified strict completion.
[Sweep boundary theorem](rocq/ActualSweepBoundary.v) · [Reentrant retirement](conformance/scheduler-origin-evidence.mjs)

[The adjacent-key and grouped-close fixtures](../tests/integration/prompt-publication.test.mjs)
show genuine nearby data and nested withdrawal. The two contributors withdraw in one
observable change. [The priority fixture](conformance/chronological-priority-evidence.mjs)
checks absence, equal values at the top rank, conflict and higher-priority selection through
read and contribution projections. The replay exercises omission, substitution, wrong
authority, wrong value and cut-boundary probes.
[Chronological replay driver](conformance/chronological-managed.mjs)

This evidence depends on authentic scheduler entry receipts, canonical positions
from the runtime key encoder, and real host acquisition and release outcomes. The checker
derives the extent of a sweep once it starts. Establishing that every native execution emits all
required receipts is part of general TypeScript refinement. Global builder progress also remains
open.

The [paired Realm Agent Harness](../examples/agent-harness/realm-evidence.ts)
replays explicit metadata, accepted placements and actual calls in two
tenants. The [provider fixture](conformance/realm-dual-evidence.mjs) uses a
private provision and an imported dependency of the same protocol in one
call, from their distinct captured and owned lanes. The structural shadow
replays their physical names. The joint trace checker separately validates
the Realm associations.

Ordered executable members use that same atomic admission batch. The checker
selects every eligible layer, rejects duplicate priority and key coordinates,
and derives the exact order and pins before any body entry. Keys are transmitted
as UTF-16 code units. [MiddlewareOrder.v](rocq/MiddlewareOrder.v) projects the
coordinate sequence to the upstream `ContribOrder.chain` and proves that
reordering the contribution bag preserves the ordered receipts when its
coordinates are distinct. Conflict detection is also invariant under permutation.

The joint replay tracks each pre-admitted frame through entry or discard.
A continuation starts a single tracked work receipt tied to the exact next
frame. The parent work cannot finish before the child acknowledges. Unentered
tail frames can close without a body, and each frame retains its exact pins
until acknowledgment. [OrderedBatchTrace.v](rocq/OrderedBatchTrace.v) establishes
that an accepted batch seals exactly the actual admission sequence.
The [paired HTTP and SQLite fixture](conformance/ordered-continuation-evidence.mjs)
checks old and new requests during two retirement interleavings, order ties,
short-circuiting, thrown callbacks and cancellation. It also checks that forged
order, continuation and disposal receipts are refused.
The [joint scenarios](conformance/direct-lifecycle.mjs) also replay a cancellation
between scheduling and successor entry, and a detached continuation whose child
owns a resource after its parent's body has ended.

[The runtime scenarios](conformance/dispatch-evidence.mjs) exercise projector reentry, dependency
retirement between export selection and key lookup, structured keys, equal priorities, duplicate
listeners, and old invocations during provider handover. The verifier refuses malformed variants
including missing listeners, a changed admission order, a stale export, a forged invocation
binding, a wrong canonical slot, and an interleaved retirement. The same gate also replays routing
from the invocation and resource scenarios.

Service and operation metadata, canonical position identities, host faults, and startup driver
completions are inputs to the checker. The trace records positions from the runtime's registry
encoder, which executes once per operation. Separate obligations cover projector behavior, the
JavaScript key encoder, arbitrary business results and the general simulation to upstream
`Scoped.krun`.

A `provider-call` carries the caller and its live provider-work ticket, the captured service and
generation, the fresh child invocation, and its pins. The joint checker derives the child's
view and resource rights from the provider episode and admits the child with the existing
invocation model. It consumes the origin ticket once and checks that child acknowledgment
precedes parent work completion. The HTTP and SQLite trace covers distinct private logger
bindings, provider-owned emission, restart and cancellation. Forged provider, pin and work
receipts are refused. Recursion path detection and execution of provider bodies are TypeScript
runtime checks.
[Provider scope trace](conformance/provider-scope-evidence.mjs) · [Joint proof](rocq/JointLifecycle.v)

A `local-scope` atomically starts a fresh parent work ticket and copies the parent's captured
invocation snapshot to a fresh child. The union of held generations stays the same. The child
has a fresh work and resource ledger, and its acknowledgment precedes parent work completion.
The joint checker of new capability work checks the child's linked ancestors for revocation.
Previously started work can still drain and compensate late resources. The standalone invocation
trace observes local children as held parent work. Use `traceLifecycle` to replay their individual
tickets and acknowledgments.

If a parent pin already has the physical hold described by `represented_hold`, the local fork
reuses that witness in the same upstream Intersect state. For a well-formed state and an unloading
provider that owns the pinned undo entry, both actual `LUndo` and `LRetireChild` remain disabled.
The bridge assumes the physical representation of the parent hold.
[Intersect transport](rocq/LocalScopeIntersect.v)

The HTTP/SQLite export exercises a detached child fork under a held closing generation,
parent return and throw, a failed release, and late physical file acquisition after cancellation.
The extracted checker refuses early work completion and invalid or revoked forks.
[Structured scope trace](conformance/local-scope-evidence.mjs) · [Joint proof](rocq/JointLifecycle.v)

The [invocation resource trace proof](rocq/InvocationResourceTrace.v) projects
an accepted joint run to the already admitted physical invocation while other
calls and lifecycle steps interleave. A named reservation must be authorized
by the captured declaration of the selected owner. The reservation, acquisition,
claim and outcome all refer to the same invocation and ticket. Its outer
acknowledgment needs one claim and one terminal release outcome for that slot.
An equal ticket number in another invocation supplies neither event. The
terminal outcome records release or leak according to the driver. The runtime
closure and the operating system supply the facts relating those receipts to an
actual file and a successful close. [Agent Harness file receipts](../benchmarks/corpora/application-lifetime)

The [native file work cohort](../benchmarks/corpora/native-file-work) exercises
a different boundary. A selected callback can acknowledge without joining a
native task that has no managed reservation. Its oracle holds a real file
open across the selected acknowledgment and owner retirement, then reads and
closes the same handle. Returning the exact native completion and using an
authentic managed driver both delay acknowledgment through their held
cleanup. A separate case joins the allocation and detaches close. Those
physical observations supplement the tracked-work theorem. The source
analysis reports which completion was joined and where a host transfer
remains unresolved.

The [file release cohort](../benchmarks/corpora/native-file-release) holds
the source acquisition, selected call and physical file identity fixed.
It observes an awaited close, a detached close, a close of another
handle and a throw that bypasses close. The managed control joins the
acquire, claim and release for one ticket before acknowledgment.
`Released` establishes that the driver reported successful completion.
The driver must return or await the canonical close to link that outcome
to physical fulfillment. `Leaked` records a reported cleanup failure.
It does not determine the operating system state.

A driver also owns any file opened before it returns the lease. The
[Agent Harness pre-handoff regression](../tests/integration/agent-file-prehandoff.test.mjs)
raises the opening audit error after a real allocation, verifies the
resource refusal and acknowledgment, and checks the actual descriptor
is gone. That compensation occurs before the runtime has a release
callback for the lease.

`accepted_resource_handoff_partitions_exact_ticket_receipts` gives the
exact selected ticket history after an accepted reservation through
physical acknowledgment. Refusal has only `AcquisitionRefused`. Transfer
has `AcquisitionSucceeded`, one claim and the exact cleanup outcome.
Actions of another invocation with the same ticket number are excluded.
The theorem uses the existing accepted joint trace.
After an accepted transfer, `accepted_transfer_never_accepts_refusal`
rules out a refusal for the same slot through any accepted suffix.
`accepted_transfer_enables_exact_cleanup_claim` proves that the
immediate claim is accepted exactly when the local reason guard holds.
An in-flight claim prevents scope close, and physical acknowledgment
requires exactly one finish receipt with the matching terminal outcome.
`accepted_cleanup_outcome_is_final` preserves the exact Released or Leaked
outcome over every accepted suffix. It rules out duplicate and contradictory
finishes for the same physical call and ticket, including after acknowledgment.
The model can also accept a projection-labelled claim for a revoked
scope. The observed source handler establishes why a particular claim
used the signal or projection reason.
[Exact resource handoff theorems](rocq/InvocationResourceTrace.v)

The [Agent file handoff conformance check](conformance/agent-file-lifetime.mjs)
matches the analyzer's source ranges to the loaded application and domain
bytes. It observes the actual native handle for a refused acquisition, a
held old lease, a fresh replacement and cancellation after the driver
returns its lease. In the cancel case the request is still pending when
the native descriptor closes, and the callback produces no business read
or SQLite history entry. Cancel precedes the acquisition receipt and the
runtime claims cleanup of the same ticket with reason `signal`. In the
refusal case the same physical handle closes before the refusal receipt. After a successful handoff the
observed close precedes the release receipt and the selected call's
acknowledgment. The observer compares native handle objects by identity
and checks their physical descriptors. It also compares the lease
received by the runtime with the release argument and the close method's
receiver. The old lease stays open across the fresh request and physical
cleanup of the fresh lease. The checker refuses handle and receiver
substitutions, a changed ticket and an early release receipt. The
extracted joint interpreter checks the corresponding runtime sequence
and lifecycle mutations. A separate test observes a rejected audit after
successful native close, with one exact `Leaked` outcome and no open
descriptor. These observations exercise the theorem's application
premises for the selected executions. They leave unrestricted
TypeScript-to-lifecycle refinement open.

The [managed process source check](conformance/managed-process-source.mjs)
runs the packaged driver against the same [TypeScript example](../examples/managed-process/app.ts)
that the CLI checks. The integration test matches the analyzer's acquisition
and factory locations to the loaded source. The observer identifies the exact
driver object, the private lease it hands to the runtime, and the native
child and its three pipes. A normal run and a cancelled run reuse the same
numeric call and ticket coordinates in different runtime instances. Each run
must observe its own child exit and pipe closure before the release receipt
and acknowledgment. The extracted checker rejects early closure, early
acknowledgment and a mismatched ticket. The observation check also rejects
evidence copied from the other run. These checks establish the host facts
for the recorded executions under the Node child-process contract.

The source-aware replay uses the same owned-child fact as the async ownership diagnostic.
The authority path starts at the invocation parameter of the authenticated registration.
Local aliases, fresh record fields, destructuring and known helper parameters can carry
the authority. A source candidate also requires a closed prefix leading to one terminal fork.
The path query can enumerate closed alternatives over supported guards. Each alternative
retains its own helper call sites. Opaque guard expressions and opaque work before a fork
leave the candidate unknown. A returned native Promise can have source-joined evidence
without a child fork.

The HTTP fixture carries the `withScope` method through a local record before opening
a child. It verifies which emitted module ran and joins the candidate to the runtime's
registered owner, service lane and selected call. The same valid source word with a fresh
child and ticket is accepted while the parent facade is open and rejected after the facade
closes, before physical acknowledgment. The Agent Harness
compiles its actual application and domain modules and checks the resolved runtime import.
Two tenants run real tools and read their own SQLite session history. Each tenant registers
both `Driver.run` and `Driver.history`. The host joins the source registration ordinal to
the registry contributions made during the actual activation and checks the selected token.
During overlapping turns the checker refuses a valid origin from another tenant and the
history token from the same owner.

The extracted `source-fork` transition checks the claimed owner, registry generation and
registration token against the actual parent call in the joint state. It checks the source
word and runs the ordinary joint fork transition. An accepted fork preserves the parent
snapshot in the child and ties it to an unfinished parent work ticket. Every accepted
joint suffix before the child's physical acknowledgment preserves that exact link and
refuses finishing the ticket. Local child closure alone leaves the link intact. A failed
check leaves the replay state unchanged. These fixtures check source parsing, module loading and the
association of the source word with the registration. The Rocq result applies to the
supplied word and observed execution. Other callback shapes, child bodies and host
settlement still require evidence.
[Source authority](rocq/SourceScopeAuthority.v) · [Joint transition](rocq/SourceScopeRefinement.v) · [HTTP evidence](conformance/async-source-evidence.mjs) · [Agent evidence](conformance/agent-async-source-evidence.mjs)

The branching HTTP and SQLite fixture makes two overlapping requests through one
registration. Both reach the same authored fork expression through different calls to
its helper. A fresh Node process checks the loaded script bytes and observes each
physical fork tuple and synchronous source stack at the runtime recorder. The host
maps stack positions to authored call ranges and joins each path with its selected
invocation. Requests drain before the SQLite generation releases.

The extracted `source-mark-fork` checks the independently supplied path and parent
identity against that invocation's candidate. It refuses substituting the other helper
path even when both invocations share the owner, registry and registration token.
[SourceForkMarks.v](rocq/SourceForkMarks.v) proves erasure to the ordinary source fork
and preserves its parent-work guarantee. Anchoring the mark to loaded source and a
real selection remains a host premise.
[Branching HTTP evidence](conformance/async-path-http-evidence.mjs)

The provider source profile starts at the first scope parameter of an authenticated
`ctx.implement` member. The HTTP request calls that member through its captured Notes
binding. The member's `withScope` child uses a SQLite dependency that the HTTP
handler itself does not hold. During retirement, a replacement handles a fresh
request while the old request still uses its original SQLite connection.

The host checks the loaded code, the authored member and caller locations, and
the provider and child receipts. `source-mark-provider-fork` additionally checks that
the provider still owns the exact lane and generation selected by the outer call's
consumed work ticket. A local descendant with matching synthetic owner and token
cannot satisfy that check. The Rocq result preserves the exact provider link and
keeps parent work from finishing until the child acknowledges. A separate
chronological replay checks the cleanup order and refuses early SQLite cleanup.
[Provider source proof](rocq/ProviderForkMarks.v) · [HTTP provider evidence](conformance/provider-source-http-evidence.mjs)

[DirectScopedBegin.v](rocq/DirectScopedBegin.v) advances a reference state with the pinned
`Scoped.kstep` while replaying required dependencies, publication, failure, and retirement. The
manifest records each declaration's order of provisions and spawns and its terminal outcome. Each root slot
has its own upstream insertion alias. Spawn slots extend the ancestor path, while instance
identity stays separate from activation generation. Each provision PID comes from the
upstream binding created by `LStep`. Several services provided by one runtime generation can
therefore have distinct PIDs.

For each `LBegin`, the checker compares direct export candidates, translated to their
provider scopes, with the reference candidates. It checks inherited global selection, private
keys and exact visible PIDs before executing the upstream step.
`accepted_begin_commits_exact_scoped_view` proves that the upstream step commits that same
required view. `checked_prefix_reaches_upstream_scoped` proves required-projection reachability from the pinned calculus's
initial state for every accepted prefix under the fixed manifest. This yields the upstream
well-formedness and scoped invariants in `accepted_scoped_prefix_is_well_formed_and_hygienic`. The
[shared scenario](conformance/scoped-begin-evidence.mjs) checks duplicate mounts, nearest and
grandparent private bindings, and two inherited public services supplied by one generation,
including their complete handover to a fallback and then a replacement.

Optional capture combines scoped provider selection with `Optional.xstep` on a projection that
preserves physical visibility. A unique winner supplies its scope and PID. A missing winner,
including a highest-priority tie, uses an empty-scope key proved invisible. A child inherits its
parent's committed optional selection. The checker stores the exact full capture returned by
`Optional.xstep LBegin` and keeps it through draining. When ordinary Scoped close is disabled,
it checks the changed optional capture with an actual Optional leave or divert before performing a
Scoped restart of the required projection. The HTTP and nested-child fixtures check presence,
replacement, ties, private ancestry, and invocation pins. [Optional transition proofs](rocq/ScopedOptionalLabels.v) · [Optional replay fixtures](conformance/scoped-optional-evidence.mjs)
The reentrant child fixture retires the parent's captured provider before
the child begins. It checks that the original child stays unbegun. The
checker refuses both the former empty capture and a forged direct fallback.
With a fallback, the replacement child starts under a rebuilt parent and
receives that parent's exact capture. Another fixture exercises committed
absence, replacement by a higher priority, a tie, and recovery after the tie.
[Inherited view regressions](conformance/scoped-begin-evidence.mjs)

A direct `Close` is atomic at host observation boundaries. The bridge unfolds it into
reference disposal and close steps in the order derived from the direct state. It gives an
upstream `ODispose` to each newly unwanted descendant, including an allocated child that has
yet to begin. The accepted batch preserves the physical binding table while hiding the
matched owners. At `Finish`, actual `LUndo` steps must match the generation's recorded
binding PIDs and may undo a spawn only after the child fiber has been removed. The underlying
reference step also checks that the provision is unheld and preserves all other scoped keys.
`LUnloaded` and `LRemove` end each
retirement. A restart retains its fiber and allocates fresh PIDs. Reusing a root slot after
removal allocates a new fiber.

The [retirement scenarios](conformance/scoped-retirement-evidence.mjs) check hidden yet retained
bindings, drain order, and exact withdrawal. The [cut and fallback scenarios](conformance/scoped-cut-evidence.mjs)
check that a new root resolves the fallback before an accepted call releases its hold on the
old parent, and that an unbegun child is removed. Both the scoped projection and the joint
checker replay these traces. The scoped projection checks structural state and managed binding
identities. The joint checker also checks invocation tickets, startup tickets, and owned effects.

For a current failed activation, the scoped projection executes an actual `LStep` at `PFail`
and observes the failure's captured bindings. The `ViewFail` unload step saves the exact physical
PID view after the journal is unwound. Before an automatic retry, the checker runs `VClear`
against the view the next root activation would select, then executes the compatible `Scoped`
reset and checked begin. The compatibility proof shows that clearing the failure preserves
provider selection, including when the old provider is still serving at lower priority. An
explicit restart authorizes `OReset` even with an unchanged view. If cleanup is already running,
the direct restart waits and the reference performs `OReset` after `LUnloaded`.
[Failure transition compatibility](rocq/ScopedFailureLabels.v)

The failure scenarios cover restart in the same root slot, priority replacement while the older
provider remains active, and explicit retry without a provider change. They check that failed
drafts stay absent and each listener is released exactly once. A failed root prevents endpoint
certification. Removing it lets the surviving provider agree with a fresh assembly.
[Failure and recovery scenarios](conformance/scoped-failure-evidence.mjs)

An asynchronous startup can become obsolete while a driver is pending. The scoped checker
diverts the obsolete generation and keeps its failure view empty after the driver later rejects.
A rejection in the replacement generation saves its current PID view. The joint replay also
checks release of a prepared listener and retains the startup hold until cleanup can run.
[Superseded startup scenario](conformance/scoped-failure-evidence.mjs)

For optional dependencies, the required `Scoped` projection and the complete failure capture
are checked together. A current `PFail` executes `Optional.LStep` with the selected optional
keys and exact PIDs. After journal unwind, `Optional.LUnloaded` and `ViewFail.VCore` save
the complete capture. Automatic retry refreshes the optional selection before `ViewFail.VClear`.
If the required projection still permits the old program but its optional capture has changed,
an obsolete `PFail` takes `Optional.LDivert` with no error before the projected restart.
[Optional failure proofs](rocq/ScopedOptionalFailureLabels.v)

The checked full-view retry projects the current physical capture into Optional and uses
the upstream `OptionalViewFail.clear_failure`. It performs Optional's native reset,
retains the saved view, and any immediately following accepted Optional Begin commits
a capture different from that saved view. The local Scoped transport still derives the
physical view and executes its own native reset.

The HTTP and listener scenarios check absence, chosen providers, ties, priority replacement
while the old provider still serves, and late rejection from a superseded startup. A losing
candidate's publication or departure keeps the full saved view and starts no new attempt.
Computed Rocq examples also check a new PID at the same physical key and reject an unchanged
capture or forged PID. These are local witnesses over the required shadow and the retained
physical capture. A single composed upstream execution for all optional and failure steps
remains a separate refinement obligation.
[Live traces](conformance/scoped-optional-failure-evidence.mjs) · [Computed examples](rocq/ScopedOptionalFailureExamples.v)

The reachability theorem uses unrestricted `Scoped.krun`, whose `ODispose` accepts a child fiber.
Upstream `ScopedDynamic.KDRun` derives disposal inputs from its root ledger. The endpoint
comparison instead applies upstream `ScopedSpawn.final_agreeX` directly to normalized states.
The proof derives `PInv` along the projected non-reaction steps and uses stable root slots to
compare certified endpoints. [Endpoint agreement](rocq/DirectScopedAgreement.v)

The verifier derives the finite body bound and checks total provisioning, the upstream rank on
every provision/dependency and spawn edge, and inheritance of child globals. At each endpoint it
checks upstream quiescence, absence of failures, the spawn stack invariant, matched export
candidates, and drained direct calls. Each compared root must agree on both its stable slot and
its component identity. [Manifest premises](rocq/DirectScopedPremises.v) · [Endpoint checks](rocq/DirectScopedEndpoint.v)

The fallback fixture compares the recovered nonempty endpoint with a fresh assembly that
installs the four surviving roots in a different order. It aligns trace-local component ordinals
by their declared mount and child roles before comparing the manifest. The certificate also proves agreement of
the direct export winner and tie observations for checked names. The gate probes a comparison
before draining, one with a changed surviving root slot and the same public responses, an
incorrect rank witness, and a declaration whose body omits a provision.
[Fallback and static assembly](conformance/scoped-cut-evidence.mjs)

The projection uses one stable observed provision/spawn body and terminal outcome per declaration.
An interrupted attempt must follow a prefix of that body. Optional begin and retirement have
local transition witnesses. The whole-manifest endpoint certificate requires required-only declarations.
Full Optional trace refinement, required child bindings inherited from a parent's optional
declaration, failure composition for optional consumers, and branches with different terminal
outcomes remain separate obligations. Joint replay and end-to-end
assertions provide evidence for managed callbacks and resource cleanup. The
direct and reaction Begin guards check that a parent's ordinary inherited
public capture is still active and uniquely selected. Genuine optional
absence remains available. Private ancestry and a reaction's exact captured
subject follow their own resolution rules. A descendant can use the
reaction subject exception when each intervening ancestor retains the
same capture and the descendant has the exact subject grant.
[Begin refusal theorem](rocq/DirectLifecycle.v) · [Reaction subject check](rocq/ReactionReplay.v)

[JointLifecycle.v](rocq/JointLifecycle.v) checks the base transitions and invocation effects in
one event stream. It derives the invocation snapshot from the admitted handler's owner, provider
view, pin set and declared resources. The scheduler state supplies the disposal guard. The
checker also links each nested route to the parent work ticket for its captured service. A parent
ticket remains live until routing has ended and every admitted child has acknowledged release
to the scheduler. `joint_replay_from_initial_preserves_lifetime` proves the invocation
pin invariant from the initial state, including replay with refused commands.

The local `scope-closed` action requires the body, work and invocation leases to finish.
The later scheduler `ack` releases generation holds. The gate accepts the genuine microtask
prefix in which the scope has closed and the owner has started retiring, and refuses cleanup in
that gap. The full-trace check requires all routes and scheduler call holds to end and all
tracked startup attempts to be published or disposed. The
[HTTP and SQLite blue-green replay](conformance/report-blue-green.mjs)
consumes the trace from the same fixture that asserts old and new HTTP responses and the two
physical connection closes. Driver outcomes enter the model as observations.

[StartupLifetime.v](rocq/StartupLifetime.v) checks the direct runtime's asynchronous activation
traces. The startup ledger shares invocation resource phases and distinguishes a reserved
ticket from a driver in flight and an acquired lease from a prepared result. Drivers start in
reservation order. Publication requires every ticket prepared, and a closed attempt cannot
publish. An in-flight driver blocks disposal. A late successful lease owns one LIFO cleanup
claim and must record release or leak before disposal. A tracked dependent blocks cleanup and
disposal of its captured startup generation. The Rocq checker proves acceptance and refusal
against these rules. `represented_cleanup_records_upstream_outcome` projects the host outcome
to `Resource.rstep` when the corresponding acquire is the exact enabled managed undo.

The joint checker derives startup dependencies from the scheduler's captured view and
immediate parent. It checks a single FIFO queue for scoped tasks, standalone drivers and
provider drivers. A queued job has no physical lease. An actual acquisition appends a
fresh ticket and its exact scheduler undo token. Scoped acquisitions and staged provisions
draw on the component's budget. Staged provisions stay invisible until the queue and
all declared provisions are complete and the captured view is still current.

A stale generation can still receive an in-flight acquisition result. The checker waits
for that driver to settle, requires reverse-order cleanup, and matches each outcome to its
claimed undo token. `acquired_startup_ticket_has_exact_token_outcome` links the original
ticket to the released or leaked outcome at disposal.
`startup_reservations_normalize` maps a finite run with sequential on-demand reservations
to an upfront-reservation run of the same ledger, preserving ticket indices, operational
order and the final state. [Joint replay proof](rocq/JointLifecycle.v) · [Reservation proof](rocq/StartupScopeReservation.v)

The [startup scenarios](conformance/startup.mjs) replay staged publication, retirement with an
in-flight acquire, a late leak, stale refusal, projection failure and retry. The
[startup intersection scenario](conformance/startup-intersection.mjs) holds a real file lease
across a parent and child close, and releases the parent after the late child lease closes.
It also checks that a synchronous failure before a queued driver's start creates no lease.
`takeStartupTrace()` emits the standalone driver projection for dependency-closed legacy
attempts. `takeLifecycleTrace()` includes all startup jobs.

The [structured startup scenarios](conformance/structured-startup-evidence.mjs) compose SQLite,
a file index and a real listener during blue-green HTTP replacement. They check that both
routes switch together after readiness, an admitted Blue request keeps its resources, and a
superseded Green attempt closes its late file before the SQLite connection. A mixed queue
also checks that a trailing legacy driver can still use its scoped prerequisite during
release. Replay supplies driver outcomes and callback settlement as observations. General
TypeScript execution, arbitrary driver behavior and the full upstream simulation remain
separate proof obligations.

[InvocationLifetime.v](rocq/InvocationLifetime.v) models invocation lifetimes in the direct
scheduler. Admission checks and pins the handler owner, dispatch registry, captured provider
generations and their ancestors together. `reachable_pins_present` shows that every held
generation remains accepting or closing across finite executions from the initial state.
Disposal requires the base teardown guard and the absence of invocation holders. Closing
rejects future admissions that require that generation. Cancellation revokes new scoped work
and retains existing pins and pending work. Acknowledgment requires the body to finish, all
tracked operations to settle and resource cleanup to complete.

Acquisition reserves a resource ticket before the host returns. If an acquisition succeeds
after cancellation, the invocation can claim its compensator. Each ticket permits one cleanup
claim, and successful acquisitions have a released or leaked outcome before acknowledgment.
`represented_pin_blocks_intersect_unload` uses upstream `Ext.Intersect.unload_blocked_i`
when the pinned provision appears in a distinct installed fiber's retained view under the
upstream owner premises. The overlay takes dispatch resolution and the base teardown guard
as inputs. TypeScript callback scheduling, host driver behavior and progress require separate
refinement evidence.

[InvocationReplay.v](rocq/InvocationReplay.v) proves the executable checker's per-command
soundness and completeness for that overlay, including unchanged state on refusal. Its
trace theorem preserves active pins from the initial state. Holder absence, captured provider
membership, operation completion, resource transitions and acknowledgment are checked by
Rocq. The standalone invocation trace supplies the selected dispatch snapshot and the base teardown guard.
With these observations justified at each accepted predecessor, `initial_replay_against_supplied_premises`
derives one `Invocation.execution` under the shared resolver and guard after dropping refused commands.

The [invocation conformance scenario](conformance/invocation.mjs) enables `traceInvocations`
on the public runtime and replays its observed numeric ownership events. It runs nested dispatch,
a blocked provider operation, cancellation, late acquisition and compensation, acquisition
failure and cleanup failure. It also attempts early acknowledgment, wrong-provider calls,
unauthorized resource reservation, repeat cleanup, admission after close, and premature
disposal. Refused commands leave the original execution available for the rest of the replay.

[EventSubscriptions.v](rocq/EventSubscriptions.v) specializes upstream `EventBus` per topic.
Distinct subscription tokens have independent inverses. Removing one token preserves other active
recipients, including subscriptions with the same callback. Successful subscription orders give
the same active listener multiset up to permutation. Upstream `on_not_commute` and
`on_emit_not_indep` distinguish ordered delivery and live emission from this bag observation.

The multicast case in the [invocation scenario](conformance/invocation.mjs) observes both listener
admissions before the first body begins. That body retires its peer, whose captured invocation
continues through asynchronous cleanup. A later emission selects the surviving listener, and
withdrawing the retired owner's subscription preserves a shared callback registered by its peer.
The extracted checker validates each listener's ownership actions, including refusal of disposal
before acknowledgment. Batch selection, body execution and callback outcomes are exercised by the
TypeScript scenario.

[StructuralKeys.v](rocq/StructuralKeys.v) proves that typed atom and array tokens decode a
full structural key uniquely. Registry lookup matches exactly the corresponding abstract key.
Selected callback members use a tuple of their opaque namespace and projected key. A multicast
registration uses the namespace atom as its whole key. The two shapes are disjoint. Legacy
keys use a reserved boxed namespace, disjoint from each distinct selected namespace. Members
that intentionally share a selected namespace and project the same key share one callback slot.

Distinct registration tokens are revert-independent even within that slot. Exact withdrawal
preserves every other token and commutes with another withdrawal. The outcome of a live lookup
can depend on when a same-key registration occurs. The callback state product agrees up to
permutation exactly when all member projections agree. Inserting or withdrawing at
one member preserves the other projections. Business methods can share the provider generation
and lifetime guards. The product proof covers the managed callback entries and their observations.

The encoding theorem starts with normalized typed atoms. JavaScript's primitive framing,
finite number representation, negative-zero normalization, and issued reference identity
supply those atoms. Runtime key validation and the protocol's capability routing enforce the
implementation side of that representation.

The mixed protocol case in [the invocation scenario](conformance/invocation.mjs) selects a
callback using a structurally equal tuple, delivers a nested multicast, and calls a business
operation through the same captured provider generation after it closes. The replay checks
per-invocation pins and refuses disposal before acknowledgment. The TypeScript scenario checks
member routing and the business operation's observed value.

[ContributionMembers.v](rocq/ContributionMembers.v) uses the structural member paths and
upstream `Contrib` for managed data. Registration returns the exact token inverse. Erasing a
live token before or after withdrawal agrees up to permutation. The priority and counted
multiset observations respect permutation, and an equal-rank pair coalesces exactly when its
canonical values agree. Member-local changes preserve the other projections.

The [data-member replay](conformance/data-members.mjs) compares public observations with the
extracted structural decoder, token insertion and inverse, provider selector, and member
observations. Both contributor orders cover equal and unequal top values, counted duplicates,
exact withdrawal, and a closing contributor hidden before its pinned invocation drains.
It also checks an unrelated callback and key, scoped reads, and absent, tied and replaced
providers. The fixture supplies provider publication and owner visibility at each stage.

[ManagedProtocol.v](rocq/ManagedProtocol.v) proves that an accepted direct `Select` after a
checked prefix observes the pinned upstream contribution selector or `EventBus.Emit`, according
to the route's mode. The proof derives unique operation tokens from the accepted prefix. It
also proves that insertion and exact withdrawal at one structural position preserve selection,
ordered multicast, priority and counted multiset observations at every other position. Two
callback names that share a namespace and project the same key observe one position. Distinct
top-priority tokens still tie when their handlers are equal.

The product proof covers one provider generation with a fixed eligibility predicate. The
data-member replay interleaves all four managed observers and a scoped business method in the same
actual generation, including partial withdrawal and provider replacement. JavaScript handler
behavior and the general refinement from runtime state to the Rocq checker have separate premises.

The [scoped-key scenarios](conformance/scoped-reference.mjs) give the same declarations to
`defineScopedPlan` and the extracted upstream `Scoped.kstep`. They compare accepted and refused
actions, allocator state, enabled rules, fiber scopes, committed views, inverse stacks, scoped
bindings, export conflicts and winners, and public observations through `createScopedRuntime`.
The schedules cover private instance isolation, guarded child teardown, stale loading diversion,
active rebinding after the winner leaves, and concurrent providing reactions at one handler site.
The inheritance replay covers child start refusal after a higher-priority export appears,
parent teardown, fresh spawn under the new winner, and reaction children with inherited choices.
Scoped installation may specify an orchestrator instance ID (`install(component, instance)`).
It names the root scope independently of the returned runtime fiber identifier. Each Coq
insertion label points to a fixed declaration row containing a base and an instance ID.
Multiple rows can reuse the same base definition. `taken` blocks every duplicate ID while
its root remains present, including after disposal and before removal.

`kstep_core` and `kwf_reachable` establish core correspondence and reachable well-formedness.
The pinned `ScopedSafety.si_reachable` preserves unique scopes, and `insert_enabled`, `spawn_ok`,
`react_enabled` and `provide_self` cover fresh insertion, a pending spawn, eligible reactions
and ownership of a binding at the fiber's own scope. Each reaction scope records the handler
index and the freshly allocated child identifier. `kstep_conservative` specializes states with
no global dependencies and empty selections to the renamed core table using functional
extensionality. Its insertion case also assumes an unused instance ID.

`ScopedTerm.ktermination_reachable` proves termination of lifecycle-only runs from reachable
states under a common program bound and a bounded rank increasing along the upstream
`KAbove` edges. Under the rank and `kSub` premises, `ScopedProgress.kquiet_settled_reachable`
makes a quiet reachable state settled. For a present, non-disposed fiber with no begin target,
`bt_none_reason` identifies an absent export candidate, a top-priority tie, or an invisible
dependency key. The upstream rank relation includes all same-name private and exported
providers paired with local and global dependencies, plus spawn and handler edges.

[ScopedAdmission.v](rocq/ScopedAdmission.v) discharges the upstream program bound, provision
completeness, and whole-name rank conditions on a checked finite replay table. It also reflects
`kSub`, which requires each startup or reaction child's global dependencies to be declared globally
by its parent. The child inherits the corresponding committed provider choices. These
certificates instantiate termination and settledness for the scoped managed reference. With no startup spawn, the
upstream control confluence theorem compares two lifecycle-only runs from a shared invariant
state at quiet, failure-free endpoints. It preserves fiber identities, scopes, active
statuses, binding owners, candidates and selected exports. The replay corollary derives
selection and tie invariance from an accepted installation prefix, two lifecycle-only
label lists, empty reported enabled sets and error-free observations. The gate exercises
an early selection with rebinding and a late selection from the same common start. It also
checks the reported liveness ranks and lifecycle of the source-compiled production scoped
deployment.

`ScopedSpawn.kspawn_confluence` extends the upstream theorem to spawning and equivalent
service states. It assumes a common program bound, a bounded `KAbove` ranking, complete
provisions, and `kSub`. Its service hypotheses require well-behaved operations, uniform inverses,
token irrelevance, and conditional revert independence and commutativity for operation pairs
that can meet. Two lifecycle-only runs must start from a common state satisfying `PInv`,
`SLInv`, and `SI` and end quiet and failure-free. After normalizing stale selections on
inactive roots, the endpoints agree up to canonical fiber identity, including binding owners,
service-state equivalence, export selection and ties.
[ScopedSpawnConfluence.v](rocq/ScopedSpawnConfluence.v) discharges the service algebra for
recorded contributions and transfers `kSub` from the concrete certificate to the erased table.
It proves that an accepted root-only installation prefix establishes the start invariants.
Its replay corollary uses empty enabled lists and error-free observations to discharge the
endpoint premises. Slot resolution then agrees at corresponding bindings.

[ScopedTokenErasure.v](rocq/ScopedTokenErasure.v) lifts the one-step relation to scoped
selection, including fresh child inheritance, root re-selection, stale diversion and leave,
and reaction stamping. [ScopedTokenErasureTrace.v](rocq/ScopedTokenErasureTrace.v) obtains
the live-token invariant for every reachable state of a certified finite table. Its trace theorem
pairs acceptance and relates final states for every scoped label list, including repeated
reactions and the scoped provider inheritance rules. It uses the upstream program view
augmented with existing children so that re-stamping a reaction cannot invalidate the
provenance of an earlier child.

[ScopedReplay.v](rocq/ScopedReplay.v) drives both extracted instances with each scoped
trace. The gate compares admission, enabled labels, control state, allocations, views, inverse
stacks, scope metadata, binding bags and export selection at every reported state. Erasing
allocation tags keeps the multiplicity of equal contributions. The compiled TypeScript fixture
covers inherited startup and reaction choices, and withdrawing one of two equal writes. Separate
[HTTP integration](../tests/integration/certified-authoring.test.mjs) checks both the exact
withdrawal and agreement across two schedules with different startup child IDs.
[ScopedDynamicConfluence.v](rocq/ScopedDynamicConfluence.v) instantiates upstream
`ScopedDynamic.kdynamic_agree` and static assembly for the erased contribution service.
The checked bounds, rankings, provisions and `kSub` supply the declaration premises. Two
runs built from lifecycle transitions and root insertion, disposal, reset or restart inputs
must end quiet and failure-free with the same surviving component-instance rows in the same
order. Their normalized endpoints agree up to canonical fiber identity, with the same
binding owners, service-state equivalence, export selections and ties. The concrete bridge
preserves the same typed input sequence and root ledger under erasure and carries over the
quiet and failure-free premises. A differential scenario compares a temporary export and
rebind history against static assembly on the same fixed instance table. General arbitrary TypeScript traces, interleaved reactions, and combination
with failure profiles remain outside these theorem claims. The paired Rocq trace theorem
supplies a reference bridge for the
[direct execution architecture](../docs/architecture/lifecycle-effects.md).

The [direct-effects comparison](conformance/direct-effects.mjs) evaluates real registered
callbacks and compares settled scope and route observations with the extracted model.
It covers two configured instances, an equal-priority conflict, exact withdrawal and provider
retirement. The reference fixture uses callbacks with distinct fixed return values, which gives
this comparison a concrete observation without assuming equivalence of arbitrary closures.

[`ScopedSelection.v`](rocq/ScopedSelection.v) proves that the one-pass maximum and top-candidate
update matches upstream selection and tie detection for every finite sequence of candidates
with natural-number priorities. It also proves that permuting the same candidate multiset
preserves the unique winner, tie status, and maximum priority, and preserves the top candidates
up to permutation. This proof treats the candidate sequence as input. The differential gate
compares TypeScript lifecycle steps, candidate maintenance, and selection on its covered schedules.

The native builder installs `verification/extraction/lib/cordis-rocq` or
`verification/extraction/lib/cordis-rocq.exe`, depending on the build platform. Use
`--output <path>` to place the executable elsewhere. It reports the locked revision and the
protocol version before loading a plan. Protocol 2 adds the prepared-read and resource replay modes. A process handles one immutable plan after initialization.

The gate establishes executable conformance over its covered traces for the JavaScript runtime.
Runtime guarantees for the extracted machine inherit the conditions of their corresponding
Rocq theorems. Separately formalized extensions require a joint proof before the same guarantees
can be claimed for an arbitrary combination. The extracted implementation scans historical
allocations, so processes with sustained fiber churn need capacity measurements.

## Follow the original upstream

The submodule points to [alpha-beta-eta/cordis-rocq](https://github.com/alpha-beta-eta/cordis-rocq),
the original repository behind [Wybxc/cordis-rocq](https://github.com/Wybxc/cordis-rocq).
Track both default branches when reviewing new semantics. Compare them with the commit in
`rocq.lock.json` to identify upstream changes, fork-specific work, and gaps in the implementation.

For a candidate update, record the upstream SHA and its merge base with the current pin.
Review any changed theorem statements, premises and executable rules. Compile the candidate
proofs, carry the applicable changes through model admission, runtime, static checks and
conformance fixtures, and update the guarantee matrix with the evidence for each change.
Advance the gitlink and lock together after the engineering, package and Rocq gates pass.

Upstream revision 0b1a097 adds an inventory of external resource patterns in
audited plugins. Its proof sources and reference executors are identical to
the preceding pin. The inventory distinguishes resources with an isolated
inverse from overwrites that can erase another owner's contribution.
[Upstream resource inventory](https://github.com/alpha-beta-eta/cordis-rocq/blob/0b1a097899b6af679d668d61d857bce61a30dde4/docs/PRIMITIVES.md)

Upstream revision 107ac2d adds timeout and interval resources to the EDSL.
The replay covers disposal, restart, and a callback queued before release.
The Racket and OCaml examples exercise the reference runtime, and the same
generated example exercises the upstream adapter against published Cordis. The pinned
Rocq sources and the DSH payloads used by this repository are unchanged
from the inventory revision.
[Upstream timer resources](https://github.com/alpha-beta-eta/cordis-rocq/blob/107ac2d08993c701893ddc4299d240f0a2ce6542/docs/EDSL.md)

The first comparison found
[upstream `003066a`](https://github.com/alpha-beta-eta/cordis-rocq/commit/003066a393b666154855f7b101f4223e067fc6d3)
ten commits ahead of the former fork pin. The queue adapter now supplies the upstream
root-eligibility predicate and preserves the existing admission policy. The pinned proofs also
cover deterministic external reads and accounting for release failures under their respective
models.

The later scoped-key proof was introduced at
[upstream `6487e8b`](https://github.com/alpha-beta-eta/cordis-rocq/commit/6487e8bc1af9ede9106d022bf0d3f68b7efe471c).
[Upstream `18ca757`](https://github.com/alpha-beta-eta/cordis-rocq/commit/18ca7576fd5032e1f04b2a749ece1a9a72e9a5b8)
adds the scoped safety proof and allocates a distinct scope for each reaction firing.
[Upstream `dbec61e`](https://github.com/alpha-beta-eta/cordis-rocq/commit/dbec61ee35139c4fecaa0dc0c5d93223025beb3e)
adds scoped progress and termination.
[Upstream `7a970b9`](https://github.com/alpha-beta-eta/cordis-rocq/commit/7a970b9338ca7b2b317aa3f39a31113ecb2f79b5)
includes control confluence, proves scopes nonempty, and checks freshness by comparing the
complete stored and current selections.
[Upstream `a280c00`](https://github.com/alpha-beta-eta/cordis-rocq/commit/a280c000a5ae342b568ef6c5e2af26380c11077b)
adds scoped spawn and service-state confluence.
[Upstream `1933d81`](https://github.com/alpha-beta-eta/cordis-rocq/commit/1933d81f4ad258426b06157467001247428281c3)
updates the ecosystem case notes.
[Upstream `9d9cd2e`](https://github.com/alpha-beta-eta/cordis-rocq/commit/9d9cd2e9b6154b1290d3c67a85ce84224f22cd77)
lets children inherit their parent's selection and extends scoped confluence to that profile.
[Upstream `dac034d`](https://github.com/alpha-beta-eta/cordis-rocq/commit/dac034d4309c7d490e9d1128687cc07e2ac1f916)
consolidates the scoped history and adds explicit root instance identity, dynamic scoped
confluence, and static assembly. Runtime instance IDs and allocation IDs are tracked separately.

The `4c4726c` revision adds `ScopedCons.v`. Its backward simulation covers scoped runs with only
exported names, only global dependencies, inherited child dependencies, and disjoint declared
provisions at every prefix. Its forward simulation covers core runs that avoid duplicate
instance creation, conflicts on creation, and displaced loads. The reference build compiles
the module through the upstream keys manifest.
[Upstream `4c4726c`](https://github.com/alpha-beta-eta/cordis-rocq/commit/4c4726c4976ad8b6399b82e594d6a8b07803112d)

The `0345555` revision includes two fixes to the upstream Racket manager examples. It leaves the
Rocq sources and project manifests unchanged.
[Upstream `0345555`](https://github.com/alpha-beta-eta/cordis-rocq/commit/0345555b713eb83497662a9806edb60b56dc8864)

The `4c9c199` revision adds the upstream Optional and ViewFail composition. It compares the
committed capture for an explicit program failure and the prospective complete capture
for a retry. The proofs preserve Optional well-formedness under their stated premises.
[Upstream `4c9c199`](https://github.com/alpha-beta-eta/cordis-rocq/commit/4c9c199b8f2f33149b84a76a589d9f5dd43d2e82)

The `740a0a4` revision synchronizes the upstream EDSL notes with the extension proofs.
[Upstream `740a0a4`](https://github.com/alpha-beta-eta/cordis-rocq/commit/740a0a4c7ae669aaf938847545d784f4ef85e2a5)

The `138023d` revision adds upstream JavaScript EDSL runtime and differential test updates
covering restart, failures scoped to their view, and release failure reporting. The root Rocq
manifest and the `theories`, `keys`, and `errors` directories used by downstream verification
are byte-identical to the previous pin.
[Upstream `138023d`](https://github.com/alpha-beta-eta/cordis-rocq/commit/138023d251723f2c7655404b5c4cfb5a3a09d186)

The `e53592e` revision includes the upstream dsh EDSL service ports and demo,
real checker updates, and differential fixtures. The root manifest and the
`theories`, `keys`, and `errors` directories used by downstream verification
are byte-identical to `138023d`.
[Upstream `e53592e`](https://github.com/alpha-beta-eta/cordis-rocq/commit/e53592e1ab9986cf0d12c3fc01f18f5ca2283bf6)

The `8a88372` revision includes upstream's frozen contributions, tokenized contribution
refinement, conservative Core catalogs, and lexical Scoped rank. The verification build
compiles these modules through the upstream manifests.
[Upstream `8a88372`](https://github.com/alpha-beta-eta/cordis-rocq/commit/8a88372292083dd047953a3c746b0ac990178577)

The `4431e3f` revision adds stepwise comparison of the upstream JavaScript
EDSL runtime against the hygienic-key calculus. An inheriting child's captured
provider must still be the winning physical generation when it resolves the
service. The Rocq libraries and project manifests used by downstream extraction
match the preceding pin.
[Upstream `4431e3f`](https://github.com/alpha-beta-eta/cordis-rocq/commit/4431e3fc1fdb72ae79cdb95dadd9b55271f40713)

The `dcee91f` revision includes the contribution-key EDSL and adapter
changes in `4359721` and the explicit external-read operation in `dcee91f`.
The contribution lockstep matched 720,000 queries, and both frontends and
the native Cordis adapter passed the new external-read checks.
The Rocq libraries and project manifests used by downstream extraction match
the preceding pin.
[Contribution keys](https://github.com/alpha-beta-eta/cordis-rocq/commit/4359721752f2256f7b1a9037a7e3f57b77348115) ·
[External reads](https://github.com/alpha-beta-eta/cordis-rocq/commit/dcee91f888b10ef03eb9277c840ef9343d7ccfdd)

The `a669478` revision includes the external-read differential suite from
`482fd8f` and the upstream documentation of its longer run. The locally
re-extracted length-three suite matched 74,352 traces in four fixed worlds.
The core and intersection suites also matched. The Rocq library manifests and
the native adapter match the preceding pin.
[External-read lockstep suite](https://github.com/alpha-beta-eta/cordis-rocq/commit/482fd8f15c1032b5e98220c826896b722de2044d) ·
[Upstream longer run](https://github.com/alpha-beta-eta/cordis-rocq/commit/a66947812e93fb6ca9a5e55c2a1453975c5a8779)

The `c5a76ee` revision documents the direct semantics and its position
among the upstream layers. The Rocq theories, manifests, native adapter,
extracted differential checker and fixtures match the preceding revision.
[Upstream direct semantics](https://github.com/alpha-beta-eta/cordis-rocq/blob/c5a76eecd085b5fb4a6c02bd3265c2b10f638430/docs/DIRECT-SEMANTICS.md)

The `64d018b` revision adds the upstream layer-over-contributions
theory. Its core build and nine selected assumption checks pass with
Rocq 9.3. The layer results are stated for the upstream semantic
model and its coverage and endpoint premises. The native EDSL adapter
and differential fixtures match the preceding pin.
[Upstream Layer.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/64d018b46160fb24c49dbd81483a36f6b6d86a22/theories/Services/Layer.v)

The `0a81e7c` revision adds the upstream layer owner and host
adapter. The stock layer tests pass with Racket and OCaml artifacts and
with the native Cordis adapter. The Rocq library and project manifests
match `64d018b`.
[Upstream layer adapter](https://github.com/alpha-beta-eta/cordis-rocq/commit/0a81e7c04d6882e37fd1a4bd27b4bef2e9a91b04)

The `54f1af5` revision checks upstream layer-owner observations in lockstep
with `Layer.v`. The committed and locally re-extracted oracles both match
635,996 snapshots in the 20,000-scenario run with seed 1. The upstream
runtime and native Cordis layer tests pass. The Rocq theory and project
manifests, native adapter, and Whale recorder match the preceding pin.
[Upstream layer lockstep](https://github.com/alpha-beta-eta/cordis-rocq/commit/54f1af545a7e11f4c6af3bf0530eadb063595350)

The `d8936ca` revision models Whale's DNS order as a value layer on the
real host. It also changes the recorder to restore DNS order after importing
the published plugin. The held-widget fixture authenticates the updated
recorder with a fixed digest and uses the same published package. The timer
check stages the pinned upstream runtime directory so the reducer can load
its sibling layer module in a clean checkout.
[Upstream real-host DNS change](https://github.com/alpha-beta-eta/cordis-rocq/commit/d8936cab284c778c9a00eb94d2283f7d7bd99609)

The `032379a` revision adds the upstream Pet EDSL rewrite. The Rocq
libraries and project manifests, shared EDSL reducer, and Whale recorder
match the preceding pin. All 18 portable generated outputs match the
checked-in artifacts, and the native Cordis layer and Whale smoke tests
pass. With published DSH dependencies, Pet produced one extra live
Timeout on the first run and passed all seven checks on 26 successive
runs, including runs with a fresh transpilation cache.

The Linux process probe subsequently passed with network access disabled.
In that environment the Pet EDSL smoke test reached the uninstall check
with one live timer. The initial whisper had started a request backed by
`dsh-pet@0.4.9`'s `fetchJson`. It was still in its 400 ms retry delay
after disposal and started fallback requests. The instrumented run saw
no referenced timer by 1.5 seconds. This records unfinished business
work at the uninstall boundary of the EDSL host. The native DSH
network-isolation comparison still requires a separate run.
[Upstream Pet EDSL rewrite](https://github.com/alpha-beta-eta/cordis-rocq/commit/032379a3b125f183d25b74e6999f0673faa9f05c)

The `a3b26a8` revision composes hygienic keys with three extensions
separately. `KeysAsync.ka_step` identifies the core step under either
order of key lifting and external-read unfolding for a fixed world.
`KeysOptional.kowf_reachable` and `KeysIntersect.kiwf_reachable` preserve
well-formedness for scoped optional capture and reaction-dependent
intersection lifetimes. The core, errors and keys builds pass, and the
Rocq kernel checks all three new libraries. The optional and intersection
safety results are closed under the global context. The table equalities
and conservativity lemmas use the existing dependent functional
extensionality axiom. Combined progress, termination and confluence still
require separate results. Relating a TypeScript publication to the fixed
world requires exact generation, view and value correspondence.
[Upstream hygienic-key compositions](https://github.com/alpha-beta-eta/cordis-rocq/commit/a3b26a8717f593dd26a03640e1814c8f4199ae86)

The `ea18b01` revision adds differential execution of the upstream EDSL
against extracted `KeysOptional` and `KeysIntersect`. A child now uses
the parent's optional selection. If the selected binding has become
stale, the upstream runtime blocks Begin until the child can inherit a
current view. A fresh Rocq extraction matched 29,612 optional and 9,552
intersection executions of length three across four schedules. Using
the previous adapter with the new oracle reproduced 76 divergences.
The keys build, kernel replay and downstream native timer probe pass.

The direct runtime, direct checker, and reaction checker now apply the
stale-inheritance guard at Begin. A previously captured Clock that is
closing or has lost selection blocks the old child. A live fallback
becomes available to the replacement child after its parent captures it.
The reentrant trace checks rejection of the old Begin with and without
a fallback. Computed checker cases also cover an active losing capture
and a tie. This comparison covers the ordinary inherited public binding
rule. A general relation between the complete downstream and upstream
states still needs a proof.
[Upstream lockstep](https://github.com/alpha-beta-eta/cordis-rocq/commit/ea18b01617a1f6961f3f00692a0dbcb4f26986e0) ·
[Downstream reentrant fixture](conformance/scoped-begin-evidence.mjs)

The `f4918c3` revision records research on key hygiene and view-sensitive
failures and revisits the premises of earlier notes. It includes the
`d138f29` discussion of retractable folds. The Rocq theories, extraction
and EDSL runtime match `ea18b01`.
[Upstream research status](https://github.com/alpha-beta-eta/cordis-rocq/blob/f4918c3ee56e78421590735041e72d5b09b5b296/research/README.md)

### Finite Jelly coverage

`JellyCoverageCertificate.v` checks a finite set of source requirements
against proposed targets. Its adapter also accepts forwarding between
contextual slots and proves the adapter derives exactly the compiled rules.
A diagnostic reports the first missing fact. An open slot, empty target list,
or target without a property check cannot be certified. Matching another
slot cannot discharge a missing source requirement. The TypeScript audit
currently uses ground rules and exposes all issues per slot. The proof
assumes the inputs cover the selected source semantics. The Jelly engine's
incomplete runs and authenticated source spans are handled by the adapter.

Run the extracted audit alongside the production TypeScript checker.

```sh
pnpm build
node verification/conformance/jelly-coverage-audit.mjs
```

Pass `--capture` with a JSON file produced by the Jelly comparison's
`--with-agent` option to use the actual Provider and Agent candidate graphs.
The comparison checks source identity before interning the location and
caller path of each authored demand.
[Generate a Jelly capture](../evaluation/jelly-lifecycle/README.md)

`JellyPrivateRelease.v` checks exact paired release endpoints separately
from the ordinary close call. The allocation check requires a nonempty
set of values tied to the independently selected allocation. It proves
that a release candidate corroborated
by the accepted invocation trace and exact ticket entails a permitted driver
and the corresponding acquisition, claim, and finish history. A refused
driver ticket cannot corroborate delivery. A public facade supplies no
private fulfillment evidence. The driver may fulfill before public delivery
is cancelled, and cleanup then uses the exact private lease. Relating a
solver allocation to the actual JavaScript value and observing successful
OS close require their own evidence.

`JellyHandoffDecision.v` proves the property client's decision rule. A
conditional verification requires an independent protected-source judgment
and exact, authenticated coverage of the acquire, factory, private release,
and close slots. An authored failure witness remains a refusal even when the
engine is incomplete. Source and coverage gaps remain Unknown. The model
takes source identity and the finite source judgment as inputs.

`JellyPublicationDecision.v` composes finite source member-target checks with
the accepted publication-member transition in `JointLifecycle.v`. An exact
source record and own method descriptor must match the lease's runtime
operation snapshot, under the standard promise and descriptor premises.
An accepted member receipt then uses the same watch, draft, lease, lane and
provider as the open scope. A mismatching draft cannot be accepted even
with the same provider. The source check establishes the requested callable
identity under these premises. The replay establishes the captured dynamic
lifetime. [DSH publication experiment](../evaluation/jelly-lifecycle/README.md)

`JellyReactionDecision.v` joins independently checked owner, subject and
child routes with an accepted attachment and its exact admitted generations.
For a consecutive accepted attachment and Begin, the child's view contains
the nominated physical subject. Accepted runtime cleanup of either endpoint
requires prior accepted removal of the attached child, including startup
traces. The source-to-runtime interpretation and accepted receipts are
premises. The finite source check records separate caller contexts even
when both endpoints use the same source installation.
[DSH reaction experiment](../evaluation/jelly-lifecycle/README.md)

`JellyStartupDecision.v` joins an authenticated startup route with
independently accepted runtime receipts. The reservation belongs to the
exact generation, job, ticket and token. A scoped provision establishes
staging. A closed attempt cannot publish, and a late acquired token stays
owned through the accepted release or leak outcome. Physical cleanup
depends on the driver's host behavior.
[Notebook startup experiment](../evaluation/jelly-lifecycle/README.md)

`JellyTimerDecision.v` relates an authenticated timer callback and each
authored operation role to a separately interpreted physical registration.
An accepted delivery binds the timer owner and its captured generations.
A cancelled timer or a retiring owner refuses delivery. An admitted operation
uses the provider selected in the captured view, and release requires an
accepted acknowledgement for the admitted call. Connecting source roles and
the physical registration requires independent evidence about the runtime
instrumentation.
[Notebook timer experiment](../evaluation/jelly-lifecycle/README.md)

`NativeResourceHandoff.v` checks completion paths after a successful
allocation. The state model carries dynamic resource, release, and ticket
identities. A rejecting path must join the release of the selected resource.
A resolving path must transfer that resource with its exact ticket. The
checker treats open behavior as missing evidence and requires separate
feasibility evidence for an abandonment witness. Successful physical closure
uses a host release contract. The model takes path coverage and the
interpretation of concrete events as premises. The Notebook conformance
check projects nine observed attempts and three controls into the model.
It combines startup settlements with separately observed SQLite connection
identity and synchronous close. Missing transfer or close evidence produces
Unknown in the corresponding controls.
[SQLite and FileHandle experiment](../evaluation/jelly-lifecycle/README.md#native-resource-handoff)

`JellyMiddlewareDecision.v` joins the authored middleware roles to an
independently interpreted sealed runtime vector. An accepted first delivery
maps to the first source registration. An accepted continuation maps to the
adjacent source role, retains its exact successor redemption, and cannot
reuse that redemption. Discarded slots remain closed across accepted suffixes.
The source-to-physical registration and forwarding identities are premises.
Payload values and branch feasibility require their own evidence.
[Agent middleware comparison](../evaluation/jelly-lifecycle/README.md#agent-ordered-middleware)
