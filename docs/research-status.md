# Composable lifecycle programming research

## Research question and evaluation

Some application lifecycle failures arise when an interface leaves effect ownership, lifetime,
or withdrawal conditions implicit. This project tests whether ordinary TypeScript, typed
services, scopes, and composable algebras can express those conditions while preserving the
application's existing behavior.

The evaluation covers expressiveness, correctness, developer experience, and practical use.
Each migration comparison keeps the business functionality constant and measures the resources
and relationships developers track by hand, the findings available from source analysis,
actual retirement behavior, and runtime overhead.
[Engineering goal](GOAL.md) ·
[Upstream review status](upstream-review-status.md) ·
[Acceptance scenarios from the dsh report](guarantees/limitations.md#practical-acceptance-from-the-dsh-report)

## Evidence at a glance

| Question                                                                    | Evidence                                                                                                                                                                                                                                                  | Boundary                                                                                                                                                          |
| --------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Can ordered business computation use independently withdrawn contributions? | Middleware order depends on priority and UTF-16 key order. Rocq proves permutation invariance and stable conflict detection for duplicate coordinates.                                                                                                    | Business results also depend on inputs, callbacks, and host state.                                                                                                |
| Can composed calls survive retirement?                                      | Batch admission pins each layer's generations. Joint replay checks one-shot `next()`, entry or release of reserved layers, and exact acknowledgment. An HTTP and SQLite comparison retires a layer before `next()` and while waiting for downstream work. | Replay uses host outcomes recorded in the trace. A full TypeScript refinement requires a connection from each relevant execution path to the reference semantics. |
| Can startup and cleanup compose across phases?                              | Startup acquires resources sequentially and publishes prepared services together. File and SQLite regressions cover late compensation, failure, and replacement.                                                                                          | External release correctness, startup input stability, and termination each require evidence.                                                                     |

In the controlled middleware comparison, the native implementation has the same ordering,
conflict, and registration withdrawal rules. When the audit layer retires, an old request
in the native implementation attempts to use a closed SQLite connection. The managed version
retains that connection until the call acknowledges. The old request succeeds in both tested
interleavings, and fresh requests skip the retired layer. Microbenchmarks report lifecycle and
dispatch costs under a stable workload.
[Middleware comparison](../tests/integration/ordered-continuation-evidence.test.mjs) ·
[Benchmark commands and results](../benchmarks/README.md#ordered-middleware)

The source analyzer reports Verified, Refused, or Unknown for individual obligations. Typed
interfaces and runtime guards enforce the authority and cleanup rules they can check at their
boundaries. The verification entry point and guarantee matrix identify which claims have a
proof, reference semantics, checked trace, or measured result.
[Verification](../verification/README.md) · [Theorem mapping](guarantees/theorem-mapping.md) ·
[Analyzer scope](reference/cli.md)

## Application comparisons

### Agent Harness and the DSH migrations

Native Cordis and the managed Agent Harness produce the same 26 business and resource events
and 12 completion notifications with the same file tools, SQLite sessions, tool selection,
and permission policy. Both wait for an existing file call to acknowledge before completing
Blue's retirement. The native adapter tracks admitted calls and cleanup order directly.
The managed adapter uses scopes and projections. Joint replay checks the actual member,
source of authority, and service generation, and refuses seven inserted invalid receipts.
This initial comparison uses separate runtime instances.
[Agent Harness](../examples/agent-harness) · [Acceptance test](../tests/integration/agent-harness.test.mjs)

The managed protocol also hosts the published `dsh-free-search@0.9.82` `cache_search` tool.
Both paths share the tool definition, DSH executor, and SQLite data. The comparison checks
the model-visible schema, real query results, argument errors, and language switching.
Restarting the prompt provider drops the native registration until the plugin is reinstalled.
The managed version suspends fresh admissions, retains two admitted calls and their original
generation, and restores discovery and execution after drain. The upstream module still owns
the cache. The experiment covers registration, invocation, and provider generations.
[Pinned dependencies and reproduction](../examples/dsh-free-search-cache)

The steady-state comparison alternates native and managed runs against the same SQLite
workload and records each round. The paths share DSH business processing and have different
registration lookup and pipeline reuse strategies. The measurements cover the actual
end-to-end migration.
[Timing method and results](../examples/dsh-free-search-cache#steady-state-timing-on-the-same-workload)

The settings editor from the same release has also been migrated. Both implementations use
the real DSH host, authentication, and configuration editor. Tests cover reads, writes,
stale-revision refusal, and persisted YAML. The native plugin stays active after a name
collision, but the placeholder handler responds with HTTP 418. The managed route responds
with HTTP 409 in either installation order and runs neither competing handler. A write
blocked on a real file lock completes across logical provider retirement. The replacement
can read the committed settings, and the host HTTP listener keeps serving throughout.
[Settings migration and reproduction](../examples/dsh-free-search-settings)

In a single real DSH profile, an authenticated settings write also drives tool execution.
Native DSH retains its plugin fiber and configuration reference. Persisting
`promptLanguage` switches its tool catalog to Chinese. The managed path consumes the actual
settings event and builds a new revision from the released package's tool definitions. A new
call matches the native Chinese catalog and query result. An earlier call holding an English
lease completes a SQLite query and still reads the English catalog. The two managed calls
share one component generation.
[Single-profile acceptance](../examples/dsh-free-search-settings#one-profile-from-settings-edit-to-tool-invocation)

The dsh-ops report describes repeated restarts shifting prompt-section identifiers after a
name collision. A controlled native comparison reproduces the drift and a call to an old
callback. The repaired native implementation and the managed version preserve stable section
names and notification sets.
[Report acceptance](guarantees/limitations.md#practical-acceptance-from-the-dsh-report) ·
[Prompt-section regression](../tests/integration/report-prompt-ownership.test.mjs)

The coupled settings-and-tool experiment now records actual managed lifecycle receipts.
The extracted chronological checker accepts the complete run through teardown and
refuses independent attempts to open a future draft, replace the old draft under
a held operation, or close its lease early. The authenticated edit, persistent settings
and real cache query are verified by the fixture's native comparison.
[Coupled replay command](../examples/dsh-free-search-settings/README.md#replay-the-coupled-lifecycle)

### Source analysis on the applications

Run `cordis-lint check --effects --project examples/agent-harness/tsconfig.json --format json`
to reproduce analyzer coverage. The measured stock audit covers 29 declarations and 189 obligations. It verifies 70,
leaves 119 Unknown, and reports zero refusals. The focused study compares these results
with the expanded Harness, Notebook, HTTP and SQLite, two real DSH migrations, and
native and finite plan controls. It traces unresolved obligations to their checker
branches and tests both missed findings and false refusals.
[Static analysis research report](research/linter-status.md)

The analyzer follows genuine ESM imports and immutable aliases to inspectable synchronous
functions that return their argument unchanged. Returning a scope or facade through such a
function reports an escape. Mutable bindings, CommonJS forwarding, and opaque function bodies
require separate evidence.
[Cross-module regression](../packages/eslint-plugin-cordis/test/effects-source.test.mjs)

## Publication and captured authority

### Visibility changes and publication leases

The direct and transitive publication switch regressions attempt to enter an old handler from
a synchronous cancellation listener. The scheduler marks the entire stale closure before
notifying listeners. At that boundary fresh calls return `absent`, admitted calls keep their
pinned generations, and fresh calls after the switch use the replacement.
[Runtime comparison and replay input](../verification/conformance/publication-cut-evidence.mjs)

An invocation pinned to one component generation can read a summary from an old SQLite draft
and details from a newer draft. `withPublication` leases one actual published operation table for
all methods in its body. After replacement publishes and the provider starts retirement, the
admitted scope can still call the old table. Replay checks the physical binding, exact
projection, method ordinal, child scope drain, and draft release order. Other shared data used
by a method follows its own contract.
[SQLite comparison and forged receipts](../verification/conformance/publication-lease-evidence.mjs)

### Stable startup inputs

Rocq gives a counterexample for live startup reads. Two legal schedules with the same roots,
pinned generation, and final contributions publish 0 and 7 respectively. The read/write pair
violates upstream `Covers`. Freezing the returned value does not stabilize the state read by
the schedule. A product of sealed initialization data and a mutable contribution bag satisfies
upstream `ConfHyps`. Reads commute with contribution insertion, and each operation and inverse
preserves the initialization value.

The runtime exposes sealed data through `published` and the startup scope. Joint replay checks
the active startup task, captured generation, declared member grant, and returned value. The
proof establishes preservation of sealed values along accepted traces. Live business reads
retain their ordinary invocation contract.
[Upstream live-read counterexample](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/theories/Examples/LiveReadSchedules.v) ·
[Upstream frozen contribution algebra](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/theories/Services/FrozenContrib.v) ·
[Downstream startup handover](../verification/rocq/StartupReadBoundary.v)

In Agent Harness, a live policy row changes within one SQLite provider while an old startup
still reads the first sealed revision. At the switch to revision two, the stale index draft
never publishes and its late file handle closes exactly once. Both implementations finish
admitted requests with the old policy, admit new requests under the new policy, and refuse
tool calls during the gap. The native adapter captures revisions and arranges resource drain
explicitly. The experiment tests input stability and the timing of a business cutover under
the same real workload.
[Paired regression](../tests/integration/agent-startup-policy.test.mjs) ·
[Joint replay rules](../verification/rocq/PublishedObservation.v)

## Realms and catalog changes

Alpha and Beta share one runtime while keeping their tool catalogs, workspaces, and SQLite
sessions separate. Eleven model calls use the same physical generation. A failed mixed
admission leaves the whole batch unchanged. A late tool appears only in Alpha. During
withdrawal an old request retains its file lease, and Beta's existing generations stay
active. Model inputs, session records, notifications, and resource actions match between the
managed and native implementations.
[Paired Realm experiment](../tests/integration/agent-realms.test.mjs)

Admission replay checks physical lanes, explicit placements, and import grants. Upstream
`KAbove` requires separate evidence. Two runnable lexical branches can form a global rank cycle
when their unrelated private providers reuse a name. The Rocq comparison separates those
names by lexical provider, preserves actual captures and generations, and recovers rank for
the example.
[Realm checker](../verification/rocq/RealmReplay.v) ·
[Rank counterexample and name-splitting witness](../verification/rocq/RealmRankBoundary.v)

For a fixed catalog, Rocq lifts the admitted graph rank to contextual rows distinguished
by the nearest private provider. An HTTP and SQLite comparison reuses one Reader reference.
Alpha's hot replacement and reverse static assembly give the same HTTP results and checked
endpoint. Joint replay refuses the farther Alpha ancestor and the same-named private provider
in Beta. The CLI's `inspect --effects --lexical` checks the source contexts it can identify.
[General rank lemma](../verification/rocq/LexicalRealmRank.v) ·
[Lexical assembly comparison](../tests/integration/lexical-assembly.test.mjs)

Catalog extension has a stepwise correspondence theorem. The old prefix executes in the same
state under the old and fixed final catalogs if every old declaration is preserved and the old
catalog contains every child that an old program can create. Checking only the already-started
components can miss a future child and change its capture. Rocq supplies a counterexample.
The HTTP and SQLite experiment checks the prefix of a real late admission under both catalogs.
It compares quiet endpoints under the final catalog against reverse static assembly.
[Catalog extension theorem](../verification/rocq/CatalogRunTransport.v) ·
[Paired experiment](../tests/integration/catalog-assembly.test.mjs)

When optional Search appears, one actual cut is quiet under required dependencies while
parent and child still retain their old captures. An old HTTP request finishes using its
captured SQLite lease. Rebuilding the parent and child makes the full captures agree with
reverse fresh assembly for each current physical binding. Rocq verifies each assembly's
actual PIDs and then compares canonical provider identities. The certificate assumes accepted
replays under one final catalog.
[Optional endpoint theorem](../verification/rocq/CatalogOptionalEndpoint.v) ·
[Paired experiment](../tests/integration/catalog-assembly.test.mjs)

Definitions that never start can still contain structural effects. Source verification reads
their programs from a fixed TypeScript and runtime package snapshot and uses the loaded
references to associate them with trace identifiers. The gate checks complete structural
words for never-started old and new roots in two real assembly traces. The loader refuses an
artifact with two provision instructions swapped before execution. The Rocq catalog
certificate also refuses a changed word for a never-started old root. This path covers the
synchronous structural subset in one explicit Realm.
[Source verification entry point](../verification/conformance/sealed-source-catalog.mjs) ·
[Regression](../tests/integration/source-catalog-seal.test.mjs)

## Reactive updates, cleanup, and progress

### Revisions and observations

Managed derivation reads revisioned priority observations within one provider generation.
An HTTP and file comparison changes the input from A to B and back to A, publishing
a replacement before the old draft returns. The old request retains its file to completion.
Late drafts each close once, a current build failure leaves the last successful publication
serving, and retirement stops fresh calls. The native implementation tracks the same
revisions and resource drain directly. The final prompt matches fresh assembly.

Rocq exhibits a same-PID observation change and revision erasure in the actual Calculus.
In the application, each draft acquires a file before building a SQLite index from it.
An old request can hold a complete draft while other obsolete drafts independently close
their indexes and then release their files. An index acquisition failure releases just the
file already acquired. Validation failure after both acquisitions releases both leases.
The proof projects each draft's ordinals into its own Startup ledger and checks the declared
acquisition bound.
[Reactive HTTP regression](../tests/integration/prompt-publication.test.mjs) ·
[Revision theorem](../verification/rocq/ManagedUpdateRevision.v) ·
[Publication replay](../verification/rocq/ManagedUpdateReplay.v)

Chronological replay reconstructs the complete observation bucket from eligible owners
using the actual derived provision, contribution key positions, and atomic visibility cuts.
Writes to a neighboring key leave the revision unchanged. Withdrawal of nested contributors
at one cut produces one revision. At each draft start, replay checks absence, conflict, or
the normalized value using the upstream priority selector.

Replay reconstructs the full stale sweep in instance insertion order. When two equal-priority
providers become invisible in succession, there can briefly be one eligible candidate. The
actual runtime then closes a watcher that captured absence. The gate refuses an omitted
close and a fabricated revision that splits one sweep. Rocq proves that the checked sweep
terminates at a fixed point. Scheduler entry depends on the host, and external releases and
general reactive progress require separate evidence.
[Chronological observations](../verification/rocq/ChronologicalBucketCut.v) ·
[Sweep theorem](../verification/rocq/SchedulerSweep.v) ·
[Optional dependencies and reentry regression](../verification/conformance/scheduler-origin-evidence.mjs)

Grouped derivation reads an ordered tuple at one visibility cut. In Agent Harness, an atomic
withdrawal removes the old paragraph and the old disclosure policy. The HTTP route built
on independent derivations briefly renders the new paragraph under the old policy and returns
a synthetic private path. The grouped route serves the complete old result while preparing a
SQLite index, then publishes the redacted result in one step. Old requests finish, and
superseded indexes drain independently. Rocq recomputes slot membership and priority results
in the same physical state. It refuses missing inputs, mismatched projections, swapped slots,
and observations joined across cuts.
[HTTP comparison](../tests/integration/grouped-observation.test.mjs) ·
[Joint replay](../verification/conformance/chronological-managed.mjs)

### Settlement and eventual drain

A SQLite comparison distinguishes a ready current publication, drained old drafts, and a
disposed owner. While an obsolete index is still being acquired, the host can see the new
publication through `settle()`, then await old calls and compensation through
`drainRetired()`. The current version can serve while that barrier is pending. Owner disposal
also drains current calls and remaining acquisitions.

The endpoint checker refuses actual prefixes that still require startup, rebuilding,
withdrawal, or cleanup. Instances blocked on a missing required dependency or a recorded
failure under the same view can remain dormant. Rocq checks a decreasing measure for
reverse-order retirement cleanup. Host drivers and business callbacks still need their own
termination evidence.
[SQLite drain regression](../tests/integration/grouped-settlement.test.mjs) ·
[Endpoint criteria](../verification/rocq/ReactiveFinalQuiet.v) ·
[Cleanup rank](../verification/rocq/ReactiveRetiredRank.v)

For a fixed, strictly ranked catalog after root installation and restart requests end,
continuations containing a physical start or a derivation build for a specified finite
watch set form a well-founded relation. Authorized startup reads can repeat indefinitely
without changing state. They can be erased from accepted traces.
[Well-founded progress](../verification/rocq/RankedComputationProgress.v) ·
[Read self-loops](../verification/rocq/ProgressStutter.v)

At a stale sweep fixed point, if invocation holds are gone and the needed host receipts
are ready, a nonempty retirement set has a next step that the actual checker accepts.
Each of the six retirement step kinds strictly decreases a natural-number potential
derived from state tables, startup, and undo records. A continuation consisting of these
steps has length bounded by the initial potential.
[Retirement progress](../verification/rocq/SweptRetirementProgress.v) ·
[Retirement potential](../verification/rocq/DirectRetirementPotential.v)

Those steps also preserve the sweep fixed point, the absence of activation, and the
absence of a live routing admission batch. If every intermediate reachable state with
remaining retirement has at least one host-ready retirement frontier, the proof constructs
a bounded drain suffix accepted by the actual checker. Joint progress for other events,
scheduler fairness, eventual host completion, and refinement of arbitrary TypeScript
executions remain separate obligations.
[Conservative retirement drain](../verification/rocq/SweptRetirementDrain.v)

An explicit weak-fairness contract now gives a schedule theorem for swept retirement.
If a fixed frontier receives its required host report by a finite deadline, the report
persists through idle polling, and an offered command is eventually serviced or disabled,
every accepted retirement-only schedule eventually stays drained. The proof also
constructs its exact physical prefix after erasing polls. Host invocation completion
and mixed TypeScript scheduling remain independent obligations.
[Fair swept retirement](../verification/rocq/FairSweptRetirement.v)

The joint drain result admits the finite host receipts required to close local scopes and
acknowledge outer calls under the same readiness and fairness discipline. The chronological
model also requires the cleanup gates for managed watches. Its completion criterion exposes
the work still owed by routes, active or dormant instances and startup and managed ledgers.
A real HTTP and SQLite run checks both ordinary file release and compensation of an acquisition
that completed after cancellation, including the refusals before acknowledgment and cleanup.
[Joint drain and completion](../verification/rocq/FairDrainCompletion.v) ·
[HTTP and SQLite replay](../verification/conformance/local-scope-evidence.mjs)

### Bounds for configuration and scheduler work

An accepted compound publication receipt expands to chronological receipts with the same checked
endpoint. The projection preserves physical births, management inputs, visibility cuts, and
watch attempt counts. The existing ranked bounds therefore apply to this checked publication
layer under the same premises.
[Receipt projection](../verification/rocq/PublicationProjection.v) ·
[Transported bounds](../verification/rocq/PublicationProjectionBounds.v)

Each accepted physical begin now also funds a finite budget for managed initialization,
journal cleanup and phase changes. The publication replay preserves those receipt counts.
A checked continuation that spends any of those receipts, begins a generation, or starts a
listed watcher is well-founded after the final admitted root installation or restart.
[Ranked structural work](../verification/rocq/PublicationLifecycleWorkBudget.v)

Failure recording, startup settlement and removal of dormant instances now share the ranked
budget. The proof charges these commands to admitted root and child instances, physical begins,
restart requests and startup entries. Publication replay preserves their counts.
[Ranked administrative work](../verification/rocq/RankedAdministrativeWork.v)

Accepted declarations and root disposals add at most the catalog size and the installed
root count. The chronological rank now includes these commands, and publication expansion
preserves the combined measure. Work outside this measure retains separate progress premises.
[Ranked control work](../verification/rocq/RankedControlWork.v)

In accepted joint replay, the number of build attempts for each watcher is bounded by
the number of visibility cuts. At an accepted quiet endpoint, physical publication and
close events bound the cut count. A SQLite comparison shows that one external restart
can lead to three or nine admitted restart requests through a cancellation callback,
with every startup and release completing. A progress bound therefore counts accepted
management requests from callbacks. A cycle through optional dependencies can repeatedly
start components in the compatibility replay. Runtime admission and the extracted rank
query refuse the cycle.

Joint replay checks one birth and at most one publication and one close per physical
generation, including child generations closed atomically and startups that never
publish. Each watcher's build count is therefore at most twice the trace's actual
`Begin` count. The endpoint gate requires a strictly ranked declared physical catalog
and refuses a cycle through optional edges even when a missing dependency keeps a
component dormant. Under a fixed catalog, lower-ranked providers alone affect each
root's global dependency view. The projection retains tied and losing candidates so
it can express a transient unique winner during a sweep.

Joint replay projects all direct-state transitions, and one rank from the final catalog
applies to each earlier reachable catalog. Each accepted spawn follows a strictly
rank-increasing declaration edge and spends part of its parent's activation budget.
Starting the same instance again requires the old generation to have closed and drained.
Retrying a recorded failure requires a different captured view or an explicit restart.
For a stale root, the proof locates the actual lower-ranked candidate change that closed
it, including when successive starts have equal captures.

A SQLite regression covers an unpublished parent generation and a child removed before
its first start. In complete joint replay, each subsequent root start can be attributed
to that root's explicit restart or to a lower-ranked provider's actual publication or
close. The proof locates the receipt and transition between the starts. It covers child
generations in close trees and a transient winner between equal captures. The catalog
bound counts one first start per installed root and each accepted restart. It charges
physical visibility cuts to root instances that a lower-ranked source can affect.
[Root restart causality](../verification/rocq/JointRootAttempt.v)

A named-Realm SQLite comparison withdraws an inherited Index during a cancellation
notification. The old child cannot retry while the parent's capture is stale. A rebuilt
parent starts a replacement child with absent Index or its new standby capture.
The replacement inherits the nearest private Workspace and the distinct grandparent
Archive. Replay refuses the old child Begin and both private-provider substitutions.
The fixture checks that every opened SQLite handle closes exactly once.
[Child capture regression](../tests/integration/child-capture-causality.test.mjs)

A parent generation remains present until its child instance is removed. The full
ancestry chain stays consistent when lookup has sufficient depth. An accepted close that
marks a generation also marks every still-open current lexical child. This preserves the
invariant that an active generation has active lexical ancestors at every depth. As a
result, any two accepted ordinary starts of the same physical child under one parent
generation would have the exact same public and private capture. The unchanged capture
rule permits at most one such start. The Direct proof extends to the ordinary Joint
chronology through its exact projection. Reattachment to an explicit reaction subject
has separate lifetime rules.
[Close coverage and single-start theorem](../verification/rocq/DirectRetirementTopology.v)

From admitted root installations and restarts, joint replay derives a bound on total starts
using a fixed catalog's rank and effect budgets. Each ordinary spawn supplies at most one
child start, so the aggregate bound has no dependency-count multiplier. The bound applies
to incomplete prefixes and also bounds attempts for each reactive watcher. External driver
and call termination, scheduling fairness, and refinement of arbitrary TypeScript trace
production remain separate.
[Joint counting theorem](../verification/rocq/JointRankedGenerationBound.v)

Acknowledgment precedes cleanup. The acknowledgment path advances retirement scheduling
only when a retiring generation loses its last call hold. Realm Agent Harness benchmarks
measure calls without I/O, real file and SQLite work, and drain after withdrawal separately.
[Engineering benchmarks](../benchmarks/README.md)

### Discovery and execution from shared registrations

Agent Harness discovery and execution observe the same callback registrations. The file
and SQLite comparison creates a conflict between tools that share a name and priority
but have different implementations. After withdrawal, both the catalog and dispatch
see only the remaining tool. An old invocation retains its original file and closes it
once. During cancellation reentry, both surfaces exclude a candidate with a retiring
dependency even while its component is marked active.

Rocq proves that revoking one token removes exactly one visible metadata contribution
and preserves selection at other keys. Replay checks ownership and invocation receipts.
Engineering tests check metadata encoding.
[Agent Harness regression](../tests/integration/agent-harness.test.mjs) ·
[Catalog algebra](../verification/rocq/CatalogedCallback.v)

### Optional failure reuse

Upstream merged the native Optional and ViewFail reset in PR #7. Direct replay uses
that reset to check physical retry snapshots after the local Scoped projection.
The resulting Optional Begin, when it succeeds, captures a view different from the
historical failure. Scoped capture resolution and joint runtime replay retain their
separate correctness obligations.
[Scoped optional failure bridge](../verification/rocq/ScopedOptionalFailureLabels.v) ·
[Upstream review](https://github.com/alpha-beta-eta/cordis-rocq/pull/7)

## Open composition questions

- **Contribution, observation, and execution.** Callback and data members share keyed
  storage. Every registration has a separate withdrawal receipt. Rocq connects exact
  withdrawal and token-erased observations to the actual upstream contribution model.
  Differential tests compare the real store's insertion order and old withdrawal receipts.
  Custom algebras need checkable contracts.
- **Authority and resolution environments.** Member permissions restrict activation and
  invocation independently on the same physical generation. Joint replay checks the actual
  owner's grants and routing receipts. An explicitly shared namespace shares its candidates.
  Realms provide isolation, sharing, and attenuated imports. Future dynamic rebinding and
  interception must preserve pinned bindings.
- **Time and consistency.** Startup jobs, invocations, and components need compatible resource
  receipts and close ordering. Published snapshots provide a stable input path. Custom read
  contracts need their own evidence. Dynamic assembly and reactive derivation need convergence
  conditions after finite external input.
- **Engineering acceptance.** Extend the Agent Harness tenant-isolation and incremental
  admission comparisons with reactive derivation. Compare retirement, lifecycle accounting,
  analyzer coverage, and costs under the same workload. Keep the Notebook and HTTP comparisons
  as independent regressions.

## Upstream review

These independent branches are based on `4c4726c` from the original
`alpha-beta-eta/cordis-rocq` repository. They were submitted to its `main` branch
from `Wybxc/cordis-rocq`. Each pull request contains the source, build commands,
assumption audit, and applicable premises.

| Contribution                   | Verified scope                                                                                                                                  | Pull request                                               |
| ------------------------------ | ----------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------- |
| Frozen contribution algebra    | Generic sealed value and contribution bag, `ConfHyps` across operations, and an executable live-read counterexample to `Covers`                 | [#1](https://github.com/alpha-beta-eta/cordis-rocq/pull/1) |
| Token contribution refinement  | Successful operations and exact withdrawal of live entries erase to logical contributions, preserving private tags and multiplicity             | [#2](https://github.com/alpha-beta-eta/cordis-rocq/pull/2) |
| Lexical dependency rank        | Contextual renaming preserves operation addressing scopes and recovers a rank and termination theorem for the renamed table                     | [#3](https://github.com/alpha-beta-eta/cordis-rocq/pull/3) |
| Conservative catalog extension | Core preserves a closed old-catalog prefix, including branch continuations and reactions. The suffix after the switch can use new declarations. | [#4](https://github.com/alpha-beta-eta/cordis-rocq/pull/4) |
| Logical observation revisions  | Revision metadata erases at checked cuts. Actual contributions and withdrawal exhibit an ABA change within one generation.                      | [#5](https://github.com/alpha-beta-eta/cordis-rocq/pull/5) |
| Asynchronous resource ledger   | Closing retains outstanding reservations for late completions. Every successful acquisition has exactly one cleanup outcome in a drained trace. | [#6](https://github.com/alpha-beta-eta/cordis-rocq/pull/6) |
| Optional dependency failure    | Full Optional captures distinguish a real failure from an obsolete startup and check a changed retry capture                                    | [#7](https://github.com/alpha-beta-eta/cordis-rocq/pull/7) |
| Invocation admission and drain | Atomic pinning, local inheritance, refusal of new admissions after revocation, and child-first drain                                            | [#8](https://github.com/alpha-beta-eta/cordis-rocq/pull/8) |

Scoped catalog transport depends on the Core extension. Preliminary proofs cover actual
`kstep`, selection, and ties. Exact continuation equality has an explicit extensionality
premise. Full lexical simulation of source execution, composition of invocation and
startup models with the existing calculus, open-world static assembly, and reactive
convergence are tracked separately. When the corresponding upstream definitions are
accepted, update the submodule pin and theorem mapping together and rerun the downstream
refinement checks and application regressions.

## Related research

- OpenJDK structured concurrency makes child completion part of the scope exit condition.
  This project applies that principle to service-generation holds and asynchronous release.
  [Java Structured Concurrency](https://docs.oracle.com/en/java/javase/26/core/structured-concurrency.html)
- The unique tags and permutation equivalence of observed-remove sets provide a comparison
  for contribution ledgers. The properties to compare are exact withdrawal of one
  registration, observations after token erasure, and independence from insertion order.
  [An Optimized Conflict-free Replicated Set](https://arxiv.org/abs/1210.3368)
- Object-capability research binds interaction permissions to transferable references.
  Cordis asks how attenuation can preserve service identity, phase, and pinned generation
  together.
  [Robust Composition](https://jscholarship.library.jhu.edu/bitstream/handle/1774.2/873/markm-thesis.pdf)
