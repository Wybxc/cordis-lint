# Theorem mapping

The proof source is the commit recorded in [verification/rocq.lock.json](../../verification/rocq.lock.json).
The contract covers lifecycle state and managed contributions. It reaches application behavior when
that behavior depends only on the managed observation, as the HTTP example's route selection does.

## Evidence levels

| Status             | Scope                                                                                                                                                                                             | Check                                                                                                                               |
| ------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------- |
| Proved             | Rocq service inverse, independence and observation lemmas and the reference calculus theorems under their stated premises.                                                                        | `pnpm verify` builds the exact submodule revision and `cordis-safe` service proofs.                                                 |
| Conformance tested | TypeScript admission and runtime behavior for the exercised core, optional, intersection, queue, failure, prepared read, resource release and scoped key traces.                                  | `pnpm verify` compares lifecycle states, each label's admission and enabled sets. `pnpm test:integration` exercises the public API. |
| Assumed            | Hosts route observations through the managed service and respect their own external resource contracts. Confluence compares the inputs and quiet, failure-free endpoints required by the theorem. | Application-specific tests and the scenario's orchestration contract.                                                               |
| Unsupported        | A full TypeScript transition proof, arbitrary extension composition and a guarantee for unrestricted host effects.                                                                                | These remain open; the proof and test commands report the supported profiles above.                                                 |

## Direct execution

`createLifecycleRuntime` runs the actual TypeScript callback under an admitted declaration graph.
Its engineering evidence includes HTTP traffic with SQLite and concurrent lifecycle actions.
[InvocationLifetime.v](../../verification/rocq/InvocationLifetime.v) proves that an admitted call's
generations remain retained in the invocation overlay until acknowledgment.
[JointLifecycle.v](../../verification/rocq/JointLifecycle.v) derives the snapshot and disposal
premises of [InvocationReplay.v](../../verification/rocq/InvocationReplay.v) from the base
scheduler. It checks local scope closure before the scheduler releases the pins, and links each
nested request to the parent ticket until every admitted child has dropped its pins. The
Intersect adapter has an explicit representation premise. The
[HTTP and SQLite blue-green fixture](../../verification/conformance/report-blue-green.mjs) checks physical
connection closure and replays the same managed execution. [EventSubscriptions.v](../../verification/rocq/EventSubscriptions.v) proves
independent withdrawal of owned registration tokens and permutation equivalence of the active
audience after successful additions. The audience observation excludes the order and business results
of arbitrary listener code.

A scoped provider admission pins its exact physical generation and captures
its logical view. The rebinding proof preserves both through an accepted
prefix leading to a qualified route for that lane. The route may select a
replacement, restore an earlier winner, or report conflict or absence.
Cleanup of a pinned generation requires a prior acknowledgment of the
exact call. The conformance case holds a scoped operation over HTTP,
changes selection through a Realm projection, and observes physical SQLite
closure after the child and parent acknowledgments.
[Provider rebinding theorem](../../verification/rocq/ProviderRebinding.v) ·
[Qualified HTTP and SQLite case](../../verification/conformance/provider-rebinding.mjs)

A process lease uses this same invocation ledger. While its exact release
ticket is pending, the Rocq checker excludes local closure and outer
acknowledgment even across unrelated steps. Once a result is accepted, the
same ticket cannot be finished again or relabelled. The example's source
conformance check joins the acquisition to the actual child and confirms
exit and pipe closure before that ticket reports release. The Node driver
and the upstream EDSL process primitive have separate host termination
contracts. [Invocation resource theorem](../../verification/rocq/InvocationResourceTrace.v) ·
[Process source conformance](../../verification/conformance/managed-process-source.mjs)

The Worker exit gate checks successful invocation and startup releases
against a host observation of the exact acquired thread. It checks the
owner and ticket, requires exit before the success receipt, and delegates
admission to the existing lifecycle checker. The conformance cases exercise
an interrupted invocation with a real loopback server and a startup failure
against the published Prime Memory SQLite Worker. The host authenticates
the Node exit observation. Effects that outlive the thread require their
own resource contract.
[Worker exit theorem](../../verification/rocq/HostResourceExit.v) ·
[Prime Memory comparison](../../examples/dsh-prime-memory-worker)

The retained-resource theorem covers an exact invocation's resources held
at revocation and transfers from its prior awaiting tickets. Under the
no-leak premise, each such ticket has one exact claim and successful
finish before acknowledgment. A separately authenticated physical
settlement must belong to that ticket and precede its finish.
The late-transfer fixture cancels before receiving the lease, releases
the same Worker after it arrives, and checks that acknowledgment follows
its observed exit.
[Retained-resource theorem](../../verification/rocq/RetainedResourceFrontier.v) ·
[Late Worker conformance](../../verification/conformance/retained-worker.mjs)

After an accepted cancellation signal, the selected invocation's projected
suffix contains no work starts or new reservations. A later successful
acquisition must fulfill the same ticket that was already awaiting a reply
at the signal. The DSH installer comparison exercises a late mirror probe
and cancellation during a running process. Its reservation control is
accepted before the signal and rejected after revocation. Physical process
closure is checked separately from the accepted receipt history.
[Cancellation theorem](../../verification/rocq/InvocationResourceTrace.v) ·
[DSH installer comparison](../../examples/dsh-windows-mcp)

For captured native ingress, the Rocq gate checks the exact provider,
registration owner and registration token at capture and dispatch. With
host-supplied ingress and signal liveness, accepted dispatches erase to
the ordinary route, selection, call and route-end steps. The runtime
receipt checker joins the ingress to its ordinary dispatch request and
requires the exact call acknowledgements before drainage. Given an accepted
`Own` on the same history and no intervening claim of that entry, the
registration theorem identifies the exact journal row at selection and
the matching pending call after route completion. The pinned DSH witness
matches its native registration and adapter with the managed capture.
It also checks the authored handler's input identity, native settlement
and physical process exit. Signal delivery and withdrawal depend on the
host contract.
[Ingress theorem](../../verification/rocq/HostIngress.v) ·
[Registration theorem](../../verification/rocq/HostIngressRegistration.v) ·
[Runtime receipt checker](../../verification/conformance/callback-ingress.mjs) ·
[DSH tool ingress](../../examples/dsh-free-search-settings#native-tool-ingress)

[ContributionBuckets.v](../../verification/rocq/ContributionBuckets.v) relates exact
key-bucket insertion and withdrawal to upstream `Contrib`. The built store's bucket
observer is compared with extracted Rocq after repeated equal registrations, key
mutation, complete withdrawal, reinsertion and stale withdrawal.
[Data and store conformance](../../verification/conformance/data-members.mjs)

[CatalogedCallback.v](../../verification/rocq/CatalogedCallback.v) proves that directory and
selection use the same eligible rows and that withdrawing a unique registration token removes
exactly its visible metadata occurrence. Selection at every other key is preserved. The
runtime regression covers dependency retirement during abort reentry and a held call that
finishes after its registration stops admitting work. The joint trace checks ownership and
call selection. Payload encoding and discovery use engineering evidence.
[Agent Harness regression](../../tests/integration/agent-harness.test.mjs) · [DSH migration](../../examples/dsh-free-search-cache)

[CapabilityProjection.v](../../verification/rocq/CapabilityProjection.v) and
[JointLifecycle.v](../../verification/rocq/JointLifecycle.v) check membership in the
actual owner's phase grant and reuse of the exact associated binding and call work.
Projection keeps one physical dependency. The guarantee covers direct named
member access, with shared callback namespaces and user operation behavior governed
by their own semantics.

The Agent Harness completion experiment combines a publisher's invocation grant, a
child scope, and a listener's activation grant. The direct checker validates the
selected subscription tokens and holds through listener retirement. Its negative
probes test swapped grants, a parent substituted for its child, a missing provider
hold, a retired listener in the new audience, and early acknowledgment. The
source audit binds the imported helper's two ordinary call edges and the resulting
listener delivery, conditional on admission of the exact subscriber.
[Runtime receipt check](../../verification/conformance/agent-projected-multicast.mjs) ·
[Source and runtime experiment](../../evaluation/jelly-lifecycle/README.md#agent-multicast-through-projected-permissions)

[PublishedObservation.v](../../verification/rocq/PublishedObservation.v) and
[JointLifecycle.v](../../verification/rocq/JointLifecycle.v) check startup seals and
reads against a staged provision, a complete publication, the current startup
job, the provider in the captured view and exact member authority. Accepted
traces preserve each sealed value. The upstream frozen contribution algebra proves that
reading an immutable initializer commutes with updates to a separate contribution bag.
The runtime materializes and freezes plain JSON. Driver contracts govern how the
provider obtains that input, and source analysis leaves general startup termination unknown.
[Upstream frozen algebra](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/theories/Services/FrozenContrib.v) · [Paired SQLite policy fixture](../../examples/agent-harness/policy-startup-evidence.ts)

[RealmReplay.v](../../verification/rocq/RealmReplay.v) checks admitted
placement, exact host lane selection, imported capability and the prospective
catalog graph. [RealmFlatten.v](../../verification/rocq/RealmFlatten.v)
proves stable transitive resolution and attenuation. The paired Agent Harness
checks that a late Alpha plug-in leaves Beta's instances and bindings intact
while both use the same Model generation. [LexicalRealmRank.v](../../verification/rocq/LexicalRealmRank.v)
derives upstream rank for valid contextual clones in a fixed catalog.
The joint and Scoped checks connect one actual HTTP and SQLite replacement
run to a fresh assembly in the opposite order. [CatalogRunTransport.v](../../verification/rocq/CatalogRunTransport.v)
transports old required Scoped transitions through an immutable, spawn-closed
catalog extension. Its Core case and support preservation instantiate the upstream
catalog theorem. [Upstream catalog extension](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/theories/CatalogExtension.v) [CatalogEndpointAgreement.v](../../verification/rocq/CatalogEndpointAgreement.v)
checks the final table's rank and total provision, matched retained root signatures
and quiet, failure-free endpoints. It applies to the required Scoped shadow.
The [late admission fixture](../../examples/agent-harness/catalog-assembly-evidence.mjs)
uses those premises for an actual held-request catalog change.
[CatalogOptionalEndpoint.v](../../verification/rocq/CatalogOptionalEndpoint.v)
adds exact capture checks at accepted endpoints under a common final manifest.
It pairs each visible provider by canonical owner and lane while preserving the
actual PID in each run. The HTTP fixture includes inherited optional bindings,
an old request that drains against its earlier capture, and the transient stale
state that the required projection alone would accept as quiet. The Optional
progress theorem for the composed runtime and direct TypeScript refinement remain open.
The [sealed source profile](../../verification/conformance/sealed-source-catalog.mjs)
adds source-derived structural words for dormant catalog rows. It fixes the
compiler and emitted import graph inside a trusted verifier, binds exported
objects to the runtime's actual ordinals, and checks the observed trace.
Its profile is limited to synchronous structural effects in one explicit Realm.

[ManagedUpdateRevision.v](../../verification/rocq/ManagedUpdateRevision.v) shows actual
same-PID observation changes and exact erasure of revision accounting into upstream
Calculus. [ManagedUpdateReplay.v](../../verification/rocq/ManagedUpdateReplay.v)
checks current captured revision, publication eligibility and call-to-draft ownership.
Every acquired ordinal reaches exactly one recorded terminal outcome at an accepted finish.
Cleanup waits for that draft's calls and checks reverse-order withdrawal independently of other
drafts. The running application checks SQLite withdrawal against its still-held file and verifies
output parity across late updates and fresh assembly.

The publication checker in [JointLifecycle.v](../../verification/rocq/JointLifecycle.v)
connects the exact granted operations of a `withPublication` scope to one managed draft.
Accepted opens hold the parent work and reactive call. Member starts preserve the same draft
association. Close checks local drain before acknowledging the draft. The runtime supplies
the operation receipt at the retained table, and SQLite conformance checks actual method
selection across replacement. External transaction isolation has its own application contract.
[Publication scope conformance](../../verification/conformance/publication-lease-evidence.mjs)

[PublicationProjection.v](../../verification/rocq/PublicationProjection.v)
expands an entire checked publication trace to the same chronological endpoint.
[PublicationProjectionBounds.v](../../verification/rocq/PublicationProjectionBounds.v)
keeps the accepted physical starts, visibility cuts, and each watch's attempted revisions
under that expansion. The fixed-ranked-catalog bounds apply to the expanded model
even when the runtime uses publication leases.
[PublicationLifecycleWorkBudget.v](../../verification/rocq/PublicationLifecycleWorkBudget.v)
counts initialization, ownership journal receipts and one-way lifecycle phase receipts
under the same ranked envelope. It also bounds continuation segments that start a listed
watcher, begin a physical generation, or spend one of these structural receipts after
the final root installation or restart.
[RankedAdministrativeWork.v](../../verification/rocq/RankedAdministrativeWork.v)
includes accepted fault recording, startup settlement, and dormant-instance removal.
The bound counts these receipts together with structural work in chronological and
publication replay.
[RankedControlWork.v](../../verification/rocq/RankedControlWork.v) includes accepted
catalog declarations and root disposal in the working rank. Each consumes finite credit
from the catalog or the installed root set. Publication expansion preserves those counts.
[ChronologicalBucketCut.v](../../verification/rocq/ChronologicalBucketCut.v)
derives each slot's exact membership from its captured physical provider, canonical
position and active ownership at one checked cut. A grouped watch advances one revision for
that vector. The pinned priority resolver checks each value at draft admission in declaration
order. [SchedulerSweep.v](../../verification/rocq/SchedulerSweep.v)
proves that the insertion-ordered scan terminates with no stale candidate.
[The joint checker](../../verification/rocq/JointLifecycle.v) recomputes that complete
root sequence when a sweep starts and checks each reported tree before allowing a cut.
[ReactiveFinalQuiet.v](../../verification/rocq/ReactiveFinalQuiet.v) and the grouped completion
check reject endpoints with pending starts, stale views, live invocations or unfinished obsolete
drafts. Missing dependencies and an unchanged saved failure can be terminal. The
[retired cleanup rank](../../verification/rocq/ReactiveRetiredRank.v) decreases under the
accepted reverse-order cleanup transitions. [The reactive attempt bound](../../verification/rocq/ReactiveCutJoint.v)
uses accepted physical publish and close actions as an upper bound for attempts per watch.
[JointGenerationBudget.v](../../verification/rocq/JointGenerationBudget.v) bounds these
actions by twice the number of recorded `Begin` commands. Completion requires a strict rank
for the declared public provider and spawn edges. [RankedRootViews.v](../../verification/rocq/RankedRootViews.v)
identifies the root dependency whose lower-ranked candidate set changes when the capture
becomes stale. [DirectCatalogRank.v](../../verification/rocq/DirectCatalogRank.v) provides one
final rank for all reachable prefixes. [JointSpawnBudget.v](../../verification/rocq/JointSpawnBudget.v)
bounds accepted child allocations using actual activation budgets and places each spawn edge
in that rank. [DirectOwnership.v](../../verification/rocq/DirectOwnership.v) requires the
previous generation's close and finish between successive starts.
[JointRootAttempt.v](../../verification/rocq/JointRootAttempt.v) locates an actual accepted
restart or a lower-ranked provider's publish or close receipt between consecutive starts
of the same root in a completed joint chronology.
[DirectRetirementTopology.v](../../verification/rocq/DirectRetirementTopology.v) proves that
the accepted close covers open lexical children and that every active generation has
active lexical ancestors. At any depth, a fixed parent determines the same ordinary public
and private capture for the same physical child. The unchanged-capture rule gives at most
one accepted start of that child in Direct and projected Joint runs.
[JointRankedGenerationBound.v](../../verification/rocq/JointRankedGenerationBound.v)
combines these facts with the bound of one child start per ordinary spawn at each rank.
This yields uniform physical-generation and per-watch attempt bounds across accepted prefixes
without a dependency-count multiplier. The bounds use one checked ranked catalog and a finite budget for actual
root installations and restart receipts, including requests from callbacks. General host
settlement, scheduler fairness, and arbitrary TypeScript trace emission remain open.
[RankedComputationProgress.v](../../verification/rocq/RankedComputationProgress.v)
establishes well-foundedness of productive continuation segments for physical starts and
builds of finitely many named watchers under a fixed ranked catalog after the last root
install or restart. [SweptRetirementProgress.v](../../verification/rocq/SweptRetirementProgress.v)
constructs a direct retirement transition from a checked sweep fixed point under its idle-route,
activation and host-readiness premises.
[DirectRetirementPotential.v](../../verification/rocq/DirectRetirementPotential.v)
proves that every such accepted retirement step strictly lowers a physical work measure.
The relation restricted to these retirement steps is well-founded.
[SweptRetirementDrain.v](../../verification/rocq/SweptRetirementDrain.v)
shows the checked retirement actions preserve the swept boundary. If at least one
frontier is ready whenever a reachable draining state still needs work, a
bounded suffix reaches a state without retiring episodes.
[FairSweptRetirement.v](../../verification/rocq/FairSweptRetirement.v) extends this to
every swept retirement-only schedule with idle polls, explicit finite host readiness,
and weak delivery fairness. It shows that the schedule eventually stays drained and
that the counted physical retirement commands replay within the initial potential.
[FairAcknowledgedRetirement.v](../../verification/rocq/FairAcknowledgedRetirement.v)
extends the profile to the actual joint interpreter with outer-call acknowledgments.
Each productive batch presents a finite checked host word and performs one physical
acknowledgment or retirement step. With host readiness, reports stable across polls,
and weak fairness, the schedule eventually stays free of outer calls and retiring episodes.
[FairDrainCompletion.v](../../verification/rocq/FairDrainCompletion.v) lifts that drain
to chronology exactly when the managed-watch gates permit every cleanup in its word.
It characterizes the remaining checks for full completion, including pending routes,
continuing captures, dormant instances, catalog rank, startup settlement and the managed ledger.
[ActualSweepBoundary.v](../../verification/rocq/ActualSweepBoundary.v) checks the handoff after
an actual completed sweep. Closing the reported tree and completing the visibility cut
establish the stale and routing conditions for the drain. The proof requires no activation
already in progress. A computed trace shows that an empty itinerary and an idle visibility
frame can still coexist with a running activation.

[MixedFairSchedule.v](../../verification/rocq/MixedFairSchedule.v) joins ranked productive
segments with the checked acknowledgment and retirement suffix. Under the fixed catalog,
finite input, witnessed handoff, selected suffix profile, stable host readiness and
weak delivery fairness premises, the physical drain has a finite bound. Every later poll in
that profile has an empty receipt block and leaves the full chronological state unchanged.
Strict completion still requires the residual endpoint checks in `FairDrainCompletion`.
[MixedDrainInterleaving.v](../../verification/rocq/MixedDrainInterleaving.v) projects an
accepted interleaving of managed and physical receipts to its exact Joint subsequence.
The chronological checker applies the managed cleanup guard at each original position.
The exact `Clean` rule requires an idle timeline, a successful Joint transition, and every
opened watch of that owner to be closed with all its drafts finished. In the SQLite
publication regression, the Joint prefix stays fixed while the chronological checker
refuses cleanup through pending acquisition, compensation, and draft finish. The same
physical cleanup becomes admissible after the checked settlement receipts.
[Exact Clean rule](../../verification/rocq/ChronologicalPhysicalClean.v) ·
[SQLite publication regression](../../verification/conformance/managed-clean-evidence.mjs)
[ManagedCleanupChronology.v](../../verification/rocq/ManagedCleanupChronology.v) bounds admitted
settlement after new reserve, attempt, and call admissions stop. Existing acquisition
tickets retain credit for late outcomes and compensation. A continuing open publication
can be complete with unused retirement credit.
[GuardedDrainProgress.v](../../verification/rocq/GuardedDrainProgress.v) combines that budget
with the physical retirement and acknowledgment potential. For a swept idle handoff
with stable host reports, finite readiness for the actual chronological guard, and weak
delivery fairness, the checked interleaved drain has a finite number of accepted work
batches and preserves the entire state on all later polls. Strict completion still
checks the residual endpoint. General TypeScript scheduling and host termination remain open.

[RetirementReceiptBridge.v](../../verification/rocq/RetirementReceiptBridge.v)
connects an accepted FIFO cleanup start to the exact guarded job when the host profile
admits an empty receipt word. A scope-close receipt exposes the exact acknowledgment offer.
The guarded acknowledgment also takes the matching outer `Ack` with the scope-close receipt
as its authorized host word. An accepted publication close spends at least two drain credits.
[TrackedRetirementReceipts.v](../../verification/rocq/TrackedRetirementReceipts.v)
matches an accepted startup worker receipt to its pending episode and a tracked release
or leak to its exact generation and token. The retained report enables checked undo
at the hold-free frontier. Untracked outcomes and future host settlement remain premises.
[GuardedLocalDischarge.v](../../verification/rocq/GuardedLocalDischarge.v) derives
weak fairness from work conservation under the checked drain rank. It turns finite
deadlines for named call, episode and draft receipts into the global readiness premise.
It identifies the watches and drafts that can hold a physical cleanup. Host outcomes,
physical receipt persistence and actual scheduler work conservation remain premises.
[RankedGuardedChronology.v](../../verification/rocq/RankedGuardedChronology.v) composes
this drain with checked productive work in the same fixed-catalog ranked chronology.
Given the ranked suffix witness, an observed swept handoff, exact drain-job mapping
and the host premises above, it identifies a permanently stable suffix. It proves
exact chronological replay, exact physical projection, a drain bound and the residual
condition for strict completion at every later state.
[RankedLocalDischarge.v](../../verification/rocq/RankedLocalDischarge.v) supplies the
ranked theorem's tail premise from the local deadlines and work conservation on the
same observed schedule.
[PhysicalRetirementOffers.v](../../verification/rocq/PhysicalRetirementOffers.v) computes
direct retirement offers from finite state and exact host reports. Its checked wrapper
adds Joint scope-closed acknowledgments and applies the chronological guard.
[RetirementScheduling.v](../../verification/rocq/RetirementScheduling.v) checks the runtime's
recorded physical cleanup enqueues, FIFO starts and absence of unqueued cleanups at
pump boundaries. It preserves the exact publication replay. This is evidence for
work-conserving cleanup admission at recorded boundaries. Delivery and settlement
of host work remain separate premises.
[RetirementPumpCoverage.v](../../verification/rocq/RetirementPumpCoverage.v) proves both
directions of pump-boundary coverage on accepted histories. Coverage requires an Idle
timeline and no locked routing batch. A cleanup starts at an enabled FIFO head. Its computed accepted trace can
keep that head queued for arbitrarily many repeated pump boundaries.
[QueuedCleanPersistence.v](../../verification/rocq/QueuedCleanPersistence.v)
proves that the same enabled cleanup remains queued across accepted foreign drain
work. Its profile includes label-free host receipts and existing managed settlement.
New admissions, visibility cuts, and consuming the target itself fall outside the
frame theorem. The [Whale widget regression](../../examples/dsh-whale-widget) checks
the admission and retirement receipts of a real DSH HTTP request held across
replacement of its owner.
[CleanupFIFO.v](../../verification/rocq/CleanupFIFO.v) proves exact predecessor
order at the first accepted start. [CleanupHeadDelivery.v](../../verification/rocq/CleanupHeadDelivery.v)
and [CleanupReadyIntake.v](../../verification/rocq/CleanupReadyIntake.v) use a
host contract for the enabled head and a protected checked schedule from an
earlier empty queue. They derive an eventual target start and the exact number
of preceding starts. Event-loop delivery and settlement are separate premises.
[CheckedRetirementProfile.v](../../verification/rocq/CheckedRetirementProfile.v)
derives queue protection from the extracted classification of an accepted
receipt. [QueuedGuardedDelivery.v](../../verification/rocq/QueuedGuardedDelivery.v)
identifies the delivered queue head with the actual guarded cleanup job after
its accepted chronological lead-in. The local host delivery contract remains
a premise. [RetirementBarrier.v](../../verification/rocq/RetirementBarrier.v)
checks a service-preserving drain completion observation. Accepted observations
erase to the exact queue history. The live barrier regression distinguishes
obsolete draft cleanup from work on the current publication.
[RetirementBarrierFIFO.v](../../verification/rocq/RetirementBarrierFIFO.v)
uses a finite accepted barrier as evidence that an earlier queued target
actually started after exactly its original predecessors.
[RoutingBatchClean.v](../../verification/rocq/RoutingBatchClean.v) proves that
an accepted synchronous selection, its same-request admissions, and successful
close restore all pre-selection cleanup offers and preserve FIFO order.
[CleanupCheckpointDelivery.v](../../verification/rocq/CleanupCheckpointDelivery.v)
and [RoutedCleanupDelivery.v](../../verification/rocq/RoutedCleanupDelivery.v)
extend conditional delivery to observed schedules with these routing batches.
[RouteBoundaryClean.v](../../verification/rocq/RouteBoundaryClean.v) frames
plain, projected, and Realm route openings and pre-selection refusals.
[RoutingBlockParser.v](../../verification/rocq/RoutingBlockParser.v) proves that
the extracted block check accepts exactly the specified blocks and endpoint
states. The delivery proof assumes host delivery for a continuously enabled
queue head at block boundaries. The reentrant projector runs before the locked
interval.
[HTTP and SQLite conformance](../../verification/conformance/local-scope-evidence.mjs)
[ProgressStutter.v](../../verification/rocq/ProgressStutter.v)
exhibits authorized repeated startup reads and proves that they can be erased from an
accepted trace while preserving the exact endpoint.
[Managed prompt publication fixture](../../tests/integration/prompt-publication.test.mjs) ·
[Grouped HTTP and SQLite fixture](../../tests/integration/grouped-observation.test.mjs)

[MiddlewareOrder.v](../../verification/rocq/MiddlewareOrder.v) connects the
priority and UTF-16 coordinate order to upstream `ContribOrder.chain`. It
establishes permutation-invariant conflicts and exact ordered admissions for
distinct coordinates. [JointLifecycle.v](../../verification/rocq/JointLifecycle.v)
checks route closure before entering the admitted chain, one-shot continuation
work and exact frame acknowledgment. The [paired HTTP and SQLite fixture](../../verification/conformance/ordered-continuation-evidence.mjs)
checks resource validity on both sides of an await through `next()`. Handler
execution and requests' business state remain host observations.
[OrderedContinuationHistory.v](../../verification/rocq/OrderedContinuationHistory.v)
proves that a successful `next` remains recorded at the same sealed request
position after any checked suffix. The extracted refusal observation matches
that position, call and work ticket while leaving replay state intact. A runtime
receipt supplies evidence that the JavaScript guard was reached in the owning
async context. Source analysis and host execution are separate premises.
[OrderedWitnessAuthority.v](../../verification/rocq/OrderedWitnessAuthority.v)
relates a repeat after completed first work to the same physical call and
owned registry token selected by the original locked batch. Its accepted
trace includes the invocation admission, work start and finish, and a later
physical acknowledgment. At the repeat cut, the original call remains
pending and the saved ticket is unchanged.
[OrderedSourceMarks.v](../../verification/rocq/OrderedSourceMarks.v) checks
two authored paths against the same physical holder and saved ticket.
The refusal check also applies before work completion and rejects marks
on a physically acknowledged call. Loaded script identity and the mapping
from V8 program counters to TypeScript ranges come from the host experiment.
[Actual attempts and controls](../../benchmarks/corpora/lifecycle/deployment-oracle.mjs)

[PrimitiveGuardSummary.v](../../verification/rocq/PrimitiveGuardSummary.v)
preserves compatible primitive executions through branch refinement and
lowers guarded evaluation to the affine effect term with the same completion
and event order. It establishes the affine bound for accepted summaries
under a correspondence for immutable bindings and operand effects.

[LexicalBindingFrames.v](../../verification/rocq/LexicalBindingFrames.v)
proves that a checked slot read has the claimed value and resolves through the
closure's defining frame. The frame and initialized slots remain available after
the call returns. A separately checked projection gives the guarded affine
theorem a valuation from these slots. The scope is the finite immutable model.
Layout, effect lowering and the association with TypeScript source remain
premises. The conformance gate checks representative source certificates and
observed values against the extracted checker.
[Lexical source evidence](../../verification/conformance/lexical-binding-evidence.mjs)

[ReportRouteRecoveryBoundary.v](../../verification/rocq/ReportRouteRecoveryBoundary.v)
illustrates the fixed-program premise on a real native Cordis recovery defect.
Both recorded activations satisfy provision totality for the readiness marker.
Their required route contributions differ. A managed run keeps one fixed
consumer body and records the route against the fresh provider and operation
token. Identifying the two native activation words uses the observed host
schedule and a source projection. Generation-independent JavaScript
registration behavior remains a separate application obligation.
[MandatoryContribution.v](../../verification/rocq/MandatoryContribution.v)
proves exact journal and binding agreement for the mandatory contribution after
an accepted owner-only activation ending Active and quiet. Its selection
conclusion uses a sole dynamic candidate at the tested slot.
[ReportRouteAuthority.v](../../verification/rocq/ReportRouteAuthority.v)
instantiates those conditions for both recorded managed C2 provider epochs.
[Recovery cohort and analyzer comparison](../../benchmarks/recovery-accuracy.md)

For scoped async provider operations, the joint checker proves actual invocation admission under
the provider's own committed bindings and resources. It derives the child pins and ties the
child to one live caller work ticket. That ticket cannot finish before the child acknowledges.
The real HTTP and SQLite fixture tests distinct private bindings, internal emission, hot reload
and cancellation. Its replay verifies the reported lifetimes. Runtime operation identity,
reentry detection and arbitrary provider logic remain distinct obligations.
[Provider scope proof](../../verification/rocq/JointLifecycle.v) · [Runtime fixture](../../verification/conformance/provider-scope-evidence.mjs)

A local child scope reuses its parent's published bindings without growing the set of held
generations. The joint checker requires a live unrevoked ancestor chain for new capability work,
independent child resource accounting, and a child acknowledgment before parent work finishes.
The HTTP export regressions exercise the same rules with SQLite and real temporary file handles.
An existing physical Intersect hold witness survives the fork and still blocks undo and child
retirement of the pinned provider under the upstream well-formedness and unloading premises.
[Local scope proof](../../verification/rocq/JointLifecycle.v) · [Intersect transport](../../verification/rocq/LocalScopeIntersect.v) · [HTTP export fixture](../../verification/conformance/local-scope-evidence.mjs)

A closed source path may also supply the authority word for a local fork.
`accepted_source_fork_uses_exact_parent` derives the lexical authority path, the parent
call's exact owner and registration, and the physical parent-ticket link. The child retains
the invocation snapshot, and a premature finish of the parent ticket is refused. The proof
assumes that the source word corresponds to the claimed registration. The HTTP and SQLite
fixture checks this association against the emitted module and runtime selection.
[Source-to-fork proof](../../verification/rocq/SourceScopeRefinement.v) · [Source-aware HTTP fixture](../../verification/conformance/async-source-evidence.mjs)
`source_fork_link_and_parent_work_survive_until_outer_ack` carries the exact child
link across any accepted joint suffix without the child's outer acknowledgment.
Finishing the parent's linked ticket is refused even if the child has closed
its local scope.

[SourceForkMarks.v](../../verification/rocq/SourceForkMarks.v) adds exact parent,
registration and helper-path agreement to a source fork. A checked mark erases to the
same joint transition and preserves the parent-work link until child acknowledgment.
The selected-call theorem starts from an accepted selection event and trace prefix.
In the branching HTTP fixture, a Node observer supplies authenticated script positions
and the exact fork tuple for each of two invocations of one registration.
[Branching source and replay evidence](../../verification/conformance/async-path-http-evidence.mjs)

[ProviderForkMarks.v](../../verification/rocq/ProviderForkMarks.v) checks that the
authored fork starts inside the exact admitted provider call. The caller's
consumed service work identifies the lane and generation. The source mark erases
to the existing joint fork, and the parent ticket remains held across any
accepted suffix before the child's outer acknowledgment. The host still
authenticates the operation member and helper path. The HTTP fixture also checks
old and new SQLite pins and replays their chronological release.
[Provider source and retirement evidence](../../verification/conformance/provider-source-http-evidence.mjs)

[StructuralKeys.v](../../verification/rocq/StructuralKeys.v) proves injective tree-key encoding over
distinct abstract atoms, namespace disjointness, independent withdrawal at equal keys, and a pointwise
product observation for owned registrations. The mixed protocol replay observes one provider generation
across selection, multicast and direct business methods. The TypeScript primitive encoding and
correspondence of all host transitions remain separate obligations.

[ContributionMembers.v](../../verification/rocq/ContributionMembers.v) connects owned writes
to the upstream contribution service. It proves exact inversion, independent member projections,
and permutation-invariant priority and multiset observations. The extracted reference is compared
with the actual TypeScript public APIs under both contributor insertion orders, conflict and
withdrawal, and provider replacement. The comparison supplies lifecycle actions from the
fixture and checks the resulting observations. It provides finite conformance evidence for
the composition with lifecycle scheduling.

[ManagedProtocol.v](../../verification/rocq/ManagedProtocol.v) proves exact independence of the
four managed observers at distinct positions within one provider generation. It derives agreement
of every accepted direct selection and broadcast with the pinned `Contrib` selector and
`EventBus.Emit` from a checked prefix. The managed observation is conditional on the selected
generation and its eligible registrations. The mixed runtime fixture supplies finite evidence for
that correspondence during withdrawal and replacement. Arbitrary business results and the full
TypeScript simulation remain separate obligations.

Asynchronous startup queues legacy drivers and scoped bodies in registration order.
The runtime publishes their staged services together after all tasks succeed and their
captured view remains current. [JointLifecycle.v](../../verification/rocq/JointLifecycle.v)
checks FIFO job order, capability bounds, the captured view and exact scheduler undo
tokens against [StartupLifetime.v](../../verification/rocq/StartupLifetime.v).
[StartupScopeReservation.v](../../verification/rocq/StartupScopeReservation.v) proves that
moving sequential on-demand reservations to the beginning of the execution preserves the
terminal ledger without changing any acquisition or cleanup indices.
The [blue-green HTTP fixture](../../verification/conformance/structured-startup-evidence.mjs)
checks partial failure, atomic service publication, real late-file release and reverse
cleanup across mixed drivers. Driver outcomes and callback settlement are observed inputs.
External cleanup correctness and end-to-end simulation of arbitrary TypeScript remain
separate obligations.

[DirectLifecycle.v](../../verification/rocq/DirectLifecycle.v) replays the direct scheduler's
recorded declarations, lifecycle actions, and dispatch admissions. It recomputes public and
captured bindings, derives the eligible registrations at each recorded canonical position, and
checks the unique maximum or the complete multicast audience against the exact call tokens
and pins. The routing theorems check origin, batch order and completeness, and the active pin
prerequisites. Cleanup readiness still follows from live dependencies, children and invocation
holds. The trace supplies the canonical positions, registration priorities, and request mode.
Projector and key encoder refinement, external operation results, and a complete refinement of
direct TypeScript execution are separate proof obligations.

[DirectScopedBegin.v](../../verification/rocq/DirectScopedBegin.v) connects required-dependency
publication, handover, failure and teardown to upstream `Scoped.kstep` under a fixed observed
provision/spawn manifest with terminal outcomes. It links root and spawn slots to the reference scopes and resolves
each accepted `LBegin` view to actual provision PIDs. The bridge proves that accepted provision
undo removes the exact recorded, unheld binding and preserves unrelated scoped keys.
Spawn undo requires the child fiber to be absent. Every accepted prefix entails upstream
well-formedness and scoped invariants. The retirement witness uses generated child disposals in
unrestricted `Scoped.krun`.

For required dependencies, a current terminal failure and its cleanup can be replayed as
upstream Scoped steps, and the exact saved failure view comes from `ViewFail`. The reset
compatibility lemmas cover a replacement that wins selection while the old binding remains
visible. The failure scenarios exercise guarded automatic retry, explicit retry under an
unchanged view, and agreement with fresh assembly after the failed root is removed.
An asynchronous rejection from a superseded view is separately checked to leave no failure mark.
An explicit restart during cleanup clears the reference error after `LUnloaded` and before
the next `LBegin`.
[Failure proof](../../verification/rocq/ScopedFailureLabels.v) · [Failure scenarios](../../verification/conformance/scoped-failure-evidence.mjs)

Optional dependencies use a local `Optional.xstep` witness over physical bindings selected
by the scoped model. The bridge checks the captured PID suffix and retains it through close.
Before a child begins, the direct and reaction checkers require an inherited
ordinary public capture to match an active unique winner. They accept optional
absence from the parent and retain separate checks for private ancestry and
exact reaction subjects. The reentrant fixture rejects the old empty view
and direct fallback substitution. A new child can start with the fallback
after its parent rebuilds. For optional-only changes, a checked Optional leave
or divert authorizes a restart of the required projection. The direct model
also checks provider holds and invocation drain.
[Optional proof](../../verification/rocq/ScopedOptionalLabels.v) ·
[Direct Begin checker](../../verification/rocq/DirectLifecycle.v) ·
[Inherited view regression](../../verification/conformance/scoped-begin-evidence.mjs)

For a fixed terminal failure, the optional witness checks actual `Optional.PFail` and
`LUnloaded` before storing the complete physical capture with `ViewFail`. A refreshed
`VClear` accepts a changed selected scope or PID, including when the required view stays
fixed and the old provider is still live. A late rejection after optional-only diversion
leaves no failure mark. These checks apply to the recorded structural profile at its
captured views.
[Combined failure proof](../../verification/rocq/ScopedOptionalFailureLabels.v) · [Runtime regressions](../../verification/conformance/scoped-optional-failure-evidence.mjs)

The pinned upstream `OptionalViewFail` reset now decides eligibility against the
prospective complete capture. The downstream proof establishes the correspondence
with the checked physical snapshot, then uses the upstream theorem to relate an
accepted reset and subsequent Optional Begin to the historical capture.
[Upstream OptionalViewFail](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/errors/theories/OptionalViewFail.v)

The endpoint proof instantiates `ScopedSpawn.final_agreeX` and `select_corr` for that structural projection. Two accepted
histories with one certified required-only manifest and matching surviving root slots and component identities
agree once both pass the quiescence, failure, spawn stack, export candidate and call-drain checks.
The corollary transfers selection and ties to the direct state at checked export names.
[Endpoint agreement](../../verification/rocq/DirectScopedAgreement.v)

The fallback fixture compares a reloaded system with a fresh assembly in a different order.
It also checks actual callback responses for those runs. Arbitrary callback results and the
behavior during handover remain separate obligations. [Fallback fixture](../../verification/conformance/scoped-cut-evidence.mjs)

[Direct effects tests](../../tests/integration/lifecycle-effects.test.mjs) ·
[Settled Rocq observations for direct effects](../../verification/conformance/direct-effects.mjs)

| Property                      | Engineering evidence                                                                                                                                                                                                   | Remaining proof boundary                                                                                               |
| ----------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------- |
| Authority and well-formedness | Typed declarations, exact runtime identities, generation-bound method facades, and sticky refusal of an illegal activation effect.                                                                                     | General refinement of TypeScript execution and static provenance through arbitrary aliases.                            |
| Teardown and exact withdrawal | Calls, descendant scopes and dependent episodes hold providers. Closing hides all subtree exports before abort callbacks. Upstream replay withdraws exact PIDs and checks structural child removal before parent undo. | Prove host-driver cleanup contracts and lift root-input properties to the composed scheduler.                          |
| Progress                      | Ranked child and global dependency graph, an effect budget, and recomputation against the current view. Pending invocations keep their resources.                                                                      | Prove activation termination and eventual drain under stated callback and driver premises.                             |
| Configuration observation     | Unique top provider and a conservative conflict for multiple eligible top executable registrations. An ineligible registration cannot hide an eligible fallback. Withdrawal restores the surviving exact entry.        | Establish equivalence for closures with an appropriate domain observation and the complete direct transition relation. |
| Scoped and optional services  | Required handover, terminal failure and teardown use Scoped steps. Optional begin, retirement and fixed terminal failures have actual label witnesses over the selected physical keys and captured PIDs.               | Establish a single composed Optional and failure execution and handle variable terminal outcomes.                      |

The remaining reference tables describe the extracted kernel and its checked traces.

## Core properties

| Property                 | Rocq theorem and premises                                                                                                                                                                                                                                                          | Engineering evidence                                                                                                                                                                                                                                                                                     |
| ------------------------ | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Lifecycle safety         | `summary_wf` preserves `WF` from the initial state along accepted transitions. `Ordering.v` establishes declared access, coherent provision identities, dependent-before-provider teardown, and child-before-parent teardown.                                                      | The runtime reserves provision keys on admission, captures provider generations in each view, holds the entire provider's inverse stack while a dependent is installed, and waits for a child to leave before undoing an older parent action. Differential replay compares these states and transitions. |
| Progress and termination | `summary_live` assumes `Obligations`. A lifecycle-only run terminates, and a quiet state is settled. Pending components with missing providers and inactive failed components can be settled. Unbounded external input is outside this termination statement.                      | Admission gives each declaration a finite program bound and an increasing rank on provider, spawn, and handler edges. The runtime reports which steps remain enabled.                                                                                                                                    |
| Exact recovery           | `summary_recovery` assumes `Revertible G` and `Covers G`. After a fiber is uninstalled, each binding agrees with its counterpart in the shadow run omitting that fiber's effects, whenever that shadow run exists. `Runtime.effect_exact` covers independently disposed reactions. | A `put` records its operation token and provision generation. Withdrawal removes exactly that contribution, including one of two equal contributions. The executable service instance has machine-checked inverse and pair-coverage lemmas.                                                              |
| Schedule independence    | `summary_confluence` assumes `ConfHyps G`, `Covers G`, `Obligations`, and `TotalProv`. Two core orchestrated runs with the same inputs and quiet, failure-free endpoints agree up to renaming and service equivalence.                                                             | Startup programs cannot inspect mutable contributions. The service observation erases allocation tokens and resolves the resulting bag deterministically. The conformance suite tests several schedules with equal inputs.                                                                               |
| Static assembly          | `summary_static` has the same conditions. The quiet, failure-free dynamic endpoint agrees with static assembly of the surviving roots. `Dynamic.Input` covers root insert, dispose, restart, and reset.                                                                            | The comparison runs install and disposal sequences, then compares the result with a fresh runtime installing the surviving roots. The comparison uses component state and service observations with allocator identities erased.                                                                         |

[Summary.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/theories/Summary.v)
[Ordering.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/theories/Ordering.v)
[Runtime.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/theories/Runtime.v)
[Dynamic.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/theories/Dynamic.v)

For the scoped profile in which all provisions are exported, all dependencies are global, and
children inherit only dependencies declared by their parent, `ScopedCons.back_run` relates each
prefix-disjoint scoped execution to a core execution. Disjointness applies to the declared
provisions of all present fibers. `ScopedCons.fwd_run` covers the reverse direction after
excluding reused instance IDs, conflicting creation, and displaced loads. The relation drops
scope from keys while preserving fiber state, views, and undo items. These are results about
the scoped and core Rocq machines under their stated premises.
[ScopedCons.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/keys/theories/ScopedCons.v)

## Premise ownership

The recovery service records token-tagged contributions. The confluence service interprets the same
operations over a bag whose dynamic tags have been erased. The Coq bridge in
[Extract.v](../../verification/rocq/Extract.v) proves the relation for adding a contribution and
removing a live contribution. It also proves that the program translation preserves the static
component obligations. [TokenErasure.v](../../verification/rocq/TokenErasure.v) proves that
related core states agree on transition admission and remain related after each accepted label
when every live inverse has its exact entry in the current provision.
[TokenErasureTrace.v](../../verification/rocq/TokenErasureTrace.v) derives this premise from
reachability under bounded core bodies and total provision. The paired core executions agree
on acceptance and have related final states.
[ScopedTokenErasure.v](../../verification/rocq/ScopedTokenErasure.v) proves the corresponding
scoped step with the live-token premise.
[ScopedTokenErasureTrace.v](../../verification/rocq/ScopedTokenErasureTrace.v) establishes
that premise on all reachable states from certified finite scoped declarations. This pairs
all scoped labels and relates both reference executions on accepted traces.

| Premise                    | Meaning                                                                                                                                                                                | Evidence                                                                                                                                                                                                                                                    |
| -------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `WellBehaved`              | Every successful operation gives an inverse that recovers its input up to equivalence. The operation's result and inverse each respect equivalence.                                    | **Rocq service proof.** The token-tagged operation reuses `contrib_well_behaved` at its actual token. The erased operation uses the same service theorem.                                                                                                   |
| `Covers G`                 | Every pair of operations that two fibers may perform together under `CoPair` belongs to the chosen relation `G`.                                                                       | **Rocq program translation.** The recovery relation includes every pair. The confluence translation emits only `Contribute`, and `abstract_covers` rules out the excluded read/write pairs.                                                                 |
| `RevertIndep`              | An inverse can move across another operation without changing its results or its inverse. The two inverses commute. The statement applies to all service states under distinct tokens. | **Rocq service proof.** `reference_indep` reduces to `contrib_revert_indep` because different tokens produce different entries, even for equal values.                                                                                                      |
| `UniformInv`               | The inverse for one operation and token is independent of the current state.                                                                                                           | **Rocq service proof.** In the erased model, the inverse removes one copy of the contribution described by the operation.                                                                                                                                   |
| `TokIrr`                   | Replacing an allocation token leaves the operation's observable result and successor state equivalent.                                                                                 | **Rocq service proof.** The erased operation ignores its token. Lifecycle inspection exposes raw identities separately from service observations.                                                                                                           |
| `RevAfter`                 | The inverse commutes with a permitted operation on states reached after the original operation, along permitted operations.                                                            | **Rocq service proof.** The erased bag retains a copy of the original contribution on those states. `contrib_revert_after` uses this premise to justify removal.                                                                                            |
| `ComG`                     | A permitted pair of operations commutes up to observation, including their returned results.                                                                                           | **Rocq service proof.** Adding two contributions commutes under permutation. Neither operation reads the current bag.                                                                                                                                       |
| `Obligations`              | All programs have a common `Bounded` depth. A bounded rank increases along every dependency and child edge in `Above`.                                                                 | **Admission check and Rocq translation.** Finite instruction arrays give the program bound. The ranked graph includes provider, spawn, and handler edges. `abstract_obligations` preserves these premises under erasure.                                    |
| `TotalProv`                | Every declared provision is executed on every path that reaches `PDone`.                                                                                                               | **Admission check and Rocq translation.** Every successful linear program and presence variant must issue each declared `provide` exactly once. An explicit terminal `fail` has no successful path. `abstract_total_provisions` preserves the premise.      |
| `WF` at runtime boundaries | The reachable state satisfies the core calculus invariant.                                                                                                                             | **Rocq reachability theorem and bounded TypeScript conformance.** The extracted transition functions enforce the model's own rules. The TypeScript machine's labels, preconditions, and resulting observations are checked on the conformance trace corpus. |

`RevAfter` is the confluence premise for an inverse after its contribution is present. Exact
recovery needs the stronger `RevertIndep` premise. The finite run comparison across confluence
schedules uses the erased service observation, while recovery traces include the actual tokens.
[Service.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/theories/Service.v)
[Compose.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/theories/Compose.v)
[ContribConf.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/theories/Services/ContribConf.v)

### Timer ownership

An admitted timer firing carries the same captured view and retained
provider generations as a routed invocation. The executable timer overlay
projects delivery onto the invocation admission relation, keeps pins through
acknowledgment, refuses new delivery after cancellation, and records one
terminal cleanup outcome. The closure and cleanup result come from the
runtime's recorded owner and Node timer contract. These results cover timer
receipt traces and their projection. Timer fairness and termination of arbitrary async business code remain host assumptions.
[Timer proof](../../verification/rocq/ManagedTimerReplay.v) ·
[Actual Notebook replay](../../verification/conformance/managed-timer-evidence.mjs)

## Extensions and error profiles

| Model                                     | Theorem scope                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              | Engineering mapping                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  |
| ----------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| Optional dependencies                     | `xsum_wf`, `xsum_live`, and `xsum_recovery` extend the core properties. `xsum_confluence` additionally needs bounded and complete variants, a rank including optional edges, `NoOptChild`, the same surviving component sequence, and quiet, failure-free endpoints.                                                                                                                                                                                                                                                       | The selected presence set is part of the fiber's load episode. A presence change forces rollback and re-selection. The plan reports whether spawned and reaction-handler components satisfy `NoOptChild`. Replay uses `xstep`.                                                                                                                                                                                                                                                                                                       |
| Orchestrators                             | `osum_confluence` allows the same surviving roots up to permutation under the core premises and quiet, failure-free endpoints.                                                                                                                                                                                                                                                                                                                                                                                             | An orchestrator is responsible for its choice of external inputs. Equality up to permutation is conditional on the surviving roots.                                                                                                                                                                                                                                                                                                                                                                                                  |
| Intersection lifetimes                    | `isum_wf` guarantees containment of an installed reaction within its parent and committed providers. `isum_live` and `isum_recovery` give lifecycle termination, progress, and recovery under their respective premises. These statements cover payload-indexed reactions.                                                                                                                                                                                                                                                 | Payloads select a declared child component from a finite family. The selected child has its own committed dependencies and inverse stack. Replay uses `istep`. Startup confluence's input language excludes reactions.                                                                                                                                                                                                                                                                                                               |
| Superseded load failures                  | `sstep_core` translates failure from an obsolete view into `LDivert`. The resulting run inherits core safety, progress, and termination.                                                                                                                                                                                                                                                                                                                                                                                   | The superseded profile drops the obsolete failure and rolls back the episode. Replay uses `sstep`.                                                                                                                                                                                                                                                                                                                                                                                                                                   |
| View-scoped failures                      | `vquiet_current` ties every quiet failure to its current target. `vtermination_reachable` proves termination. `vcontrol_confluence` proves control-state agreement from the same initial state under lifecycle steps when the failed sets coincide.                                                                                                                                                                                                                                                                        | The profile saves the last unloaded view and clears failures when the target differs. Replay compares `vstep` and eligibility for `VClear`.                                                                                                                                                                                                                                                                                                                                                                                          |
| Admission queue                           | `qstep_core` projects accepted actions into core transitions or stuttering. `qtermination_reachable` gives termination. `qquiet_empty` gives an empty queue at quiescence under its ranking and queue admission invariants.                                                                                                                                                                                                                                                                                                | A request may wait for a retired conflicting provider. Enqueue reserves a ticket, and admission allocates the fiber. The queue profile checks the no-providing-child restriction and compares its transitions through `qstep`.                                                                                                                                                                                                                                                                                                       |
| Confluent startup with failures           | `vdynamic_confluence` and `vstatic_assembly` cover quiet endpoints, with equal inputs or assembly of surviving roots. They require nonrejecting operations, path-valid provisions and spawn obligations in addition to the core bounds, ranking, total provisioning and service premises.                                                                                                                                                                                                                                  | [FailureConfluence.v](../../verification/rocq/FailureConfluence.v) instantiates the erased service for startup children that provide no keys. `confluent-failures` enforces this declaration subset and root-only orchestration. Replay compares Active and failed bits and managed observations. Exact saved error views fall outside the theorem's agreement.                                                                                                                                                                      |
| Deterministic external reads              | `Async.unfold` turns a fixed external answer into the continuation or `PFail`. Upstream proves preservation of bounds, access and spawn relations.                                                                                                                                                                                                                                                                                                                                                                         | The plan seals JSON replies and lowers reads before runtime execution. Replay constructs the original external syntax in Rocq and compares the lowered lifecycle. Admission checks source obligations beyond a refused read.                                                                                                                                                                                                                                                                                                         |
| Resource release accounting               | `Resource.rstep` classifies acquired tokens in its held, released and leaked ledgers. `rroutcomes_unique` and `rroutcome_exact_at_unload` instantiate upstream exactness. Accepted prefixes contain no duplicate outcome tokens. After full unload, each tagged journal entry has exactly one release or leak outcome.                                                                                                                                                                                                     | `createResourceRuntime` uses one inverse per accepted acquire. Replay compares the ledgers and managed state on successful and failed release. Host acquisition rejection and actual process listener ownership have separate engineering tests.                                                                                                                                                                                                                                                                                     |
| Scoped service keys                       | `kstep_core` relates scoped steps to renamed core steps, including selection-triggered restarts. `kwf_reachable` proves reachable well-formedness. `conflict_scope` rules out reservation conflicts between disjoint scopes. `ScopedSafety.si_reachable` proves scope uniqueness and that each child’s selection is inherited from its parent. `insert_enabled`, `spawn_ok` and `react_enabled` remove scope conflicts under their guards. The conservativity theorem assumes no global dependencies and empty selections. | Scoped admission checks ancestry, rank, provision paths and the `kSub` child-global subset rule. Roots choose global providers. Startup and reaction children inherit the committed selection of their parent. Differential replay compares step acceptance, enabled labels, scope keys, views, inverse stacks and export observations with `Scoped.kstep`. The selector proof establishes finite candidate-order independence and agreement with the upstream selector. The runtime evidence covers the replayed states and labels. |
| Scoped lifecycle termination and progress | `ktermination_reachable` requires a common program bound and a bounded rank increasing along every `KAbove` edge. `kquiet_settled_reachable` uses the rank premises and `kSub`. `bt_none_reason` explains an unresolved begin target in terms of absence, ties and invisible keys.                                                                                                                                                                                                                                         | `describeScopedPlan().liveness` reports a rank witness for the exact upstream name and child graph, or the cycles preventing that witness. Regular scoped admission retains the graph used for declared access and lexical availability. The projected runtime still has finite conformance evidence.                                                                                                                                                                                                                                |
| Scoped control and selection confluence   | `kcontrol_confluence` and `kselect_confluence` compare lifecycle-only runs from the same reachable start with quiet, failure-free endpoints. They require the common bounds, `KAbove` rank, total provisioning, `kSub` and absence of startup spawns. They compare control state and export choices.                                                                                                                                                                                                                       | `describeScopedPlan().controlConfluence` exposes eligibility and the original startup spawn sites. [ScopedAdmission.v](../../verification/rocq/ScopedAdmission.v) instantiates the premises using finite scoped tables, and replay compares observable choices under alternate schedules.                                                                                                                                                                                                                                            |
| Scoped confluence with startup spawns     | `kspawn_confluence` compares quiet, failure-free lifecycle-only runs from a common state satisfying `PInv`, `SLInv` and `SI`. With the liveness bounds, total provisioning, `kSub` and service algebra premises, normalized endpoints agree by canonical identity, service state equivalence, export selection and ties.                                                                                                                                                                                                   | `describeScopedPlan().spawnConfluence` checks declaration premises. [ScopedSpawnConfluence.v](../../verification/rocq/ScopedSpawnConfluence.v) proves agreement of the erased managed instance, including slot observations. Replay compares concrete and erased states at each step. A same-start HTTP test retains the multiplicity of equal contributions and checks the final export tie.                                                                                                                                        |
| Scoped dynamic and static assembly        | `ScopedDynamic.kdynamic_agree` and `kstatic_assembly` compare quiet, failure-free runs with the same surviving instance rows under their scope, rank and service hypotheses.                                                                                                                                                                                                                                                                                                                                               | The finite table theorem transports concrete typed inputs and the root ledger through erasure. An exact replay compares an interleaved temporary export and provider handover to static assembly. [ScopedDynamicConfluence.v](../../verification/rocq/ScopedDynamicConfluence.v)                                                                                                                                                                                                                                                     |
| Recorded effect elaboration               | `compile_checked_effects_sound` gives `Bounded`, declared and total provisioning, access availability and exact operation and spawn occurrences for accepted recorded effects. It applies to the extracted replay compiler after recording and name encoding.                                                                                                                                                                                                                                                              | Trusted TypeScript authoring and the bounded source interpreter both generate admitted lifecycle IR. Separate replay compares each with the extracted model. The Rocq bridge starts at the recorded effects and its context.                                                                                                                                                                                                                                                                                                         |

The direct host `runtime.react` API fixes a declared subject's physical generation.
Its checked profile proves exact admission and capture, requires the inherited
subject grant at descendant Begin, and refuses cleanup or finish of either
endpoint while the attachment row exists. A close that reaches either endpoint
also marks its unbegun attachments unwanted. The fixture replays exact release
for overlapping retirement, with additional runs against the published DSH
Scope and Tools packages. Attached startup checks the exact current subject
while reusing the joint reservation and release transitions. The SQLite
fixtures cover successful publication, late compensation, and explicit retry.
Chronological replay checks the planned order of stale roots, the augmented
closure of each root, and the aggregate visibility cut. Publication leases
keep their exact physical and draft pins while retired attachments drain.
The upstream capture lemma covers an accepted `IReact` followed by `LBegin`
with a nominated visible key. The qualified capture bridge maps each
`(source lane, provider generation)` to a distinct native provision in a
checked ledger. A frozen handler specialization captures the exact
nominated subject even when two physical providers share a public lane.
The sealed-source fixture links two such native comparisons to actual
host handles and captured generations. A whole-runtime simulation,
general Realm refinement, and liveness of the host scheduler remain
proof obligations.
[Direct reaction checker](../../verification/rocq/ReactionReplay.v) ·
[Attached startup checker](../../verification/rocq/ReactionStartupReplay.v) ·
[Hold across startup traces](../../verification/rocq/ReactionStartupLifetimeTrace.v) ·
[Chronological reaction sweeps](../../verification/rocq/ReactionChronology.v) ·
[Exact sweep projection](../../verification/rocq/ReactionSweepProjection.v) ·
[Reaction cleanup order](../../verification/rocq/ReactionRetirement.v) ·
[Upstream subject capture](../../verification/rocq/IntersectSubjectCapture.v) ·
[Qualified native capture](../../verification/rocq/QualifiedIntersectCapture.v) ·
[Sealed reactions](../../verification/conformance/sealed-reaction-evidence.mjs) ·
[Native DSH scope migration](../../examples/dsh-free-search-settings/README.md#two-ended-withdrawal-of-a-dsh-tool-restriction)

The qualified pending ledger projects accepted steps into native Intersect
and retains an exact owner, subject, provision ID, and child from `IReact` to
physical `LRemove`. The ledger guards both endpoints before the child's view
exists and after the child unloads. A checked `LBegin` requires both endpoints
to accept and commits the nominated subject provision. Under upstream
well-formedness that capture establishes a native view hold. Two sampled
TypeScript schedules compare with the extracted native ledger. One retires
the subject before Begin and removes the unbegun child before endpoint
cleanup. The other admits Begin after an unrelated root has already begun
and published, preserving the exact nominated subject beside its live peer.
The lifetime result is for accepted native ledger traces, and the runtime
comparison covers these finite schedules.
[Pending ledger proof](../../verification/rocq/PendingIntersectAttachment.v) ·
[Native schedule examples](../../verification/rocq/PendingIntersectExamples.v) ·
[Runtime schedule comparison](../../verification/conformance/qualified-intersect-evidence.mjs)

Given an exact match to a valid, unbegun native ledger row and native
well-formedness, an accepted direct removal simulates native cancellation
followed by physical removal. Both preserve the original native subject
binding. The checker also requires a pump completion to leave no enabled
attachment removal. A real SQLite restart at the same installation slot
exercises both pending removal and removal after a begun child's Finish.
[Local removal simulation](../../verification/rocq/UnbegunDirectProjection.v) ·
[Pump completion](../../verification/rocq/ReactionRetirement.v) ·
[Same-slot restart](../../verification/conformance/reaction-restart-evidence.mjs)

The constructive native Attach derives a fresh child from a reachable native
state, an exact open subject binding, the selected handler, and native
conflict freedom. An accepted prefix that leaves the child unbegun preserves
the qualified row. A later direct Remove then produces accepted native
cancellation and physical removal. A direct Begin instead produces a native
Begin and a subject hold when the current reported view matches the qualified
native dependency table. The engine evidence pairs these local results with
one stateful native replay of the SQLite handover. The full refinement still
requires proving that arbitrary admitted TypeScript transitions maintain the
generation correspondence, handler mapping, and dependency-view relation.
[Constructive allocation](../../verification/rocq/PendingNativeAttach.v) ·
[Removal trajectory](../../verification/rocq/UnbegunAttachmentTrajectory.v) ·
[Pending Begin](../../verification/rocq/UnbegunNativeBegin.v) ·
[Stateful native replay](../../verification/conformance/qualified-intersect-evidence.mjs)

The pre-Begin SQLite regression exercises reentrant retirement from a Node
async hook while the scheduler enqueues cleanup. A queued attachment waits
for a fresh sweep. If an owner ancestor or the subject's optional view is
stale, the attachment disappears without opening the database. The
chronological checker rejects a forged Begin at that boundary. With
unrelated retirement, the attachment still runs once and releases its
SQLite handle once. Ordinary startup spawns retain their readiness rule.
[Pre-Begin SQLite evidence](../../verification/conformance/reaction-pending-evidence.mjs) ·
[Runtime regression](../../packages/cordis-safe/test/reaction-prebegin.test.mjs)

The upstream EDSL runtime also checks payload-indexed scoped reactions against
a reference replay combining `Intersect` and `ViewFail`. At upstream revision `b81529f`,
a local run of `RT_LIB=intersect sh rt/run.sh 4` reproduced agreement in all
182,856 generated script and scheduler cases. This finite comparison covers
the upstream EDSL scheduler and its reference profile. The same upstream
revision reports a real-host comparison of the `dsh-windows-mcp` rewrite.
Its agent restrictions are stateful resources with intersecting lifetimes.
Cordis Lint's [native Scope and Tools fixture](../../examples/dsh-free-search-settings#native-baseline-for-scoped-tool-restrictions)
checks the host disposal behavior independently.
[Scoped-reaction comparison](https://github.com/alpha-beta-eta/cordis-rocq/blob/b81529f6957a33a05ca7a7cf6c6f642cc3c3a4ef/difftest/README.md) ·
[Upstream Windows MCP comparison](https://github.com/alpha-beta-eta/cordis-rocq/blob/b81529f6957a33a05ca7a7cf6c6f642cc3c3a4ef/docs/EDSL.md#L626-L689)

[ExtSummary.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/theories/Ext/ExtSummary.v)
[Superseded.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/errors/theories/Superseded.v)
[ViewFail.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/errors/theories/ViewFail.v)
[Classify.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/errors/theories/Classify.v)
[DynamicF.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/errors/theories/DynamicF.v)
[Queue.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/errors/theories/Queue.v)
[Async.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/errors/theories/Async.v)
[Resource.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/errors/theories/Resource.v)
[Scoped.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/keys/theories/Scoped.v)
[ScopedSafety.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/keys/theories/ScopedSafety.v)
[ScopedTerm.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/keys/theories/ScopedTerm.v)
[ScopedProgress.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/keys/theories/ScopedProgress.v)
[ScopedConf.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/keys/theories/ScopedConf.v)
[ScopedSpawn.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/keys/theories/ScopedSpawn.v)
[ScopedDynamic.v](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/keys/theories/ScopedDynamic.v)
[EffectElaboration.v](../../verification/rocq/EffectElaboration.v)

The extracted scoped trace theorem establishes the erasure bridge on certified finite declarations.
The dynamic correspondence preserves the typed orchestration inputs and surviving root ledger.
The direct TypeScript runtime still needs a refinement theorem, including its invocation and resource
boundary, a general composition theorem, and source-level discharge of the required premises.
