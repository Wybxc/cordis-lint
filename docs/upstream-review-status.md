# Cordis Rocq upstream review status

This record follows contributions across eight research topics from `Wybxc/cordis-lint` to `alpha-beta-eta/cordis-rocq`. It records the reviewed branch, the response, the evidence available for that revision, and any downstream reuse. GitHub statuses were checked on 2026-11-30 after the latest replies to #6 and #8. [Upstream pull requests](https://github.com/alpha-beta-eta/cordis-rocq/pulls) · [Downstream theorem mapping](guarantees/theorem-mapping.md)

The original submissions branched from `4c4726c4976ad8b6399b82e594d6a8b07803112d`. Upstream `main` had reached `87c8ef0e7fd2f97076a8c393ed1778bad206dd39` at the first review. The current pin is `f4918c3`. The downstream verification lock identifies the exact upstream revision used for downstream proofs. [Upstream main at review time](https://github.com/alpha-beta-eta/cordis-rocq/commit/87c8ef0e7fd2f97076a8c393ed1778bad206dd39) · [Downstream lock](../verification/rocq.lock.json)

| PR                                                                                        | Fork branch under `Wybxc/cordis-rocq` | Revision                                           | Status                                         |
| ----------------------------------------------------------------------------------------- | ------------------------------------- | -------------------------------------------------- | ---------------------------------------------- |
| [#1 Frozen contribution algebra](https://github.com/alpha-beta-eta/cordis-rocq/pull/1)    | `frozen-contribution-algebra`         | `1286ac1d1505e26b34a303c0ef03a8c51d256d5f` (merge) | Merged                                         |
| [#2 Tokenized contributions](https://github.com/alpha-beta-eta/cordis-rocq/pull/2)        | `token-contrib-refinement`            | `330118e0975cfa4ec2d710e2a7889ab1e66accf1` (merge) | Merged                                         |
| [#3 Lexical dependency rank](https://github.com/alpha-beta-eta/cordis-rocq/pull/3)        | `scoped-lexical-rank`                 | `2637ad4bcd1ef365f29378224a6d86f24fbc36de` (merge) | Merged                                         |
| [#4 Conservative catalog extension](https://github.com/alpha-beta-eta/cordis-rocq/pull/4) | `conservative-core-catalogs`          | `8c4d2d487af01bfa85b23a4f4f29dbeea90b1e82` (merge) | Merged                                         |
| [#5 Observation revisions](https://github.com/alpha-beta-eta/cordis-rocq/pull/5)          | `observation-revisions`               | `fb988fdab2b0e00128d57d6494e3946c4903f4ba`         | Closed without merge. Retained downstream      |
| [#6 Asynchronous acquisition](https://github.com/alpha-beta-eta/cordis-rocq/pull/6)       | `async-resource-ledger`               | `c77f155cf794771b9dfe873bdf7b3121e34a4930`         | Draft. Quiet retirement and outcome accounting |
| [#7 Optional view failure](https://github.com/alpha-beta-eta/cordis-rocq/pull/7)          | `optional-view-failure`               | `4c9c199b8f2f33149b84a76a589d9f5dd43d2e82` (merge) | Merged. Downstream proof reuse described below |
| [#8 Invocation lifetime](https://github.com/alpha-beta-eta/cordis-rocq/pull/8)            | `invocation-admission-drain`          | `0f1c1e7d66f5a7ae8c35db26382826d948bcb786`         | Draft. Self-retirement and guarded expiry      |
| [#11 Exact resource outcomes](https://github.com/alpha-beta-eta/cordis-rocq/pull/11)      | `exact-resource-outcomes`             | `32b80ab560a3aac1ad99b2a874617f2dc0b89b74` (merge) | Merged. Native exact outcome theorem           |

The merged contributions above are included in the current downstream pin. The maintainer built the
merged lexical change against Rocq 9.1 with all 25 audit commands closed and asked
future submissions to target that version.
[Maintainer compatibility note](https://github.com/alpha-beta-eta/cordis-rocq/pull/3#issuecomment-7251221633)

## #1 Frozen contribution algebra

The maintainer recognized OPLIB §7 item 2 and requested two documentation changes. `FrozenContrib` reads immutable provider data. Contributions leave that data unchanged, so reads commute with writes and `ConfHyps` holds for the full operation-pair relation. E6's `Contrib` supports live reads. Its `Covers` premise restricts meetings to pairs allowed by `contrib_meet`, excluding conflicting reads and writes. The Core schedule in `LiveReadSchedules.v` holds provider and capture fixed and computes different startup results when a live contribution moves across the read. [Maintainer review](https://github.com/alpha-beta-eta/cordis-rocq/pull/1#issuecomment-7249987051)

The docs mark item 1, recovery from `RevAfter`, and item 3, a uniform algebra including `Listeners` and `Registry`, open. Items 2 and 4, the frozen algebra and equivalence-preserving host observation, have proofs. Item 1 links to #2's token-based route. The revision changed documentation only. The branch built when combined with upstream `740a0a4`. All eight assumption audits closed and `FrozenContrib` and `LiveReadSchedules` passed an independent kernel check. [Revision and validation reply](https://github.com/alpha-beta-eta/cordis-rocq/pull/1#issuecomment-7250347618)

Downstream uses the merged frozen algebra and live-read fixture directly.
The downstream handover test instantiates the frozen service with a version and value.
Downstream `published` values are immutable startup inputs with checked capture and member authorization. The paired real SQLite policy test checks the old published snapshot while the database changes and runs a cutover to a separately published snapshot. Live business reads still follow the ordinary invocation contract. [Upstream frozen algebra](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/theories/Services/FrozenContrib.v) · [Upstream counterexample](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/theories/Examples/LiveReadSchedules.v) · [Runtime publication checks](../verification/rocq/PublishedObservation.v) · [SQLite policy regression](../tests/integration/agent-startup-policy.test.mjs)

## #2 Tokenized contribution refinement

The maintainer identified the direct recovery corollary and requested a no-read coverage lemma and a correction to the confluence description. `token_contrib_recovery` instantiates `summary_recovery` on `TokenContrib` under the full `contrib_meet` relation. Recovery there has no `TokIrr` premise. The `token_covers_no_read` condition admits repeated logical entries, which `contrib_rev` excludes when abstract contributions meet. A computed Core schedule allocates distinct tokens to equal entries, unloads one fiber, and checks that real and shadow stores both retain the surviving entry and its original token. [Maintainer review](https://github.com/alpha-beta-eta/cordis-rocq/pull/2#issuecomment-7249987331)

Core, keys, and errors built with Rocq 9.3.0. `TokenContrib` passed an independent kernel check and all 16 assumption audits closed. `Compose` supplies `UniformInv`. `Summary` supplies `Revertible`, `Covers`, and `summary_recovery`. [Revision and validation reply](https://github.com/alpha-beta-eta/cordis-rocq/pull/2#issuecomment-7250378827)

Upstream abstract confluence remains a theorem about `Contrib`. The upstream refinement relates accepted individual operations and inverses for unique, live token ownership. The downstream proofs relate actual Core and Scoped lifecycle steps and runs for their particular service interpretations under the stated representation and reachability premises. [Core erasure](../verification/rocq/TokenErasure.v) · [Core trace erasure](../verification/rocq/TokenErasureTrace.v) · [Scoped trace erasure](../verification/rocq/ScopedTokenErasureTrace.v)

The downstream service bridge now separates initializer entries from upstream
dynamic token ownership. It reuses upstream withdrawal erasure under exact live-token
and uniqueness premises, and connects the upstream read to the downstream initializer
fallback. The existing reachable-trace proof establishes its own runtime obligations.
[Downstream token contribution bridge](../verification/rocq/TokenContribBridge.v)

## #3 Lexical dependency rank

The maintainer confirmed that same-name rank edges can introduce spurious cycles. The original renaming split a dual-visibility provider into two keys. Its body created the private binding alone, which removed a public candidate and could violate total provisioning. The reviewed original revision built against Core and keys and had 17 closed assumption audits. Those checks apply to the original statements and did not address dual visibility. [Maintainer review](https://github.com/alpha-beta-eta/cordis-rocq/pull/3#issuecomment-7250054378)

The selected revision strategy keeps one binding and gives it `PublicName y` whenever its provider exports `y`. A lexical child resolving to that ancestor uses `Local (PublicName y)`. Public selection still uses `Global (PublicName y)`, so a higher-priority exporter can win globally without overriding the lexical selection. A purely private key uses `PrivateName provider y`. An unresolved local key remains `VacantName y`. This adds rank edges from exporters only when the consumer's nearest provider exports the name in a valid lexical context. The rank condition is sufficient for `KAbove` and can still conservatively reject programs.

The `Scoped.krun` regressions preserve the private false cycle and nearest-ancestor shadowing. A dual-visibility ancestor creates one binding and one undo entry. A lexical consumer captures the ancestor while a global consumer captures a higher-priority competitor. Candidate transport assumes corresponding enumerated fibers, scopes, and visible PIDs. Whole-run simulation and the resulting transfer of confluence and static assembly remain open. Core, keys, and errors built against `87c8ef0`, both changed modules passed recursive kernel checks, and 25 audits closed. [Revision and validation reply](https://github.com/alpha-beta-eta/cordis-rocq/pull/3#issuecomment-7250464640)

The Realm private-frame projection now uses the merged lexical lookup and its exact
nearest-scope theorem. The checked Realm catalog still supplies the context and the
downstream proof checks rank for its translated bodies and handlers.
[Upstream lexical proof](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/keys/theories/ScopedLexicalRank.v)

Downstream `cordis-safe` currently enforces disjoint `provides` and `exports` declarations. Its lexical assembly check uses that profile. Supporting both visibilities on one physical binding is a downstream design gap that also affects Realm lanes, permission projection and generation pinning. [Downstream lexical rank](../verification/rocq/LexicalRealmRank.v) · [Paired lexical assembly regression](../tests/integration/lexical-assembly.test.mjs)

## #4 Conservative catalog extension

The maintainer confirmed the transport theorem and counterexample and requested the advertised audits in the source. The revision adds `Print Assumptions` for `catalog_step`, `catalog_run`, `catalog_run_init`, `catalog_switch`, `catalog_quiet`, and `catalog_step_preserved` in `CatalogExtension.v` and for three examples in `CatalogSwitch.v`. The Core build and independent kernel checks for both modules passed with Rocq 9.3.0. All nine audits closed. [Maintainer review](https://github.com/alpha-beta-eta/cordis-rocq/pull/4#issuecomment-7249986767) · [Revision and validation reply](https://github.com/alpha-beta-eta/cordis-rocq/pull/4#issuecomment-7250378651)

The theorem transports an old prefix under exact agreement on a closed component support. This includes result continuations and reaction targets. After the switch, a suffix may use new declarations. The counterexample demonstrates that inserting a fresh provider can change acceptance. Downstream `CatalogRunTransport.v` proves a separate required-dependency Scoped transport for immutable rows and closed spawn support. The product checks catalog admission and certified endpoints separately. The Scoped transport now reuses the upstream Core step and support-preservation proofs through a closed-support adapter. Scoped selection and endpoint agreement remain downstream. [Upstream Core transport](https://github.com/alpha-beta-eta/cordis-rocq/blob/8a88372292083dd047953a3c746b0ac990178577/theories/CatalogExtension.v) · [Scoped transport](../verification/rocq/CatalogRunTransport.v) · [Endpoint comparison](../verification/rocq/CatalogEndpointAgreement.v)

## #5 Observation revisions

The maintainer judged the submitted change counter appropriate for host-facing verification. The calculus does not currently use revision numbers in its transitions. The contributor agreed and closed the PR without a revised submission. The reviewed branch remains a historical record. [Maintainer review](https://github.com/alpha-beta-eta/cordis-rocq/pull/5#issuecomment-7250107599) · [Closure reply](https://github.com/alpha-beta-eta/cordis-rocq/pull/5#issuecomment-7250321612)

Downstream retains the same-generation ABA example, revision erasure at checked cuts and the real publication evidence. That evidence distinguishes accepted revision, actual draft publication and draft retirement. Revision histories can depend on the schedule even when final business observations agree. A future upstream contribution would need revision-sensitive calculus transitions and a theorem such as convergence after finite inputs or equivalence of quiet business observations after erasing history identifiers. [Revision model](../verification/rocq/ManagedUpdateRevision.v) · [Managed draft replay](../verification/rocq/ManagedUpdateReplay.v) · [Publication lease regression](../verification/conformance/publication-lease-evidence.mjs)

## #6 Asynchronous resource lifetime

The maintainer identified an existing gap between issuing an acquisition and receiving its outcome. The revised draft uses `Async` to select the Core operation from the host answer. An actual matching `IsAcq` operation can land while its disposed requester remains Loading. The native step takes the current Core token, journals the operation and pushes its real `UOp`. Diversion keeps the undo entry and both `Resource` outcomes use the same managed successor. Core and errors builds and independent kernel checks passed. All 17 assumption audits closed. [Maintainer review](https://github.com/alpha-beta-eta/cordis-rocq/pull/6#issuecomment-7250107855) · [Draft reply](https://github.com/alpha-beta-eta/cordis-rocq/pull/6#issuecomment-7250322338) · [Proof follow-up](https://github.com/alpha-beta-eta/cordis-rocq/pull/6#issuecomment-7250630856)

The draft was updated over upstream `8a88372` using Rocq 9.1-compatible proof aliases.
Core, keys and errors built with Rocq 9.1.1 and OCaml 4.14.2. The three changed modules
passed independent kernel checks. The 17 bridge audits and 10 ledger audits closed.
[Compatibility commit](https://github.com/Wybxc/cordis-rocq/commit/7bf885460a5b09e728ea3e7012bf3ccc7363ab59) ·
[Upstream validation reply](https://github.com/alpha-beta-eta/cordis-rocq/pull/6#issuecomment-7251430007)

The maintainer requested a separate non-draft PR for the two completed exact-outcome
proof modules. [#11](https://github.com/alpha-beta-eta/cordis-rocq/pull/11) contains those
modules and the endpoint documentation. Its Core, keys and errors build and independent
kernel check passed with Rocq 9.1.1, and all six assumption audits closed. The draft
dropped the standalone ledger and its introductory documentation in `fc4f39e`. Its
three remaining native modules passed the same build and independent checks with 17
closed audits.
[Maintainer request](https://github.com/alpha-beta-eta/cordis-rocq/pull/6#issuecomment-7251428833) ·
[Response](https://github.com/alpha-beta-eta/cordis-rocq/pull/6#issuecomment-7251982555)

An accepted native run that uninstalls every fiber has exactly one release or leak record per journaled `IsAcq` token. The proof excludes duplicate outcomes and revival of a consumed undo token. It uses bounded bodies, total provisioning, well-behaved operations, uniform inverses and the contextual inverse compatibility of `StateInv.sinv_step`. This result establishes accounting for committed operations. [Exact outcome theorem](https://github.com/Wybxc/cordis-rocq/blob/faeb7e94abdc872cdb6f2e4bdf502528c4dde64f/errors/theories/ResourceExactness.v)

An earlier draft revision attached a fresh reservation ordinal to the original native Loading
episode. A matching live result still lands through the real `LStep` and records its
journal token. An accepted `LDivert` or `ORestart` detaches the old reservation. A late
success on that ordinal enables a compensation claim and a unique release or leak receipt,
with the native state unchanged. Checked examples exercise the native transitions and a
restart that reuses the fiber, capture, and allocator clock. Core, keys, and errors built
on Rocq 9.1.1, both native draft modules passed an independent kernel check, and the
27 remaining assumption audits closed. Host outcome authenticity, joint recovery, and
joint progress remain open.
[Reservation proof](https://github.com/Wybxc/cordis-rocq/blob/3e648a2f058953ddbd0c5d24bf9ec022d297cb3d/errors/theories/AsyncResourceReservation.v) ·
[Compensation follow-up](https://github.com/alpha-beta-eta/cordis-rocq/pull/6#issuecomment-7252160663)

The latest review accepts the native outcome accounting and asks for a
direct link to quiet retirement. In `c77f155`,
`autonomous_retirement_accounts_for_reservations` establishes accessibility
of the autonomous scheduler from an accepted prefix. At a reachable quiet
endpoint with retirement requested for every still-installed fiber, the
corollary derives that every fiber is uninstalled and applies
`settled_reservation_outcome` to the complete history. The documentation
states the host compensation premise for `Owed` and `Releasing`.
Core, errors, and keys compiled with Rocq 9.1.1 on integration with
`a3b26a8`. The new audit is closed and the module passed the kernel check.
The merge tree with `ea18b01` preserves the tested Core and errors inputs.
[Latest review](https://github.com/alpha-beta-eta/cordis-rocq/pull/6#issuecomment-7267706770) ·
[Revision and reply](https://github.com/alpha-beta-eta/cordis-rocq/pull/6#issuecomment-7275565864)

Downstream already checks the startup journal and late cleanup over admitted runtime traces. It projects a host cleanup outcome to `Resource.rstep` when the corresponding acquisition is the exact enabled managed undo. It also checks real SQLite and file acquisition order, stale completion, release, and old-request drain. These are step-level bridges and engineering evidence while the upstream calculus integration is open. [Startup accounting](../verification/rocq/StartupLifetime.v) · [Structured startup fixtures](../verification/conformance/structured-startup-evidence.mjs)

## #7 Optional view failure

The maintainer confirmed the composition of `Optional` with `ViewFail` and `Superseded`. The revision built with Core and errors and all 12 assumption audits closed. Upstream merged #7 as `4c9c199b8f2f33149b84a76a589d9f5dd43d2e82`, adding `OptionalViewFail.v` and `OptionalViewFailExamples.v`. [Maintainer review](https://github.com/alpha-beta-eta/cordis-rocq/pull/7#issuecomment-7249986404) · [Upstream merge](https://github.com/alpha-beta-eta/cordis-rocq/commit/4c9c199b8f2f33149b84a76a589d9f5dd43d2e82)

Downstream commit `c01905a` selected `740a0a4c7ae669aaf938847545d784f4ef85e2a5`, a descendant containing #7, and updated the submodule and lock together. The checked full-view retry invokes `OptionalViewFail.clear_failure` instead of rebuilding the refresh and clear step locally. The bridge uses upstream lemmas to establish the native Optional reset, retention of the historical failure view, and a changed capture on a subsequent accepted Begin. The downstream Scoped snapshot, physical generation correspondence, asynchronous startup and joint replay checks still establish their own premises. A full combined Scoped, Optional and Failure execution refinement remains open. Downstream commit `c01905a` passed the full verification gate with the coupled DSH replay, plus build, lint, format, type checks, and all 120 integration tests. Package tests and workspace-external installation also passed. Scoped optional-failure replay checked 428 direct events, seven saved views, and six refused retry probes. [Downstream commit](https://github.com/Wybxc/cordis-lint/commit/c01905a8ce62494ad162cce01e6d3d03331f59b1) · [Upstream module at the pin](https://github.com/alpha-beta-eta/cordis-rocq/blob/740a0a4c7ae669aaf938847545d784f4ef85e2a5/errors/theories/OptionalViewFail.v) · [Scoped bridge](../verification/rocq/ScopedOptionalFailureLabels.v) · [Runtime evidence](../verification/conformance/scoped-optional-failure-evidence.mjs)

## #8 Invocation lifetime

The maintainer accepted atomic `IReact` plus `LBegin` for the reaction-parent profile,
with recovery, termination and the checked pins projected to native Intersect. The next
review asked to keep the standalone ledger downstream and add a forced retirement
outcome to the calculus.
[Original review](https://github.com/alpha-beta-eta/cordis-rocq/pull/8#issuecomment-7250108156) ·
[Expiry review](https://github.com/alpha-beta-eta/cordis-rocq/pull/8#issuecomment-7251431330)

An earlier draft revision recorded `Confirm` and `Expire` separately. Both perform the same
checked native `ODispose`. Expiry needs a closing reaction owner or an exact captured
provider that is closing. Atomic admission also checks those endpoints, including a
provider that has received `ODispose` while native Core still exposes it as Active.
[Native admission and expiry](https://github.com/Wybxc/cordis-rocq/blob/7999cf85bd63dcb3f4641bddb11acbef2ba362f2/theories/Ext/InvocationIntersect.v)

An admitted scope has exactly one terminal record once all fibers are unloaded.
Under the existing body bounds and rank assumptions, every autonomous lifecycle and
expiry sequence terminates. A scheduler-quiet endpoint excludes unsettled scopes that
block a requested retirement. A healthy pending scope can remain. Until either terminal
outcome, the pin theorem retains the child, its exact view, and its physical providers.
Owner teardown still depends on native child removal.
[Outcome proof](https://github.com/Wybxc/cordis-rocq/blob/7999cf85bd63dcb3f4641bddb11acbef2ba362f2/theories/Ext/InvocationOutcomes.v) ·
[Scheduler proof](https://github.com/Wybxc/cordis-rocq/blob/7999cf85bd63dcb3f4641bddb11acbef2ba362f2/theories/Ext/InvocationScheduler.v) ·
[Physical hold proof](https://github.com/Wybxc/cordis-rocq/blob/7999cf85bd63dcb3f4641bddb11acbef2ba362f2/theories/Ext/InvocationHolds.v)

Core, keys, and errors built over `8a88372` under Rocq 9.1.1 and OCaml 4.14.2. All five
invocation modules passed recursive kernel checks and all 35 audit commands closed.
The proof applies to native lifecycle steps. A host that implements forced disposal
must arrange revocation or fencing of application work. General dispatch and nesting
remain open.
[Upstream validation reply](https://github.com/alpha-beta-eta/cordis-rocq/pull/8#issuecomment-7251760427)

The latest review found a pending scope whose native body fails while
its owner and captured providers remain open. In `0f1c1e7`, the scope's
own closing lifetime enables `Expire`. The executable example reaches
`LUnloaded` and `LRemove` without `Confirm`. The schedule corollary
`lifecycle_and_expiry_drain` proves accessibility and excludes disposed
and Unloading fibers at any reachable quiet endpoint. The scheduler
relation excludes external inputs. Nested examples accept a current
outer capture and refuse a stale one. The docs describe immediate expiry
and graceful confirmation and retain the host's obligation to revoke or
fence work when using expiry. The branch integrated with `ea18b01` builds
Core, errors, and keys on Rocq 9.1.1 and 9.3.0. Recursive kernel checks
passed and all 44 invocation audits closed.
[Latest review](https://github.com/alpha-beta-eta/cordis-rocq/pull/8#issuecomment-7267707269) ·
[Revision and reply](https://github.com/alpha-beta-eta/cordis-rocq/pull/8#issuecomment-7275588752)

Downstream invocation and joint replay check actual call tokens, pinned generations,
child work, acknowledgments and cleanup. The `represented_pin_blocks_intersect_unload`
bridge covers a distinct installed fiber that retains the pinned binding under the
Intersect ownership premises.
[Invocation bridge](../verification/rocq/InvocationLifetime.v) ·
[Replay](../verification/rocq/InvocationReplay.v) ·
[Runtime call sequence](../verification/conformance/invocation.mjs)

## Shared integration questions

The #6 and #8 studies should use the same ownership story. An Intersect invocation keeps its actual captured bindings until acknowledgment. An acquisition must attach its pending outcome and cleanup obligation to that lifetime, including when close or cancellation arrives first. Core recovery should account for managed effects that actually occurred. The host conditions for progress should state which jobs and drivers settle, how much input and nested work can be admitted, and which enabled cleanup steps the scheduler eventually takes.

The #1 documentation cites #2 as an alternative for direct recovery. PR #6 uses the outcome theorem from merged PR #11. PR #8 adds no dependency on PR #6. The current #6 and #8 revisions merge together with `ea18b01` without conflicts. At the earlier review, all six branch tips had clean merge trees with upstream `87c8ef0` and with one another. The cumulative merge of those revisions compiled all 90 entries in the Core, keys, and errors project lists with Rocq 9.3.0. The initial #1 and #2 tips added modules at the same point in `_CoqProject`. The #2 follow-up places its registration after `ContribOrder.v`. The combined #1 and #2 tree keeps both registrations and passed Core, keys and errors builds, the 16 TokenContrib audits, and the TokenContrib kernel check.

When a PR merges, check the new upstream pin against the downstream theorem mapping and regression suite before reusing its result. [Research status](research-status.md) · [Verification guide](../verification/README.md)
