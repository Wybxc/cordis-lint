(** Extract the joint checker and its source-authority transition together. *)
Require Import JointLifecycle.
Require HostIngress HostResourceExit.
Require SourceScopeRefinement ReactionReplay ReactionStartupReplay ReactionPublication ReactionRetirement.
Require OrderedContinuationHistory OrderedSourceMarks.
Require Import RetirementScheduling.
Require CheckedRetirementProfile RetirementBarrier RoutingBlockParser.
Require Import DirectScopedBegin.
Require DirectScopedPremises DirectScopedEndpoint DirectScopedAgreement CatalogRunTransport CatalogOptionalEndpoint.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From Stdlib Require Import PeanoNat.

Require SourceForkMarks ProviderForkMarks.

Module SourceAttemptWire.
Definition Position := (nat * nat * nat * nat)%type.
Definition position_eq : forall a b : Position, {a = b} + {a <> b}.
Proof. repeat first [apply Nat.eq_dec | decide equality]. Defined.

Definition site script start_line start_column end_line end_column :=
  @OrderedSourceMarks.MarkedOrdered.site nat Position script (start_line, start_column, end_line, end_column).
Definition path := @OrderedSourceMarks.MarkedOrdered.path nat Position.
Definition candidate := @OrderedSourceMarks.MarkedOrdered.source_pair nat Position.
Definition mark forward request index call work registration origin observed :=
  @OrderedSourceMarks.MarkedOrdered.mark nat Position (if forward : bool then OrderedSourceMarks.MarkedOrdered.Forward else OrderedSourceMarks.MarkedOrdered.Refusal)
    (OrderedSourceMarks.MarkedOrdered.frame request index call work) registration origin observed.
Definition first := @OrderedSourceMarks.MarkedOrdered.before_first nat Position Nat.eq_dec position_eq.
Definition refusal := @OrderedSourceMarks.MarkedOrdered.before_refusal nat Position Nat.eq_dec position_eq.
Definition fork_anchor := @SourceForkMarks.MarkedFork.anchor nat Position.
Definition fork_mark := @SourceForkMarks.MarkedFork.mark nat Position.
Definition fork := @SourceForkMarks.MarkedFork.marked_fork nat Position Nat.eq_dec position_eq.
Definition provider_origin := ProviderForkMarks.ProviderFork.origin.
Definition provider_fork state origin parent work child observed_site observed_path
    anchor_parent anchor_site expected_path bindings receiver :=
  let synthetic := ProviderForkMarks.ProviderFork.provider_scope_origin origin in
  let anchor := fork_anchor anchor_parent anchor_site synthetic expected_path bindings receiver in
  let observed := fork_mark parent work child observed_site synthetic observed_path in
  @ProviderForkMarks.ProviderFork.marked_provider_fork nat Position Nat.eq_dec position_eq
    state origin anchor observed.
End SourceAttemptWire.

Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "joint_reference.ml" JointReplay.initial JointReplay.replay_one JointReplay.R.make_import
  JointReplay.R.fixed_catalog_order
  HostIngress.ExactIngress.check_capture HostIngress.ExactIngress.check_dispatch
  HostResourceExit.ExactResourceExit.check_invocation_release
  HostResourceExit.ExactResourceExit.check_startup_release
  OrderedContinuationHistory.OrderedHistory.observed_redemption
  SourceAttemptWire.site SourceAttemptWire.path SourceAttemptWire.candidate SourceAttemptWire.mark
  SourceAttemptWire.first SourceAttemptWire.refusal
  SourceAttemptWire.fork_anchor SourceAttemptWire.fork_mark SourceAttemptWire.fork
  SourceAttemptWire.provider_origin SourceAttemptWire.provider_fork
  DirectScopedBegin.initial DirectScopedBegin.replay_one DirectScopedBegin.observe
  DirectScopedBegin.binding_pid DirectScopedBegin.observed_binding DirectScopedBegin.observe_failure
  DirectScopedBegin.observe_optional_view
  DirectScopedPremises.DirectScopedPremises.manifest_total_provision
  DirectScopedPremises.DirectScopedPremises.manifest_ranked
  DirectScopedPremises.DirectScopedPremises.manifest_globals_inherited
  DirectScopedEndpoint.ScopedEndpoint.endpoint_certified DirectScopedEndpoint.ScopedEndpoint.endpoint_roots
  DirectScopedAgreement.DirectAgreement.endpoint_agreement_check
  CatalogRunTransport.CatalogTransport.manifest_extension
  CatalogOptionalEndpoint.CatalogOptional.endpoint_view_status
  CatalogOptionalEndpoint.CatalogOptional.optional_endpoint_check
  CatalogOptionalEndpoint.CatalogOptional.optional_endpoint_agreement_check
  ChronologicalReplay.initial ChronologicalReplay.replay_one
  PublicationReplay.initial PublicationReplay.timeline PublicationReplay.replay_one
  RetirementScheduling.initial RetirementScheduling.replay_one
  CheckedRetirementProfile.DrainProfile.event_drainb
  RetirementBarrier.RetirementBarrier.replay_one RoutingBlockParser.BlockParser.check_block
  SourceScopeRefinement.SourceFork.replay_source_fork
  ReactionReplay.ReactionCheck.initial ReactionStartupReplay.ReactionStartup.replay_one
  ReactionPublication.ReactionPublication.lift
  ReactionRetirement.ReactionRetirement.initial ReactionRetirement.ReactionRetirement.replay_one.
