(** Publication admission and drain receipts carry no additional lifecycle
    birth, source, cut, management-input or managed-attempt credit. *)
From Stdlib Require Import List Bool PeanoNat.
Require PublicationProjection JointRankedGenerationBound.
Import ListNotations.

Module PublicationWorkBounds.
Import JointLifecycle.
Import PublicationReplay.
Import PublicationProjection.ExpandedPublication.
Local Abbreviation Event := (@X.Command J.Command).
Local Abbreviation Word := (list Event).

Definition accepted_original s commands :=
  accepted_ordinary_word commands (replies (expand_replay s commands)).
Definition actual_word s commands := word (expand_replay s commands).
Definition direct_endpoint s commands :=
  J.direct (X.base (PublicationReplay.timeline (endpoint (expand_replay s commands)))).

Fixpoint tally (cost : Event -> nat) (word : Word) :=
  match word with [] => 0 | head :: rest => cost head + tally cost rest end.

Lemma tally_as_unit_reports cost word :
  length (flat_map (fun event => repeat tt (cost event)) word) = tally cost word.
Proof.
  induction word as [|head rest IH]; [reflexivity|].
  cbn [flat_map tally]. now rewrite length_app, repeat_length, IH.
Qed.

Lemma expanded_replay_preserves_neutral_tally cost s commands :
  (forall event, bookkeeping event -> cost event = 0) ->
  tally cost (actual_word s commands) = tally cost (accepted_original s commands).
Proof.
  intro Neutral.
  assert (Markers : forall event, bookkeeping event -> repeat tt (cost event) = []).
  { intros event Internal. now rewrite (Neutral event Internal). }
  pose proof (expanded_replay_preserves_neutral_observation
    (fun event => repeat tt (cost event)) Markers s commands) as Equal.
  pose proof (f_equal (@length unit) Equal) as Count.
  rewrite !tally_as_unit_reports in Count. exact Count.
Qed.

Theorem expanded_replay_preserves_exact_generation_births s commands :
  JointGenerationBudget.ChronologicalGenerationBudget.actual_begins (actual_word s commands) = JointGenerationBudget.ChronologicalGenerationBudget.actual_begins (accepted_original s commands).
Proof.
  unfold JointGenerationBudget.ChronologicalGenerationBudget.actual_begins. apply expanded_replay_preserves_neutral_observation.
  intros event Internal. destruct Internal; reflexivity.
Qed.

Lemma management_inputs_as_tally word :
  JointRankedGenerationBound.ChronologicalRankedGeneration.management_inputs word = tally (fun event => if JointRankedGenerationBound.ChronologicalRankedGeneration.management_input event then 1 else 0) word.
Proof.
  unfold JointRankedGenerationBound.ChronologicalRankedGeneration.management_inputs. induction word as [|head rest IH]; [reflexivity|].
  cbn [filter tally]. destruct (JointRankedGenerationBound.ChronologicalRankedGeneration.management_input head); cbn [length Nat.add]; now rewrite IH.
Qed.

Theorem expanded_replay_preserves_management_inputs s commands :
  JointRankedGenerationBound.ChronologicalRankedGeneration.management_inputs (actual_word s commands) = JointRankedGenerationBound.ChronologicalRankedGeneration.management_inputs (accepted_original s commands).
Proof.
  rewrite !management_inputs_as_tally. apply expanded_replay_preserves_neutral_tally.
  intros event Internal. destruct Internal; reflexivity.
Qed.

Lemma sources_as_tally word :
  ReactiveCutAutomatic.AutomaticCutBound.actual_sources Chron.adapter word = tally (ReactiveCutAutomatic.AutomaticCutBound.physical_source Chron.adapter) word.
Proof. induction word; cbn [ReactiveCutAutomatic.AutomaticCutBound.actual_sources tally]; [reflexivity|now rewrite IHword]. Qed.

Lemma cut_markers_as_tally word : ReactiveCutAutomatic.AutomaticCutBound.actual_cut_count word = tally ReactiveCutAutomatic.AutomaticCutBound.begin_count word.
Proof. induction word; cbn [ReactiveCutAutomatic.AutomaticCutBound.actual_cut_count tally]; [reflexivity|now rewrite IHword]. Qed.

Lemma end_markers_as_tally word : ReactiveCutAutomatic.AutomaticCutBound.actual_end_count word = tally ReactiveCutAutomatic.AutomaticCutBound.end_count word.
Proof. induction word; cbn [ReactiveCutAutomatic.AutomaticCutBound.actual_end_count tally]; [reflexivity|now rewrite IHword]. Qed.

Theorem expanded_replay_preserves_physical_sources_and_cut_markers s commands :
  ReactiveCutAutomatic.AutomaticCutBound.actual_sources Chron.adapter (actual_word s commands) =
    ReactiveCutAutomatic.AutomaticCutBound.actual_sources Chron.adapter (accepted_original s commands) /\
  ReactiveCutAutomatic.AutomaticCutBound.actual_cut_count (actual_word s commands) = ReactiveCutAutomatic.AutomaticCutBound.actual_cut_count (accepted_original s commands) /\
  ReactiveCutAutomatic.AutomaticCutBound.actual_end_count (actual_word s commands) = ReactiveCutAutomatic.AutomaticCutBound.actual_end_count (accepted_original s commands).
Proof.
  rewrite !sources_as_tally, !cut_markers_as_tally, !end_markers_as_tally.
  repeat split; apply expanded_replay_preserves_neutral_tally;
    intros event Internal; destruct Internal; reflexivity.
Qed.

Lemma attempts_app watch left right :
  ReactiveCutAutomatic.AutomaticCutBound.R.attempts_at watch (left ++ right) = ReactiveCutAutomatic.AutomaticCutBound.R.attempts_at watch left ++ ReactiveCutAutomatic.AutomaticCutBound.R.attempts_at watch right.
Proof.
  induction left as [|head rest IH]; [reflexivity|].
  cbn [app ReactiveCutAutomatic.AutomaticCutBound.R.attempts_at]. now destruct (ReactiveCutAutomatic.AutomaticCutBound.R.attempt_at watch head); cbn [app]; rewrite IH.
Qed.

Lemma attempts_as_reports watch word :
  ReactiveCutAutomatic.AutomaticCutBound.R.attempts_at watch (ReactiveCutAutomatic.AutomaticCutBound.managed_word word) =
  flat_map (fun action : Event => ReactiveCutAutomatic.AutomaticCutBound.R.attempts_at watch (ReactiveCutAutomatic.AutomaticCutBound.project action)) word.
Proof.
  unfold ReactiveCutAutomatic.AutomaticCutBound.managed_word. induction word as [|head rest IH]; [reflexivity|].
  cbn [flat_map]. now rewrite attempts_app, IH.
Qed.

Theorem expanded_replay_preserves_exact_managed_attempt_revisions s commands watch :
  ReactiveCutAutomatic.AutomaticCutBound.R.attempts_at watch (ReactiveCutAutomatic.AutomaticCutBound.managed_word (actual_word s commands)) =
  ReactiveCutAutomatic.AutomaticCutBound.R.attempts_at watch (ReactiveCutAutomatic.AutomaticCutBound.managed_word (accepted_original s commands)).
Proof.
  rewrite !attempts_as_reports. apply expanded_replay_preserves_neutral_observation.
  intros event Internal. destruct Internal; reflexivity.
Qed.

Theorem publication_replay_carries_ranked_physical_generation_bound commands catalog order inputs :
  DirectTableDomain.DirectTableKeys.subtable (D.declarations (direct_endpoint PublicationReplay.initial commands)) catalog ->
  RankedRootViews.RootViewRank.Realm.fixed_catalog_order catalog = Some order ->
  JointRankedGenerationBound.ChronologicalRankedGeneration.management_inputs (accepted_original PublicationReplay.initial commands) <= inputs ->
  length (JointGenerationBudget.ChronologicalGenerationBudget.actual_begins (accepted_original PublicationReplay.initial commands)) <=
    JointRankedGenerationBound.ChronologicalRankedGeneration.catalog_generation_limit catalog order inputs.
Proof.
  intros Catalog Order Inputs.
  rewrite <- expanded_replay_preserves_exact_generation_births.
  eapply JointRankedGenerationBound.ChronologicalRankedGeneration.accepted_chronological_prefix_bounds_physical_begins.
  - exact (expanded_replay_is_exact_chronological_execution PublicationReplay.initial commands).
  - exact Catalog.
  - exact Order.
  - now rewrite expanded_replay_preserves_management_inputs.
Qed.

Theorem publication_replay_carries_ranked_managed_attempt_bound commands catalog order inputs watch :
  DirectTableDomain.DirectTableKeys.subtable (D.declarations (direct_endpoint PublicationReplay.initial commands)) catalog ->
  RankedRootViews.RootViewRank.Realm.fixed_catalog_order catalog = Some order ->
  JointRankedGenerationBound.ChronologicalRankedGeneration.management_inputs (accepted_original PublicationReplay.initial commands) <= inputs ->
  length (ReactiveCutAutomatic.AutomaticCutBound.R.attempts_at watch (ReactiveCutAutomatic.AutomaticCutBound.managed_word (accepted_original PublicationReplay.initial commands))) <=
    2 * JointRankedGenerationBound.ChronologicalRankedGeneration.catalog_generation_limit catalog order inputs.
Proof.
  intros Catalog Order Inputs.
  rewrite <- expanded_replay_preserves_exact_managed_attempt_revisions.
  eapply JointRankedGenerationBound.ChronologicalRankedGeneration.accepted_chronological_prefix_bounds_grouped_attempts.
  - exact (expanded_replay_is_exact_chronological_execution PublicationReplay.initial commands).
  - exact Catalog.
  - exact Order.
  - now rewrite expanded_replay_preserves_management_inputs.
Qed.

Theorem completed_publication_replay_carries_cut_and_attempt_bounds commands sealed watch :
  PublicationReplay.next (endpoint (expand_replay PublicationReplay.initial commands))
    (PublicationReplay.Ordinary (X.Lifecycle J.JointComplete)) = Some sealed ->
  length (ReactiveCutAutomatic.AutomaticCutBound.R.attempts_at watch (ReactiveCutAutomatic.AutomaticCutBound.managed_word (accepted_original PublicationReplay.initial commands))) <=
    ReactiveCutAutomatic.AutomaticCutBound.actual_end_count (accepted_original PublicationReplay.initial commands) /\
  ReactiveCutAutomatic.AutomaticCutBound.actual_end_count (accepted_original PublicationReplay.initial commands) <= ReactiveCutAutomatic.AutomaticCutBound.actual_sources Chron.adapter
    (accepted_original PublicationReplay.initial commands).
Proof.
  intro Complete.
  pose proof (ordinary_accepted_projects_exact_chronological_step _ _ _ Complete) as Closed.
  pose proof (ReactiveCutJoint.JointCutBound.accepted_joint_endpoint_bounds_grouped_attempts _ _ _ watch
    (expanded_replay_is_exact_chronological_execution PublicationReplay.initial commands) Closed) as Bounds.
  change (length (ReactiveCutAutomatic.AutomaticCutBound.R.attempts_at watch
    (ReactiveCutAutomatic.AutomaticCutBound.managed_word (actual_word PublicationReplay.initial commands))) <=
    ReactiveCutAutomatic.AutomaticCutBound.actual_end_count (actual_word PublicationReplay.initial commands) /\
    ReactiveCutAutomatic.AutomaticCutBound.actual_end_count (actual_word PublicationReplay.initial commands) <=
    ReactiveCutAutomatic.AutomaticCutBound.actual_sources Chron.adapter (actual_word PublicationReplay.initial commands)) in Bounds.
  rewrite expanded_replay_preserves_exact_managed_attempt_revisions in Bounds.
  destruct (expanded_replay_preserves_physical_sources_and_cut_markers PublicationReplay.initial commands)
    as (Sources & _ & Cuts). now rewrite Sources, Cuts in Bounds.
Qed.

End PublicationWorkBounds.
Print Assumptions PublicationWorkBounds.expanded_replay_preserves_exact_generation_births.
Print Assumptions PublicationWorkBounds.expanded_replay_preserves_management_inputs.
Print Assumptions PublicationWorkBounds.expanded_replay_preserves_physical_sources_and_cut_markers.
Print Assumptions PublicationWorkBounds.expanded_replay_preserves_exact_managed_attempt_revisions.
Print Assumptions PublicationWorkBounds.publication_replay_carries_ranked_physical_generation_bound.
Print Assumptions PublicationWorkBounds.publication_replay_carries_ranked_managed_attempt_bound.
Print Assumptions PublicationWorkBounds.completed_publication_replay_carries_cut_and_attempt_bounds.
