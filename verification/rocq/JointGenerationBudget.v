(** Reads generation phase and allocation changes from the same
    chronological replay that checks the managed projection. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require JointDirectProjection ReactiveCutJoint DirectGenerationBudget.
Import ListNotations.

Module ChronologicalGenerationBudget.
Module P := JointDirectProjection.DirectProjection.
Module Joined := P.Joined.
Module J := Joined.J.
Module X := Joined.X.
Module M := X.M.
Module D := Joined.D.
Module G := DirectGenerationBudget.DirectBudget.
Module Bound := ReactiveCutJoint.JointCutBound.
Module B := Bound.B.

Local Abbreviation Command := (@X.Command J.Command).

Definition actual_birth (action : Command) :=
  match action with X.Lifecycle (J.Lifecycle (D.Begin _ generation _)) => [generation] | _ => [] end.

Definition actual_begins (word : list Command) := flat_map actual_birth word.

Lemma direct_birth_matches_actual_action action :
  match P.direct_action action with Some command => G.birth command | None => [] end =
  actual_birth action.
Proof.
  destruct action; try reflexivity.
  - destruct command; cbn [P.direct_action P.physical_command P.direct_label J.plain_command];
      try reflexivity.
    destruct order_key; reflexivity.
  - destruct authority as [[alias member]|]; reflexivity.
Qed.

Lemma direct_births_match_actual_begins word :
  G.births (P.only_direct word) = actual_begins word.
Proof.
  induction word as [|action rest IH]; [reflexivity|].
  unfold G.births, P.only_direct, actual_begins in *. cbn [flat_map].
  rewrite flat_map_app, IH.
  pose proof (direct_birth_matches_actual_action action) as Birth.
  destruct (P.direct_action action); cbn [flat_map app] in *.
  - rewrite app_nil_r. now rewrite Birth.
  - now rewrite <- Birth.
Qed.

Lemma direct_source_matches_actual_action action :
  match P.direct_action action with Some command => G.physical_cut_label command | None => 0 end =
  B.physical_source Joined.adapter action.
Proof.
  destruct action; try reflexivity.
  - destruct command; cbn [P.direct_action P.physical_command P.direct_label J.plain_command
      B.physical_source Joined.adapter X.physical_label Joined.physical_label]; reflexivity.
  - destruct authority as [[alias member]|]; reflexivity.
Qed.

Lemma direct_sources_match_actual_sources word :
  G.physical_cut_count (P.only_direct word) = B.actual_sources Joined.adapter word.
Proof.
  induction word as [|action rest IH]; [reflexivity|].
  unfold P.only_direct in *. cbn [flat_map B.actual_sources].
  pose proof (direct_source_matches_actual_action action) as Source.
  destruct (P.direct_action action); cbn [app G.physical_cut_count] in *; lia.
Qed.

Theorem accepted_chronological_trace_records_actual_begins word after :
  X.run Joined.adapter Joined.initial word = Some after ->
  D.used_generations (J.direct (X.base after)) = rev (actual_begins word) /\
  NoDup (actual_begins word).
Proof.
  intro Trace. apply P.accepted_chronology_projects_exact_direct_run in Trace.
  pose proof (G.accepted_run_records_each_begin_exactly_once _ _ _ Trace) as [History Unique].
  rewrite direct_births_match_actual_begins in History.
  change (D.used_generations (J.direct (X.base after)) = rev (actual_begins word) ++ []) in History.
  rewrite app_nil_r in History. split; [exact History|].
  rewrite <- (rev_involutive (actual_begins word)).
  apply NoDup_rev. rewrite <- History. apply Unique. constructor.
Qed.

Theorem accepted_chronological_sources_at_most_twice_begins word after :
  X.run Joined.adapter Joined.initial word = Some after ->
  B.actual_sources Joined.adapter word <= 2 * length (actual_begins word).
Proof.
  intros Trace. rewrite <- direct_sources_match_actual_sources, <- direct_births_match_actual_begins.
  apply G.actual_direct_cut_commands_at_most_twice_begins with (after := J.direct (X.base after)).
  now apply P.accepted_chronology_projects_exact_direct_run in Trace.
Qed.

Theorem accepted_joint_endpoint_bounds_grouped_attempts_by_physical_begins word after sealed watch :
  X.run Joined.adapter Joined.initial word = Some after ->
  X.next Joined.adapter after (X.Lifecycle J.JointComplete) = Some sealed ->
  length (B.R.attempts_at watch (B.managed_word word)) <= 2 * length (actual_begins word).
Proof.
  intros Trace Complete.
  pose proof (Bound.accepted_joint_endpoint_bounds_grouped_attempts _ _ _ watch Trace Complete) as Cuts.
  pose proof (accepted_chronological_sources_at_most_twice_begins _ _ Trace) as Sources. lia.
Qed.

End ChronologicalGenerationBudget.

Print Assumptions ChronologicalGenerationBudget.accepted_chronological_trace_records_actual_begins.
Print Assumptions ChronologicalGenerationBudget.accepted_chronological_sources_at_most_twice_begins.
Print Assumptions ChronologicalGenerationBudget.accepted_joint_endpoint_bounds_grouped_attempts_by_physical_begins.
