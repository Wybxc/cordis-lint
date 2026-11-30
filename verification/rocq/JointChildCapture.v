(** Compare the captured views of a physical child in the accepted joint
    chronology, keeping its parent generation and private workspace fixed. *)
From Stdlib Require Import List.
Require JointDirectProjection FixedChildViews FixedChildRetry DirectChildBeginBudget FixedChildBudget.
Import ListNotations.


Module JointChildViews.
Module P := JointDirectProjection.DirectProjection.
Module J := P.J.
Module D := P.D.
Module X := P.X.
Module Joined := P.Joined.

Theorem accepted_child_starts_under_one_parent_cannot_gain_bindings
    history s started middle resumed id child old_generation new_generation parent old_view new_view between :
  X.run Joined.adapter Joined.initial history = Some s ->
  D.get (D.instances (J.direct (X.base s))) id = Some child ->
  D.parent_generation child = Some parent ->
  X.next Joined.adapter s (X.Lifecycle (J.Lifecycle (D.Begin id old_generation old_view))) = Some started ->
  X.run Joined.adapter started between = Some middle ->
  X.next Joined.adapter middle (X.Lifecycle (J.Lifecycle (D.Begin id new_generation new_view))) = Some resumed ->
  FixedChildViews.ChildView.ViewSubsequence new_view old_view /\
  (new_view <> old_view -> length new_view < length old_view).
Proof.
  intros History Located Parent Begin Between Again.
  pose proof (P.accepted_chronology_projects_exact_direct_run _ _ _ History) as DirectHistory.
  pose proof (P.chronological_step_keeps_exact_direct_state _ _ _ Begin) as DirectBegin.
  pose proof (P.accepted_chronology_projects_exact_direct_run _ _ _ Between) as DirectBetween.
  pose proof (P.chronological_step_keeps_exact_direct_state _ _ _ Again) as DirectAgain.
  exact (FixedChildViews.ChildView.actual_fixed_parent_child_starts_cannot_add_capture_bindings
    _ _ _ _ _ _ _ _ _ _ _ _ _
    DirectHistory Located Parent DirectBegin DirectBetween DirectAgain).
Qed.

Theorem accepted_successive_child_starts_under_one_parent_strictly_shrink
    history s started middle resumed id child old_generation new_generation parent old_view new_view between :
  X.run Joined.adapter Joined.initial history = Some s ->
  D.get (D.instances (J.direct (X.base s))) id = Some child ->
  D.parent_generation child = Some parent ->
  X.next Joined.adapter s (X.Lifecycle (J.Lifecycle (D.Begin id old_generation old_view))) = Some started ->
  X.run Joined.adapter started between = Some middle ->
  Forall (fun action => forall g v, action <> D.Begin id g v) (P.only_direct between) ->
  X.next Joined.adapter middle (X.Lifecycle (J.Lifecycle (D.Begin id new_generation new_view))) = Some resumed ->
  FixedChildViews.ChildView.ViewSubsequence new_view old_view /\ length new_view < length old_view.
Proof.
  intros History Located Parent Begin Between NoBegin Again.
  exact (FixedChildRetry.ChildRetry.successive_fixed_child_attempts_strictly_shrink
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (P.accepted_chronology_projects_exact_direct_run _ _ _ History)
    Located Parent (P.chronological_step_keeps_exact_direct_state _ _ _ Begin)
    (P.accepted_chronology_projects_exact_direct_run _ _ _ Between) NoBegin
    (P.chronological_step_keeps_exact_direct_state _ _ _ Again)).
Qed.

Theorem first_joint_child_capture_bounds_all_its_accepted_starts
    word last history s started id child declaration generation parent captured tail :
  X.run Joined.adapter Joined.initial word = Some last ->
  word = history ++ X.Lifecycle (J.Lifecycle (D.Begin id generation captured)) :: tail ->
  DirectChildBeginBudget.ChildBeginBudget.captures_of id (P.only_direct history) = [] ->
  X.run Joined.adapter Joined.initial history = Some s ->
  X.next Joined.adapter s (X.Lifecycle (J.Lifecycle (D.Begin id generation captured))) = Some started ->
  D.get (D.instances (J.direct (X.base s))) id = Some child ->
  D.parent_generation child = Some parent ->
  D.definition_of (J.direct (X.base s)) child = Some declaration ->
  length (DirectChildBeginBudget.ChildBeginBudget.captures_of id (P.only_direct word)) <= S (length captured) /\
  length captured <= length (D.requirements declaration).
Proof.
  intros Run Word First History Begin Located Parent Declared.
  assert (Projection : P.only_direct word =
    P.only_direct history ++ D.Begin id generation captured :: P.only_direct tail).
  { rewrite Word. unfold P.only_direct at 1. rewrite flat_map_app. reflexivity. }
  pose proof (P.accepted_chronology_projects_exact_direct_run _ _ _ Run) as DirectRun.
  pose proof (P.accepted_chronology_projects_exact_direct_run _ _ _ History) as DirectHistory.
  pose proof (P.chronological_step_keeps_exact_direct_state _ _ _ Begin) as DirectBegin.
  exact (FixedChildBudget.FixedChildStartBudget.first_fixed_child_capture_bounds_accepted_starts
    _ _ _ _ _ _ _ _ _ _ _ _
    DirectRun Projection First DirectHistory DirectBegin Located Parent Declared).
Qed.

(** Charge retries in the joint chronology to the local optional slots
    captured at the first ordinary Begin of the physical child. *)
Theorem first_joint_child_capture_bounds_starts_by_local_optionals
    word last history s started id child declaration generation parent captured tail :
  X.run Joined.adapter Joined.initial word = Some last ->
  word = history ++ X.Lifecycle (J.Lifecycle (D.Begin id generation captured)) :: tail ->
  DirectChildBeginBudget.ChildBeginBudget.captures_of id (P.only_direct history) = [] ->
  X.run Joined.adapter Joined.initial history = Some s ->
  X.next Joined.adapter s (X.Lifecycle (J.Lifecycle (D.Begin id generation captured))) = Some started ->
  D.get (D.instances (J.direct (X.base s))) id = Some child ->
  D.parent_generation child = Some parent ->
  D.definition_of (J.direct (X.base s)) child = Some declaration ->
  exists local_capture,
    D.resolve_requirements (J.direct (X.base s)) (Some parent)
      (filter FixedChildViews.ChildView.local_optional (D.requirements declaration)) = Some local_capture /\
    length (DirectChildBeginBudget.ChildBeginBudget.captures_of id (P.only_direct word)) <= S (length local_capture) /\
    length local_capture <= length (filter FixedChildViews.ChildView.local_optional (D.requirements declaration)).
Proof.
  intros Run Word First History Begin Located Parent Declared.
  assert (Projection : P.only_direct word =
    P.only_direct history ++ D.Begin id generation captured :: P.only_direct tail).
  { rewrite Word. unfold P.only_direct at 1. rewrite flat_map_app. reflexivity. }
  exact (FixedChildBudget.FixedChildStartBudget.first_fixed_child_capture_bounds_starts_by_local_optionals
    _ _ _ _ _ _ _ _ _ _ _ _
    (P.accepted_chronology_projects_exact_direct_run _ _ _ Run) Projection First
    (P.accepted_chronology_projects_exact_direct_run _ _ _ History)
    (P.chronological_step_keeps_exact_direct_state _ _ _ Begin) Located Parent Declared).
Qed.

End JointChildViews.
Print Assumptions JointChildViews.accepted_child_starts_under_one_parent_cannot_gain_bindings.
Print Assumptions JointChildViews.accepted_successive_child_starts_under_one_parent_strictly_shrink.
Print Assumptions JointChildViews.first_joint_child_capture_bounds_all_its_accepted_starts.
Print Assumptions JointChildViews.first_joint_child_capture_bounds_starts_by_local_optionals.
