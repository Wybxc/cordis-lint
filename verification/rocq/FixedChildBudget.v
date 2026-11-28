(** Finite per-child work from the first actual capture. *)
From Stdlib Require Import List PeanoNat Lia.
Require DirectLifecycle DirectOwnership DirectTableDomain DirectAttemptFrames DirectChildBeginBudget
  FixedChildViews FixedChildClose FixedChildRetry RootAttemptCause.
Import ListNotations.

Module FixedChildStartBudget.
Module D := DirectLifecycle.DirectReplay.
Module O := DirectOwnership.Ownership.
Module K := DirectTableDomain.DirectTableKeys.
Module B := DirectChildBeginBudget.ChildBeginBudget.
Module H := DirectAttemptFrames.DemandFrame.

Lemma no_matching_prefix_precedes_every_matching_begin
    id first rest history generation view suffix :
  Forall (B.no_begin_for id) first ->
  first ++ rest = history ++ D.Begin id generation view :: suffix ->
  exists tail, history = first ++ tail.
Proof.
  intros Initial. revert history. induction Initial as [|head prior Clear Empty IH]; intros history Same.
  - now exists history.
  - destruct history as [|start history].
    + cbn [app] in Same. injection Same as Head Tail.
      exfalso. exact (Clear _ _ Head).
    + cbn [app] in Same. injection Same as Heads Tail.
      destruct (IH _ Tail) as (later & Shape). exists later. cbn [app]. now rewrite Heads, Shape.
Qed.

Theorem first_fixed_child_capture_bounds_accepted_starts
    word last initial_history initial_generation initial_view initial_suffix start started id child parent declaration :
  D.run_checked D.initial word = Some last ->
  word = initial_history ++ D.Begin id initial_generation initial_view :: initial_suffix ->
  B.captures_of id initial_history = [] ->
  D.run_checked D.initial initial_history = Some start ->
  D.next start (D.Begin id initial_generation initial_view) = Some started ->
  D.get (D.instances start) id = Some child -> D.parent_generation child = Some parent ->
  D.definition_of start child = Some declaration ->
  FixedChildViews.ChildView.shares_immediate_private_lanes start parent declaration ->
  length (B.captures_of id word) <= S (length initial_view) /\
  length initial_view <= length (D.requirements declaration).
Proof.
  intros Run Word NoEarlier History First Located Parent Declared Private.
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as InitialInv.
  assert (StartActive : D.active_id start parent = true).
  { eapply FixedChildClose.ChildCloseFrame.accepted_child_begin_requires_active_parent; eassumption. }
  assert (Shrinks : B.successive_capture_shrink id word).
  { intros prefix old_view old_generation gap new_view new_generation suffix before midstart midend resumed
      Decompose AcceptedPrefix Begin Gap NoOther Again.
    assert (NoEarlierBegin : Forall (B.no_begin_for id) initial_history).
    { now apply B.empty_captures_have_no_matching_begins. }
    assert (SameWord : initial_history ++ D.Begin id initial_generation initial_view :: initial_suffix =
      prefix ++ (D.Begin id old_generation old_view :: gap ++ D.Begin id new_generation new_view :: suffix)).
    { now rewrite <- Word. }
    destruct (no_matching_prefix_precedes_every_matching_begin _ _ _ _ _ _ _ NoEarlierBegin SameWord)
      as (earlier & Earlier).
    assert (ToBefore : D.run_checked start earlier = Some before).
    { eapply RootAttemptCause.RootAttempt.accepted_run_append_inverse; [exact History|]. now rewrite <- Earlier. }
    destruct (D.accepted_begin _ _ _ _ _ Begin) as (at_begin & _ & AtBegin & _).
    destruct (H.extant_instance_keeps_component_and_placement _ _ _ _ _ _ InitialInv ToBefore Located AtBegin)
      as [Component Placement].
    assert (SameParent : D.parent_generation at_begin = Some parent) by (unfold D.parent_generation in *; now rewrite Placement).
    assert (NowActive : D.active_id before parent = true).
    { eapply FixedChildClose.ChildCloseFrame.accepted_child_begin_requires_active_parent; eassumption. }
    assert (SameDeclaration : D.definition_of before at_begin = Some declaration).
    { destruct (K.accepted_run_has_unique_keys _ _ History) as [Instances Episodes].
      pose proof (proj2 (K.accepted_run_preserves_tables _ _ _ ToBefore Instances Episodes)) as Extends.
      unfold D.definition_of in *. rewrite Component. now apply Extends. }
    assert (StillPrivate : FixedChildViews.ChildView.shares_immediate_private_lanes before parent declaration).
    { intros future dep Future Member Local.
      unfold D.active_id in StartActive, NowActive.
      destruct (D.episode_at start parent) as [old|] eqn:Old; [|discriminate].
      rewrite Future in NowActive.
      apply (FixedChildViews.ChildView.active_parent_keeps_immediate_private_bindings _ _ _ _ _ _
        (D.service dep) InitialInv ToBefore Old Future StartActive NowActive).
      exact (Private old dep Old Member Local). }
    exact (proj2 (FixedChildRetry.ChildRetry.successive_fixed_child_attempts_strictly_shrink
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ AcceptedPrefix AtBegin SameParent SameDeclaration StillPrivate
      Begin Gap NoOther Again)). }
  pose proof (B.accepted_begins_within_first_capture _ _ _ Run Shrinks) as Bound.
  assert (Head : B.captures_of id word = initial_view :: B.captures_of id initial_suffix).
  { rewrite Word. unfold B.captures_of in *. rewrite flat_map_app, NoEarlier.
    cbn [flat_map B.capture_of app]. now rewrite Nat.eqb_refl. }
  cbn zeta in Bound. rewrite Head in Bound. rewrite Head. split; [exact Bound|].
  destruct (B.accepted_begin_capture_within_declaration _ _ _ _ _ First)
    as (actual & actual_declaration & Actual & DeclLookup & Size).
  assert (actual = child) by congruence. subst actual.
  assert (actual_declaration = declaration) by congruence. now subst actual_declaration.
Qed.

End FixedChildStartBudget.
Print Assumptions FixedChildStartBudget.first_fixed_child_capture_bounds_accepted_starts.
