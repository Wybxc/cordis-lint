(** Finite per-child work from the first actual capture. *)
From Stdlib Require Import List PeanoNat Lia.
Require DirectLifecycle DirectOwnership DirectAttemptFrames DirectChildBeginBudget
  DirectSpawnBudget FixedChildViews FixedChildRetry RootAttemptCause.
Import ListNotations.

Module FixedChildStartBudget.
Module D := DirectLifecycle.DirectReplay.
Module O := DirectOwnership.Ownership.
Module B := DirectChildBeginBudget.ChildBeginBudget.
Module H := DirectAttemptFrames.DemandFrame.
Module V := FixedChildViews.ChildView.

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

Lemma fixed_child_trace_shrinks
    word initial_history initial_generation initial_view initial_suffix start id child parent :
  word = initial_history ++ D.Begin id initial_generation initial_view :: initial_suffix ->
  B.captures_of id initial_history = [] ->
  D.run_checked D.initial initial_history = Some start ->
  D.get (D.instances start) id = Some child -> D.parent_generation child = Some parent ->
  B.successive_capture_shrink id word.
Proof.
  intros Word NoEarlier History Located Parent.
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as InitialInv.
  intros prefix old_view old_generation gap new_view new_generation suffix before midstart midend resumed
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
  exact (proj2 (FixedChildRetry.ChildRetry.successive_fixed_child_attempts_strictly_shrink
    _ _ _ _ _ _ _ _ _ _ _ _ _ AcceptedPrefix AtBegin SameParent Begin Gap NoOther Again)).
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
  length (B.captures_of id word) <= S (length initial_view) /\
  length initial_view <= length (D.requirements declaration).
Proof.
  intros Run Word NoEarlier History First Located Parent Declared.
  pose proof (fixed_child_trace_shrinks _ _ _ _ _ _ _ _ _ Word NoEarlier History Located Parent) as Shrinks.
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

Lemma fixed_child_capture_chain_has_budget_above floor first rest :
  B.shrinking_captures (first :: rest) ->
  Forall (fun captured => floor <= length captured) (first :: rest) ->
  length (first :: rest) <= S (length first - floor).
Proof.
  revert first. induction rest as [|next tail IH]; intros first Shrinks Floors;
    [cbn [length]; lia|].
  cbn [B.shrinking_captures] in Shrinks. destruct Shrinks as [Decrease Further].
  inversion Floors as [| ? ? FirstFloor LaterFloors].
  inversion LaterFloors as [| ? ? NextFloor ?].
  specialize (IH _ Further LaterFloors). cbn [length] in *. lia.
Qed.

(** Only present local optional slots can be lost between consecutive ordinary
    starts of the same physical child of a fixed parent generation. *)
Theorem first_fixed_child_capture_bounds_starts_by_local_optionals
    word last initial_history initial_generation initial_view initial_suffix start started id child parent declaration :
  D.run_checked D.initial word = Some last ->
  word = initial_history ++ D.Begin id initial_generation initial_view :: initial_suffix ->
  B.captures_of id initial_history = [] ->
  D.run_checked D.initial initial_history = Some start ->
  D.next start (D.Begin id initial_generation initial_view) = Some started ->
  D.get (D.instances start) id = Some child -> D.parent_generation child = Some parent ->
  D.definition_of start child = Some declaration ->
  exists local_capture,
    D.resolve_requirements start (Some parent)
      (filter V.local_optional (D.requirements declaration)) = Some local_capture /\
    length (B.captures_of id word) <= S (length local_capture) /\
    length local_capture <= length (filter V.local_optional (D.requirements declaration)).
Proof.
  intros Run Word NoEarlier History First Located Parent Declared.
  pose proof (fixed_child_trace_shrinks _ _ _ _ _ _ _ _ _ Word NoEarlier History Located Parent) as Shrink.
  assert (Chain : B.shrinking_captures (B.captures_of id word)).
  { apply B.shrinking_captures_from_adjacent. intros prior earlier later tail Listed.
    exact (B.accepted_projected_neighbors_shrink id word last prior earlier later tail Run Shrink Listed). }
  assert (Head : B.captures_of id word = initial_view :: B.captures_of id initial_suffix).
  { rewrite Word. unfold B.captures_of in *. rewrite flat_map_app, NoEarlier.
    cbn [flat_map B.capture_of app]. now rewrite Nat.eqb_refl. }
  rewrite Head in Chain.
  apply D.accepted_begin in First as Validate.
  destruct Validate as (actual & row & At & Decl & Resolved & _).
  rewrite Located in At. injection At as <-. rewrite Declared in Decl. injection Decl as <-.
  unfold D.compute_view in Resolved. rewrite Declared, Parent in Resolved. cbn [D.then_check] in Resolved.
  destruct (D.active_id start parent); [|discriminate].
  apply V.resolved_requirement_partition with (test := V.local_optional) in Resolved.
  destruct Resolved as (local_capture & fixed & FirstLocal & FirstFixed & Size).
  assert (Floors : Forall (fun view => length fixed <= length view)
      (initial_view :: B.captures_of id initial_suffix)).
  { constructor; [lia|]. apply Forall_forall. intros view Captured.
    apply in_split in Captured as (left & right & Listed).
    apply B.split_at_projected_capture in Listed as (prefix & generation & suffix & Split & _).
    assert (SuffixRun : D.run_checked started initial_suffix = Some last).
    { rewrite Word in Run.
      pose proof (RootAttemptCause.RootAttempt.accepted_run_append_inverse _ _ _ _ _ History Run) as TailRun.
      cbn [D.run_checked] in TailRun. now rewrite First in TailRun. }
    rewrite Split in SuffixRun.
    apply DirectSpawnBudget.SpawnBudget.accepted_prefix_split in SuffixRun as (middle & Prefix & Tail).
    cbn [D.run_checked] in Tail.
    destruct (D.next middle (D.Begin id generation view)) as [later|] eqn:Begin; [|discriminate].
    destruct (V.accepted_fixed_parent_begins_preserve_fixed_capture
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ History Located Parent Declared First Prefix Begin)
      as (_ & same_fixed & same_local & new_local & SameFixed & _ & _ & _ & LaterSize).
    rewrite FirstFixed in SameFixed. injection SameFixed as <-. lia. }
  pose proof (fixed_child_capture_chain_has_budget_above _ _ _ Chain Floors) as Bound.
  rewrite Size in Bound. rewrite Nat.add_sub in Bound.
  exists local_capture. rewrite Head. repeat split; try assumption.
  eapply B.resolved_view_within_requirements; eassumption.
Qed.

End FixedChildStartBudget.
Print Assumptions FixedChildStartBudget.first_fixed_child_capture_bounds_accepted_starts.
Print Assumptions FixedChildStartBudget.first_fixed_child_capture_bounds_starts_by_local_optionals.
