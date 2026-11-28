From Stdlib Require Import List Bool PeanoNat Lia.
Require DirectAttemptFrames DirectLifecycle DirectOwnership DirectPhaseRank DirectGenerationBudget
  DirectChildAncestry FixedChildViews RootAttemptCause.
Import ListNotations.

Module ChildCloseFrame.
Module D := DirectLifecycle.DirectReplay.
Module O := DirectOwnership.Ownership.
Module P := DirectPhaseRank.PhaseRank.
Module G := DirectGenerationBudget.DirectBudget.

Lemma active_has_rank_three s g :
  O.invariant s -> D.active_id s g = true -> P.rank s g = 3.
Proof.
  intros Inv Active. unfold D.active_id in Active.
  destruct (D.episode_at s g) as [e|] eqn:At; [|discriminate].
  pose proof (O.generation_history _ Inv _ _ At) as Known. apply D.member_spec in Known.
  unfold P.rank, G.phase_at. rewrite Known, At.
  cbn [option_map].
  assert (Phase : D.phase e = D.Active).
  { unfold D.active in Active. destruct (D.phase e); discriminate || reflexivity. }
  now rewrite Phase.
Qed.

Lemma rank_three_is_active s g : P.rank s g = 3 -> D.active_id s g = true.
Proof.
  unfold P.rank, G.phase_at, D.active_id.
  destruct (D.member g (D.used_generations s)); [|discriminate].
  destruct (D.episode_at s g) as [e|]; [|discriminate].
  cbn [option_map]. destruct (D.phase e) eqn:Phase; cbn [P.index];
    try discriminate. unfold D.active. now rewrite Phase.
Qed.

Lemma active_at_both_ends_remains_active s prefix middle suffix after g :
  O.invariant s -> D.run_checked s prefix = Some middle -> D.run_checked middle suffix = Some after ->
  D.active_id s g = true -> D.active_id after g = true -> D.active_id middle g = true.
Proof.
  intros Inv Prefix Suffix ActiveEarlier ActiveLater.
  pose proof (O.accepted_run_preserves_exact_ownership _ _ _ Prefix Inv) as MidInv.
  pose proof (O.accepted_run_preserves_exact_ownership _ _ _ Suffix MidInv) as LaterInv.
  pose proof (active_has_rank_three _ _ Inv ActiveEarlier) as FirstRank.
  pose proof (active_has_rank_three _ _ LaterInv ActiveLater) as FinalRank.
  apply G.direct_run_has_generation_observations in Prefix, Suffix.
  pose proof (P.observed_run_keeps_monotone_generation_rank _ _ _ g Prefix).
  pose proof (P.observed_run_keeps_monotone_generation_rank _ _ _ g Suffix).
  apply rank_three_is_active. lia.
Qed.

Lemma accepted_child_begin_requires_active_parent s after id generation view child parent :
  D.get (D.instances s) id = Some child -> D.parent_generation child = Some parent ->
  D.next s (D.Begin id generation view) = Some after ->
  D.active_id s parent = true.
Proof.
  intros Located Parent Begin.
  apply D.accepted_begin in Begin as (checked & row & At & Declared & Capture & _).
  rewrite Located in At. injection At as <-.
  unfold D.compute_view in Capture. rewrite Declared, Parent in Capture.
  cbn [D.then_check] in Capture. destruct (D.active_id s parent); discriminate || reflexivity.
Qed.

Lemma marked_parent_cannot_be_active_later before after actor members word later parent :
  O.invariant before -> D.next before (D.Close actor members) = Some after ->
  D.run_checked after word = Some later -> In parent members -> D.active_id later parent = false.
Proof.
  intros Inv Close Tail Marked.
  pose proof (O.accepted_step_preserves_exact_ownership _ _ _ Close Inv) as InvAfter.
  pose proof (O.accepted_run_preserves_exact_ownership _ _ _ Tail InvAfter) as InvLater.
  pose proof (G.accepted_close_projection _ _ _ _ Close) as [_ [_ Write]].
  specialize (Write parent). cbn [G.advance_phase] in Write.
  apply D.member_spec in Marked. rewrite Marked in Write.
  unfold G.phase_at in Write. destruct (D.episode_at after parent) as [e|] eqn:At; [|discriminate].
  pose proof (O.generation_history _ InvAfter _ _ At) as Allocated.
  assert (Rank : P.rank after parent = 4).
  { apply D.member_spec in Allocated. unfold P.rank, G.phase_at. rewrite Allocated, At, Write. reflexivity. }
  destruct (D.active_id later parent) eqn:Active; [|reflexivity].
  pose proof (active_has_rank_three _ _ InvLater Active) as LaterRank.
  apply G.direct_run_has_generation_observations in Tail.
  pose proof (P.observed_run_keeps_monotone_generation_rank _ _ _ parent Tail). lia.
Qed.

Theorem successive_child_begins_have_a_self_headed_close
    history s first middle after id child parent old_generation new_generation old_view new_view between :
  D.run_checked D.initial history = Some s ->
  D.get (D.instances s) id = Some child -> D.parent_generation child = Some parent ->
  D.next s (D.Begin id old_generation old_view) = Some first ->
  D.run_checked first between = Some middle ->
  D.next middle (D.Begin id new_generation new_view) = Some after ->
  exists prefix members before_close after_close rest,
    between = prefix ++ D.Close old_generation members :: rest /\
    D.run_checked first prefix = Some before_close /\
    D.next before_close (D.Close old_generation members) = Some after_close /\
    In old_generation members /\ ~ In (D.Finish old_generation) prefix /\ In (D.Finish old_generation) rest.
Proof.
  intros History Located Parent Begin Between Again.
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as Inv.
  pose proof (O.accepted_step_preserves_exact_ownership _ _ _ Begin Inv) as InvFirst.
  pose proof (O.successive_accepted_begins_require_their_exact_finish _ _ _ _ _ _ _ _ _ _ Inv Begin Between Again)
    as Finish.
  pose proof (O.accepted_begin_requires_and_fills_empty_pointer _ _ _ _ _ Begin) as [_ StartingPointer].
  pose proof (O.old_instance_identity_is_preserved_until_removal _ _ _ _ _ Inv Begin Located ltac:(discriminate))
    as StartingIdentity.
  assert (Open : G.open_value (G.phase_at first old_generation)).
  { pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Begin) as [_ [_ Phases]].
    rewrite Phases. cbn [G.advance_phase]. unfold G.phase_write. rewrite Nat.eqb_refl. now left. }
  destruct (O.begun_generation_finish_has_first_accepted_close _ _ _ _ Between Open Finish)
    as (prefix & actor & members & before & close_after & rest & Word & Before & Close & Marked & Finished & NoFinish).
  destruct (O.removal_free_while_generation_is_held _ _ _ _ _ InvFirst Before StartingPointer NoFinish)
    as [Current Identity].
  rewrite StartingIdentity in Identity. unfold O.instance_metadata in Identity.
  unfold O.current_pointer, O.pointer in Current.
  destruct (D.get (D.instances before) id) as [row|] eqn:CurrentRow; [|discriminate].
  cbn [option_map D.then_check] in Identity, Current.
  assert (SameParent : D.parent_generation row = Some parent).
  { unfold O.immutable_instance in Identity. assert (Placement : D.placement row = D.placement child) by congruence.
    unfold D.parent_generation in Parent |- *. now rewrite Placement. }
  assert (Reachable : D.run_checked D.initial (history ++ D.Begin id old_generation old_view :: prefix) = Some before).
  { eapply O.accepted_run_append; [exact History|]. cbn [D.run_checked]. now rewrite Begin. }
  destruct (DirectChildAncestry.ChildAncestry.accepted_child_close_is_own_or_marks_the_same_parent _ _ _ _ _ _ _ _ _ Reachable CurrentRow SameParent Current Close Marked)
    as [OwnActor|ParentMarked].
  - subst actor. exists prefix, members, before, close_after, rest. repeat split; assumption.
  - exfalso.
    assert (Tail : D.run_checked close_after rest = Some middle).
    { assert (Suffix : D.run_checked before (D.Close actor members :: rest) = Some middle).
      { eapply RootAttemptCause.RootAttempt.accepted_run_append_inverse; [exact Before|]. now rewrite <- Word. }
      cbn [D.run_checked] in Suffix. now rewrite Close in Suffix. }
    assert (FromFirst : D.run_checked s (D.Begin id old_generation old_view :: between) = Some middle)
      by (cbn [D.run_checked]; now rewrite Begin).
    pose proof (D.accepted_begin _ _ _ _ _ Again) as (future & _ & Future & _).
    destruct (DirectAttemptFrames.DemandFrame.extant_instance_keeps_component_and_placement _ _ _ _ _ _
      Inv FromFirst Located Future) as [_ Placement].
    assert (FutureParent : D.parent_generation future = Some parent)
      by (unfold D.parent_generation in *; now rewrite Placement).
    pose proof (accepted_child_begin_requires_active_parent _ _ _ _ _ _ _ Future FutureParent Again) as ParentActive.
    pose proof (O.accepted_run_has_exact_ownership _ _ Reachable) as InvBefore.
    pose proof (marked_parent_cannot_be_active_later _ _ _ _ _ _ _ InvBefore Close Tail ParentMarked) as Absent.
    congruence.
Qed.

End ChildCloseFrame.
Print Assumptions ChildCloseFrame.successive_child_begins_have_a_self_headed_close.
