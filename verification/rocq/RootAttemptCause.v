From Stdlib Require Import List PeanoNat Bool.
Require DirectLifecycle DirectOwnership DirectStickyFailure RootGenerationClose
  DirectTableDomain DirectAttemptFrames.
Import ListNotations.

Module RootAttempt.
Module D := DirectLifecycle.DirectReplay.
Module O := DirectOwnership.Ownership.
Module S := DirectStickyFailure.StickyFailure.
Module E := DirectAttemptFrames.EpisodeFrame.
Module W := DirectAttemptFrames.DemandFrame.
Module F := DirectAttemptFrames.CapturedFailure.
Module T := DirectTableDomain.DirectTableKeys.

Lemma accepted_run_append_inverse left right s middle final :
  D.run_checked s left = Some middle ->
  D.run_checked s (left ++ right) = Some final ->
  D.run_checked middle right = Some final.
Proof.
  revert s. induction left as [|command rest IH]; intros s Prefix Run; cbn [app D.run_checked] in *.
  - inversion Prefix; subst. exact Run.
  - destruct (D.next s command) as [next|]; [|discriminate].
    cbn [D.then_check] in Prefix, Run. eauto.
Qed.

Lemma accepted_begin_requires_wanted s after i generation captured :
  D.next s (D.Begin i generation captured) = Some after -> W.wanted_at s i = Some true.
Proof.
  intro Step. T.expose_direct_write s Step.
  unfold W.wanted_at. rewrite Heqo. cbn [option_map].
  rewrite !andb_true_iff in Guard. destruct Guard as [[[_ New] _] _].
  unfold D.new_attempt in New. now apply andb_true_iff in New as [Wanted _]; rewrite Wanted.
Qed.

Theorem successive_root_begins_charge_restart_or_differing_view
    history s first middle after i root slot old_generation new_generation old_view new_view between :
  D.run_checked D.initial history = Some s ->
  D.get (D.instances s) i = Some root -> D.placement root = D.AtRoot slot ->
  D.next s (D.Begin i old_generation old_view) = Some first ->
  D.run_checked first between = Some middle ->
  Forall (fun command => forall g v, command <> D.Begin i g v) between ->
  D.next middle (D.Begin i new_generation new_view) = Some after ->
  In (D.Request i D.Restart) between \/
  exists visited rest observed row,
    between = visited ++ rest /\ D.run_checked first visited = Some observed /\
    D.get (D.instances observed) i = Some row /\
    O.immutable_instance row = O.immutable_instance root /\
    D.compute_view observed row <> Some old_view.
Proof.
  intros History Located Root Begin Between NoBegin Again.
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as Inv.
  pose proof (O.accepted_step_preserves_exact_ownership _ _ _ Begin Inv) as InvFirst.
  pose proof (O.instance_history _ Inv _ _ Located) as Allocated.
  destruct (D.view_eq_dec new_view old_view) as [Same|Changed].
  2:{ destruct (D.accepted_begin _ _ _ _ _ Again) as (current & declaration & Current & _ & Resolved & _).
      assert (Run : D.run_checked s (D.Begin i old_generation old_view :: between) = Some middle).
      { cbn [D.run_checked]. now rewrite Begin. }
      destruct (W.stored_identity_never_retargets s _ _ i (O.immutable_instance root)
        Run Allocated) as [Missing|Retained].
      - right. unfold O.instance_metadata. now rewrite Located.
      - unfold O.instance_metadata in Missing. rewrite Current in Missing. discriminate.
      - unfold O.instance_metadata in Retained. rewrite Current in Retained. cbn [option_map] in Retained.
        right. exists between, [], middle, current. rewrite app_nil_r. repeat split; try assumption.
        + congruence.
        + now rewrite Resolved; congruence. }
  subst new_view.
  destruct (O.successive_reachable_root_begins_have_a_self_headed_close _ _ _ _ _ _ _ _ _ _ _ _ _
    History Located Root Begin Between Again)
    as (prefix & members & before_close & after_close & rest & Word & Prefix & Close & Includes & NoFinish & _).
  pose proof (O.accepted_begin_requires_and_fills_empty_pointer _ _ _ _ _ Begin) as [_ Started].
  destruct (O.removal_free_while_generation_is_held _ _ _ _ _ InvFirst Prefix Started NoFinish)
    as [Current Identity].
  unfold O.current_pointer, O.pointer in Current.
  destruct (D.get (D.instances before_close) i) as [row|] eqn:Row; [|discriminate].
  cbn [D.then_check] in Current.
  pose proof (O.old_instance_identity_is_preserved_until_removal _ _ _ _ _ Inv Begin Located ltac:(discriminate))
    as FirstIdentity.
  rewrite FirstIdentity in Identity. unfold O.instance_metadata in Identity. rewrite Row in Identity.
  cbn [option_map] in Identity.
  assert (Metadata : O.immutable_instance row = O.immutable_instance root) by congruence.
  assert (Placement : D.placement row = D.AtRoot slot).
  { unfold O.immutable_instance in Metadata. congruence. }
  assert (Reachable : D.run_checked D.initial (history ++ D.Begin i old_generation old_view :: prefix) = Some before_close).
  { eapply O.accepted_run_append; [exact History|]. cbn [D.run_checked]. now rewrite Begin. }
  destruct (RootGenerationClose.RootClose.reachable_root_close_requires_retirement_failure_or_stale_view _ _ _ _ _ _ _ _ _
    Reachable Row Placement Current Close Includes) as (episode & BeforeEpisode & Own & Reason).
  destruct (D.accepted_begin _ _ _ _ _ Begin) as (initial & declaration & _ & _ & _ & _ & _ & FirstEpisode).
  destruct (E.capture_is_immutable_until_finish _ _ _ _ _ _ InvFirst Prefix NoFinish FirstEpisode BeforeEpisode)
    as [_ [Capture Retire]].
  cbn [D.new_episode D.view] in Capture.
  assert (Tail : D.run_checked before_close (D.Close old_generation members :: rest) = Some middle).
  { eapply accepted_run_append_inverse; [exact Prefix|]. now rewrite <- Word. }
  destruct Reason as [Retired|[Unwanted|[Failed|Stale]]].
  - destruct (Retire Retired) as [Impossible|Request]; [discriminate|].
    change (In (D.Request i D.Restart) prefix) in Request.
    left. rewrite Word. apply in_or_app. now left.
  - pose proof (O.accepted_run_has_exact_ownership _ _ Reachable) as BeforeInv.
    pose proof (O.instance_history _ BeforeInv _ _ Row) as BeforeAllocated.
    assert (Inactive : W.never_wanted_again before_close i).
    { unfold W.never_wanted_again, W.wanted_at. rewrite Row. cbn [option_map]. rewrite Unwanted. discriminate. }
    destruct (W.accepted_suffix_cannot_revive_unwanted _ _ _ _ Tail BeforeAllocated Inactive) as [_ Still].
    exfalso. exact (Still (accepted_begin_requires_wanted _ _ _ _ _ Again)).
  - unfold O.current_pointer, O.pointer in Started.
    destruct (D.get (D.instances first) i) as [first_row|] eqn:FirstRow; [|discriminate].
    cbn [D.then_check] in Started.
    assert (NoSaved : D.failed_view first_row = None).
    { pose proof (F.accepted_begin_clears_saved_failure _ _ _ _ _ Begin) as Cleared.
      unfold S.saved_view_at in Cleared. rewrite FirstRow in Cleared. cbn [option_map] in Cleared. congruence. }
    assert (Recorded : D.failed_view row = Some old_view).
    { destruct (F.saved_failure_before_own_finish_is_of_the_held_generation _ _ _ _ _ _ _ _ old_view
        InvFirst Prefix NoFinish FirstRow Started FirstEpisode eq_refl (or_introl NoSaved) Row) as [Cleared|Exact];
        [contradiction|exact Exact]. }
    pose proof (O.accepted_run_has_exact_ownership _ _ Reachable) as BeforeInv.
    pose proof (O.instance_history _ BeforeInv _ _ Row) as BeforeAllocated.
    assert (Sticky : S.failed_or_absent before_close i old_view).
    { right. unfold S.saved_view_at. rewrite Row. cbn [option_map]. now rewrite Recorded. }
    assert (NoRetryInTail : Forall (fun command => forall g v, command <> D.Begin i g v)
      (D.Close old_generation members :: rest)).
    { rewrite Word, Forall_app in NoBegin. tauto. }
    destruct (S.retry_after_saved_failure_requires_changed_capture_or_restart _ _ _ _ _ _ _ _
      BeforeAllocated Sticky Tail NoRetryInTail Again) as [Different|Request]; [contradiction|].
    left. rewrite Word. apply in_or_app. now right.
  - right. exists prefix, (D.Close old_generation members :: rest), before_close, row.
    repeat split; try assumption. now rewrite Capture.
Qed.

End RootAttempt.
Print Assumptions RootAttempt.successive_root_begins_charge_restart_or_differing_view.
