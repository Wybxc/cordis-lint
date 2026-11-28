(** A fixed child cannot retry an unchanged capture between accepted starts. *)
From Stdlib Require Import List Bool PeanoNat.
Require DirectLifecycle DirectOwnership DirectSpawnBudget DirectAttemptFrames DirectStickyFailure
  RootAttemptCause RootGenerationClose FixedChildViews FixedChildIntermediate
  DirectChildAncestry FixedChildClose.
Import ListNotations.

Module ChildRetry.
Module D := DirectLifecycle.DirectReplay.
Module O := DirectOwnership.Ownership.
Module S := DirectStickyFailure.StickyFailure.
Module W := DirectAttemptFrames.DemandFrame.
Module E := DirectAttemptFrames.EpisodeFrame.
Module F := DirectAttemptFrames.CapturedFailure.

Lemma accepted_root_request_has_a_root_row s after id kind :
  D.next s (D.Request id kind) = Some after ->
  exists row slot, D.get (D.instances s) id = Some row /\ D.placement row = D.AtRoot slot.
Proof.
  cbn [D.next]. destruct (D.active_batch (D.routing_state s)); [discriminate|].
  cbn [D.ordinary_next]. unfold D.request.
  destruct (D.get (D.instances s) id) as [row|] eqn:At; cbn [D.then_check]; [|discriminate].
  unfold D.root_scope. destruct (D.placement row) as [slot|parent slot] eqn:Placement;
    cbn [D.then_check]; [|discriminate].
  intros _. now exists row, slot.
Qed.

Lemma accepted_trace_cannot_request_existing_child s word after id x parent kind :
  O.invariant s -> D.run_checked s word = Some after ->
  D.get (D.instances s) id = Some x -> D.parent_generation x = Some parent ->
  ~ In (D.Request id kind) word.
Proof.
  intros Inv Run Found Parent Included. apply in_split in Included as (prefix & suffix & ->).
  apply DirectSpawnBudget.SpawnBudget.accepted_prefix_split in Run as (middle & Before & After).
  cbn [D.run_checked] in After. destruct (D.next middle (D.Request id kind)) as [requested|] eqn:Accepted;
    [|discriminate].
  apply accepted_root_request_has_a_root_row in Accepted as (current & slot & Located & IsRoot).
  destruct (W.extant_instance_keeps_component_and_placement _ _ _ _ _ _ Inv Before Found Located)
    as [_ SamePlacement].
  unfold D.parent_generation in Parent. rewrite <- SamePlacement, IsRoot in Parent. discriminate.
Qed.

Lemma no_middle_begin_on_suffix id prefix suffix :
  Forall (fun command => forall g v, command <> D.Begin id g v) (prefix ++ suffix) ->
  Forall (fun command => forall g v, command <> D.Begin id g v) suffix.
Proof. rewrite Forall_app. tauto. Qed.

Theorem same_fixed_child_cannot_restart_with_an_unchanged_capture
    history s first middle resumed id child parent declaration old_generation next between captured :
  D.run_checked D.initial history = Some s ->
  D.get (D.instances s) id = Some child -> D.parent_generation child = Some parent ->
  D.definition_of s child = Some declaration ->
  FixedChildViews.ChildView.shares_immediate_private_lanes s parent declaration ->
  D.next s (D.Begin id old_generation captured) = Some first ->
  D.run_checked first between = Some middle ->
  Forall (fun command => forall g v, command <> D.Begin id g v) between ->
  D.next middle (D.Begin id next captured) <> Some resumed.
Proof.
  intros History Located Parent Declared Private Begin Between NoBegin Again.
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as Inv.
  pose proof (O.accepted_step_preserves_exact_ownership _ _ _ Begin Inv) as InvFirst.
  pose proof (O.accepted_begin_requires_and_fills_empty_pointer _ _ _ _ _ Begin) as [_ Started].
  assert (Run : D.run_checked s (D.Begin id old_generation captured :: between) = Some middle).
  { cbn [D.run_checked]. now rewrite Begin. }
  pose proof (accepted_trace_cannot_request_existing_child _ _ _ _ _ _ D.Restart
    Inv Run Located Parent) as ExcludesRestart.
  assert (NoRestart : ~ In (D.Request id D.Restart) between) by (intro Request; apply ExcludesRestart; now right).
  destruct (FixedChildClose.ChildCloseFrame.successive_child_begins_have_a_self_headed_close
    _ _ _ _ _ _ _ _ _ _ _ _ _ History Located Parent Begin Between Again)
    as (prefix & members & before & after & tail & Word & Prefix & Close & Mark & NoFinish & _).
  assert (Suffix : D.run_checked before (D.Close old_generation members :: tail) = Some middle).
  { eapply RootAttemptCause.RootAttempt.accepted_run_append_inverse; [exact Prefix|]. now rewrite <- Word. }
  destruct (FixedChildIntermediate.ChildIntermediate.equal_accepted_fixed_parent_child_begins_fix_every_intermediate_view
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History Located Parent Declared Private Begin Prefix Suffix Again)
    as (row & Row & _ & _ & _ & _ & Resolved).
  destruct (O.removal_free_while_generation_is_held _ _ _ _ _ InvFirst Prefix Started NoFinish) as [Current _].
  unfold O.current_pointer, O.pointer in Current. rewrite Row in Current. cbn [D.then_check] in Current.
  pose proof (O.accepted_run_preserves_exact_ownership _ _ _ Prefix InvFirst) as InvBefore.
  destruct (O.pointer_has_exact_episode _ _ _ _ InvBefore Row Current) as (episode & At & Owner).
  destruct (D.accepted_begin _ _ _ _ _ Begin) as (? & budget & _ & _ & _ & _ & _ & FirstEpisode).
  destruct (E.capture_is_immutable_until_finish _ _ _ _ _ _ InvFirst Prefix NoFinish FirstEpisode At)
    as (_ & Capture & RetiredBy).
  cbn [D.new_episode D.view] in Capture.
  assert (NotRetired : D.retire episode = false).
  { destruct (D.retire episode) eqn:Retired; [|reflexivity].
    destruct (RetiredBy eq_refl) as [Impossible|Restart]; [discriminate|].
    exfalso. apply NoRestart. rewrite Word. apply in_or_app. now left. }
  assert (Wanted : D.is_wanted row = true).
  { destruct (D.is_wanted row) eqn:Wanted; [reflexivity|].
    assert (Inactive : W.never_wanted_again before id).
    { unfold W.never_wanted_again, W.wanted_at. rewrite Row. cbn [option_map]. now rewrite Wanted. }
    pose proof (O.instance_history _ InvBefore _ _ Row) as Allocated.
    destruct (W.accepted_suffix_cannot_revive_unwanted _ _ _ _ Suffix Allocated Inactive) as [_ Still].
    exfalso. exact (Still (RootAttemptCause.RootAttempt.accepted_begin_requires_wanted _ _ _ _ _ Again)). }
  assert (Failure : D.failed_view row <> None).
  { pose proof (RootGenerationClose.RootClose.actor_close_needs_reason _ _ _ _ _ Close At) as Reason.
    assert (Here : D.instance_of before episode = Some row).
    { unfold D.instance_of. now rewrite Owner. }
    unfold D.reason_to_close, D.fault_free, D.current, D.same_target, D.no_fault in Reason.
    rewrite Here, Resolved, <- Capture, Wanted, NotRetired in Reason.
    assert (Same : D.eq_view captured captured = true) by (apply D.eq_view_spec; reflexivity).
    intro None. now rewrite Same, None in Reason. }
  unfold O.current_pointer, O.pointer in Started.
  destruct (D.get (D.instances first) id) as [initial|] eqn:Initial; [|discriminate].
  cbn [D.then_check] in Started.
  assert (NoSaved : D.failed_view initial = None).
  { pose proof (F.accepted_begin_clears_saved_failure _ _ _ _ _ Begin) as Clear.
    unfold S.saved_view_at in Clear. rewrite Initial in Clear. cbn [option_map] in Clear. congruence. }
  assert (Recorded : D.failed_view row = Some captured).
  { destruct (F.saved_failure_before_own_finish_is_of_the_held_generation _ _ _ _ _ _ _ _ captured
      InvFirst Prefix NoFinish Initial Started FirstEpisode eq_refl (or_introl NoSaved) Row) as [Cleared|Saved];
      [contradiction|exact Saved]. }
  pose proof (O.instance_history _ InvBefore _ _ Row) as Allocated.
  assert (Sticky : S.failed_or_absent before id captured).
  { right. unfold S.saved_view_at. rewrite Row. cbn [option_map]. now rewrite Recorded. }
  assert (NoSuffixBegin : Forall (fun command => forall g v, command <> D.Begin id g v)
    (D.Close old_generation members :: tail)).
  { rewrite Word in NoBegin. now apply no_middle_begin_on_suffix in NoBegin. }
  destruct (S.retry_after_saved_failure_requires_changed_capture_or_restart _ _ _ _ _ _ _ _
    Allocated Sticky Suffix NoSuffixBegin Again) as [Different|Restart]; [contradiction|].
  apply NoRestart. rewrite Word. apply in_or_app. now right.
Qed.

Corollary successive_fixed_child_attempts_strictly_shrink
    history s first middle resumed id child parent declaration old_generation next between old_view new_view :
  D.run_checked D.initial history = Some s ->
  D.get (D.instances s) id = Some child -> D.parent_generation child = Some parent ->
  D.definition_of s child = Some declaration ->
  FixedChildViews.ChildView.shares_immediate_private_lanes s parent declaration ->
  D.next s (D.Begin id old_generation old_view) = Some first ->
  D.run_checked first between = Some middle ->
  Forall (fun command => forall g v, command <> D.Begin id g v) between ->
  D.next middle (D.Begin id next new_view) = Some resumed ->
  FixedChildViews.ChildView.ViewSubsequence new_view old_view /\ length new_view < length old_view.
Proof.
  intros History Located Parent Declared Private Begin Between NoBegin Again.
  destruct (FixedChildViews.ChildView.actual_fixed_parent_child_starts_cannot_add_capture_bindings
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ History Located Parent Declared Private Begin Between Again)
    as [Drops Shorter].
  split; [exact Drops|]. apply Shorter. intros ->.
  exact (same_fixed_child_cannot_restart_with_an_unchanged_capture _ _ _ _ _ _ _ _ _ _ _ _ _
    History Located Parent Declared Private Begin Between NoBegin Again).
Qed.

End ChildRetry.
Print Assumptions ChildRetry.successive_fixed_child_attempts_strictly_shrink.
