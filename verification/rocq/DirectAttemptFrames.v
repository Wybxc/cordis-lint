(** State maintained throughout an instance's attempt, including sticky failure
    and the once-only loss of demand after removal or disposal. *)
From Stdlib Require Import List Bool PeanoNat.
Require DirectLifecycle DirectOwnership DirectTableDomain DirectStickyFailure DirectGenerationBudget PublishedObservation.
Import ListNotations.

Module EpisodeFrame.
Module D := DirectLifecycle.DirectReplay.
Module T := DirectTableDomain.DirectTableKeys.
Module G := DirectGenerationBudget.DirectBudget.
Module B := PublishedObservation.SealedReads.
Module O := DirectOwnership.Ownership.

Definition preserves_payload old command latest :=
  D.owner_instance old = D.owner_instance latest /\
  D.view old = D.view latest /\
  (D.retire latest = true -> D.retire old = true \/ command = D.Request (D.owner_instance old) D.Restart).

Lemma identity_step old command : preserves_payload old command old.
Proof. unfold preserves_payload. auto. Qed.

Theorem live_episode_preserves_capture_and_attributes_retirement s command after g old latest :
  O.invariant s ->
  D.next s command = Some after ->
  D.episode_at s g = Some old -> D.episode_at after g = Some latest ->
  preserves_payload old command latest.
Proof.
  intros Inv Accepted Before After.
  destruct command.
  all: try solve [
    apply D.atomic_close_checks_exact_tree in Accepted as [_ ->];
    unfold D.episode_at in *; cbn [D.close_batch D.with_instances D.with_episodes D.episodes] in After;
    rewrite G.close_map_get, Before in After; cbn [option_map] in After;
    destruct D.member in After; inversion After; subst;
    unfold preserves_payload; cbn [D.set_phase D.owner_instance D.view D.retire]; auto ].
  all: T.expose_direct_write s Accepted.
  all: unfold D.episode_at in *.
  all: try (lazymatch type of After with context [if D.open_phase ?e then _ else _] => destruct (D.open_phase e) end).
  all: cbn [D.with_instances D.with_episodes D.with_calls D.with_routing D.set_instance D.set_episode
    D.add_episode D.add_instance D.add_token D.add_call D.episodes] in After.
  all: try solve [assert (latest = old) by congruence; subst latest; apply identity_step].
  all: try solve [
    lazymatch type of After with
    | D.get (D.drop _ ?target) ?query = Some _ =>
      destruct (Nat.eq_dec target query) as [->|Different];
      [rewrite D.get_drop_same in After; discriminate|
        rewrite G.looked_up_drop_preserves_other in After by exact Different;
        assert (latest = old) by congruence; subst latest; apply identity_step]
    end ].
  all: rewrite O.put_get in After;
    lazymatch type of After with
    | (if ?target =? ?query then _ else _) = Some _ =>
      destruct (target =? query) eqn:Same;
      [apply Nat.eqb_eq in Same; try subst target; inversion After; subst latest|
       assert (latest = old) by congruence; subst latest; apply identity_step]
    end.
  all: try match goal with
  | Found : D.get (D.episodes ?state) ?query = Some ?before |- _ =>
    assert (old = before) by congruence; subst old
  end.
  all: try solve [unfold preserves_payload; cbn [D.set_phase D.debit D.finish_frame D.provide
    D.allocate_child D.push_owned D.set_startup_queue D.update_startup D.set_journal
    D.owner_instance D.view D.retire]; auto].
  all: try solve [
    exfalso; pose proof (O.generation_history _ Inv _ _ Before) as Existing;
    apply D.member_spec in Existing; rewrite !andb_true_iff in Guard;
    rewrite Existing in Guard; intuition discriminate ].
  unfold preserves_payload. cbn [D.request_retire D.owner_instance D.view D.retire].
  repeat split; try reflexivity. intros _. right.
  f_equal.
  match goal with
  | Located : D.get (D.instances ?state) ?id = Some ?row,
    Pointer : D.current_generation ?row = Some ?generation |- _ =>
    destruct (O.pointer_has_exact_episode _ _ _ _ Inv Located Pointer) as (found & At & Own)
  end.
  assert (found = e) by (unfold D.episode_at in At; congruence).
  now subst found.
Qed.


Lemma episode_stays_present_without_finish s command after generation old :
  D.next s command = Some after -> command <> D.Finish generation ->
  D.episode_at s generation = Some old -> exists latest, D.episode_at after generation = Some latest.
Proof.
  intros Accepted NoFinish Before. destruct (D.episode_at after generation) as [latest|] eqn:After;
    [now exists latest|].
  pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Accepted)
    as [_ [_ Phases]].
  specialize (Phases generation). unfold G.phase_at at 1 in Phases. rewrite After in Phases.
  destruct command; cbn [G.advance_phase] in Phases;
    unfold G.phase_at, G.phase_write in Phases; rewrite Before in Phases;
    cbn [option_map] in Phases; try discriminate.
  all: try (match type of Phases with context [if ?guard then _ else _] => destruct guard eqn:Matches end;
    try discriminate).
  apply Nat.eqb_eq in Matches. congruence.
Qed.

Theorem capture_is_immutable_until_finish s word after generation old latest :
  O.invariant s -> D.run_checked s word = Some after ->
  ~ In (D.Finish generation) word ->
  D.episode_at s generation = Some old -> D.episode_at after generation = Some latest ->
  D.owner_instance old = D.owner_instance latest /\ D.view old = D.view latest /\
  (D.retire latest = true -> D.retire old = true \/ In (D.Request (D.owner_instance old) D.Restart) word).
Proof.
  revert s old. induction word as [|command tail IH]; intros s old Inv Accepted NoFinish Before After;
    cbn [D.run_checked] in Accepted.
  - inversion Accepted; subst after. assert (old = latest) by congruence. subst old. auto.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted.
    assert (NotHead : command <> D.Finish generation) by (intro Finish; apply NoFinish; now left).
    assert (NotTail : ~ In (D.Finish generation) tail) by (intro Finish; apply NoFinish; now right).
    destruct (episode_stays_present_without_finish _ _ _ _ _ Step NotHead Before) as (mid & Middle).
    pose proof (live_episode_preserves_capture_and_attributes_retirement _ _ _ _ _ _ Inv Step Before Middle)
      as (Owner & Capture & Retires).
    pose proof (O.accepted_step_preserves_exact_ownership _ _ _ Step Inv) as MiddleInv.
    destruct (IH _ _ MiddleInv Accepted NotTail Middle After) as (Owner' & Capture' & Retires').
    repeat split; try congruence. intros Retired.
    destruct (Retires' Retired) as [Earlier|Request].
    + destruct (Retires Earlier); [now left|right; now left].
    + right. right. now rewrite Owner.
Qed.

End EpisodeFrame.
Print Assumptions EpisodeFrame.live_episode_preserves_capture_and_attributes_retirement.
Print Assumptions EpisodeFrame.capture_is_immutable_until_finish.

Module DemandFrame.
Module D := DirectLifecycle.DirectReplay.
Module T := DirectTableDomain.DirectTableKeys.
Module G := DirectGenerationBudget.DirectBudget.
Module O := DirectOwnership.Ownership.

Definition wanted_at s i := option_map D.is_wanted (D.get (D.instances s) i).
Definition never_wanted_again s i := wanted_at s i <> Some true.

Lemma unwanted_if_still_present s i x :
  never_wanted_again s i -> D.get (D.instances s) i = Some x -> D.is_wanted x = false.
Proof.
  unfold never_wanted_again, wanted_at. intros Inactive At.
  rewrite At in Inactive. cbn [option_map] in Inactive.
  destruct (D.is_wanted x); congruence.
Qed.

Lemma closing_cannot_create_demand s tree i :
  never_wanted_again s i -> never_wanted_again (D.close_batch s tree) i.
Proof.
  unfold never_wanted_again, wanted_at, D.close_batch.
  cbn [D.with_instances D.with_episodes D.instances].
  rewrite O.lookup_map_values.
  destruct (D.get (D.instances s) i) as [row|]; [|auto].
  cbn [option_map].
  destruct (D.parent_generation row) as [parent|]; [|auto].
  destruct (D.member parent tree); cbn [D.mark_unwanted D.instance_update D.is_wanted]; congruence.
Qed.

Lemma accepted_step_cannot_revive_unwanted s command after i :
  D.next s command = Some after ->
  In i (D.used_instances s) -> never_wanted_again s i ->
  In i (D.used_instances after) /\ never_wanted_again after i.
Proof.
  intros Step Allocated Inactive.
  destruct command; try solve [
    apply D.atomic_close_checks_exact_tree in Step as [_ ->];
    split; [exact Allocated|now apply closing_cannot_create_demand] ].
  all: T.expose_direct_write s Step.
  all: split; [cbn [D.used_instances D.with_instances D.with_episodes D.with_calls D.with_routing
    D.set_instance D.set_episode D.add_episode D.add_instance D.add_token D.add_call]; auto using in_cons|].
  all: unfold never_wanted_again, wanted_at;
    cbn [D.instances D.with_instances D.with_episodes D.with_calls D.with_routing
      D.set_instance D.set_episode D.add_episode D.add_instance D.add_token D.add_call].
  all: try exact Inactive.
  all: try match goal with
  | |- context [D.get (D.drop ?table ?target) ?query] =>
      destruct (Nat.eq_dec target query) as [->|Different];
      [rewrite D.get_drop_same; discriminate|rewrite G.looked_up_drop_preserves_other by exact Different; exact Inactive]
  end.
  all: rewrite G.looked_up_put;
    match goal with |- context [Nat.eqb ?target ?query] =>
      destruct (target =? query) eqn:Same; [apply Nat.eqb_eq in Same; try subst target|exact Inactive]
    end.
  all: try solve [cbn [D.is_wanted D.mark_unwanted D.instance_update]; discriminate].
  all: try solve [
    exfalso; apply D.member_spec in Allocated;
    rewrite !andb_true_iff in Guard; rewrite Allocated in Guard; intuition discriminate ].
  all: try (unfold D.instance_of in *; rewrite Same in *).
  all: match goal with
  | Found : D.get (D.instances ?state) ?id = Some ?row |- _ =>
      pose proof (unwanted_if_still_present _ _ _ Inactive Found) as Unwanted
  end.
  all: try solve [cbn [D.is_wanted D.instance_update]; now rewrite Unwanted].
  all: try congruence.
  unfold D.new_attempt in Guard. rewrite Unwanted, !andb_true_iff in Guard.
  intuition discriminate.
Qed.

Theorem accepted_suffix_cannot_revive_unwanted s word after i :
  D.run_checked s word = Some after ->
  In i (D.used_instances s) -> never_wanted_again s i ->
  In i (D.used_instances after) /\ never_wanted_again after i.
Proof.
  revert s. induction word as [|command tail IH]; intros s Accepted Allocated Inactive;
    cbn [D.run_checked] in Accepted.
  - inversion Accepted; subst; auto.
  - destruct (D.next s command) as [next|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted.
    destruct (accepted_step_cannot_revive_unwanted _ _ _ _ Step Allocated Inactive).
    now apply (IH _ Accepted).
Qed.

Lemma existing_metadata_may_only_disappear s command after id :
  In id (D.used_instances s) -> D.next s command = Some after ->
  In id (D.used_instances after) /\
  (O.instance_metadata after id = O.instance_metadata s id \/ O.instance_metadata after id = None).
Proof.
  intros Used Step. pose proof (O.accepted_step_projects_immutable_instance_metadata _ _ _ Step) as (History & Fresh & Meta).
  split; [rewrite History; apply in_or_app; now right|]. rewrite Meta.
  destruct command; cbn [O.updated_instance_metadata]; try (now left).
  all: destruct (instance =? id) eqn:At; [|now left].
  all: try (now right).
  all: apply Nat.eqb_eq in At as ->; exfalso; apply (Fresh id ltac:(now left)); exact Used.
Qed.

Lemma accepted_run_keeps_prior_metadata s word after id :
  In id (D.used_instances s) -> D.run_checked s word = Some after ->
  O.instance_metadata after id = O.instance_metadata s id \/ O.instance_metadata after id = None.
Proof.
  revert s. induction word as [|command rest IH]; intros s Known Run; cbn [D.run_checked] in Run.
  - injection Run as <-. now left.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate]. cbn [D.then_check] in Run.
    destruct (existing_metadata_may_only_disappear _ _ _ _ Known Step) as [Still Prior].
    destruct (IH _ Still Run) as [Frame|Absent]; [|now right]. destruct Prior; [left|right]; congruence.
Qed.

Lemma stored_identity_never_retargets s word after i original :
  D.run_checked s word = Some after ->
  In i (D.used_instances s) ->
  (O.instance_metadata s i = None \/ O.instance_metadata s i = Some original) ->
  O.instance_metadata after i = None \/ O.instance_metadata after i = Some original.
Proof.
  intros Run Known Original.
  destruct (accepted_run_keeps_prior_metadata _ _ _ _ Known Run) as [Same|Absent];
    [now rewrite Same|now left].
Qed.

Lemma extant_instance_keeps_component_and_placement s word after id old future :
  O.invariant s -> D.run_checked s word = Some after ->
  D.get (D.instances s) id = Some old -> D.get (D.instances after) id = Some future ->
  D.component future = D.component old /\ D.placement future = D.placement old.
Proof.
  intros Inv Run Old Future. assert (Known : In id (D.used_instances s)) by (eapply O.instance_history; eassumption).
  assert (Metadata : O.instance_metadata s id = None \/ O.instance_metadata s id = Some (O.immutable_instance old)).
  { right. unfold O.instance_metadata. now rewrite Old. }
  destruct (stored_identity_never_retargets _ _ _ _ _ Run Known Metadata) as [Absent|Frame].
  - unfold O.instance_metadata in Absent. rewrite Future in Absent. discriminate.
  - unfold O.instance_metadata in Frame. rewrite Future in Frame. cbn [option_map] in Frame.
    unfold O.immutable_instance in Frame. inversion Frame. auto.
Qed.

End DemandFrame.
Print Assumptions DemandFrame.accepted_suffix_cannot_revive_unwanted.

Module CapturedFailure.
Module D := DirectLifecycle.DirectReplay.
Module T := DirectTableDomain.DirectTableKeys.
Module O := DirectOwnership.Ownership.
Module S := DirectStickyFailure.StickyFailure.
Module G := DirectGenerationBudget.DirectBudget.
Module E := EpisodeFrame.

Definition coherent_failure x captured := D.failed_view x = None \/ D.failed_view x = Some captured.

Lemma accepted_step_keeps_live_failure_coherent s command after i generation x latest episode :
  O.invariant s -> D.next s command = Some after ->
  D.get (D.instances s) i = Some x -> D.current_generation x = Some generation ->
  D.episode_at s generation = Some episode -> D.get (D.instances after) i = Some latest ->
  coherent_failure x (D.view episode) -> coherent_failure latest (D.view episode).
Proof.
  intros Inv Step Before Pointer Episode After Coherent.
  destruct command.
  all: try solve [
    apply D.atomic_close_checks_exact_tree in Step as [_ ->];
    lazymatch type of After with context [D.close_batch ?base ?tree] =>
      pose proof (S.close_batch_keeps_saved_view base tree i) as Failures
    end;
    unfold S.saved_view_at in Failures; rewrite Before, After in Failures;
    cbn [option_map] in Failures;
    assert (D.failed_view latest = D.failed_view x) as Same by congruence;
    unfold coherent_failure in *; now rewrite Same ].
  all: T.expose_direct_write s Step.
  all: try (lazymatch type of After with context [if D.open_phase ?e then _ else _] => destruct (D.open_phase e) end).
  all: cbn [D.with_instances D.with_episodes D.with_calls D.with_routing D.set_instance D.set_episode
     D.add_episode D.add_instance D.add_token D.add_call D.instances] in After.
  all: try solve [assert (latest = x) by congruence; now subst latest].
  all: try solve [
    lazymatch type of After with
    | D.get (D.drop _ ?target) ?query = Some _ =>
        destruct (Nat.eq_dec target query) as [->|Different];
        [rewrite D.get_drop_same in After; discriminate|
         rewrite G.looked_up_drop_preserves_other in After by exact Different;
         assert (latest = x) by congruence; now subst latest]
    end ].
  all: rewrite O.put_get in After;
    lazymatch type of After with
    | (if ?target =? ?query then _ else _) = Some _ =>
      destruct (target =? query) eqn:Same;
      [apply Nat.eqb_eq in Same; try subst target; inversion After; subst latest |
       assert (latest = x) by congruence; now subst latest]
    end.
  all: try solve [unfold coherent_failure; cbn [D.failed_view D.instance_update]; auto].
  all: try solve [
    exfalso; pose proof (O.instance_history _ Inv _ _ Before) as Allocated;
    apply D.member_spec in Allocated; rewrite !andb_true_iff in Guard;
    rewrite Allocated in Guard; intuition discriminate ].
  all: unfold D.instance_of in *; try rewrite Same in *.
  all: try match goal with
  | Found : D.get (D.instances ?state) ?query = Some ?record |- _ =>
    assert (x = record) by congruence; subst record
  end.
  all: try solve [unfold coherent_failure, D.mark_unwanted, D.instance_update; exact Coherent].
  right. cbn [D.failed_view D.instance_update].
  match goal with Located : D.episode_at _ _ = Some e |- _ =>
    destruct (O.episode_has_exact_pointer _ _ _ Inv Located) as (row & At & Current)
  end.
  unfold D.instance_of in At. rewrite Same in At. assert (row = x) by congruence. subst row.
  assert (generation = generation0) by congruence. subst generation0.
  now assert (e = episode) by congruence; subst e.
Qed.

Lemma accepted_begin_clears_saved_failure s after i generation capture :
  D.next s (D.Begin i generation capture) = Some after ->
  S.saved_view_at after i = Some None.
Proof.
  intro Accepted. T.expose_direct_write s Accepted.
  unfold S.saved_view_at. cbn [D.add_episode D.instances]. now rewrite D.get_put_same.
Qed.

Theorem saved_failure_before_own_finish_is_of_the_held_generation
    s word after i generation x last episode captured :
  O.invariant s -> D.run_checked s word = Some after -> ~ In (D.Finish generation) word ->
  D.get (D.instances s) i = Some x -> D.current_generation x = Some generation ->
  D.episode_at s generation = Some episode -> D.view episode = captured ->
  coherent_failure x captured -> D.get (D.instances after) i = Some last ->
  coherent_failure last captured.
Proof.
  revert s x episode.
  induction word as [|command tail IH]; intros s x episode Inv Run NoFinish Before Pointer Episode View Coherent After;
    cbn [D.run_checked] in Run.
  - inversion Run; subst after. assert (last = x) by congruence. now subst last.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run.
    assert (Present : O.current_pointer s i = Some generation).
    { unfold O.current_pointer, O.pointer. now rewrite Before. }
    destruct (O.existing_pointer_can_clear_only_at_own_finish _ _ _ _ _ Inv Step Present)
      as [Middle|Finish]; [|exfalso; apply NoFinish; now left].
    unfold O.current_pointer, O.pointer in Middle.
    destruct (D.get (D.instances middle) i) as [mid|] eqn:At; [|discriminate].
    pose proof (O.accepted_step_preserves_exact_ownership _ _ _ Step Inv) as InvMiddle.
    cbn [D.then_check] in Middle.
    destruct (O.pointer_has_exact_episode _ _ _ _ InvMiddle At Middle) as (next & During & _).
    pose proof (accepted_step_keeps_live_failure_coherent _ _ _ _ _ _ _ _
      Inv Step Before Pointer Episode At) as Saved.
    rewrite View in Saved. specialize (Saved Coherent).
    pose proof (E.live_episode_preserves_capture_and_attributes_retirement _ _ _ _ _ _
      Inv Step Episode During) as [_ [SameView _]].
    assert (NoLaterFinish : ~ In (D.Finish generation) tail) by (intro PresentLater; apply NoFinish; now right).
    eapply (IH middle mid next); try eassumption. congruence.
Qed.

End CapturedFailure.
Print Assumptions CapturedFailure.accepted_step_keeps_live_failure_coherent.
Print Assumptions CapturedFailure.saved_failure_before_own_finish_is_of_the_held_generation.
