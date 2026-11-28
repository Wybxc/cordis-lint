(** A currently present direct generation has the immutable instance and
    component of its actual accepted Begin. IDs can disappear at Finish. *)
From Stdlib Require Import List Bool PeanoNat.
Require DirectLifecycle DirectGenerationBudget DirectOwnership DirectAttemptFrames.
Import ListNotations.

Module GenerationComponent.
Module D := DirectLifecycle.DirectReplay.
Module G := DirectGenerationBudget.DirectBudget.
Module O := DirectOwnership.Ownership.

Definition generation_identity s generation : option (nat * nat) :=
  D.then_check (D.episode_at s generation) (fun episode =>
    option_map (fun owner => (D.owner_instance episode, D.component owner))
      (D.instance_of s episode)).

Lemma appearance_requires_begin s command after g latest :
  D.next s command = Some after ->
  D.episode_at s g = None -> D.episode_at after g = Some latest ->
  exists i captured, command = D.Begin i g captured.
Proof.
  intros Step Absent Present.
  pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Step) as [_ [Allowed Project]].
  specialize (Project g).
  assert (NoPhase : G.phase_at s g = None) by (unfold G.phase_at; now rewrite Absent).
  assert (AfterPhase : G.phase_at after g = Some (D.phase latest))
    by (unfold G.phase_at; now rewrite Present).
  rewrite AfterPhase in Project.
  destruct command; cbn [G.admitted_phase G.advance_phase] in *;
    try (rewrite NoPhase in Project; discriminate).
  all: try (
    unfold G.phase_write in Project; destruct (generation =? g) eqn:Same;
    [apply Nat.eqb_eq in Same as ->|now rewrite NoPhase in Project; discriminate]).
  all: try (rewrite NoPhase in Allowed; intuition discriminate).
  - eauto.
  - destruct (D.member g newly_closed) eqn:Marked; [|now rewrite NoPhase in Project; discriminate].
    apply D.member_spec in Marked. destruct Allowed as (_ & _ & Open).
    specialize (Open _ Marked). rewrite NoPhase in Open. unfold G.open_value in Open. intuition discriminate.
Qed.

Lemma live_generation_uses_existing_identity s command after g old latest i component :
  O.invariant s -> D.next s command = Some after ->
  D.episode_at s g = Some old -> D.episode_at after g = Some latest ->
  generation_identity after g = Some (i, component) ->
  generation_identity s g = Some (i, component).
Proof.
  intros Inv Step Before After Latest.
  unfold generation_identity in Latest. rewrite After in Latest. cbn [D.then_check] in Latest.
  destruct (D.instance_of after latest) as [current_owner|] eqn:Current; [|discriminate].
  cbn [option_map] in Latest.
  assert (SameOwner : D.owner_instance old = D.owner_instance latest).
  { exact (proj1 (DirectAttemptFrames.EpisodeFrame.live_episode_preserves_capture_and_attributes_retirement
      _ _ _ _ _ _ Inv Step Before After)). }
  destruct (O.episode_has_exact_pointer _ _ _ Inv Before) as (old_owner & Prior & _).
  unfold D.instance_of in Prior, Current. rewrite <- SameOwner in Current.
  assert (Accepted : D.run_checked s [command] = Some after)
    by (cbn [D.run_checked]; now rewrite Step).
  assert (SameComponent : D.component current_owner = D.component old_owner).
  { exact (proj1 (DirectAttemptFrames.DemandFrame.extant_instance_keeps_component_and_placement
      _ _ _ _ _ _ Inv Accepted Prior Current)). }
  unfold generation_identity. rewrite Before. cbn [D.then_check]. unfold D.instance_of.
  rewrite Prior, SameOwner. cbn [option_map]. now rewrite <- SameComponent.
Qed.

Theorem live_generation_steps_back_to_same_identity_or_begin s command after g i component :
  O.invariant s -> D.next s command = Some after ->
  generation_identity after g = Some (i, component) ->
  generation_identity s g = Some (i, component) \/
  exists captured owner,
    command = D.Begin i g captured /\
    D.get (D.instances s) i = Some owner /\ D.component owner = component.
Proof.
  intros Inv Step Identity.
  assert (Live : exists latest, D.episode_at after g = Some latest).
  { unfold generation_identity in Identity.
    destruct (D.episode_at after g) as [episode|]; [now exists episode|discriminate]. }
  destruct Live as [latest After].
  destruct (D.episode_at s g) as [old|] eqn:Before.
  - left. eapply live_generation_uses_existing_identity; eassumption.
  - right. destruct (appearance_requires_begin _ _ _ _ _ Step Before After) as (owner_id & captured & ->).
    destruct (D.accepted_begin _ _ _ _ _ Step) as (old_owner & declaration & Prior & _ & _ & _ & _ & Created).
    change (D.episode_at after g = Some (D.new_episode owner_id captured (D.max_effects declaration))) in Created.
    destruct (O.episode_has_exact_pointer _ _ _ (O.accepted_step_preserves_exact_ownership _ _ _ Step Inv) Created)
      as (current_owner & Current & _).
    unfold generation_identity in Identity. rewrite Created in Identity. cbn [D.then_check] in Identity.
    rewrite Current in Identity. cbn [option_map D.new_episode D.owner_instance] in Identity.
    assert (SameId : owner_id = i) by congruence. subst owner_id.
    assert (Accepted : D.run_checked s [D.Begin i g captured] = Some after)
      by (cbn [D.run_checked]; now rewrite Step).
    unfold D.instance_of in Current. cbn [D.new_episode D.owner_instance] in Current.
    pose proof (DirectAttemptFrames.DemandFrame.extant_instance_keeps_component_and_placement
      _ _ _ _ _ _ Inv Accepted Prior Current) as [SameComponent _].
    exists captured, old_owner. repeat split; congruence.
Qed.

Theorem live_generation_has_accepted_begin_in_word
    s word after g owner_id component :
  O.invariant s -> D.run_checked s word = Some after ->
  generation_identity after g = Some (owner_id, component) ->
  generation_identity s g = Some (owner_id, component) \/
  exists history captured suffix before started owner,
    word = history ++ D.Begin owner_id g captured :: suffix /\
    D.run_checked s history = Some before /\
    D.next before (D.Begin owner_id g captured) = Some started /\
    D.run_checked started suffix = Some after /\
    D.get (D.instances before) owner_id = Some owner /\ D.component owner = component.
Proof.
  revert s. induction word as [|command rest IH]; intros s Inv Run Identity; cbn [D.run_checked] in Run.
  - injection Run as <-. now left.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate]. cbn [D.then_check] in Run.
    destruct (IH _ (O.accepted_step_preserves_exact_ownership _ _ _ Step Inv) Run Identity)
      as [Previous|(history & captured & suffix & before & started & owner & Word & Prefix & Begin & Tail & At & Component)].
    + destruct (live_generation_steps_back_to_same_identity_or_begin _ _ _ _ _ _ Inv Step Previous)
        as [Initial|(captured & owner & -> & At & Component)]; [now left|].
      right. exists [], captured, rest, s, middle, owner. cbn [app D.run_checked]. repeat split; assumption || reflexivity.
    + right. exists (command :: history), captured, suffix, before, started, owner.
      repeat split; try assumption.
      * cbn [app]. now rewrite Word.
      * cbn [D.run_checked]. now rewrite Step.
Qed.

Theorem live_generation_originates_at_actual_begin word after g owner_id component :
  D.run_checked D.initial word = Some after ->
  generation_identity after g = Some (owner_id, component) ->
  exists history captured suffix before started owner,
    word = history ++ D.Begin owner_id g captured :: suffix /\
    D.run_checked D.initial history = Some before /\
    D.next before (D.Begin owner_id g captured) = Some started /\
    D.run_checked started suffix = Some after /\
    D.get (D.instances before) owner_id = Some owner /\ D.component owner = component.
Proof.
  intros Run Identity.
  destruct (live_generation_has_accepted_begin_in_word _ _ _ _ _ _
    (O.accepted_run_has_exact_ownership [] D.initial eq_refl) Run Identity)
    as [Impossible|Origin]; [discriminate|exact Origin].
Qed.

End GenerationComponent.
Print Assumptions GenerationComponent.live_generation_originates_at_actual_begin.
