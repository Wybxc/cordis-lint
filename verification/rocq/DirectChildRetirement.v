(** Physical child demand is cut by the exact parent's accepted retirement.
    In particular, an unbegun child of a draining generation cannot delay that
    parent forever merely by remaining wanted. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
Require DirectLifecycle DirectOwnership DirectAttemptFrames DirectGenerationBudget SchedulerSweep.
Import ListNotations.

Module ChildRetirement.
Module D := DirectLifecycle.DirectReplay.
Module O := DirectOwnership.Ownership.
Module F := DirectAttemptFrames.DemandFrame.
Module G := DirectGenerationBudget.DirectBudget.
Module S := SchedulerSweep.Sweep.

Definition retired s generation :=
  G.phase_at s generation = Some D.Draining \/ G.phase_at s generation = Some D.Cleaning.

Definition children_of_retired_are_unwanted s :=
  forall id child parent, D.get (D.instances s) id = Some child ->
    D.parent_generation child = Some parent -> retired s parent -> D.is_wanted child = false.

Lemma retiring_step_had_retired_parent_or_carries_close s command after generation :
  D.next s command = Some after -> retired after generation ->
  retired s generation \/ exists actor members, command = D.Close actor members /\ In generation members.
Proof.
  intros Step Closed.
  destruct (G.accepted_direct_step_projects_generation_observation _ _ _ Step)
    as (_ & Admitted & Phase).
  unfold retired in *. rewrite Phase in Closed.
  destruct command; cbn [G.advance_phase G.admitted_phase] in *; try (now left).
  all: try solve [unfold G.phase_write in Closed;
    destruct (generation0 =? generation); [intuition discriminate|now left]].
  - destruct (D.member generation newly_closed) eqn:Member; [right|now left].
    exists generation0, newly_closed. split; [reflexivity|now apply D.member_spec].
  - unfold G.phase_write in Closed. destruct (generation0 =? generation) eqn:Same; [|now left].
    apply Nat.eqb_eq in Same as ->. now left; left.
Qed.

Lemma accepted_close_marks_every_direct_child_unwanted s actor members after id child parent :
  D.next s (D.Close actor members) = Some after -> In parent members ->
  D.get (D.instances after) id = Some child -> D.parent_generation child = Some parent ->
  D.is_wanted child = false.
Proof.
  intros Step Marked Located Parent.
  apply D.atomic_close_checks_exact_tree in Step as (Equivalent & ->).
  apply (Permutation_in parent Equivalent) in Marked. apply D.member_spec in Marked.
  unfold D.close_batch in Located. cbn [D.with_instances D.with_episodes D.instances] in Located.
  rewrite O.lookup_map_values in Located.
  destruct (D.get (D.instances s) id) as [previous|]; [|discriminate].
  cbn [option_map] in Located.
  destruct (D.parent_generation previous) as [prior_parent|] eqn:Previous; [|congruence].
  destruct (D.member prior_parent _) eqn:Included.
  - now injection Located as <-.
  - injection Located as <-. assert (prior_parent = parent) by congruence. congruence.
Qed.

Lemma accepted_child_row_existed_or_was_spawned s command after id child parent :
  D.next s command = Some after -> D.get (D.instances after) id = Some child ->
  D.parent_generation child = Some parent ->
  (exists old, D.get (D.instances s) id = Some old /\ D.parent_generation old = Some parent) \/
  (exists component slot, command = D.Spawn parent id component slot).
Proof.
  intros Step Located Parent.
  destruct (D.placement child) as [root|actual slot] eqn:Place.
  { unfold D.parent_generation in Parent. now rewrite Place in Parent. }
  unfold D.parent_generation in Parent. rewrite Place in Parent. injection Parent as <-.
  destruct (O.accepted_step_projects_immutable_instance_metadata _ _ _ Step) as (_ & _ & Metadata).
  specialize (Metadata id). unfold O.instance_metadata at 1 in Metadata.
  rewrite Located in Metadata. cbn [option_map] in Metadata.
  unfold O.immutable_instance in Metadata. rewrite Place in Metadata.
  assert (Prior : O.instance_metadata s id = Some (D.component child, D.AtSpawn actual slot) ->
    exists old, D.get (D.instances s) id = Some old /\ D.parent_generation old = Some actual).
  { unfold O.instance_metadata, O.immutable_instance. destruct (D.get (D.instances s) id) as [old|]; [|discriminate].
    cbn [option_map]. intros [= _ SamePlacement]. exists old. split; [reflexivity|].
    unfold D.parent_generation. now rewrite SamePlacement. }
  destruct command; cbn [option_map O.updated_instance_metadata] in Metadata; try (left; apply Prior; symmetry; exact Metadata).
  all: destruct (instance =? id) eqn:Same; try (left; apply Prior; symmetry; exact Metadata); try discriminate.
  right. apply Nat.eqb_eq in Same as ->. injection Metadata as _ ParentOfSpawn _.
  subst generation. now exists component, slot0.
Qed.

Lemma accepted_spawn_parent_is_activating s parent id component slot after :
  D.next s (D.Spawn parent id component slot) = Some after ->
  G.phase_at after parent = Some D.Activating.
Proof.
  intro Step.
  destruct (G.accepted_direct_step_projects_generation_observation _ _ _ Step) as (_ & _ & Phase).
  rewrite Phase. cbn [G.advance_phase].
  cbn [D.next] in Step. destruct (D.active_batch (D.routing_state s)); [discriminate|].
  cbn [D.ordinary_next] in Step.
  destruct (D.episode_at s parent) as [e|] eqn:At; cbn [D.then_check] in Step; [|discriminate].
  unfold D.spawn_child in Step.
  destruct (D.episode_definition s e); cbn [D.then_check] in Step; [|discriminate].
  apply D.guarded_accept in Step as (Guard & _).
  rewrite !andb_true_iff in Guard. destruct Guard as [[[[[MayEffect _] _] _] _] _].
  unfold D.may_effect in MayEffect. apply andb_true_iff in MayEffect as [Activating _].
  unfold G.phase_at. rewrite At. cbn [option_map]. unfold D.activating in Activating.
  now destruct (D.phase e).
Qed.

Theorem accepted_step_preserves_children_of_retired_unwanted s command after :
  O.invariant s -> children_of_retired_are_unwanted s ->
  D.next s command = Some after -> children_of_retired_are_unwanted after.
Proof.
  intros Inv Invariant Step id child parent Located Parent Retired.
  destruct (retiring_step_had_retired_parent_or_carries_close _ _ _ _ Step Retired)
    as [Old|(actor & members & -> & Marked)].
  2:{ eapply accepted_close_marks_every_direct_child_unwanted; eassumption. }
  destruct (accepted_child_row_existed_or_was_spawned _ _ _ _ _ _ Step Located Parent)
    as [(previous & At & PreviousParent)|(component & slot & ->)].
  - pose proof (O.instance_history _ Inv _ _ At) as Used.
    assert (Inactive : F.never_wanted_again s id).
    { unfold F.never_wanted_again, F.wanted_at. rewrite At. cbn [option_map].
      rewrite (Invariant _ _ _ At PreviousParent Old). discriminate. }
    destruct (F.accepted_step_cannot_revive_unwanted _ _ _ _ Step Used Inactive) as [_ Still].
    exact (F.unwanted_if_still_present _ _ _ Still Located).
  - pose proof (accepted_spawn_parent_is_activating _ _ _ _ _ _ Step) as Activating.
    unfold retired in Retired. now rewrite Activating in Retired; intuition discriminate.
Qed.

Theorem accepted_run_preserves_children_of_retired_unwanted s word after :
  O.invariant s -> children_of_retired_are_unwanted s ->
  D.run_checked s word = Some after -> children_of_retired_are_unwanted after.
Proof.
  revert s. induction word as [|command rest IH]; intros s Exact Invariant Run; cbn [D.run_checked] in Run.
  - now injection Run as <-.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate].
    apply (IH middle); [eapply O.accepted_step_preserves_exact_ownership|eapply accepted_step_preserves_children_of_retired_unwanted|];
      eassumption.
Qed.

Theorem reachable_children_of_retired_are_unwanted word s id child parent parent_episode :
  D.run_checked D.initial word = Some s -> D.get (D.instances s) id = Some child ->
  D.parent_generation child = Some parent -> D.episode_at s parent = Some parent_episode ->
  (D.phase parent_episode = D.Draining \/ D.phase parent_episode = D.Cleaning) ->
  D.is_wanted child = false.
Proof.
  intros Run Located Parent At Phase.
  assert (Invariant : children_of_retired_are_unwanted D.initial) by (unfold children_of_retired_are_unwanted; discriminate).
  pose proof (O.accepted_run_has_exact_ownership [] D.initial eq_refl) as Exact.
  pose proof (accepted_run_preserves_children_of_retired_unwanted _ _ _ Exact Invariant Run) as Retired.
  apply (Retired _ _ _ Located Parent).
  unfold retired, G.phase_at. rewrite At. cbn [option_map].
  destruct Phase as [Draining | Cleaning]; rewrite ?Draining, ?Cleaning; auto.
Qed.

Lemma retired_parent_cannot_supply_a_child_view s child parent parent_episode :
  D.parent_generation child = Some parent -> D.episode_at s parent = Some parent_episode ->
  (D.phase parent_episode = D.Draining \/ D.phase parent_episode = D.Cleaning) ->
  D.compute_view s child = None.
Proof.
  intros Parent At Phase. unfold D.compute_view. rewrite Parent.
  destruct (D.definition_of s child); cbn [D.then_check]; [|reflexivity].
  unfold D.active_id. rewrite At. unfold D.active.
  destruct Phase as [Draining | Cleaning]; rewrite ?Draining, ?Cleaning; reflexivity.
Qed.

Corollary retired_parent_cannot_begin_child s after id child generation captured parent parent_episode :
  D.get (D.instances s) id = Some child ->
  D.parent_generation child = Some parent -> D.episode_at s parent = Some parent_episode ->
  (D.phase parent_episode = D.Draining \/ D.phase parent_episode = D.Cleaning) ->
  D.next s (D.Begin id generation captured) <> Some after.
Proof.
  intros At Parent ParentAt Phase Begin.
  destruct (D.accepted_begin _ _ _ _ _ Begin) as (owner & _ & Owner & _ & Computed & _).
  assert (owner = child) by congruence. subst owner.
  rewrite (retired_parent_cannot_supply_a_child_view _ _ _ _ Parent ParentAt Phase) in Computed.
  discriminate.
Qed.

Theorem sweep_fixed_point_excludes_running_child_of_retired_parent
    word s id child generation parent parent_episode :
  D.run_checked D.initial word = Some s -> S.no_stale s ->
  D.get (D.instances s) id = Some child -> D.current_generation child = Some generation ->
  D.parent_generation child = Some parent -> D.episode_at s parent = Some parent_episode ->
  (D.phase parent_episode = D.Draining \/ D.phase parent_episode = D.Cleaning) ->
  exists child_episode, D.episode_at s generation = Some child_episode /\
    S.sweeping child_episode = false.
Proof.
  intros Run Quiet Located Points Parent At Phase.
  pose proof (O.accepted_run_has_exact_ownership _ _ Run) as Inv.
  pose proof (O.instance_history _ Inv _ _ Located) as Used.
  destruct (O.pointer_has_exact_episode _ _ _ _ Inv Located Points) as (episode & Present & Owner).
  exists episode. split; [exact Present|].
  assert (Current : D.current s episode = false).
  { unfold D.current, D.instance_of. rewrite Owner, Located.
    unfold D.same_target. rewrite (reachable_children_of_retired_are_unwanted
      _ _ _ _ _ _ Run Located Parent At Phase). reflexivity. }
  unfold S.no_stale, S.order in Quiet. apply in_rev in Used. specialize (Quiet id Used).
  unfold S.stale_here in Quiet. rewrite Located in Quiet. cbn [D.then_check] in Quiet.
  rewrite Points in Quiet. cbn [D.then_check] in Quiet.
  rewrite Present in Quiet. cbn [D.then_check] in Quiet.
  rewrite Current, andb_true_r in Quiet. unfold D.guarded in Quiet.
  now destruct (S.sweeping episode).
Qed.

End ChildRetirement.
Print Assumptions ChildRetirement.accepted_close_marks_every_direct_child_unwanted.
Print Assumptions ChildRetirement.accepted_step_preserves_children_of_retired_unwanted.
Print Assumptions ChildRetirement.reachable_children_of_retired_are_unwanted.
Print Assumptions ChildRetirement.retired_parent_cannot_begin_child.
Print Assumptions ChildRetirement.sweep_fixed_point_excludes_running_child_of_retired_parent.
