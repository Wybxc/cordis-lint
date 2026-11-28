(** A checked child instance retains its physical parent episode until removal,
    including children that never begin. *)
From Stdlib Require Import List PeanoNat Bool Permutation.
Require DirectLifecycle DirectOwnership DirectSpawnBudget DirectAttemptFrames.
Import ListNotations.

Module ChildAncestry.
Module D := DirectLifecycle.DirectReplay.
Module O := DirectOwnership.Ownership.
Module E := DirectAttemptFrames.EpisodeFrame.
Module S := DirectSpawnBudget.SpawnBudget.

Definition live_parent_links s :=
  forall id x parent, D.get (D.instances s) id = Some x -> D.parent_generation x = Some parent ->
    exists e, D.episode_at s parent = Some e.

Lemma recorded_child_prevents_parent_finish s after i x parent :
  D.get (D.instances s) i = Some x -> D.parent_generation x = Some parent ->
  D.next s (D.Finish parent) <> Some after.
Proof.
  intros Located Parent Finished.
  apply D.finish_removes_only_unheld_empty_generation in Finished
    as (e & _ & _ & _ & _ & _ & _ & _ & NoChildren & _).
  assert (In (i, x) (D.child_instances s parent)).
  { unfold D.child_instances. apply filter_In. split.
    - now apply D.get_recorded in Located.
    - cbn [snd]. now rewrite Parent, Nat.eqb_refl. }
  now rewrite NoChildren in H.
Qed.

Lemma accepted_existing_parent_link_persists s command after i previous parent :
  live_parent_links s ->
  D.get (D.instances s) i = Some previous -> D.parent_generation previous = Some parent ->
  D.next s command = Some after -> exists e, D.episode_at after parent = Some e.
Proof.
  intros Parents Located Parent Accepted.
  destruct (Parents _ _ _ Located Parent) as (episode & Present).
  eapply E.episode_stays_present_without_finish; [exact Accepted| |exact Present].
  intro Finish. subst command. exact (recorded_child_prevents_parent_finish _ _ _ _ _ Located Parent Accepted).
Qed.

Theorem accepted_step_keeps_child_parent_live s command after :
  live_parent_links s -> D.next s command = Some after -> live_parent_links after.
Proof.
  intros Parents Accepted id row parent Located Parent.
  pose proof (O.accepted_step_projects_immutable_instance_metadata _ _ _ Accepted) as (_ & _ & Covers).
  assert (Metadata : O.updated_instance_metadata s command id = Some (O.immutable_instance row)).
  { rewrite <- Covers. unfold O.instance_metadata. now rewrite Located. }
  assert (Previous : O.instance_metadata s id = Some (O.immutable_instance row) ->
    exists e, D.episode_at after parent = Some e).
  { unfold O.instance_metadata. destruct (D.get (D.instances s) id) as [previous|] eqn:Found;
      [|discriminate]. cbn [option_map].
    unfold O.immutable_instance. intros [= _ Same].
    eapply accepted_existing_parent_link_persists; try eassumption.
    unfold D.parent_generation in *. now rewrite Same. }
  destruct command; cbn [O.updated_instance_metadata] in Metadata; try now apply Previous.
  - destruct (instance =? id); [|now apply Previous].
    unfold O.immutable_instance in Metadata. injection Metadata as _ Place.
    unfold D.parent_generation in Parent. now rewrite <- Place in Parent.
  - destruct (instance =? id); [|now apply Previous].
    unfold O.immutable_instance in Metadata. injection Metadata as _ Place.
    unfold D.parent_generation in Parent. rewrite <- Place in Parent.
    injection Parent as <-.
    pose proof Accepted as Spawn.
    apply S.accepted_spawn_uses_declared_edge in Spawn as (e & _ & _ & _ & Present & _).
    eapply E.episode_stays_present_without_finish; [exact Accepted|discriminate|exact Present].
  - destruct (instance =? id); [discriminate|now apply Previous].
Qed.

Theorem reachable_child_has_its_parent_episode word after :
  D.run_checked D.initial word = Some after -> live_parent_links after.
Proof.
  enough (forall s, live_parent_links s -> D.run_checked s word = Some after -> live_parent_links after) as General.
  { apply General. unfold live_parent_links. cbn [D.initial D.instances D.get find option_map]. discriminate. }
  induction word as [|command rest IH]; intros s Links Accepted; cbn [D.run_checked] in Accepted.
  - inversion Accepted. now subst after.
  - destruct (D.next s command) as [next|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted. apply (IH next); [exact (accepted_step_keeps_child_parent_live _ _ _ Links Step)|exact Accepted].
Qed.

Lemma child_cannot_receive_root_request s after id kind child parent :
  D.get (D.instances s) id = Some child -> D.parent_generation child = Some parent ->
  D.next s (D.Request id kind) <> Some after.
Proof.
  intros Found Parent. cbn [D.next].
  destruct (D.active_batch (D.routing_state s)); [discriminate|].
  cbn [D.ordinary_next]. unfold D.request. rewrite Found. cbn [D.then_check].
  unfold D.root_scope, D.parent_generation in *.
  destruct (D.placement child); discriminate.
Qed.

Lemma nonhead_close_member_has_a_marked_direct_parent s fuel actor generation :
  In generation (D.closing_tree s fuel actor) -> generation <> actor ->
  exists parent id row,
    In parent (D.closing_tree s fuel actor) /\ In (id, row) (D.instances s) /\
    D.parent_generation row = Some parent /\ D.current_generation row = Some generation.
Proof.
  revert actor. induction fuel as [|fuel IH]; intros actor Included Other; cbn [D.closing_tree] in Included;
    [contradiction|].
  destruct (D.episode_at s actor) as [episode|] eqn:At; [|contradiction].
  destruct (D.open_phase episode) eqn:Open; [|contradiction].
  destruct Included as [Same|Below]; [congruence|].
  apply in_flat_map in Below as (child & Listed & InSubtree).
  destruct (Nat.eq_dec generation child) as [->|Different].
  - destruct (O.current_child_in_lookup_tree _ _ _ Listed) as (id & row & Record & Parent & Current).
    exists actor, id, row. repeat split; try assumption.
    cbn [D.closing_tree]. rewrite At, Open. now left.
  - destruct (IH _ InSubtree Different) as (parent & id & row & Below & Record & Parent & Current).
    exists parent, id, row. repeat split; try assumption.
    cbn [D.closing_tree]. rewrite At, Open. right. apply in_flat_map. exists child. auto.
Qed.

Theorem accepted_child_close_is_own_or_marks_the_same_parent
    word s after child row parent generation actor members :
  D.run_checked D.initial word = Some s ->
  D.get (D.instances s) child = Some row -> D.parent_generation row = Some parent ->
  D.current_generation row = Some generation ->
  D.next s (D.Close actor members) = Some after -> In generation members ->
  generation = actor \/ In parent members.
Proof.
  intros Run Located Parent Current Close Included.
  destruct (Nat.eq_dec generation actor) as [Same|Different]; [now left|right].
  apply D.atomic_close_checks_exact_tree in Close as [Exact _].
  pose proof (Permutation_in generation Exact Included) as InTree.
  destruct (nonhead_close_member_has_a_marked_direct_parent _ _ _ _ InTree Different)
    as (recorded_parent & id & other & Marked & Record & ParentOfOther & OtherPointer).
  pose proof (O.accepted_run_has_exact_ownership _ _ Run) as Inv.
  destruct (O.K.accepted_run_has_unique_keys _ _ Run) as [Unique _].
  pose proof (O.unique_entry_in_table_is_exact_lookup _ _ _ Unique Record) as OtherLocated.
  destruct (O.pointer_has_exact_episode _ _ _ _ Inv Located Current) as (episode & At & Owner).
  destruct (O.pointer_has_exact_episode _ _ _ _ Inv OtherLocated OtherPointer) as (other_episode & At' & Owner').
  assert (SameEpisode : episode = other_episode) by congruence. subst other_episode.
  assert (SameId : child = id) by congruence. subst id.
  assert (SameRow : row = other) by congruence. subst other.
  assert (SameParent : parent = recorded_parent) by congruence. subst recorded_parent.
  exact (Permutation_in parent (Permutation_sym Exact) Marked).
Qed.

End ChildAncestry.
Print Assumptions ChildAncestry.reachable_child_has_its_parent_episode.
Print Assumptions ChildAncestry.accepted_child_close_is_own_or_marks_the_same_parent.
