(** The settled sweep leaves no open episode holding a retired generation,
    at scheduler boundaries with no activation body in flight. *)
From Stdlib Require Import List Bool.
Require DirectLifecycle DirectOwnership SchedulerSweep FixedChildViews.
Import ListNotations.

Module SweptRetirement.
Module D := DirectLifecycle.DirectReplay.
Module O := DirectOwnership.Ownership.
Module S := SchedulerSweep.Sweep.

Lemma current_view_and_parent_are_exact s episode :
  D.current s episode = true ->
  exists owner,
    D.instance_of s episode = Some owner /\
    D.compute_view s owner = Some (D.view episode).
Proof.
  unfold D.current, D.same_target.
  destruct (D.instance_of s episode) as [owner|]; [|discriminate].
  destruct (D.compute_view s owner) as [expected|] eqn:Capture; rewrite !andb_true_iff;
    try (intros [[_ Impossible] _]; discriminate).
  intros [[_ View] _]. apply D.eq_view_spec in View.
  exists owner. split; [reflexivity|]. now rewrite View.
Qed.

Lemma computed_parent_is_active s owner view parent :
  D.compute_view s owner = Some view ->
  D.parent_generation owner = Some parent ->
  D.active_id s parent = true.
Proof.
  intros Capture Parent. unfold D.compute_view in Capture.
  destruct (D.definition_of s owner); cbn [D.then_check] in Capture; [|discriminate].
  rewrite Parent in Capture. destruct (D.active_id s parent); congruence.
Qed.

Lemma current_prerequisite_is_active s episode provider :
  D.current s episode = true ->
  ((exists key, In (key, provider) (D.view episode)) \/ D.episode_parent s episode = Some provider) ->
  D.active_id s provider = true.
Proof.
  intros Current Held.
  destruct (current_view_and_parent_are_exact _ _ Current) as (owner & Owns & View).
  destruct Held as [(key & Binding)|Parent].
  - exact (FixedChildViews.ChildView.computed_view_uses_active_generations _ _ _ _ _ View Binding).
  - unfold D.episode_parent in Parent. rewrite Owns in Parent. cbn [D.then_check] in Parent.
    exact (computed_parent_is_active _ _ _ _ View Parent).
Qed.

Lemma sweep_fixed_point_keeps_open_rows_current s generation episode :
  O.invariant s ->
  S.no_stale s ->
  D.episode_at s generation = Some episode ->
  S.sweeping episode = true ->
  D.current s episode = true.
Proof.
  intros Invariant Stable Present Swept.
  destruct (O.episode_has_exact_pointer _ _ _ Invariant Present) as (row & Owner & Pointer).
  unfold D.instance_of in Owner.
  pose proof (O.instance_history _ Invariant _ _ Owner) as Recorded.
  apply (in_rev (D.used_instances s) (D.owner_instance episode)) in Recorded.
  specialize (Stable _ Recorded).
  unfold S.stale_here in Stable. rewrite Owner in Stable. cbn [D.then_check] in Stable.
  rewrite Pointer in Stable. cbn [D.then_check] in Stable.
  rewrite Present in Stable. cbn [D.then_check] in Stable. rewrite Swept in Stable.
  cbn [D.then_check andb] in Stable.
  destruct (D.current s episode); [reflexivity|discriminate].
Qed.

Theorem reachable_sweep_fixed_point_closes_every_retiring_blocker
    word s provider retiring :
  D.run_checked D.initial word = Some s ->
  S.no_stale s ->
  (forall generation episode, D.episode_at s generation = Some episode -> D.activating episode = false) ->
  D.episode_at s provider = Some retiring ->
  D.draining retiring || D.cleaning retiring = true ->
  forall other episode,
  D.episode_at s other = Some episode ->
  ((exists key, In (key, provider) (D.view episode)) \/ D.episode_parent s episode = Some provider) ->
  D.draining episode || D.cleaning episode = true.
Proof.
  intros Run Stable Outside Target Retired other episode Present Held.
  pose proof (O.accepted_run_has_exact_ownership _ _ Run) as Invariant.
  assert (NotActive : D.active_id s provider = false).
  { unfold D.active_id. rewrite Target. unfold D.draining, D.cleaning, D.active in *.
    destruct (D.phase retiring); try discriminate; reflexivity. }
  assert (NotCurrent : D.current s episode <> true).
  { intro Current. pose proof (current_prerequisite_is_active _ _ _ Current Held) as Active.
    congruence. }
  assert (NotSwept : S.sweeping episode <> true).
  { intro Swept. apply NotCurrent.
    exact (sweep_fixed_point_keeps_open_rows_current _ _ _ Invariant Stable Present Swept). }
  specialize (Outside _ _ Present).
  unfold D.activating, S.sweeping, D.active, D.starting, D.draining, D.cleaning in *.
  destruct (D.phase episode); try contradiction || discriminate || reflexivity.
Qed.

End SweptRetirement.
Print Assumptions SweptRetirement.reachable_sweep_fixed_point_closes_every_retiring_blocker.
