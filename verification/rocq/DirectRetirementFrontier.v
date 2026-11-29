(** The latest-born retiring generation has no begun blockers when the
    retiring set is closed under captured dependencies and parent links. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require DirectLifecycle DirectOwnership DirectTableDomain DirectRetirementTopology.
Import ListNotations.

Module RetirementFrontier.
Module D := DirectLifecycle.DirectReplay.
Module O := DirectOwnership.Ownership.
Module K := DirectTableDomain.DirectTableKeys.
Import DirectRetirementTopology.RetirementTopology.

Definition retiring_phase episode := D.draining episode || D.cleaning episode.

Definition retiring_blockers_closed s provider :=
  forall other episode, D.episode_at s other = Some episode ->
    ((exists key, In (key, provider) (D.view episode)) \/ D.episode_parent s episode = Some provider) ->
    retiring_phase episode = true.

Lemma closed_dependents_latest_has_no_begun_holders word s generation :
  D.run_checked D.initial word = Some s ->
  retiring_blockers_closed s generation ->
  (forall other e, D.episode_at s other = Some e -> retiring_phase e = true ->
    begin_ordinal s other <= begin_ordinal s generation) ->
  D.dependent_held s generation = false /\
    forall id row, In (id, row) (D.child_instances s generation) -> D.current_generation row = None.
Proof.
  intros Run Closed Latest.
  pose proof (K.accepted_run_has_unique_keys _ _ Run) as [Instances Episodes].
  pose proof (O.accepted_run_has_exact_ownership _ _ Run) as Inv.
  pose proof (reachable_generation_prerequisites_are_strictly_earlier _ _ Run) as Order.
  split.
  - destruct (D.dependent_held s generation) eqn:Held; [|reflexivity].
    apply D.dependent_spec in Held as (other & e & Present & Binding).
    assert (At : D.episode_at s other = Some e)
      by (apply O.unique_entry_in_table_is_exact_lookup; assumption).
    apply in_map_iff in Binding as ([key provider] & Same & Binding).
    cbn [snd] in Same. subst provider.
    assert (Retiring : retiring_phase e = true) by (apply (Closed _ _ At); left; now exists key).
    pose proof (Latest _ _ At Retiring) as NotLater.
    destruct (Order _ _ At) as [Capture _].
    destruct (Capture _ _ Binding) as (_ & _ & Later).
    exfalso. lia.
  - intros id row Child. destruct (D.current_generation row) as [other|] eqn:Current; [|reflexivity].
    unfold D.child_instances in Child. apply filter_In in Child as [Present Parent].
    cbn [snd] in Parent.
    destruct (D.parent_generation row) as [provider|] eqn:Link; [|discriminate].
    apply Nat.eqb_eq in Parent as <-.
    assert (Owner : D.get (D.instances s) id = Some row)
      by (apply O.unique_entry_in_table_is_exact_lookup; assumption).
    destruct (O.pointer_has_exact_episode _ _ _ _ Inv Owner Current) as (e & At & OwnerId).
    assert (ExactParent : D.episode_parent s e = Some generation).
    { unfold D.episode_parent, D.instance_of. now rewrite OwnerId, Owner. }
    assert (Retiring : retiring_phase e = true) by (apply (Closed _ _ At); now right).
    pose proof (Latest _ _ At Retiring) as NotLater.
    destruct (Order _ _ At) as [_ ParentOlder].
    destruct (ParentOlder _ ExactParent) as (_ & _ & Later).
    exfalso. lia.
Qed.

Theorem some_retiring_generation_has_no_begun_holders word s :
  D.run_checked D.initial word = Some s ->
  (exists generation e, D.episode_at s generation = Some e /\ retiring_phase e = true) ->
  (forall generation e, D.episode_at s generation = Some e -> retiring_phase e = true ->
    retiring_blockers_closed s generation) ->
  exists generation e,
    D.episode_at s generation = Some e /\ retiring_phase e = true /\
    D.dependent_held s generation = false /\
    forall id row, In (id, row) (D.child_instances s generation) -> D.current_generation row = None.
Proof.
  intros Run (witness & episode & At & Retiring) Closed.
  set (rows := filter (fun row => retiring_phase (snd row)) (D.episodes s)).
  assert (Present : In (witness, episode) rows).
  { apply filter_In. split; [now apply D.get_recorded|exact Retiring]. }
  destruct rows as [|first rest] eqn:Candidates; [contradiction|].
  destruct (finite_nonempty_list_has_maximizer (fun row : nat * D.Episode => begin_ordinal s (fst row)) first rest)
    as ([generation e] & Latest & Maximum).
  rewrite <- Candidates in Latest. apply filter_In in Latest as [Listed RetiringNow].
  pose proof (K.accepted_run_has_unique_keys _ _ Run) as [_ Episodes].
  assert (Located : D.episode_at s generation = Some e)
    by (apply O.unique_entry_in_table_is_exact_lookup; assumption).
  exists generation, e. split; [exact Located|]. split; [exact RetiringNow|].
  apply (closed_dependents_latest_has_no_begun_holders word s generation Run (Closed _ _ Located RetiringNow)).
  intros other ep Here Retired. apply (Maximum (other, ep)).
  rewrite <- Candidates. apply filter_In. split; [now apply D.get_recorded|exact Retired].
Qed.

End RetirementFrontier.
Print Assumptions RetirementFrontier.some_retiring_generation_has_no_begun_holders.
