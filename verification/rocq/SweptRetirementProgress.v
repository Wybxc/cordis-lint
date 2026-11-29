(** Progress of the checked direct machine at a swept retirement boundary.
    The structural frontier is derived from the accepted prefix. Host
    settlement is asked only where the next receipt depends on it. *)
From Stdlib Require Import List Bool PeanoNat.
Require DirectLifecycle DirectOwnership DirectTableDomain DirectGenerationBudget SchedulerSweep
  DirectChildRetirement DirectRetirementFrontier SweptRetirementClosure.
Import ListNotations.

Module RetirementProgress.
Module D := DirectLifecycle.DirectReplay.
Module O := DirectOwnership.Ownership.
Module K := DirectTableDomain.DirectTableKeys.
Module G := DirectGenerationBudget.DirectBudget.
Module F := DirectRetirementFrontier.RetirementFrontier.
Module S := SchedulerSweep.Sweep.

Definition cleanup_shape episode :=
  (D.cleaning episode = false -> D.claimed episode = None) /\
  (D.cleaning episode = true -> D.startup_pending episode = false).

Definition cleanup_shapes s :=
  forall generation episode, D.episode_at s generation = Some episode -> cleanup_shape episode.

Lemma close_preserves_cleanup_shapes s actor reported after :
  cleanup_shapes s -> D.next s (D.Close actor reported) = Some after -> cleanup_shapes after.
Proof.
  intros Before Step query chosen Located.
  apply D.atomic_close_checks_exact_tree in Step as [_ ->].
  unfold D.episode_at in Located. cbn [D.close_batch D.with_instances D.with_episodes D.episodes] in Located.
  rewrite G.close_map_get in Located.
  destruct (D.episode_at s query) as [old|] eqn:At;
    unfold D.episode_at in At; rewrite At in Located; [|discriminate].
  cbn [option_map] in Located. destruct (D.member query _) eqn:Closed;
    injection Located as <-; [|exact (Before _ _ At)].
  apply D.member_spec in Closed.
  pose proof (G.closing_tree_only_open _ _ _ _ Closed) as Open.
  assert (NotCleaning : D.cleaning old = false).
  { unfold G.open_value, G.phase_at in Open. unfold D.episode_at in Open. rewrite At in Open.
    cbn [option_map] in Open. unfold D.cleaning.
    destruct (D.phase old); try reflexivity; intuition discriminate. }
  pose proof (Before _ _ At) as [Unclaimed _].
  unfold cleanup_shape. cbn [D.cleaning D.set_phase D.phase D.claimed D.startup_pending].
  split; [intros _; now apply Unclaimed|discriminate].
Qed.

Lemma accepted_step_preserves_cleanup_shapes s command after :
  cleanup_shapes s -> D.next s command = Some after -> cleanup_shapes after.
Proof.
  intros Before Step. destruct command; try solve [eapply close_preserves_cleanup_shapes; eassumption].
  all: K.expose_direct_write s Step.
  all: intros query episode Located; unfold D.episode_at in Located.
  all: try (lazymatch type of Located with context [if D.open_phase ?old then _ else _] =>
    destruct (D.open_phase old) end).
  all: cbn [D.with_instances D.with_episodes D.with_calls D.with_routing D.set_instance D.set_episode
    D.add_episode D.add_instance D.add_token D.add_call D.episodes] in Located.
  all: try solve [exact (Before _ _ Located)].
  all: try solve [
    lazymatch type of Located with D.get (D.drop _ ?actor) ?receiver = Some _ =>
      destruct (Nat.eq_dec actor receiver) as [->|Other];
        [rewrite D.get_drop_same in Located; discriminate
        |rewrite G.looked_up_drop_preserves_other in Located by exact Other; exact (Before _ _ Located)]
    end].
  all: rewrite O.put_get in Located;
    lazymatch type of Located with (if ?actor =? ?receiver then _ else _) = Some _ =>
      destruct (actor =? receiver) eqn:Same;
        [apply Nat.eqb_eq in Same as <-; injection Located as <-|exact (Before _ _ Located)]
    end.
  all: try solve [unfold cleanup_shape; cbn [D.new_episode D.cleaning D.phase D.claimed D.startup_pending];
    split; congruence].
  all: match goal with
  | Old : D.episode_at ?base ?actor = Some ?prior |- _ =>
      pose proof (Before _ _ Old) as Prior
  end.
  all: try solve [exact Prior].
  all: unfold cleanup_shape in *;
    cbn [D.set_phase D.set_journal D.phase D.claimed D.startup_pending D.cleaning] in *.
  all: try solve [split; intuition discriminate].
  all: try solve [rewrite !andb_true_iff in Guard; split; intuition discriminate].
  - assert (NotCleaning : D.cleaning e = false).
    { apply andb_true_iff in Guard as [Activating _].
      unfold D.cleaning, D.activating in *.
      destruct (D.phase e); congruence. }
    split; [intros _; now apply Prior|discriminate].
  - assert (NotCleaning : D.cleaning e = false).
    { rewrite !andb_true_iff in Guard. destruct Guard as [[Publishing _] _].
      unfold D.publish_phase, D.cleaning, D.starting, D.activating in *.
      destruct (D.has_startup_jobs e), (D.phase e); cbn [andb orb] in Publishing; congruence. }
    split; [intros _; now apply Prior|discriminate].
  - rewrite !andb_true_iff in Guard. destruct Guard as [[Cleaning _] _].
    change ((D.cleaning e = false -> Some token = None) /\
      (D.cleaning e = true -> D.startup_pending e = false)).
    split; [congruence|exact (proj2 Prior)].
Qed.

Theorem accepted_reachable_cleanup_shape word s :
  D.run_checked D.initial word = Some s -> cleanup_shapes s.
Proof.
  assert (Preserves : forall initial, cleanup_shapes initial ->
    D.run_checked initial word = Some s -> cleanup_shapes s).
  { induction word as [|command rest IH]; intros initial Before Run; cbn [D.run_checked] in Run.
    - now injection Run as <-.
    - destruct (D.next initial command) as [middle|] eqn:Step; [|discriminate].
      apply (IH middle); [eapply accepted_step_preserves_cleanup_shapes; eassumption|exact Run]. }
  intro Run. eapply Preserves; [|exact Run]. intros query episode Impossible. discriminate.
Qed.

Definition frontier s generation episode :=
  D.episode_at s generation = Some episode /\ F.retiring_phase episode = true /\
  D.dependent_held s generation = false /\
  forall id child, In (id, child) (D.child_instances s generation) ->
    D.current_generation child = None.

Theorem swept_prefix_has_structural_retirement_frontier word s :
  D.run_checked D.initial word = Some s ->
  S.no_stale s ->
  (forall generation episode, D.episode_at s generation = Some episode -> D.activating episode = false) ->
  (exists generation episode, D.episode_at s generation = Some episode /\ F.retiring_phase episode = true) ->
  exists generation episode, frontier s generation episode.
Proof.
  intros Run NoStale Outside Nonempty.
  apply (F.some_retiring_generation_has_no_begun_holders _ _ Run Nonempty).
  intros generation episode Located Retired.
  exact (SweptRetirementClosure.SweptRetirement.reachable_sweep_fixed_point_closes_every_retiring_blocker
    _ _ _ _ Run NoStale Outside Located Retired).
Qed.

Lemma located_child_entry word s generation id row :
  D.run_checked D.initial word = Some s ->
  In (id, row) (D.child_instances s generation) ->
  D.get (D.instances s) id = Some row /\ D.parent_generation row = Some generation.
Proof.
  intros Run Child. unfold D.child_instances in Child. apply filter_In in Child as [At Parent].
  cbn [snd] in Parent. destruct (D.parent_generation row) as [actual|] eqn:Link; [|discriminate].
  apply Nat.eqb_eq in Parent as <-.
  split; [|reflexivity]. apply O.unique_entry_in_table_is_exact_lookup; [|exact At].
  exact (proj1 (K.accepted_run_has_unique_keys _ _ Run)).
Qed.

Lemma retiring_phase_disjunction episode :
  F.retiring_phase episode = true -> D.phase episode = D.Draining \/ D.phase episode = D.Cleaning.
Proof.
  unfold F.retiring_phase, D.draining, D.cleaning.
  destruct (D.phase episode); intuition discriminate.
Qed.

Section HostSettlement.
  Context {Outcome : Type}.
  Variable startup_settled : D.State -> nat -> Prop.
  Variable cleanup_report : D.State -> nat -> nat -> option Outcome.

  Record host_ready s generation episode := settled {
    no_invocation_hold : D.invocation_held s generation = false;
    pending_startup_settled : D.startup_pending episode = true ->
      startup_settled s generation /\ D.can_finish_startup s episode = true;
    claimed_outcome_reported : forall token, D.claimed episode = Some token ->
      exists outcome, cleanup_report s generation token = Some outcome
  }.

  Inductive retirement_action s generation episode : D.Command -> Prop :=
  | remove_child id child :
      In (id, child) (D.child_instances s generation) ->
      D.is_wanted child = false -> D.current_generation child = None ->
      retirement_action s generation episode (D.Remove id)
  | finish_startup :
      D.phase episode = D.Draining -> D.startup_pending episode = true -> startup_settled s generation ->
      retirement_action s generation episode (D.StartupDone generation)
  | begin_cleanup : retirement_action s generation episode (D.Clean generation)
  | claim_head token owned rest :
      D.journal episode = (token, owned) :: rest ->
      retirement_action s generation episode (D.Claim generation token)
  | record_undo token outcome :
      D.claimed episode = Some token -> cleanup_report s generation token = Some outcome ->
      retirement_action s generation episode (D.Undo generation token)
  | finish_retirement : retirement_action s generation episode (D.Finish generation).

  (** This is the actual executable next step, with the returned state
      determined by DirectReplay. Outcome evidence is a host premise for
      Undo, whose direct label carries the exact generation and token. *)
  Theorem ready_structural_frontier_has_actual_next word s generation episode :
    D.run_checked D.initial word = Some s ->
    D.active_batch (D.routing_state s) = None ->
    frontier s generation episode -> host_ready s generation episode ->
    exists command after,
      retirement_action s generation episode command /\ D.next s command = Some after.
  Proof.
    intros Run Idle (Located & Retired & Dependents & Dormant) [Invocations StartupReport UndoReport].
    pose proof (accepted_reachable_cleanup_shape _ _ Run _ _ Located) as [Unclaimed NoPending].
    destruct (D.child_instances s generation) as [|[id child] rest] eqn:Children.
    2:{
      assert (Member : In (id, child) (D.child_instances s generation)) by (rewrite Children; now left).
      destruct (located_child_entry _ _ _ _ _ Run Member) as [ChildAt Parent].
      pose proof (DirectChildRetirement.ChildRetirement.reachable_children_of_retired_are_unwanted
        _ _ _ _ _ _ Run ChildAt Parent Located (retiring_phase_disjunction _ Retired)) as Unwanted.
      pose proof (Dormant id child ltac:(now left)) as Current.
      exists (D.Remove id). eexists. split.
      - eapply remove_child; eassumption.
      - cbn [D.next]. rewrite Idle. cbn [D.ordinary_next]. unfold D.remove.
        rewrite ChildAt. cbn [D.then_check]. rewrite Unwanted, Current. reflexivity. }
    destruct (retiring_phase_disjunction _ Retired) as [Draining|Cleaning].
    - assert (Claimed : D.claimed episode = None) by (apply Unclaimed; unfold D.cleaning; now rewrite Draining).
      destruct (D.startup_pending episode) eqn:Pending.
      + destruct (StartupReport eq_refl) as [Settled CanFinish].
        exists (D.StartupDone generation). eexists. split.
        * now apply finish_startup.
        * cbn [D.next]. rewrite Idle. cbn [D.ordinary_next]. rewrite Located. cbn [D.then_check].
          unfold D.mark_startup_done. now rewrite Pending, CanFinish.
      + exists (D.Clean generation). eexists. split; [constructor|].
        cbn [D.next]. rewrite Idle. cbn [D.ordinary_next]. rewrite Located. cbn [D.then_check].
        unfold D.cleanup, D.clean_ready, D.no_claim, D.draining.
        now rewrite Draining, Pending, Claimed, Dependents, Invocations, Children.
    - assert (Pending : D.startup_pending episode = false) by (apply NoPending; unfold D.cleaning; now rewrite Cleaning).
      destruct (D.claimed episode) as [token|] eqn:Claimed.
      + destruct (UndoReport token eq_refl) as (outcome & Receipt).
        exists (D.Undo generation token). eexists. split.
        * eapply record_undo; eassumption.
        * cbn [D.next]. rewrite Idle. cbn [D.ordinary_next]. rewrite Located. cbn [D.then_check].
          unfold D.complete_undo, D.cleaning. rewrite Claimed, Cleaning. cbn [D.then_check]. now rewrite Nat.eqb_refl.
      + destruct (D.journal episode) as [|[token owned] rest] eqn:Journal.
        * pose proof (O.accepted_run_has_exact_ownership _ _ Run) as Inv.
          destruct (O.episode_has_exact_pointer _ _ _ Inv Located) as (owner & Owner & _).
          exists (D.Finish generation). eexists. split; [constructor|].
          cbn [D.next]. rewrite Idle. cbn [D.ordinary_next]. rewrite Located. cbn [D.then_check].
          unfold D.finish. rewrite Owner. cbn [D.then_check].
          unfold D.both_empty, D.journal_empty, D.no_claim, D.cleaning.
          now rewrite Cleaning, Journal, Claimed, Pending, Dependents, Invocations, Children.
        * exists (D.Claim generation token). eexists. split.
          -- eapply claim_head; eassumption.
          -- cbn [D.next]. rewrite Idle. cbn [D.ordinary_next]. rewrite Located. cbn [D.then_check].
             unfold D.claim_entry, D.no_claim, D.cleaning. now rewrite Journal, Claimed, Cleaning, Nat.eqb_refl.
  Qed.

  Theorem swept_retirement_has_actual_next word s :
    D.run_checked D.initial word = Some s ->
    S.no_stale s ->
    (forall generation episode, D.episode_at s generation = Some episode -> D.activating episode = false) ->
    D.active_batch (D.routing_state s) = None ->
    (exists generation episode, D.episode_at s generation = Some episode /\ F.retiring_phase episode = true) ->
    (forall generation episode, frontier s generation episode -> host_ready s generation episode) ->
    exists generation episode command after,
      frontier s generation episode /\ retirement_action s generation episode command /\
      D.next s command = Some after.
  Proof.
    intros Run NoStale Outside Idle Nonempty Ready.
    destruct (swept_prefix_has_structural_retirement_frontier _ _ Run NoStale Outside Nonempty)
      as (generation & episode & Front).
    destruct (ready_structural_frontier_has_actual_next _ _ _ _ Run Idle Front (Ready _ _ Front))
      as (command & after & Action & Step).
    now exists generation, episode, command, after.
  Qed.
End HostSettlement.

End RetirementProgress.

Print Assumptions RetirementProgress.accepted_reachable_cleanup_shape.
Print Assumptions RetirementProgress.swept_prefix_has_structural_retirement_frontier.
Print Assumptions RetirementProgress.ready_structural_frontier_has_actual_next.
Print Assumptions RetirementProgress.swept_retirement_has_actual_next.
