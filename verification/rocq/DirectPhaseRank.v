(** Auxiliary monotonic lifetime index over the checked phase projection. *)
From Stdlib Require Import List PeanoNat Bool Lia.
Require DirectGenerationBudget.
Import ListNotations.

Module PhaseRank.
Module G := DirectGenerationBudget.DirectBudget.
Module D := G.D.

Definition index (p : option D.Phase) :=
  match p with
  | Some D.Activating => 1 | Some D.Starting => 2 | Some D.Active => 3
  | Some D.Draining => 4 | Some D.Cleaning => 5 | None => 6
  end.
Definition rank s g := if D.member g (D.used_generations s) then index (G.phase_at s g) else 0.

Lemma rank_6_iff_finished s g : rank s g = 6 <->
  In g (D.used_generations s) /\ G.phase_at s g = None.
Proof.
  unfold rank. rewrite <- (D.member_spec g (D.used_generations s)).
  destruct (D.member g (D.used_generations s)), (G.phase_at s g) as [[]|];
    cbn [index]; split; intuition discriminate.
Qed.

Theorem observed_step_keeps_monotone_generation_rank s command after query :
  G.observation s command after -> rank s query <= rank after query.
Proof.
  intros [History [Allowed Phases]]. unfold rank. rewrite History, Phases.
  destruct command; cbn [G.birth app G.advance_phase G.admitted_phase] in *; try lia.
  - unfold D.member at 2. cbn [existsb]. unfold G.phase_write.
    rewrite (Nat.eqb_sym generation query). destruct (query =? generation) eqn:Same; cbn [orb]; [|reflexivity].
    apply Nat.eqb_eq in Same as ->. apply (proj2 (D.member_false_spec _ _)) in Allowed.
    rewrite Allowed. cbn [index]. lia.
  - unfold G.phase_write. destruct (generation =? query) eqn:Hit; [|lia].
    apply Nat.eqb_eq in Hit as ->. rewrite Allowed.
    destruct (D.member query (D.used_generations s)); cbn [index]; lia.
  - unfold G.phase_write. destruct (generation =? query) eqn:Hit; [|lia].
    apply Nat.eqb_eq in Hit as ->. destruct Allowed as [Old|Old]; rewrite Old;
      destruct (D.member query (D.used_generations s)); cbn [index]; lia.
  - destruct (D.member query newly_closed) eqn:Close; [|lia].
    apply D.member_spec in Close. destruct Allowed as (_ & _ & Opened).
    destruct (Opened _ Close) as [Old|[Old|Old]]; rewrite Old;
      destruct (D.member query (D.used_generations s)); cbn [index]; lia.
  - unfold G.phase_write. destruct (generation =? query) eqn:Hit; [|lia].
    apply Nat.eqb_eq in Hit as ->. rewrite Allowed.
    destruct (D.member query (D.used_generations s)); cbn [index]; lia.
  - unfold G.phase_write. destruct (generation =? query) eqn:Hit; [|lia].
    apply Nat.eqb_eq in Hit as ->. rewrite Allowed.
    destruct (D.member query (D.used_generations s)); cbn [index]; lia.
Qed.

Theorem observed_run_keeps_monotone_generation_rank s word after query :
  G.ObservedRun s word after -> rank s query <= rank after query.
Proof.
  intros Run. induction Run; try lia.
  pose proof (observed_step_keeps_monotone_generation_rank _ _ _ query H). lia.
Qed.

Theorem accepted_direct_run_cannot_reopen_finished_generation s word after query :
  D.run_checked s word = Some after ->
  In query (D.used_generations s) -> G.phase_at s query = None ->
  In query (D.used_generations after) /\ G.phase_at after query = None.
Proof.
  intros Run Old NoneBefore. apply G.direct_run_has_generation_observations in Run.
  pose proof (observed_run_keeps_monotone_generation_rank _ _ _ query Run) as Progress.
  assert (Bound : rank after query <= 6).
  { unfold rank. destruct (D.member query (D.used_generations after)), (G.phase_at after query) as [[]|];
      cbn [index]; lia. }
  pose proof (proj2 (rank_6_iff_finished s query) (conj Old NoneBefore)) as Finished.
  rewrite Finished in Progress. apply rank_6_iff_finished. lia.
Qed.

End PhaseRank.
Print Assumptions PhaseRank.observed_step_keeps_monotone_generation_rank.
Print Assumptions PhaseRank.accepted_direct_run_cannot_reopen_finished_generation.
