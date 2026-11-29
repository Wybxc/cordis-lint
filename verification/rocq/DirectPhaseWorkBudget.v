(** A physical generation funds its own one-way lifecycle phase changes. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require DirectLifecycle DirectGenerationBudget DirectPhaseRank DirectOwnership DirectSpawnBudget.
Import ListNotations.

Module PhaseWork.
Module D := DirectLifecycle.DirectReplay.
Module G := DirectGenerationBudget.DirectBudget.
Module P := DirectPhaseRank.PhaseRank.
Module O := DirectOwnership.Ownership.
Module A := DirectSpawnBudget.SpawnBudget.

Definition phase_actor command :=
  match command with
  | D.StartingEvent g | D.Publish g | D.Close g _ | D.Clean g | D.Finish g => Some g
  | _ => None
  end.

Definition phase_work command :=
  match phase_actor command with Some _ => 1 | None => 0 end.
Definition credit s g := 6 - P.rank s g.
Definition remaining_work s := A.sum_by (credit s) (D.used_generations s).

Lemma spends_actor_phase s command actor :
  G.admitted_phase s command -> phase_actor command = Some actor ->
  (exists phase, G.phase_at s actor = Some phase) /\
  P.index (G.phase_at s actor) < P.index (G.advance_phase s command actor).
Proof.
  destruct command; cbn [phase_actor] in *; try discriminate.
  all: intros Allowed Equal; injection Equal as <-.
  all: cbn [G.admitted_phase G.advance_phase] in *.
  all: try (unfold G.phase_write; rewrite Nat.eqb_refl).
  - rewrite Allowed. split; [eauto|cbn [P.index]; lia].
  - destruct Allowed as [Old|Old]; rewrite Old; (split; [eauto|cbn [P.index]; lia]).
  - destruct Allowed as (Root & _ & Open).
    rewrite (proj2 (D.member_spec _ _) Root).
    specialize (Open _ Root). destruct Open as [Old|[Old|Old]]; rewrite Old;
      (split; [eauto|cbn [P.index]; lia]).
  - rewrite Allowed. split; [eauto|cbn [P.index]; lia].
  - rewrite Allowed. split; [eauto|cbn [P.index]; lia].
Qed.

Lemma present_phase_has_allocation s g p :
  O.invariant s -> G.phase_at s g = Some p -> In g (D.used_generations s).
Proof.
  intros Invariant Phase.
  unfold G.phase_at, D.episode_at in Phase.
  destruct (D.get (D.episodes s) g) as [entry|] eqn:At; [|discriminate].
  exact (O.generation_history _ Invariant _ _ At).
Qed.

Lemma strictly_lower_actor_credit s command after g :
  G.observation s command after -> O.invariant s -> phase_actor command = Some g ->
  In g (D.used_generations s) /\ 1 + credit after g <= credit s g.
Proof.
  intros (History & Allowed & Phases) Inv Actor.
  destruct (spends_actor_phase _ _ _ Allowed Actor) as ((p & Before) & Changes).
  assert (Used : In g (D.used_generations s)) by (eapply present_phase_has_allocation; eauto).
  assert (UsedAfter : In g (D.used_generations after)) by
    (rewrite History; apply in_or_app; now right).
  split; [exact Used|].
  unfold credit, P.rank.
  rewrite (proj2 (D.member_spec _ _) Used), (proj2 (D.member_spec _ _) UsedAfter), Phases.
  assert (IndexBound : forall phase, P.index phase <= 6)
    by (intros [[]|]; cbn [P.index]; lia).
  specialize (IndexBound (G.advance_phase s command g)). lia.
Qed.

Lemma sum_strictly_spends_actor (before after : nat -> nat) (entries : list nat) actor :
  (forall g, after g <= before g) ->
  In actor entries -> 1 + after actor <= before actor ->
  1 + A.sum_by after entries <= A.sum_by before entries.
Proof.
  intros Monotone Located Actor.
  induction entries as [|g rest IH]; [contradiction|].
  cbn [In A.sum_by] in *.
  destruct Located as [<-|InTail].
  - pose proof (A.sum_by_le after before rest (fun h _ => Monotone h)) as Other. lia.
  - specialize (IH InTail). specialize (Monotone g). lia.
Qed.

Lemma birth_supplies_phase_credit s command after :
  G.observation s command after ->
  A.sum_by (credit after) (G.birth command) <= 5 * length (G.birth command).
Proof.
  intro Seen. destruct command; cbn [G.birth A.sum_by length]; try lia.
  destruct Seen as (History & _ & Phases).
  assert (UsedAfter : In generation (D.used_generations after))
    by (rewrite History; cbn [G.birth app In]; auto).
  unfold credit, P.rank. rewrite (proj2 (D.member_spec _ _) UsedAfter), Phases.
  cbn [G.advance_phase]. unfold G.phase_write. rewrite Nat.eqb_refl. cbn [P.index]. lia.
Qed.

Theorem accepted_direct_phase_receipt_spends_credit s command after :
  D.next s command = Some after -> O.invariant s ->
  phase_work command + remaining_work after <= remaining_work s + 5 * length (G.birth command).
Proof.
  intros Step Inv.
  pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Step) as Seen.
  pose proof (proj1 Seen) as History.
  assert (Monotone : forall g, credit after g <= credit s g).
  { intro g. unfold credit. pose proof (P.observed_step_keeps_monotone_generation_rank _ _ _ g Seen).
    lia. }
  pose proof (birth_supplies_phase_credit _ _ _ Seen) as Credits.
  unfold remaining_work. rewrite History, A.sum_by_append.
  unfold phase_work. destruct (phase_actor command) as [actor|] eqn:Actor.
  - destruct (strictly_lower_actor_credit _ _ _ _ Seen Inv Actor) as [Located Spent].
    pose proof (sum_strictly_spends_actor _ _ _ _ Monotone Located Spent). lia.
  - pose proof (A.sum_by_le (credit after) (credit s) (D.used_generations s)
      (fun g _ => Monotone g)). lia.
Qed.

Lemma accepted_direct_phase_word_spends_credit s word after :
  D.run_checked s word = Some after -> O.invariant s ->
  A.sum_by phase_work word + remaining_work after <= remaining_work s + 5 * length (G.births word).
Proof.
  revert s. induction word as [|command rest IH]; intros s Run Inv; cbn [D.run_checked] in Run.
  - injection Run as <-. cbn [A.sum_by G.births flat_map length]. lia.
  - destruct (D.next s command) as [middle|] eqn:Step; cbn [D.then_check] in Run; [|discriminate].
    pose proof (accepted_direct_phase_receipt_spends_credit _ _ _ Step Inv) as First.
    pose proof (O.accepted_step_preserves_exact_ownership _ _ _ Step Inv) as Next.
    specialize (IH middle Run Next).
    unfold G.births in *. cbn [A.sum_by flat_map]. rewrite length_app.
    rewrite Nat.mul_add_distr_l. lia.
Qed.

Theorem accepted_direct_phase_receipts_bounded_by_physical_begins word after :
  D.run_checked D.initial word = Some after ->
  A.sum_by phase_work word <= 5 * length (G.births word).
Proof.
  intro Run.
  pose proof (accepted_direct_phase_word_spends_credit _ _ _ Run
    (O.accepted_run_has_exact_ownership [] D.initial eq_refl)) as Budget.
  change (remaining_work D.initial) with 0 in Budget. lia.
Qed.

End PhaseWork.
Print Assumptions PhaseWork.accepted_direct_phase_receipt_spends_credit.
Print Assumptions PhaseWork.accepted_direct_phase_receipts_bounded_by_physical_begins.
