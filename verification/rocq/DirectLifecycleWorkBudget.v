(** Cleanup claims and acknowledgments spend credits supplied by the
    actual ownership receipts. Combined with bounded initialization,
    this also bounds journal work across generations. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require DirectLifecycle DirectTableDomain DirectGenerationBudget DirectSpawnBudget
  DirectRetirementPotential SelectedSpawnBudget DirectInitializationBudget DirectPhaseWorkBudget.
Import ListNotations.
Module LifecycleWorkBudget.
Module D := DirectLifecycle.DirectReplay.
Module T := DirectTableDomain.DirectTableKeys.
Module A := DirectSpawnBudget.SpawnBudget.
Module G := DirectGenerationBudget.DirectBudget.
Module R := DirectRetirementPotential.RetirementPotential.
Module I := DirectInitializationBudget.InitializationBudget.
Module P := DirectPhaseWorkBudget.PhaseWork.

Definition episode_credit e :=
  2 * length (D.journal e) + R.claim_credit (D.claimed e).
Definition remaining_work s := R.table_credit episode_credit (D.episodes s).
Definition cleanup_work c :=
  match c with D.Claim _ _ | D.Undo _ _ => 1 | _ => 0 end.
Definition ownership_grant (_ : D.State) c :=
  match c with D.Own _ _ _ | D.OwnOrdered _ _ _ _ | D.StartupLease _ _ _ _ => 2 | _ => 0 end.

Lemma replacing_episode_keeps_budget s g e next charge grant :
  D.episode_at s g = Some e ->
  charge + episode_credit next <= episode_credit e + grant ->
  charge + R.table_credit episode_credit (D.put (D.episodes s) g next) <= remaining_work s + grant.
Proof.
  intros Located Credits.
  pose proof (R.dropping_known_row_debits_credit episode_credit _ _ _ Located).
  change (charge + (episode_credit next + R.table_credit episode_credit (D.drop (D.episodes s) g))
    <= R.table_credit episode_credit (D.episodes s) + grant). lia.
Qed.

Lemma closing_preserves_undo_credit s root reported after :
  D.next s (D.Close root reported) = Some after -> remaining_work after = remaining_work s.
Proof.
  intro Accepted. apply D.atomic_close_checks_exact_tree in Accepted as [_ ->].
  unfold remaining_work, D.close_batch. cbn [D.with_instances D.with_episodes D.episodes].
  set (closed := D.closing_tree s (S (length (D.instances s))) root). clearbody closed.
  induction (D.episodes s) as [|[g e] tail IH]; cbn [map R.table_credit fold_right snd]; [reflexivity|].
  destruct (D.member g closed);
    exact (f_equal (fun tail_credit => episode_credit e + tail_credit) IH).
Qed.

Theorem accepted_direct_undo_work_spends_only_owned_credits s command after :
  D.next s command = Some after ->
  cleanup_work command + remaining_work after <= remaining_work s + ownership_grant s command.
Proof.
  intro Step. destruct command; try solve [
    rewrite (closing_preserves_undo_credit _ _ _ _ Step); cbn [cleanup_work ownership_grant]; lia].
  all: T.expose_direct_write s Step.
  all: cbn [cleanup_work ownership_grant].
  all: unfold remaining_work at 1;
    cbn [D.with_instances D.with_episodes D.with_calls D.with_routing
      D.set_instance D.set_episode D.add_episode D.add_instance D.add_token D.add_call D.episodes].
  all: try solve [unfold remaining_work; lia].
  all: try solve [apply Nat.le_trans with (m := remaining_work s);
      [unfold remaining_work; apply R.dropping_rows_never_adds_credit|lia]].
  all: try solve [
    change (R.table_credit episode_credit (D.drop (D.episodes s) generation) <= remaining_work s + 0);
    rewrite Nat.add_0_r; unfold remaining_work; apply R.dropping_rows_never_adds_credit].
  all: try (eapply replacing_episode_keeps_budget; [eassumption|]).
  all: unfold episode_credit;
    cbn [D.journal D.claimed D.new_episode D.allocate_child D.request_retire
      D.debit D.finish_frame D.provide D.push_owned D.update_startup
      D.set_startup_queue D.set_phase D.set_journal length].
  all: try solve [lia].
  all: try solve [
    change (R.table_credit episode_credit (D.drop (D.episodes s) generation) <=
      R.table_credit episode_credit (D.episodes s) + 0);
    rewrite Nat.add_0_r; apply R.dropping_rows_never_adds_credit].
  all: try solve [
    rewrite !andb_true_iff in Guard;
    assert (NoClaim : D.no_claim e = true) by tauto;
    unfold D.no_claim in NoClaim;
    destruct (D.claimed e) eqn:Claimed; [discriminate|];
    match goal with
    | Journal : D.journal ?actor = ?row :: ?rest |- _ => rewrite Journal
    end; cbn [length R.claim_credit]; lia].
  all: try solve [
    match goal with
    | Claimed : D.claimed ?actor = Some ?token |- _ => rewrite Claimed
    end; cbn [R.claim_credit]; lia].
Qed.

Definition ownership_work command :=
  match command with
  | D.Own _ _ _ | D.OwnOrdered _ _ _ _ | D.StartupLease _ _ _ _ => 1
  | _ => 0
  end.

Lemma ownership_grant_counts_actual_receipts s command :
  ownership_grant s command = 2 * ownership_work command.
Proof. now destruct command. Qed.

Theorem accepted_direct_cleanup_word_spends_actual_ownership s word after :
  D.run_checked s word = Some after ->
  A.sum_by cleanup_work word + remaining_work after <=
    remaining_work s + 2 * A.sum_by ownership_work word.
Proof.
  revert s. induction word as [|command rest IH]; intros s Run; cbn [D.run_checked] in Run.
  - injection Run as <-. cbn [A.sum_by]. lia.
  - destruct (D.next s command) as [next|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run. specialize (IH next Run).
    pose proof (accepted_direct_undo_work_spends_only_owned_credits _ _ _ Step) as This.
    rewrite ownership_grant_counts_actual_receipts in This.
    cbn [A.sum_by]. lia.
Qed.

Definition lifecycle_work command := I.initialization_work command + cleanup_work command.

Theorem accepted_direct_initialization_and_cleanup_are_bounded word after cap :
  D.run_checked D.initial word = Some after ->
  SelectedSpawnBudget.SelectedSpawn.catalog_effects_capped (D.declarations after) cap ->
  A.sum_by lifecycle_work word <= 21 * cap * length (G.births word).
Proof.
  intros Run Cap.
  pose proof (I.accepted_direct_initialization_receipts_bounded_by_physical_begins _ _ _ Run Cap)
    as Initialization.
  pose proof (accepted_direct_cleanup_word_spends_actual_ownership _ _ _ Run) as Cleanup.
  change (remaining_work D.initial) with 0 in Cleanup.
  assert (Owned : A.sum_by ownership_work word <= A.sum_by I.initialization_work word).
  { apply A.sum_by_le. intros command _. destruct command;
      cbn [ownership_work I.initialization_work]; lia. }
  unfold lifecycle_work. rewrite A.sum_by_add. nia.
Qed.

Definition structural_work command := lifecycle_work command + P.phase_work command.

Theorem accepted_direct_structural_work_is_bounded word after cap :
  D.run_checked D.initial word = Some after ->
  SelectedSpawnBudget.SelectedSpawn.catalog_effects_capped (D.declarations after) cap ->
  A.sum_by structural_work word <= (21 * cap + 5) * length (G.births word).
Proof.
  intros Run Cap.
  pose proof (accepted_direct_initialization_and_cleanup_are_bounded _ _ _ Run Cap) as Effects.
  pose proof (P.accepted_direct_phase_receipts_bounded_by_physical_begins _ _ Run) as Phases.
  unfold structural_work. rewrite A.sum_by_add, Nat.mul_add_distr_r. lia.
Qed.

End LifecycleWorkBudget.
Print Assumptions LifecycleWorkBudget.accepted_direct_undo_work_spends_only_owned_credits.
Print Assumptions LifecycleWorkBudget.accepted_direct_cleanup_word_spends_actual_ownership.
Print Assumptions LifecycleWorkBudget.accepted_direct_initialization_and_cleanup_are_bounded.
Print Assumptions LifecycleWorkBudget.accepted_direct_structural_work_is_bounded.
