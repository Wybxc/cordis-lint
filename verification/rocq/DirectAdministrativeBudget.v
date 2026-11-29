(** Failure recording and dormant removals are paid by instance admission,
    physical starts and explicit restarts. Startup settlement spends the
    pending bit set by startup entry. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require DirectLifecycle DirectTableDomain DirectSpawnBudget DirectRetirementPotential
  DirectPhaseWorkBudget DirectInitializationBudget.
Import ListNotations.

Module AdministrativeBudget.
Module D := DirectLifecycle.DirectReplay.
Module T := DirectTableDomain.DirectTableKeys.
Module A := DirectSpawnBudget.SpawnBudget.
Module R := DirectRetirementPotential.RetirementPotential.
Module Phase := DirectPhaseWorkBudget.PhaseWork.
Module G := Phase.G.
Module I := DirectInitializationBudget.InitializationBudget.

Definition instance_credit row := 1 + R.bit (D.no_fault row).
Definition instance_potential s := R.table_credit instance_credit (D.instances s).
Definition instance_work command :=
  match command with D.Fault _ | D.Remove _ => 1 | _ => 0 end.
Definition instance_grant command :=
  match command with
  | D.Root _ _ _ | D.Spawn _ _ _ _ => 2
  | D.Begin _ _ _ | D.Request _ D.Restart => 1
  | _ => 0
  end.

Lemma replace_instance_spends_credit s id row after charge grant :
  D.get (D.instances s) id = Some row ->
  charge + instance_credit after <= instance_credit row + grant ->
  charge + R.table_credit instance_credit (D.put (D.instances s) id after) <=
    instance_potential s + grant.
Proof.
  intros At Spent.
  pose proof (R.dropping_known_row_debits_credit instance_credit _ _ _ At) as Debit.
  change (charge + (instance_credit after + R.table_credit instance_credit (D.drop (D.instances s) id))
    <= R.table_credit instance_credit (D.instances s) + grant). lia.
Qed.

Lemma close_preserves_instance_potential s root reported after :
  D.next s (D.Close root reported) = Some after -> instance_potential after = instance_potential s.
Proof.
  intro Step. apply D.atomic_close_checks_exact_tree in Step as [_ ->].
  unfold instance_potential, D.close_batch. cbn [D.with_instances D.with_episodes D.instances].
  set (closed := D.closing_tree s (S (length (D.instances s))) root). clearbody closed.
  induction (D.instances s) as [|[id row] rest IH]; cbn [map R.table_credit fold_right snd];
    [reflexivity|].
  destruct (D.parent_generation row) as [parent|]; [destruct (D.member parent closed)|];
    cbn [R.table_credit fold_right snd] in *;
    now apply (f_equal (fun credit => instance_credit row + credit) IH).
Qed.

Theorem accepted_fault_and_removal_receipts_spend_instance_credit s command after :
  D.next s command = Some after ->
  instance_work command + instance_potential after <= instance_potential s + instance_grant command.
Proof.
  intro Step. destruct command; try solve [
    rewrite (close_preserves_instance_potential _ _ _ _ Step); cbn [instance_work instance_grant]; lia].
  all: T.expose_direct_write s Step.
  all: cbn [instance_work instance_grant].
  all: unfold instance_potential at 1;
    cbn [D.with_instances D.with_episodes D.with_calls D.with_routing D.set_instance D.set_episode
      D.add_episode D.add_instance D.add_token D.add_call D.instances].
  all: try solve [unfold instance_potential; lia].
  all: try solve [
    match goal with
    | |- context [D.put (D.instances ?prior) ?id (D.new_instance _ _)] =>
      pose proof (R.dropping_rows_never_adds_credit instance_credit (D.instances prior) id) as Drop;
      change (0 + (2 + R.table_credit instance_credit (D.drop (D.instances prior) id))
        <= instance_potential prior + 2)
    end; unfold instance_potential; lia].
  all: try (eapply replace_instance_spends_credit; [eassumption|]).
  all: try solve [
    unfold instance_credit, D.no_fault; cbn [D.instance_update D.mark_unwanted D.failed_view R.bit];
    destruct (D.failed_view i); cbn [R.bit]; lia].
  all: try solve [
    match goal with Found : D.instance_of ?starting ?e = Some ?x |- _ =>
      unfold D.instance_of in Found; eapply replace_instance_spends_credit; [exact Found|] end;
    unfold instance_credit, D.no_fault;
      cbn [D.instance_update D.mark_unwanted D.failed_view R.bit]; lia].
  all: try solve [
    rewrite !andb_true_iff in Guard;
    match goal with
    | |- context [D.instance_update ?row _ _ (Some _)] =>
        assert (NoFault : D.no_fault row = true) by tauto;
        try (eapply replace_instance_spends_credit; [eassumption|]);
        unfold instance_credit, D.no_fault in *;
        cbn [D.instance_update D.failed_view R.bit] in *;
        destruct (D.failed_view row); cbn [R.bit] in *; try discriminate; lia
    end].
  all: try solve [
    match goal with
    | At : D.get (D.instances ?prior) ?id = Some ?row |- _ =>
      pose proof (R.dropping_known_row_debits_credit instance_credit _ _ _ At) as Debit;
      assert (Positive : 1 <= instance_credit row) by (unfold instance_credit; lia)
    end; unfold instance_potential; lia].
Qed.

Definition startup_potential s := R.table_credit (fun e => R.bit (D.startup_pending e)) (D.episodes s).
Definition settlement_work command := match command with D.StartupDone _ => 1 | _ => 0 end.
Definition startup_grant command := match command with D.StartingEvent _ => 1 | _ => 0 end.

Lemma close_preserves_startup_potential s root reported after :
  D.next s (D.Close root reported) = Some after -> startup_potential after = startup_potential s.
Proof.
  intro Step. apply D.atomic_close_checks_exact_tree in Step as [_ ->].
  unfold startup_potential, D.close_batch. cbn [D.with_instances D.with_episodes D.episodes].
  set (closed := D.closing_tree s (S (length (D.instances s))) root). clearbody closed.
  induction (D.episodes s) as [|[id row] rest IH]; cbn [map R.table_credit fold_right snd];
    [reflexivity|].
  destruct (D.member id closed); cbn [R.table_credit fold_right snd] in *;
    now apply (f_equal (fun credit => R.bit (D.startup_pending row) + credit) IH).
Qed.

Lemma replace_episode_spends_pending_credit s id row after charge grant :
  D.episode_at s id = Some row ->
  charge + R.bit (D.startup_pending after) <= R.bit (D.startup_pending row) + grant ->
  charge + R.table_credit (fun e => R.bit (D.startup_pending e)) (D.put (D.episodes s) id after) <=
    startup_potential s + grant.
Proof.
  intros At Spent.
  pose proof (R.dropping_known_row_debits_credit (fun e => R.bit (D.startup_pending e)) _ _ _ At) as Debit.
  change (charge + (R.bit (D.startup_pending after) +
    R.table_credit (fun e => R.bit (D.startup_pending e)) (D.drop (D.episodes s) id))
    <= R.table_credit (fun e => R.bit (D.startup_pending e)) (D.episodes s) + grant).
  lia.
Qed.

Theorem accepted_startup_settlement_spends_pending_bit s command after :
  D.next s command = Some after ->
  settlement_work command + startup_potential after <= startup_potential s + startup_grant command.
Proof.
  intro Step. destruct command; try solve [
    rewrite (close_preserves_startup_potential _ _ _ _ Step); cbn [settlement_work startup_grant]; lia].
  all: T.expose_direct_write s Step.
  all: cbn [settlement_work startup_grant].
  all: unfold startup_potential at 1;
    cbn [D.with_instances D.with_episodes D.with_calls D.with_routing D.set_instance D.set_episode
      D.add_episode D.add_instance D.add_token D.add_call D.episodes].
  all: try solve [unfold startup_potential; lia].
  all: try solve [
    apply Nat.le_trans with (m := startup_potential s);
    [unfold startup_potential; apply R.dropping_rows_never_adds_credit|lia]].
  all: try solve [
    match goal with
    | |- context [D.put (D.episodes ?prior) ?id (D.new_episode _ _ _)] =>
      pose proof (R.dropping_rows_never_adds_credit
        (fun e => R.bit (D.startup_pending e)) (D.episodes prior) id) as Drop;
      change (R.table_credit (fun e => R.bit (D.startup_pending e))
        (D.drop (D.episodes prior) id) <= startup_potential prior + 0)
    end; unfold startup_potential; lia].
  all: try (eapply replace_episode_spends_pending_credit; [eassumption|]).
  all: cbn [D.debit D.finish_frame D.provide D.allocate_child D.push_owned D.update_startup
    D.set_startup_queue D.set_phase D.set_journal D.request_retire D.startup_pending R.bit].
  all: try solve [lia].
  all: try solve [
    rewrite andb_true_iff in Guard; destruct Guard as [Pending _];
    unfold R.bit; now rewrite Pending].

Qed.

Lemma allocated_budget_counts_receipts grant s word after :
  D.run_checked s word = Some after ->
  A.allocated_in (fun _ => grant) s word = A.sum_by grant word.
Proof.
  revert s. induction word as [|command rest IH]; intros s Accepted; [reflexivity|].
  cbn [D.run_checked] in Accepted.
  destruct (D.next s command) as [middle|] eqn:Step; [|discriminate].
  cbn [D.then_check] in Accepted.
  cbn [A.allocated_in A.sum_by]. now rewrite Step, (IH _ Accepted).
Qed.

Definition administrative_work command := instance_work command + settlement_work command.
Definition administrative_grant command := instance_grant command + startup_grant command.

Theorem accepted_administrative_receipts_bounded_by_creation_and_retry word after :
  D.run_checked D.initial word = Some after ->
  A.sum_by administrative_work word <= A.sum_by administrative_grant word.
Proof.
  intro Run.
  pose proof (A.run_budget instance_potential instance_work (fun _ => instance_grant) _ _ _
    (fun command _ => fun before next => accepted_fault_and_removal_receipts_spend_instance_credit before command next) Run) as Instance.
  pose proof (A.run_budget startup_potential settlement_work (fun _ => startup_grant) _ _ _
    (fun command _ => fun before next => accepted_startup_settlement_spends_pending_bit before command next) Run) as Startup.
  change (instance_potential D.initial) with 0 in Instance.
  change (startup_potential D.initial) with 0 in Startup.
  rewrite (allocated_budget_counts_receipts instance_grant _ _ _ Run) in Instance.
  rewrite (allocated_budget_counts_receipts startup_grant _ _ _ Run) in Startup.
  unfold administrative_work, administrative_grant. rewrite !A.sum_by_add. lia.
Qed.

(** The entitlement to enter startup expires on leaving activation. *)
Definition startup_entry_credit s generation := R.bit (Phase.P.rank s generation <=? 1).
Definition startup_entry_potential s := A.sum_by (startup_entry_credit s) (D.used_generations s).

Lemma phase_rank_preserves_startup_entry_credit s command after g :
  G.observation s command after -> startup_entry_credit after g <= startup_entry_credit s g.
Proof.
  intro Observed.
  pose proof (Phase.P.observed_step_keeps_monotone_generation_rank _ _ _ g Observed).
  unfold startup_entry_credit, R.bit.
  destruct (Phase.P.rank after g <=? 1) eqn:Next, (Phase.P.rank s g <=? 1) eqn:Before;
    try lia. apply Nat.leb_le in Next. apply Nat.leb_gt in Before. lia.
Qed.

Lemma starting_spends_entry_credit s after generation :
  G.observation s (D.StartingEvent generation) after ->
  Phase.O.invariant s ->
  In generation (D.used_generations s) /\
  1 + startup_entry_credit after generation <= startup_entry_credit s generation.
Proof.
  intros (History & Allowed & Step) Inv.
  cbn [G.admitted_phase] in Allowed.
  pose proof (Phase.present_phase_has_allocation _ _ _ Inv Allowed) as Used.
  cbn [G.birth app] in History.
  split; [exact Used|].
  unfold startup_entry_credit, Phase.P.rank.
  rewrite History, (proj2 (D.member_spec _ _) Used), Allowed, Step.
  cbn [G.advance_phase]. unfold G.phase_write. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma accepted_startup_entry_spends_credit s command after :
  D.next s command = Some after -> Phase.O.invariant s ->
  startup_grant command + startup_entry_potential after <=
    startup_entry_potential s + length (G.birth command).
Proof.
  intros Step Inv.
  pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Step) as Observed.
  pose proof (proj1 Observed) as History.
  assert (Added : A.sum_by (startup_entry_credit after) (G.birth command) <= length (G.birth command)).
  { transitivity (A.sum_by (fun _ => 1) (G.birth command)).
    - apply A.sum_by_le. intros key _. unfold startup_entry_credit, R.bit. destruct (_ <=? _); lia.
    - assert (Units : forall keys : list nat, A.sum_by (fun _ => 1) keys = length keys).
      { induction keys; cbn [A.sum_by length Nat.add]; congruence. }
      now rewrite Units. }
  unfold startup_entry_potential. rewrite History, A.sum_by_append.
  destruct command; cbn [startup_grant] in *; try solve [
    pose proof (A.sum_by_le (startup_entry_credit after) (startup_entry_credit s)
      (D.used_generations s) (fun g _ => phase_rank_preserves_startup_entry_credit _ _ _ g Observed));
    lia].
  destruct (starting_spends_entry_credit _ _ _ Observed Inv) as [Present One].
  pose proof (Phase.sum_strictly_spends_actor _ _ _ _
    (fun g => phase_rank_preserves_startup_entry_credit _ _ _ g Observed) Present One).
  lia.
Qed.

Lemma accepted_startup_word_spends_entry_credit s word after :
  D.run_checked s word = Some after -> Phase.O.invariant s ->
  A.sum_by startup_grant word + startup_entry_potential after <=
    startup_entry_potential s + length (G.births word).
Proof.
  revert s. induction word as [|command rest IH]; intros s Run Inv; cbn [D.run_checked] in Run.
  - injection Run as <-. cbn [A.sum_by G.births flat_map length]. lia.
  - destruct (D.next s command) as [middle|] eqn:Step; cbn [D.then_check] in Run; [|discriminate].
    pose proof (accepted_startup_entry_spends_credit _ _ _ Step Inv) as Entry.
    pose proof (Phase.O.accepted_step_preserves_exact_ownership _ _ _ Step Inv) as Next.
    specialize (IH middle Run Next).
    unfold G.births in *. cbn [A.sum_by flat_map]. rewrite length_app. lia.
Qed.

Theorem accepted_startup_entries_bounded_by_physical_begins word after :
  D.run_checked D.initial word = Some after ->
  A.sum_by startup_grant word <= length (G.births word).
Proof.
  intro Run.
  pose proof (accepted_startup_word_spends_entry_credit _ _ _ Run
    (Phase.O.accepted_run_has_exact_ownership [] D.initial eq_refl)) as Budget.
  change (startup_entry_potential D.initial) with 0 in Budget. lia.
Qed.

Lemma allocations_scale grant factor s word :
  A.allocated_in (fun prior command => factor * grant prior command) s word =
    factor * A.allocated_in grant s word.
Proof.
  revert s. induction word as [|command rest IH]; intros s; cbn [A.allocated_in].
  - now rewrite Nat.mul_0_r.
  - destruct (D.next s command) as [middle|]; [rewrite IH, Nat.mul_add_distr_l|rewrite Nat.mul_0_r];
      reflexivity.
Qed.

Lemma accepted_children_bounded_by_effect_cap word after cap :
  D.run_checked D.initial word = Some after ->
  SelectedSpawnBudget.SelectedSpawn.catalog_effects_capped (D.declarations after) cap ->
  A.sum_by A.child_allocation word <= cap * length (G.births word).
Proof.
  intros Run Cap.
  pose proof (A.direct_trace_total_children_within_allocated_budgets _ _ Run) as Spawn.
  pose proof (I.initialization_allocations_bound_by_final_catalog _ _ _ _ Run
    (NoDup_nil _) (NoDup_nil _) Cap) as Allocation.
  unfold I.initialization_grant in Allocation. rewrite allocations_scale, <- Nat.mul_assoc in Allocation.
  lia.
Qed.

End AdministrativeBudget.
Print Assumptions AdministrativeBudget.accepted_fault_and_removal_receipts_spend_instance_credit.
Print Assumptions AdministrativeBudget.accepted_startup_settlement_spends_pending_bit.
Print Assumptions AdministrativeBudget.accepted_administrative_receipts_bounded_by_creation_and_retry.
Print Assumptions AdministrativeBudget.accepted_startup_entries_bounded_by_physical_begins.
Print Assumptions AdministrativeBudget.accepted_children_bounded_by_effect_cap.
