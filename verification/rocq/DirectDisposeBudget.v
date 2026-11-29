(** Each accepted Dispose request spends the wanted bit of one physical
    root. Only admitting a new root can add this credit. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require DirectLifecycle DirectTableDomain DirectSpawnBudget DirectRetirementPotential.
Import ListNotations.

Module DisposeBudget.
Module D := DirectLifecycle.DirectReplay.
Module T := DirectTableDomain.DirectTableKeys.
Module A := DirectSpawnBudget.SpawnBudget.
Module R := DirectRetirementPotential.RetirementPotential.

Definition dispose_tick (command : D.Command) :=
  match command with D.Request _ D.Dispose => 1 | _ => 0 end.
Definition install_tick (command : D.Command) :=
  match command with D.Root _ _ _ => 1 | _ => 0 end.
Definition wanted_root (row : D.Instance) :=
  match D.root_scope row with
  | Some _ => R.bit (D.is_wanted row)
  | None => 0
  end.
Definition live_roots s := R.table_credit wanted_root (D.instances s).

Lemma replace_root_credit s id row replacement charge :
  D.get (D.instances s) id = Some row ->
  charge + wanted_root replacement <= wanted_root row ->
  charge + R.table_credit wanted_root (D.put (D.instances s) id replacement) <=
    live_roots s.
Proof.
  intros At Spending.
  pose proof (R.dropping_known_row_debits_credit wanted_root _ _ _ At) as Debit.
  change (charge + (wanted_root replacement +
    R.table_credit wanted_root (D.drop (D.instances s) id)) <= live_roots s).
  unfold live_roots. lia.
Qed.

Lemma closing_keeps_root_credit s generation reported after :
  D.next s (D.Close generation reported) = Some after -> live_roots after = live_roots s.
Proof.
  intro Accepted. apply D.atomic_close_checks_exact_tree in Accepted as [_ ->].
  unfold live_roots, D.close_batch. cbn [D.with_instances D.with_episodes D.instances].
  set (closed := D.closing_tree s (S (length (D.instances s))) generation). clearbody closed.
  induction (D.instances s) as [|[id row] rest IH]; cbn [map R.table_credit fold_right snd];
    [reflexivity|].
  destruct row as [component [slot|parent slot] wanted current failed];
    cbn [D.parent_generation D.placement]; [|destruct (D.member parent closed)];
    cbn [D.mark_unwanted wanted_root R.table_credit fold_right snd D.root_scope
      D.is_wanted D.placement] in *;
    f_equal; first [reflexivity | exact IH].
Qed.

Theorem dispose_spends_a_live_root s command after :
  D.next s command = Some after ->
  dispose_tick command + live_roots after <= live_roots s + install_tick command.
Proof.
  intro Step. destruct command; try solve [
    rewrite (closing_keeps_root_credit _ _ _ _ Step); cbn [dispose_tick install_tick]; lia].
  all: T.expose_direct_write s Step.
  all: cbn [dispose_tick install_tick].
  all: unfold live_roots at 1;
    cbn [D.with_instances D.with_episodes D.with_calls D.with_routing D.set_instance
      D.set_episode D.add_episode D.add_instance D.add_token D.add_call D.instances].
  all: try solve [unfold live_roots; lia].
  all: try solve [
    match goal with
    | |- context [D.put (D.instances ?prior) ?id (D.new_instance ?component ?place)] =>
      pose proof (R.dropping_rows_never_adds_credit wanted_root (D.instances prior) id);
      change (0 + (wanted_root (D.new_instance component place) +
        R.table_credit wanted_root (D.drop (D.instances prior) id)) <= live_roots prior + _)
    end;
    unfold live_roots, wanted_root, D.root_scope;
    cbn [D.new_instance R.bit D.is_wanted D.placement];
    lia].
  all: try solve [
    match goal with
    | At : D.get (D.instances ?prior) ?id = Some ?row |- _ =>
      pose proof (R.dropping_rows_never_adds_credit wanted_root (D.instances prior) id)
    end; unfold live_roots; lia].
  all: try rewrite Nat.add_0_r.
  all: try (eapply replace_root_credit; [eassumption|]).
  all: try solve [
    match goal with Found : D.instance_of ?starting ?e = Some ?x |- _ =>
      unfold D.instance_of in Found; eapply replace_root_credit; [exact Found|] end;
    unfold wanted_root, D.root_scope;
    cbn [D.instance_update D.mark_unwanted D.placement D.is_wanted R.bit]; lia].
  all: unfold wanted_root, D.root_scope in *;
    cbn [D.instance_update D.mark_unwanted D.placement D.is_wanted R.bit] in *.
  all: try solve [match goal with row : D.Instance |- _ =>
    destruct (D.placement row), (D.is_wanted row); try discriminate; cbn [R.bit] in *; lia end].
  all: try solve [lia].
  1: { pose proof (R.dropping_rows_never_adds_credit wanted_root (D.instances s) instance).
    change (1 + R.table_credit wanted_root (D.drop (D.instances s) instance) <= live_roots s + 1).
    unfold live_roots. lia. }
  2: { pose proof (R.dropping_rows_never_adds_credit wanted_root (D.instances s) instance).
    change (R.table_credit wanted_root (D.drop (D.instances s) instance) <= live_roots s).
    unfold live_roots. lia. }
  assert (Wanted : D.is_wanted i = true).
  { unfold D.new_attempt in Guard. rewrite !andb_true_iff in Guard. tauto. }
  rewrite Wanted. destruct (D.placement i); reflexivity.
Qed.

Theorem accepted_disposals_bounded_by_installations word after :
  D.run_checked D.initial word = Some after ->
  A.sum_by dispose_tick word <= A.sum_by install_tick word.
Proof.
  assert (Balance : forall s, D.run_checked s word = Some after ->
    A.sum_by dispose_tick word + live_roots after <= live_roots s + A.sum_by install_tick word).
  { induction word as [|command rest IH]; intros s Accepted; cbn [D.run_checked] in Accepted.
    - injection Accepted as <-. cbn [A.sum_by]. lia.
    - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate].
      cbn [D.then_check] in Accepted. specialize (IH _ Accepted).
      pose proof (dispose_spends_a_live_root _ _ _ Step).
      cbn [A.sum_by]. lia. }
  intro Run. specialize (Balance _ Run).
  change (live_roots D.initial) with 0 in Balance. lia.
Qed.

End DisposeBudget.
Print Assumptions DisposeBudget.dispose_spends_a_live_root.
Print Assumptions DisposeBudget.accepted_disposals_bounded_by_installations.
