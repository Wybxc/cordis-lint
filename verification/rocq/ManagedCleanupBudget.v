(** Account for already-admitted managed work in the actual replay.
    Pending acquisition is charged before the host supplies its result. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require ManagedUpdateReplay ReactiveRetiredRank DirectRetirementPotential.
Import ListNotations.
Import ManagedUpdateReplay ReactiveRetiredRank DirectRetirementPotential.

Module ManagedCleanup.
Module M := ManagedUpdate.
Import ManagedUpdate.

Definition prepare_credit slot :=
  match slot with S.ResourceTicket I.Awaiting | S.ResourceTicket I.Owned => 1 | _ => 0 end.
Definition ticket_credit slot := RetiredRank.task_remaining slot + prepare_credit slot.
Fixpoint tickets_remaining slots :=
  match slots with [] => 0 | ticket :: rest => ticket_credit ticket + tickets_remaining rest end.
Definition attempt_remaining a := tickets_remaining (S.tickets a).

Lemma ticket_mark_preserves_exact_credit slots index old new :
  nth_error slots index = Some old ->
  tickets_remaining (I.replace_at index new slots) + ticket_credit old =
  tickets_remaining slots + ticket_credit new.
Proof.
  revert index. induction slots as [|head rest IH]; intros [|index] Found;
    cbn [nth_error I.replace_at tickets_remaining] in *; try discriminate.
  - injection Found as <-. lia.
  - specialize (IH _ Found). lia.
Qed.

Lemma existing_lease_event_spends_credit before ordinal event after :
  event <> M.Start ->
  S.local_next before (M.lease_action ordinal event) = Some after ->
  attempt_remaining after < attempt_remaining before.
Proof.
  intros Existing Accepted. apply S.local_next_sound in Accepted.
  destruct event; [contradiction| ..]; cbn [M.lease_action] in Accepted.
  all: inversion Accepted; subst.
  all: unfold attempt_remaining; cbn [S.mark S.with_tickets S.tickets].
  all: match goal with
    | At : nth_error _ _ = Some _ |- context [I.replace_at _ ?new _] =>
        pose proof (ticket_mark_preserves_exact_credit _ _ _ new At) as Balance
    end.
  all: try match goal with Claim : S.claimable _ |- _ => destruct Claim as [Owned|Prepared]; subst end.
  all: cbv [ticket_credit RetiredRank.task_remaining prepare_credit] in Balance; lia.
Qed.

Definition phase_remaining phase :=
  match phase with
  | M.Running => 4
  | M.Ready => 3
  | M.Rejected | M.Shown => 2
  | M.Retired => 1
  | M.Finished => 0
  end.

Definition lease_remaining a :=
  match M.lease a with None => 0 | Some lease => attempt_remaining lease end.
Lemma lease_remaining_with_phase a phase : lease_remaining (M.with_phase a phase) = lease_remaining a.
Proof. reflexivity. Qed.
Lemma lease_remaining_with_calls a calls : lease_remaining (M.with_calls a calls) = lease_remaining a.
Proof. reflexivity. Qed.

Definition draft_remaining a :=
  phase_remaining (M.phase a) + length (M.calls a) + lease_remaining a.
Definition watch_remaining w :=
  (if M.closed w then 0 else 1) +
    RetirementPotential.table_credit draft_remaining (M.drafts w).
Definition managed_remaining (s : M.State) :=
  RetirementPotential.table_credit watch_remaining s.

Lemma lease_step_uses_same_admitted_ticket a w ordinal event after :
  event <> M.Start ->
  M.lease_step w a ordinal event = Some after ->
  exists before later,
    M.lease a = Some before /\
    S.local_next before (M.lease_action ordinal event) = Some later /\
    after = M.with_lease a (Some later).
Proof.
  intros Existing. unfold M.lease_step.
  destruct (M.lease_allowed w a event); [|discriminate].
  destruct event; [contradiction| ..];
    destruct (M.lease a) as [prior|] eqn:Found; cbn [D.then_check]; try discriminate.
  all: unfold M.update_lease.
  all: destruct (S.local_next prior _) as [later|] eqn:Step; [|discriminate].
  all: intros [= <-]; now exists prior, later.
Qed.

Lemma existing_managed_lease_spends_credit a w ordinal event after :
  event <> M.Start ->
  M.lease_step w a ordinal event = Some after ->
  draft_remaining after < draft_remaining a.
Proof.
  intros Existing Accepted.
  destruct (lease_step_uses_same_admitted_ticket _ _ _ _ _ Existing Accepted)
    as (before & later & Stored & Step & ->).
  pose proof (existing_lease_event_spends_credit _ _ _ _ Existing Step) as Debit.
  unfold draft_remaining, lease_remaining in *. cbn [M.with_lease M.phase M.calls M.lease].
  rewrite Stored. lia.
Qed.

Lemma phase_only_lease_action_frames_credits before action after :
  action = S.Publish \/ action = S.Close \/ action = S.Dispose ->
  S.local_next before action = Some after ->
  attempt_remaining after = attempt_remaining before.
Proof.
  intros Kinds Accepted; destruct Kinds as [Kind | [Kind | Kind]]; subst action; apply S.local_next_sound in Accepted;
    inversion Accepted; subst; reflexivity.
Qed.

Lemma accepted_phase_only_lease_action_frames_draft a action after :
  action = S.Publish \/ action = S.Close \/ action = S.Dispose ->
  M.when_has_lease a action = Some after ->
  M.phase after = M.phase a /\ M.calls after = M.calls a /\ lease_remaining after = lease_remaining a.
Proof.
  intros Kind. unfold M.when_has_lease.
  destruct (M.lease a) as [before|] eqn:Found; [|now injection 1 as <-].
  destruct (S.local_next before action) as [later|] eqn:Step; [|discriminate].
  intros [= <-]. do 2 (split; [reflexivity|]).
  unfold lease_remaining. cbn [M.with_lease M.lease]. rewrite Found.
  exact (phase_only_lease_action_frames_credits _ _ _ Kind Step).
Qed.

Lemma removing_existing_call_spends_credit id calls :
  D.member id calls = true -> length (remove Nat.eq_dec id calls) < length calls.
Proof.
  intro Held. apply D.member_spec in Held.
  induction calls as [|first rest IH]; [contradiction|].
  simpl. destruct (Nat.eq_dec id first) as [->|Different].
  - pose proof (@remove_length_le nat Nat.eq_dec rest first). lia.
  - destruct Held as [Same|Held]; [congruence|]. cbn [length]. specialize (IH Held). lia.
Qed.

Lemma replacing_charged_table_row {A : Type} credit (rows : D.Map A) key old new :
  D.get rows key = Some old -> credit new < credit old ->
  RetirementPotential.table_credit credit (D.put rows key new) <
  RetirementPotential.table_credit credit rows.
Proof.
  intros At Decreases.
  change (credit new + RetirementPotential.table_credit credit (D.drop rows key) <
    RetirementPotential.table_credit credit rows).
  pose proof (RetirementPotential.dropping_known_row_debits_credit credit rows key old At).
  lia.
Qed.

Lemma remembering_draft_spends_watch_credit w key old new :
  D.get (M.drafts w) key = Some old ->
  draft_remaining new < draft_remaining old ->
  watch_remaining (M.remember w key new) < watch_remaining w.
Proof.
  intros At Less. pose proof (replacing_charged_table_row draft_remaining _ _ _ _ At Less).
  unfold watch_remaining. cbn [M.remember M.with_drafts M.closed M.drafts].
  now apply Nat.add_lt_mono_l.
Qed.

Definition cleanup_event event :=
  match event with M.Lease _ M.Start | M.Call _ => false | _ => true end.

Theorem accepted_existing_draft_work_spends_credit w id a event after :
  D.get (M.drafts w) id = Some a ->
  cleanup_event event = true ->
  M.draft_step w id a event = Some after ->
  watch_remaining after < watch_remaining w.
Proof.
  intros Found IsCleanup Accepted.
  assert (Debits : forall new, draft_remaining new < draft_remaining a ->
    watch_remaining (M.remember w id new) < watch_remaining w).
  { intros. eapply remembering_draft_spends_watch_credit; eassumption. }
  destruct event as [ordinal event|successful|revision| |call|call|];
    cbn [cleanup_event M.draft_step] in *; try discriminate.
  - destruct (M.lease_step w a ordinal event) as [later|] eqn:Step; [|discriminate].
    injection Accepted as <-. apply Debits.
    eapply existing_managed_lease_spends_credit; [|exact Step]. intro Start. subst event. discriminate.
  - apply D.guarded_accept in Accepted as [Guard ->].
    repeat rewrite andb_true_iff in Guard. destruct Guard as [[Running _] _].
    apply M.phase_is_exact in Running. apply Debits.
    unfold draft_remaining. destruct successful;
      cbn [M.with_phase M.phase M.calls]; rewrite Running, lease_remaining_with_phase; cbn [phase_remaining]; lia.
  - destruct (M.phase_is a M.Ready && M.current w a && (revision =? M.revision w)) eqn:Guard;
      [|discriminate].
    destruct (M.when_has_lease a S.Publish) as [shown|] eqn:Lease; [|discriminate].
    cbn [D.then_check] in Accepted. injection Accepted as <-.
    repeat rewrite andb_true_iff in Guard. destruct Guard as [[Ready _] _].
    apply M.phase_is_exact in Ready.
    destruct (accepted_phase_only_lease_action_frames_draft _ _ _ (or_introl eq_refl) Lease)
      as (_ & Calls & Credit).
    change (watch_remaining (M.remember w id (M.with_phase shown M.Shown)) < watch_remaining w).
    apply Debits. unfold draft_remaining.
    cbn [M.with_phase M.phase M.calls lease_remaining M.lease].
    change (phase_remaining M.Shown + length (M.calls shown) + lease_remaining shown <
      phase_remaining (M.phase a) + length (M.calls a) + lease_remaining a).
    rewrite Calls, Credit, Ready. cbn [phase_remaining]. lia.
  - destruct (M.phase_is a M.Rejected || M.phase_is a M.Ready && negb (M.current w a) ||
      M.phase_is a M.Shown && (M.closed w || negb (M.points_to w id))) eqn:Guard; [|discriminate].
    destruct (M.when_has_lease a S.Close) as [retired|] eqn:Lease; [|discriminate].
    cbn [D.then_check] in Accepted. injection Accepted as <-.
    destruct (M.points_to w id).
    all: change (watch_remaining (M.remember w id (M.with_phase retired M.Retired)) < watch_remaining w).
    all: apply Debits.
    all: destruct (accepted_phase_only_lease_action_frames_draft _ _ _ (or_intror (or_introl eq_refl)) Lease)
      as (_ & Calls & Credit).
    all: unfold draft_remaining.
    all: change (phase_remaining M.Retired + length (M.calls retired) + lease_remaining retired <
      phase_remaining (M.phase a) + length (M.calls a) + lease_remaining a).
    all: rewrite Calls, Credit; apply orb_true_iff in Guard as [Either|Shown].
    all: try (apply orb_true_iff in Either as [Rejected|Ready]).
    all: try (apply andb_true_iff in Ready as [Ready _]).
    all: try (apply andb_true_iff in Shown as [Shown _]).
    all: match goal with H : M.phase_is _ _ = true |- _ => apply M.phase_is_exact in H; rewrite H end.
    all: cbn [phase_remaining]; lia.
  - apply D.guarded_accept in Accepted as [Held ->]. apply Debits.
    pose proof (removing_existing_call_spends_credit _ _ Held) as Debit.
    unfold draft_remaining. cbn [M.with_calls M.phase M.calls].
    rewrite lease_remaining_with_calls. lia.
  - destruct (M.phase_is a M.Retired && M.idle a) eqn:Guard; [|discriminate].
    destruct (M.when_has_lease a S.Dispose) as [ended|] eqn:Lease; [|discriminate].
    cbn [D.then_check] in Accepted. injection Accepted as <-.
    apply andb_true_iff in Guard as [Retired _]. apply M.phase_is_exact in Retired.
    destruct (accepted_phase_only_lease_action_frames_draft _ _ _ (or_intror (or_intror eq_refl)) Lease)
      as (_ & Calls & Credit).
    apply Debits. unfold draft_remaining.
    change (phase_remaining M.Finished + length (M.calls ended) + lease_remaining ended <
      phase_remaining (M.phase a) + length (M.calls a) + lease_remaining a).
    rewrite Calls, Credit, Retired. cbn [phase_remaining]. lia.
Qed.

Definition cleanup_command command :=
  match command with
  | M.DraftEventAt _ _ event => cleanup_event event
  | M.Close _ | M.Complete => true
  | _ => false
  end.
Definition cleanup_cost command :=
  match command with
  | M.DraftEventAt _ _ event => if cleanup_event event then 1 else 0
  | M.Close _ => 1
  | _ => 0
  end.
Definition positive_cleanup command := cleanup_command command = true /\ cleanup_cost command = 1.

Theorem accepted_managed_cleanup_spends_budget s command after :
  cleanup_command command = true ->
  M.next s command = Some after ->
  cleanup_cost command + managed_remaining after <= managed_remaining s.
Proof.
  intros Allowed Accepted.
  destruct command as [| | |id slot event|id|]; cbn [cleanup_command cleanup_cost M.next] in *; try discriminate.
  - rewrite Allowed. unfold M.modify in Accepted.
    destruct (D.get s id) as [w|] eqn:Watch; [|discriminate].
    cbn [D.then_check] in Accepted.
    destruct (D.get (M.drafts w) slot) as [a|] eqn:Draft; [|discriminate].
    cbn [D.then_check] in Accepted.
    destruct (M.draft_step w slot a event) as [later|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted. injection Accepted as <-.
    pose proof (accepted_existing_draft_work_spends_credit _ _ _ _ _ Draft Allowed Step) as Debit.
    pose proof (replacing_charged_table_row watch_remaining _ _ _ _ Watch Debit) as Less.
    unfold managed_remaining. lia.
  - unfold M.modify in Accepted. destruct (D.get s id) as [w|] eqn:Watch; [|discriminate].
    cbn [D.then_check] in Accepted.
    destruct (M.closed w) eqn:Open; [discriminate|].
    cbn [negb D.guarded D.then_check] in Accepted. injection Accepted as <-.
    assert (Debit : watch_remaining (M.close_watch w) < watch_remaining w).
    { unfold watch_remaining. cbn [M.close_watch M.closed M.drafts]. rewrite Open. lia. }
    pose proof (replacing_charged_table_row watch_remaining _ _ _ _ Watch Debit).
    unfold managed_remaining. lia.
  - apply D.guarded_accept in Accepted as [_ ->]. reflexivity.
Qed.

Theorem accepted_positive_managed_cleanup_strict s command after :
  positive_cleanup command ->
  M.next s command = Some after ->
  managed_remaining after < managed_remaining s.
Proof.
  intros [Allowed Positive] Accepted.
  pose proof (accepted_managed_cleanup_spends_budget _ _ _ Allowed Accepted) as Debit.
  lia.
Qed.

End ManagedCleanup.
Print Assumptions ManagedCleanup.existing_lease_event_spends_credit.
Print Assumptions ManagedCleanup.accepted_existing_draft_work_spends_credit.
Print Assumptions ManagedCleanup.accepted_managed_cleanup_spends_budget.
Print Assumptions ManagedCleanup.accepted_positive_managed_cleanup_strict.
