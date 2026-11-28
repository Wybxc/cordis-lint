(** Work remaining in a retired draft ledger. This rank bounds the
    cleanup actions after retirement, with host settlement and call
    acknowledgement supplied by the containing runtime. *)
From Stdlib Require Import List PeanoNat Bool Lia.
Require StartupLifetime InvocationLifetime.
Import ListNotations.

Module RetiredRank.
Module S := StartupLifetime.Startup.
Module I := InvocationLifetime.Invocation.

Definition task_remaining slot :=
  match slot with
  | S.Prepared | S.ResourceTicket I.Owned => 2
  | S.ResourceTicket I.Awaiting => 3
  | S.ResourceTicket I.Releasing => 1
  | _ => 0
  end.
Fixpoint pending_work slots :=
  match slots with [] => 0 | first :: rest => task_remaining first + pending_work rest end.
Definition work s := pending_work (S.tickets s).

Lemma ticket_terminal_iff_zero t : S.terminal t <-> task_remaining t = 0.
Proof. destruct t as [|[]|]; cbn [S.terminal task_remaining]; unfold I.terminal_resource; intuition discriminate. Qed.

Lemma empty_work_iff_all_terminal slots :
  pending_work slots = 0 <-> Forall S.terminal slots.
Proof.
  induction slots as [|slot rest IH]; cbn [pending_work]; [split; auto|].
  split.
  - intro Zero. constructor; [apply ticket_terminal_iff_zero; lia|apply IH; lia].
  - intro All. inversion All; subst. apply ticket_terminal_iff_zero in H1. apply IH in H2. lia.
Qed.

Lemma mark_updates_exact_weight slots index old new :
  nth_error slots index = Some old ->
  pending_work (I.replace_at index new slots) + task_remaining old =
  pending_work slots + task_remaining new.
Proof.
  revert index. induction slots as [|head rest IH]; intros [|index] At;
    cbn [I.replace_at nth_error pending_work] in *; try discriminate.
  - injection At as <-. lia.
  - specialize (IH _ At). lia.
Qed.

Definition cleanup_only action :=
  match action with S.Claim _ | S.CompleteCleanup _ _ => true | _ => false end.

Theorem every_accepted_cleanup_action_spends_exactly_one_rank s action after :
  cleanup_only action = true ->
  S.local_step s action after ->
  S (work after) = work s.
Proof.
  intros Cleanup Taken. destruct Taken; cbn [cleanup_only] in Cleanup; try discriminate.
  - unfold work. cbn [S.mark S.with_tickets S.tickets].
    match goal with H : nth_error _ _ = Some _ |- _ =>
      pose proof (mark_updates_exact_weight _ _ _ (S.ResourceTicket I.Releasing) H) as Edit end.
    match goal with H : S.claimable _ |- _ => destruct H as [Owned|Prepared]; subst end;
      cbn [task_remaining] in Edit; lia.
  - unfold work. cbn [S.mark S.with_tickets S.tickets].
    match goal with H : nth_error _ _ = Some _ |- _ =>
      pose proof (mark_updates_exact_weight _ _ _
        (S.ResourceTicket (if leaked then I.Leaked else I.Released)) H) as Edit end.
    destruct leaked; cbn [task_remaining] in Edit; lia.
Qed.

Theorem accepted_cleanup_word_is_bounded_by_initial_owned_work s labels after :
  Forall (fun label => cleanup_only label = true) labels ->
  S.local_execution s labels after ->
  length labels + work after = work s.
Proof.
  intros Only Run. induction Run as [s|s middle final label rest Head Tail IH].
  - reflexivity.
  - inversion Only; subst. cbn [length].
    pose proof (every_accepted_cleanup_action_spends_exactly_one_rank _ _ _ H1 Head).
    specialize (IH H2). lia.
Qed.

Lemma newest_nonterminal_has_no_nonterminal_suffix slots :
  pending_work slots <> 0 ->
  exists index ticket, nth_error slots index = Some ticket /\
    ~ S.terminal ticket /\ Forall S.terminal (skipn (S index) slots).
Proof.
  induction slots as [|slot rest IH]; cbn [pending_work]; [contradiction|].
  intro Nonzero. destruct (Nat.eq_dec (pending_work rest) 0) as [Rest|Rest].
  - exists 0, slot. cbn [nth_error skipn]. repeat split; [|now apply empty_work_iff_all_terminal].
    intros Terminal. apply ticket_terminal_iff_zero in Terminal. lia.
  - destruct (IH Rest) as (index & found & At & Unfinished & Tail).
    exists (S index), found. tauto.
Qed.

Theorem a_closed_settled_ledger_can_advance_when_host_supplies_the_outcome s :
  S.phase s = S.Closing ->
  ~ In (S.ResourceTicket I.Awaiting) (S.tickets s) ->
  (exists after, S.local_step s S.Dispose after) \/
  (exists action after, cleanup_only action = true /\ S.local_step s action after).
Proof.
  intros Closed Settled.
  destruct (Nat.eq_dec (work s) 0) as [Empty|Pending].
  - left. eexists. apply S.dispose; [exact Closed|now apply empty_work_iff_all_terminal].
  - right. destruct (newest_nonterminal_has_no_nonterminal_suffix _ Pending)
      as (index & slot & At & NotTerminal & Suffix).
    assert (CannotWait : slot <> S.ResourceTicket I.Awaiting).
    { intro E; subst. apply Settled. now apply nth_error_In in At. }
    assert (Can : S.claimable slot \/ slot = S.ResourceTicket I.Releasing).
    { destruct slot as [|[]|]; unfold S.claimable, S.terminal, I.terminal_resource in *;
        intuition congruence. }
    destruct Can as [CanClaim|CanComplete].
    + exists (S.Claim index), (S.mark s index (S.ResourceTicket I.Releasing)).
      split; [reflexivity|eapply S.claim; eassumption].
    + subst slot. exists (S.CompleteCleanup index false), (S.mark s index (S.ResourceTicket I.Released)).
      split; [reflexivity|now apply S.complete_cleanup].
Qed.

End RetiredRank.
Print Assumptions RetiredRank.every_accepted_cleanup_action_spends_exactly_one_rank.
Print Assumptions RetiredRank.accepted_cleanup_word_is_bounded_by_initial_owned_work.
Print Assumptions RetiredRank.a_closed_settled_ledger_can_advance_when_host_supplies_the_outcome.
