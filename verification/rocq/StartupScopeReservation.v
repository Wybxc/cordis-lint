(** Reorder sequential startup reservations without changing the final ledger.
    Only the reservation labels move; acquisition and cleanup retain their
    indices and order. The comparison uses the existing upfront Reserve rule. *)
From Stdlib Require Import List PeanoNat Lia Bool.
Require StartupLifetime InvocationLifetime.
Import ListNotations.

Module StartupReservation.
Module P := StartupLifetime.Startup.
Module I := InvocationLifetime.Invocation.

Definition is_reserve action :=
  match action with P.Reserve _ | P.ReserveLater _ => true | _ => false end.
Definition reservation_count events := length (filter is_reserve events).
Definition operational_labels events := filter (fun action => negb (is_reserve action)) events.
Definition pad count s := P.with_tickets s (P.tickets s ++ repeat P.Reserved count).

Lemma pad_zero s : pad 0 s = s.
Proof. destruct s as [deps phase tickets]. unfold pad. cbn [repeat P.tickets P.with_tickets]. now rewrite app_nil_r. Qed.

Lemma pad_with_phase count s phase : pad count (P.with_phase s phase) = P.with_phase (pad count s) phase.
Proof. reflexivity. Qed.

Lemma replace_at_app_prefix {A} (items extra : list A) index old new :
  nth_error items index = Some old ->
  I.replace_at index new (items ++ extra) = I.replace_at index new items ++ extra.
Proof.
  revert index. induction items as [|head tail IH]; intros [|index] At; cbn in *; try discriminate; auto.
  now rewrite (IH index At).
Qed.

Lemma pad_mark count s index old new :
  nth_error (P.tickets s) index = Some old ->
  pad count (P.mark s index new) = P.mark (pad count s) index new.
Proof.
  intros At. unfold pad, P.mark, P.with_tickets; cbn [P.tickets].
  now rewrite (replace_at_app_prefix _ _ _ _ _ At).
Qed.

Lemma padded_lookup count s index old :
  nth_error (P.tickets s) index = Some old ->
  nth_error (P.tickets (pad count s)) index = Some old.
Proof.
  intros At. cbn [pad P.with_tickets P.tickets].
  rewrite nth_error_app1; [exact At|apply nth_error_Some; congruence].
Qed.

Lemma padded_start_prefix count s index old :
  nth_error (P.tickets s) index = Some old ->
  firstn index (P.tickets (pad count s)) = firstn index (P.tickets s).
Proof.
  intros At. assert (Below : index < length (P.tickets s)) by (apply nth_error_Some; congruence).
  cbn [pad P.with_tickets P.tickets]. rewrite firstn_app.
  replace (index - length (P.tickets s)) with 0 by lia.
  cbn [firstn]. now rewrite app_nil_r.
Qed.

Lemma reserved_tail_is_terminal count : Forall P.terminal (repeat P.Reserved count).
Proof. induction count; cbn; auto. constructor; [exact Logic.I|exact IHcount]. Qed.

Lemma padded_cleanup_suffix count s index old :
  nth_error (P.tickets s) index = Some old ->
  Forall P.terminal (skipn (S index) (P.tickets s)) ->
  Forall P.terminal (skipn (S index) (P.tickets (pad count s))).
Proof.
  intros At Terminal.
  assert (Below : index < length (P.tickets s)) by (apply nth_error_Some; congruence).
  cbn [pad P.with_tickets P.tickets]. rewrite skipn_app.
  replace (S index - length (P.tickets s)) with 0 by lia.
  cbn [skipn]. apply Forall_app; split; [exact Terminal|apply reserved_tail_is_terminal].
Qed.

Lemma operational_step_with_reserved_tail s action after count :
  is_reserve action = false ->
  (action = P.Publish -> count = 0) ->
  P.local_step s action after ->
  P.local_step (pad count s) action (pad count after).
Proof.
  intros Ordinary Last Taken.
  destruct Taken as [s Reserving|s Starting Prepared|s index May At Prefix|s index Settle At|s index Settle At
    |s index Starting At|s index old Closing At Claim Later|s index leaked Closing At
    |s Starting NonEmpty Prepared|s May|s Closing Terminal].
  - discriminate Ordinary.
  - discriminate Ordinary.
  - rewrite pad_with_phase, (pad_mark _ _ _ _ _ At). apply P.start.
    + exact May.
    + now apply padded_lookup.
    + now rewrite (padded_start_prefix _ _ _ _ At).
  - rewrite (pad_mark _ _ _ _ _ At). apply P.acquired; [exact Settle|now apply padded_lookup].
  - rewrite (pad_mark _ _ _ _ _ At). apply P.refused; [exact Settle|now apply padded_lookup].
  - rewrite (pad_mark _ _ _ _ _ At). apply P.prepare; [exact Starting|now apply padded_lookup].
  - rewrite (pad_mark _ _ _ _ _ At). apply P.claim with (slot := old); try assumption.
    + now apply padded_lookup.
    + now apply padded_cleanup_suffix with (old := old).
  - rewrite (pad_mark _ _ _ _ _ At). apply P.complete_cleanup; [exact Closing|now apply padded_lookup].
  - rewrite (Last eq_refl), !pad_zero. now apply P.publish.
  - rewrite pad_with_phase. now apply P.close.
  - rewrite pad_with_phase. apply P.dispose; [exact Closing|].
    cbn [pad P.with_tickets P.tickets]. apply Forall_app; split; [exact Terminal|apply reserved_tail_is_terminal].
Qed.

Definition cannot_reserve s :=
  P.phase s = P.Published \/ P.phase s = P.Closing \/ P.phase s = P.Disposed.

Lemma step_cannot_reopen_reservation s action after :
  P.local_step s action after -> cannot_reserve s -> cannot_reserve after.
Proof.
  intros Step. destruct Step; unfold P.may_start, P.may_close, P.settling, cannot_reserve in *;
    cbn [P.with_tickets P.with_phase P.mark P.phase] in *; intuition congruence.
Qed.

Lemma no_future_reserves s events after :
  P.local_execution s events after -> cannot_reserve s -> reservation_count events = 0.
Proof.
  intros Run. induction Run as [s|s middle final action rest Step Tail IH]; [reflexivity|].
  intros Closed.
  assert (Ordinary : is_reserve action = false).
  { destruct Step; unfold cannot_reserve in Closed; cbn; intuition congruence. }
  unfold reservation_count. cbn [filter]. rewrite Ordinary.
  apply IH. eapply step_cannot_reopen_reservation; eassumption.
Qed.

Lemma appended_slot_consumes_reserved_suffix before count :
  pad (S count) before =
  pad count (P.with_tickets before (P.tickets before ++ [P.Reserved])).
Proof.
  unfold pad. cbn [P.with_tickets P.tickets repeat]. now rewrite <- app_assoc.
Qed.

Lemma reservation_appends s action after :
  P.local_step s action after -> is_reserve action = true ->
  after = P.with_tickets s (P.tickets s ++ [P.Reserved]).
Proof. intros Step. destruct Step; cbn; intuition discriminate. Qed.

Lemma normalized_execution s events final :
  P.local_execution s events final ->
  P.local_execution (pad (reservation_count events) s) (operational_labels events) final.
Proof.
  intros Run. induction Run as [s|s middle final action rest First Tail IH].
  - change (P.local_execution (pad 0 s) [] s). rewrite pad_zero. constructor.
  - destruct (is_reserve action) eqn:Reserve.
    + assert (Appended := reservation_appends _ _ _ First Reserve).
      unfold reservation_count at 1. unfold operational_labels at 1.
      cbn [filter]. rewrite Reserve. cbn [length negb].
      rewrite appended_slot_consumes_reserved_suffix, <- Appended. exact IH.
    + assert (NoMore : action = P.Publish -> reservation_count rest = 0).
      { intros ->. apply (no_future_reserves _ _ _ Tail).
        apply P.publication_requires_preparation in First as (_ & _ & _ & Published).
        now left. }
      unfold reservation_count at 1. unfold operational_labels at 1.
      cbn [filter]. rewrite Reserve. cbn [negb].
      econstructor; [|exact IH].
      now apply operational_step_with_reserved_tail.
Qed.

Lemma reserve_every_future_slot s count :
  P.phase s = P.Reserving ->
  P.local_execution s (map P.Reserve (seq (length (P.tickets s)) count)) (pad count s).
Proof.
  revert s. induction count as [|count IH]; intros s Reserving.
  - cbn [seq map]. rewrite pad_zero. constructor.
  - cbn [seq map]. rewrite appended_slot_consumes_reserved_suffix.
    econstructor; [now apply P.reserve|].
    replace (S (length (P.tickets s))) with
      (length (P.tickets (P.with_tickets s (P.tickets s ++ [P.Reserved])))).
    + now apply IH.
    + cbn [P.with_tickets P.tickets]. rewrite length_app. cbn [length]. lia.
Qed.

Lemma append_existing_startup_run start middle final head rest :
  P.local_execution start head middle -> P.local_execution middle rest final ->
  P.local_execution start (head ++ rest) final.
Proof.
  intros Run. induction Run; cbn [app]; intros Tail; auto.
  econstructor; [exact H|now apply IHRun].
Qed.

Theorem startup_reservations_normalize deps events final :
  P.local_execution (P.begin_attempt deps) events final ->
  P.local_execution (P.begin_attempt deps)
    (map P.Reserve (seq 0 (reservation_count events)) ++ operational_labels events) final.
Proof.
  intros Dynamic. eapply append_existing_startup_run.
  - apply (reserve_every_future_slot (P.begin_attempt deps)). reflexivity.
  - now apply normalized_execution.
Qed.

End StartupReservation.
