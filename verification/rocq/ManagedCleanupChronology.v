(** Finite post-admission work on the chronological managed subsequence. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require ManagedCleanupBudget ManagedCleanupEndpoint ManagedUpdateReplay ReactiveCutAutomatic
  MixedDrainInterleaving JointDirectProjection FairAcknowledgedRetirement DirectRetirementPotential.
Import ListNotations.
Import ManagedCleanupBudget ManagedUpdateReplay ReactiveCutAutomatic
  JointDirectProjection.DirectProjection FairAcknowledgedRetirement DirectRetirementPotential.

Module CleanupChronology.
Import MixedDrainInterleaving.
Local Abbreviation budget := ManagedCleanup.managed_remaining.
Local Abbreviation cost := ManagedCleanup.cleanup_cost.
Local Abbreviation allowed := ManagedCleanup.cleanup_command.

Fixpoint cleanup_tally commands :=
  match commands with [] => 0 | first :: rest => cost first + cleanup_tally rest end.

Theorem actual_managed_cleanup_word_spends_finite_budget s commands after :
  Forall (fun command => allowed command = true) commands ->
  M.run s commands = Some after ->
  cleanup_tally commands + budget after <= budget s.
Proof.
  intros Allowed. revert s.
  induction Allowed as [|command rest Ready Tail IH]; intros s Accepted; cbn [M.run] in Accepted.
  - injection Accepted as <-. reflexivity.
  - destruct (M.next s command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted.
    pose proof (ManagedCleanup.accepted_managed_cleanup_spends_budget _ _ _ Ready Step) as Debit.
    specialize (IH _ Accepted). cbn [cleanup_tally]. lia.
Qed.

Definition cleanup_in_scope receipt :=
  InterleavedDrain.in_scope receipt /\
  match receipt with
  | InterleavedDrain.physical _ => True
  | InterleavedDrain.managed action => allowed action = true
  end.
Definition managed_projection :=
  fun receipts => AutomaticCutBound.managed_word (map InterleavedDrain.chronological receipts).
Definition managed_receipt_count receipts := cleanup_tally (managed_projection receipts).

Lemma allowed_interleaving_has_only_existing_managed_work receipts :
  Forall cleanup_in_scope receipts ->
  Forall (fun command => allowed command = true) (managed_projection receipts).
Proof.
  induction 1 as [|event rest [_ Allowed] Tail IH]; [constructor|].
  unfold managed_projection in *. cbn [map AutomaticCutBound.managed_word flat_map].
  destruct event; cbn [InterleavedDrain.chronological AutomaticCutBound.project app] in *;
    [exact IH|now constructor].
Qed.

Theorem actual_idle_interleaved_drain_spends_managed_budget s receipts after :
  X.frame s = X.Idle ->
  Forall cleanup_in_scope receipts ->
  X.run Joined.adapter s (map InterleavedDrain.chronological receipts) = Some after ->
  FairAckDrain.run_joint (X.base s) (InterleavedDrain.physical_word receipts) = Some (X.base after) /\
  X.frame after = X.Idle /\
  managed_receipt_count receipts + budget (X.managed after) <= budget (X.managed s).
Proof.
  intros Idle Allowed Taken.
  assert (Interleaved : Forall InterleavedDrain.in_scope receipts).
  { eapply Forall_impl; [|exact Allowed]. intros receipt [InScope _]. exact InScope. }
  destruct (InterleavedDrain.accepted_idle_mixed_drain_projects _ _ _ Idle Interleaved Taken)
    as (Physical & EndIdle).
  split; [exact Physical|]. split; [exact EndIdle|].
  unfold managed_receipt_count.
  eapply actual_managed_cleanup_word_spends_finite_budget.
  - now apply allowed_interleaving_has_only_existing_managed_work.
  - exact (AutomaticCutBound.actual_chronology_projects_managed_attempt_trace _ _ _ _ Taken).
Qed.

Lemma table_zero_has_zero_member {A : Type} (weight : A -> nat) (rows : D.Map A) id row :
  RetirementPotential.table_credit weight rows = 0 ->
  In (id, row) rows -> weight row = 0.
Proof.
  induction rows as [|[key value] rest IH]; [contradiction|].
  intros Zero [Same|Tail].
  - injection Same as <- <-.
    change (weight value + RetirementPotential.table_credit weight rest = 0) in Zero. lia.
  - apply IH; [|exact Tail].
    change (weight value + RetirementPotential.table_credit weight rest = 0) in Zero. lia.
Qed.

Lemma zero_watch_is_closed_and_finished w :
  ManagedCleanup.watch_remaining w = 0 ->
  M.closed w = true /\
  forall slot draft, In (slot, draft) (M.drafts w) -> M.phase draft = M.Finished.
Proof.
  unfold ManagedCleanup.watch_remaining.
  destruct (M.closed w) eqn:Closed; cbn; [|lia].
  intro Zero. split; [reflexivity|]. intros slot draft Present.
  pose proof (table_zero_has_zero_member _ _ _ _ Zero Present) as DraftZero.
  unfold ManagedCleanup.draft_remaining in DraftZero.
  destruct (M.phase draft) eqn:Phase; cbn [ManagedCleanup.phase_remaining] in DraftZero; lia || reflexivity.
Qed.

Theorem zero_managed_budget_implies_clean_guard (s : @X.State J.CombinedState) generation :
  budget (X.managed s) = 0 -> X.active_watch_drained s generation = true.
Proof.
  intro Zero. unfold X.active_watch_drained. apply forallb_forall.
  intros [id intent] At. cbn. destruct (X.owner intent =? generation); [|reflexivity].
  destruct (D.get (X.managed s) id) as [watch|] eqn:Exists; [|reflexivity].
  apply D.get_recorded in Exists.
  destruct (zero_watch_is_closed_and_finished _
    (table_zero_has_zero_member _ _ _ _ Zero Exists)) as (Closed & Done).
  rewrite Closed. cbn. apply forallb_forall.
  intros [slot draft] Present. cbn [snd]. apply M.phase_is_exact.
  now apply (Done slot draft).
Qed.

Theorem zero_managed_budget_implies_complete s :
  budget s = 0 -> M.complete s = true.
Proof.
  intro Zero. unfold M.complete, M.settled. apply andb_true_iff.
  split; apply forallb_forall; intros [id w] Here; cbn [snd].
  - destruct (zero_watch_is_closed_and_finished _
      (table_zero_has_zero_member _ _ _ _ Zero Here)) as (_ & Done).
    unfold M.watch_settled. apply forallb_forall.
    intros [slot draft] Present. cbn [fst snd].
    apply orb_true_iff. left. apply M.phase_is_exact. now apply (Done slot draft).
  - destruct (zero_watch_is_closed_and_finished _
      (table_zero_has_zero_member _ _ _ _ Zero Here)) as (Closed & _).
    unfold M.current_watch_terminal. now rewrite Closed.
Qed.

Definition retained_publication_word :=
  [M.Register 0 0 [1] [[]]; M.Attempt 0 0 0;
   M.DraftEventAt 0 0 (M.EndAttempt true); M.DraftEventAt 0 0 (M.Show 0)].

Example retained_publication_is_complete_with_positive_unused_cleanup_credit :
  option_map (fun s => (M.complete s, budget s)) (M.run M.initial retained_publication_word) =
  Some (true, 3).
Proof. vm_compute. reflexivity. Qed.

Definition pending_acquisition_word :=
  [M.Register 0 0 [1] [[]]; M.Attempt 0 0 0; M.DraftEventAt 0 0 (M.Lease 0 M.Start)].
Definition late_acquisition_cleanup_word :=
  [M.Close 0; M.DraftEventAt 0 0 (M.Lease 0 M.Acquired);
   M.DraftEventAt 0 0 (M.EndAttempt false); M.DraftEventAt 0 0 M.Retire;
   M.DraftEventAt 0 0 (M.Lease 0 M.Claim); M.DraftEventAt 0 0 (M.Lease 0 M.Leaked);
   M.DraftEventAt 0 0 M.Finish].

Example pending_acquisition_pays_for_accepted_late_leak_and_final_cleanup :
  option_map budget (M.run M.initial pending_acquisition_word) = Some 9 /\
  option_map (fun s => (M.complete s, budget s))
    (M.run M.initial (pending_acquisition_word ++ late_acquisition_cleanup_word)) = Some (true, 0) /\
  cleanup_tally late_acquisition_cleanup_word = 7.
Proof. vm_compute. repeat split; reflexivity. Qed.
(** The original chronological history supplies managed reachability
    to the exact strict-completion exclusion. *)
Theorem actual_chronological_complete_excludes_idle_managed_receipt history s sealed command :
  X.run Joined.adapter Joined.initial history = Some s ->
  X.next Joined.adapter s (X.Lifecycle J.JointComplete) = Some sealed ->
  ManagedCleanupEndpoint.CleanupEndpoint.ready_idle_cleanup command ->
  X.next Joined.adapter s (X.Reactive command) = None.
Proof.
  intros History Complete Ready.
  pose proof (AutomaticCutBound.actual_chronology_projects_managed_attempt_trace _ _ _ _ History)
    as ManagedHistory.
  destruct (Joined.chronological_complete_checks_both_quiet_layers _ _ Complete) as (_ & _ & ManagedComplete).
  destruct (X.next Joined.adapter s (X.Reactive command)) as [after|] eqn:Taken; [|reflexivity].
  apply AutomaticCutBound.reactive_step_projects in Taken.
  rewrite (ManagedCleanupEndpoint.CleanupEndpoint.reachable_managed_complete_excludes_ready_idle_cleanup
    _ _ _ ManagedHistory ManagedComplete Ready) in Taken. discriminate.
Qed.
End CleanupChronology.

Print Assumptions CleanupChronology.actual_managed_cleanup_word_spends_finite_budget.
Print Assumptions CleanupChronology.actual_idle_interleaved_drain_spends_managed_budget.
Print Assumptions CleanupChronology.zero_managed_budget_implies_clean_guard.
Print Assumptions CleanupChronology.zero_managed_budget_implies_complete.
Print Assumptions CleanupChronology.retained_publication_is_complete_with_positive_unused_cleanup_credit.
Print Assumptions CleanupChronology.pending_acquisition_pays_for_accepted_late_leak_and_final_cleanup.
Print Assumptions CleanupChronology.actual_chronological_complete_excludes_idle_managed_receipt.
