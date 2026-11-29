(** A ready FIFO head remains deliverable after a foreign drain word.
    The result characterizes a possible checked next start. *)
From Stdlib Require Import List PeanoNat.
Require QueuedCleanPersistence ForeignRetirementFrame RetirementReceiptBridge
  JointDirectProjection.
Import ListNotations.
Import QueuedCleanPersistence ForeignRetirementFrame
  JointDirectProjection.DirectProjection.

Module QueuedHead.
Module Q := QueuedClean.Q.
Module P := QueuedClean.P.

Lemma foreign_receipt_keeps_head_queue s g tail event queue :
  Q.queued s = g :: tail ->
  QueuedClean.publication_event g event ->
  Q.receipt_queue s event = Some queue ->
  queue = Q.queued s.
Proof.
  intros Head Profile Update. destruct Profile as [event Profile|].
  - destruct Profile as [command Physical|host Stutter|watch draft event Within].
    + destruct Physical as [id|id|other Foreign|other Foreign|
          other token Foreign|other token Foreign|other Foreign];
        try solve [cbn [Q.receipt_queue] in Update; now injection Update as <-].
      change (Q.consume_clean (Q.queued s) other = Some queue) in Update.
      apply Q.consumed_clean_is_at_head in Update. congruence.
    + rewrite (QueuedClean.host_receipt_stutters_queue _ _ Stutter) in Update. congruence.
    + cbn [Q.receipt_queue] in Update. congruence.
  - cbn [Q.receipt_queue] in Update. congruence.
Qed.

Lemma accepted_foreign_drain_step_only_appends_behind_ready_head s g tail event after :
  Q.queued s = g :: tail ->
  QueuedClean.command g event ->
  Q.next s event = Some after ->
  exists appended, Q.queued after = (g :: tail) ++ appended.
Proof.
  intros Head Profile Step. destruct Profile as [other| |event Foreign].
  - apply Q.accepted_enqueue_has_a_fresh_guarded_offer in Step as (_ & _ & ->).
    exists [other]. now rewrite <- Head.
  - apply Q.accepted_pump_end_has_no_unqueued_offer in Step as [-> _].
    exists []. now rewrite app_nil_r.
  - exists []. rewrite app_nil_r, <- Head.
    eapply foreign_receipt_keeps_head_queue; [exact Head|exact Foreign|].
    exact (QueuedClean.accepted_receipt_has_queue_update _ _ _ Step).
Qed.

Theorem accepted_foreign_drain_word_only_appends_behind_ready_head g s tail word after :
  Q.queued s = g :: tail ->
  Forall (QueuedClean.command g) word ->
  Q.run Q.next s word = Some after ->
  exists appended, Q.queued after = (g :: tail) ++ appended.
Proof.
  intros Head Profile. revert s tail Head.
  induction Profile as [|event rest Allowed Tail IH]; intros s tail Head Run; cbn [Q.run] in Run.
  - injection Run as <-. exists []. now rewrite app_nil_r.
  - destruct (Q.next s event) as [middle|] eqn:Step; cbn [D.then_check] in Run; [|discriminate].
    destruct (accepted_foreign_drain_step_only_appends_behind_ready_head _ _ _ _ _ Head Allowed Step)
      as [appended Earlier].
    destruct (IH middle (tail ++ appended) Earlier Run) as [latest Final].
    exists (appended ++ latest). cbn [app] in Final |- *. now rewrite app_assoc.
Qed.

Theorem ready_fifo_head_still_has_accepted_start_after_foreign_drain g s tail word after :
  Q.queued s = g :: tail ->
  QueuedClean.pending g s ->
  Forall (QueuedClean.command g) word ->
  Q.run Q.next s word = Some after ->
  exists appended started,
    Q.queued after = g :: (tail ++ appended) /\
    Q.next after (Q.Receipt (Q.clean g)) = Some started /\
    Q.queued started = tail ++ appended.
Proof.
  intros Head Ready Profile Run.
  destruct (accepted_foreign_drain_word_only_appends_behind_ready_head _ _ _ _ _ Head Profile Run)
    as [appended Later].
  destruct (QueuedClean.accepted_foreign_drain_preserves_queued_clean _ _ _ _ Profile Run Ready)
    as [_ [target Accepted]].
  exists appended, (Q.state target (tail ++ appended)). split; [exact Later|]. split; [|reflexivity].
  change (D.then_check (Q.consume_clean (Q.queued after) g)
    (fun queue => D.then_check (P.next (Q.publication after) (Q.clean g))
      (fun checked => Some (Q.state checked queue))) = Some (Q.state target (tail ++ appended))).
  rewrite Later. cbn [app Q.consume_clean]. rewrite Nat.eqb_refl. cbn [D.guarded D.then_check].
  now rewrite Accepted.
Qed.
End QueuedHead.

Print Assumptions QueuedHead.accepted_foreign_drain_word_only_appends_behind_ready_head.
Print Assumptions QueuedHead.ready_fifo_head_still_has_accepted_start_after_foreign_drain.
