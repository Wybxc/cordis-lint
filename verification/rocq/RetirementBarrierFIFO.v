(** A finite accepted retirement observation discharges earlier queue offers.
    The exact accepted history supplies delivery rather than a host fairness model. *)
From Stdlib Require Import List.
Require RetirementBarrier RetirementScheduling CleanupFIFO CleanupHeadDelivery.
Import ListNotations.
Import CleanupFIFO.FIFOProof CleanupHeadDelivery.

Module BarrierFIFO.
Local Abbreviation erase := (fold_right RetirementBarrier.RetirementBarrier.erase []).

Lemma first_start_or_avoids generation word :
  avoids generation word \/
  exists first last, word = first ++ start generation :: last /\ avoids generation first.
Proof.
  induction word as [|event rest IH].
  - left. constructor.
  - destruct (HeadDelivery.option_nat_eq (started event) (Some generation)) as [Here|Else].
    + apply started_exact in Here. subst event. right. exists [], rest. split; [reflexivity|constructor].
    + destruct IH as [No|[first [last [Shape Before]]]].
      * left. now constructor.
      * right. exists (event :: first), last. split; [now cbn [app]; rewrite Shape|now constructor].
Qed.

Lemma accepted_split {State Label : Type} (step : State -> Label -> option State) before first last after :
  Q.run step before (first ++ last) = Some after ->
  exists middle, Q.run step before first = Some middle /\ Q.run step middle last = Some after.
Proof.
  revert before. induction first as [|event rest IH]; intros before Accepted; cbn [app Q.run] in *.
  - now exists before.
  - destruct (step before event) as [middle|] eqn:Taken; cbn in Accepted; [|discriminate].
    destruct (IH middle Accepted) as [cut [Before After]].
    exists cut. split; [exact Before|exact After].
Qed.

(** The suffix may contain other observations or later deliveries. The first
    start identified here consumed this particular queued position. *)
Theorem accepted_barrier_discharges_earlier_fifo_offer
    checkpoint events barrier_state generation predecessors tail :
  NoDup (Q.queued checkpoint) ->
  Q.queued checkpoint = predecessors ++ generation :: tail ->
  Q.run RetirementBarrier.RetirementBarrier.step checkpoint events = Some barrier_state ->
  RetirementBarrier.RetirementBarrier.observe barrier_state = Some barrier_state ->
  exists first last ready after,
    erase events = first ++ start generation :: last /\
    avoids generation first /\ starts first = predecessors /\
    Q.run Q.next checkpoint first = Some ready /\
    Q.next ready (start generation) = Some after /\
    Q.run Q.next after last = Some barrier_state.
Proof.
  intros Unique Queue Replayed Observed.
  apply RetirementBarrier.RetirementBarrier.accepted_observations_erase_to_exact_schedule in Replayed.
  apply RetirementBarrier.RetirementBarrier.accepted_barrier_is_a_checked_stutter in Observed as [_ Ready].
  apply RetirementBarrier.RetirementBarrier.ready_exact in Ready as (_ & _ & Empty & _).
  destruct (first_start_or_avoids generation (erase events)) as [Avoided|[first [last [Shape First]]]].
  - destruct (accepted_prefix_before_target_pops_original_predecessors _ _ _ _ _ _ Queue Avoided Replayed)
      as [remaining [appended [_ Kept]]].
    rewrite Empty in Kept. now destruct remaining.
  - rewrite Shape in Replayed.
    destruct (accepted_split _ _ _ _ _ Replayed) as [ready [Prefix Suffix]].
    cbn [Q.run] in Suffix. destruct (Q.next ready (start generation)) as [after|] eqn:Taken;
      cbn in Suffix; [|discriminate].
    exists first, last, ready, after.
    repeat split; try assumption.
    eapply first_target_clean_starts_after_exactly_its_original_predecessors; try eassumption.
    apply HeadDelivery.nodup_keeps_target_out_of_predecessors with (tail := tail). now rewrite <- Queue.
Qed.

Theorem accepted_initial_history_supplies_distinct_ids prefix checkpoint :
  Q.run RetirementBarrier.RetirementBarrier.step Q.initial prefix = Some checkpoint ->
  NoDup (Q.queued checkpoint).
Proof.
  intro Accepted.
  now apply RetirementBarrier.RetirementBarrier.accepted_observations_erase_to_exact_schedule,
    a_reachable_queue_has_distinct_ids in Accepted.
Qed.
End BarrierFIFO.

Print Assumptions BarrierFIFO.accepted_barrier_discharges_earlier_fifo_offer.
Print Assumptions BarrierFIFO.accepted_initial_history_supplies_distinct_ids.
