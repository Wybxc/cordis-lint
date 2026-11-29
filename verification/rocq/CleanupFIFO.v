(** FIFO accounting for all accepted cleanup scheduling events. A work
    bound counts Clean starts and places no bound on intervening events. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require RetirementPumpCoverage RetirementReceiptBridge JointDirectProjection QueuedCleanPersistence.
Import ListNotations.
Import RetirementPumpCoverage RetirementReceiptBridge QueuedCleanPersistence JointDirectProjection.DirectProjection.

Module FIFOProof.
Module Q := ReceiptBridge.Q.
Module P := ReceiptBridge.P.

Definition start g := Q.Receipt (Q.clean g).

Inductive Effect := Stay | Push (generation : nat) | Pop (generation : nat).
Definition effect event :=
  match event with
  | Q.EnqueueClean g => Push g
  | Q.Receipt (P.Ordinary (X.Lifecycle event)) =>
      match P.Chron.physical_label event with Some (D.Clean g) => Pop g | _ => Stay end
  | _ => Stay
  end.

Definition started event :=
  match effect event with Pop g => Some g | _ => None end.
Fixpoint starts word :=
  match word with
  | [] => []
  | event :: rest =>
      match started event with Some g => g :: starts rest | None => starts rest end
  end.
Definition avoids g word := Forall (fun event => started event <> Some g) word.

Lemma started_exact event g : started event = Some g <-> event = start g.
Proof.
  split; [|intros ->; reflexivity].
  destruct event as [receipt|g'|]; try discriminate.
  destruct receipt as [event| | | | ]; try discriminate.
  destruct event as [joined| | | | | | | | ]; try discriminate.
  destruct joined; try discriminate.
  - destruct command; try discriminate. now intros [= <-].
  - unfold started, effect, P.Chron.physical_label, J.plain_command, J.projected_owned_event.
    destruct order_key; discriminate.
Qed.

Lemma receipt_queue_has_exact_effect s event queue :
  Q.receipt_queue s event = Some queue ->
  match effect (Q.Receipt event) with
  | Stay => queue = Q.queued s
  | Push _ => False
  | Pop g => Q.queued s = g :: queue
  end.
Proof.
  destruct event as [event| | | | ]; try (cbn [Q.receipt_queue effect]; now intros [= <-]).
  destruct event as [joined| | | | | | | | ]; try (cbn [Q.receipt_queue effect]; now intros [= <-]).
  destruct joined; try (cbn [Q.receipt_queue effect]; now intros [= <-]).
  - destruct command; try (cbn [Q.receipt_queue effect]; now intros [= <-]).
    cbn [Q.receipt_queue effect]. apply Q.consumed_clean_is_at_head.
  - unfold Q.receipt_queue. destruct (Q.queued s);
      cbn [effect D.nonempty D.guarded]; [now intros [= <-]|discriminate].
  - unfold Q.receipt_queue, effect, P.Chron.physical_label, J.plain_command, J.projected_owned_event.
    destruct order_key; now intros [= <-].
Qed.

Theorem accepted_queue_effect_exact s event after :
  Q.next s event = Some after ->
  match effect event with
  | Stay => Q.queued after = Q.queued s
  | Push g => ~ In g (Q.queued s) /\
      (exists successor, P.next (Q.publication s) (Q.clean g) = Some successor) /\
      Q.publication after = Q.publication s /\
      Q.queued after = Q.queued s ++ [g]
  | Pop g => Q.queued s = g :: Q.queued after
  end.
Proof.
  intro Accepted. destruct event as [event|g|].
  - pose proof (receipt_queue_has_exact_effect s event (Q.queued after)
      (QueuedClean.accepted_receipt_has_queue_update _ _ _ Accepted)) as Queue.
    destruct (effect (Q.Receipt event)); try exact Queue. contradiction.
  - apply Q.accepted_enqueue_has_a_fresh_guarded_offer in Accepted as (Fresh & Ready & ->).
    exact (conj Fresh (conj Ready (conj eq_refl eq_refl))).
  - apply Q.accepted_pump_end_has_no_unqueued_offer in Accepted as [-> _]. reflexivity.
Qed.

Lemma append_fresh_keeps_distinct (g : nat) rows :
  NoDup rows -> ~ In g rows -> NoDup (rows ++ [g]).
Proof.
  intros Distinct. induction Distinct as [|head rest Outside Distinct IH]; intro Fresh.
  - cbn [app]. repeat constructor. exact (fun InEmpty => InEmpty).
  - cbn [app]. constructor.
    + rewrite in_app_iff. intros [InRest|[Same|Impossible]].
      * contradiction.
      * apply Fresh. left. congruence.
      * contradiction.
    + apply IH. intro Present. apply Fresh. now right.
Qed.

Theorem accepted_queue_step_preserves_distinct_ids s event after :
  NoDup (Q.queued s) -> Q.next s event = Some after -> NoDup (Q.queued after).
Proof.
  intros Distinct Step. pose proof (accepted_queue_effect_exact _ _ _ Step) as Trace.
  destruct (effect event) as [|g|g].
  - now rewrite Trace.
  - destruct Trace as (Fresh & _ & _ & ->). now apply append_fresh_keeps_distinct.
  - rewrite Trace in Distinct. now inversion Distinct.
Qed.

Theorem accepted_queue_history_preserves_distinct_ids s word after :
  NoDup (Q.queued s) -> Q.run Q.next s word = Some after -> NoDup (Q.queued after).
Proof.
  revert s. induction word as [|event rest IH]; intros s Distinct History; cbn [Q.run] in History.
  - now injection History as <-.
  - destruct (Q.next s event) as [next|] eqn:Step; cbn [D.then_check] in History; [|discriminate].
    apply (IH next); [eapply accepted_queue_step_preserves_distinct_ids; eassumption|exact History].
Qed.

Theorem a_reachable_queue_has_distinct_ids prefix s :
  Q.run Q.next Q.initial prefix = Some s -> NoDup (Q.queued s).
Proof.
  intro Reach. eapply accepted_queue_history_preserves_distinct_ids; [|exact Reach].
  constructor.
Qed.

(** Before the protected generation starts, the only starts are the
    exact FIFO prefix of its original predecessors. *)
Theorem accepted_prefix_before_target_pops_original_predecessors g before ahead tail word after :
  Q.queued before = ahead ++ g :: tail ->
  avoids g word ->
  Q.run Q.next before word = Some after ->
  exists remaining appended,
    ahead = starts word ++ remaining /\
    Q.queued after = remaining ++ g :: (tail ++ appended).
Proof.
  intros Queue Allowed. revert before ahead tail Queue.
  induction Allowed as [|event rest NotTarget Remaining IH];
    intros before ahead tail Queue Accepted; cbn [Q.run] in Accepted.
  - injection Accepted as <-. exists ahead, []. cbn [starts app]. now rewrite app_nil_r.
  - destruct (Q.next before event) as [middle|] eqn:Taken; cbn [D.then_check] in Accepted;
      [|discriminate].
    pose proof (accepted_queue_effect_exact _ _ _ Taken) as Update.
    unfold started in NotTarget. cbn [starts]. unfold started.
    destruct (effect event) as [|more|popped].
    + apply (IH middle ahead tail); [now rewrite Update|exact Accepted].
    + destruct Update as (_ & _ & _ & Shape).
      rewrite Queue, <- app_assoc in Shape. cbn [app] in Shape.
      destruct (IH middle ahead (tail ++ [more]) Shape Accepted)
        as (left & appended & Consumed & Kept).
      exists left, ([more] ++ appended). split; [exact Consumed|].
      rewrite app_assoc. exact Kept.
    + rewrite Queue in Update.
      destruct ahead as [|first others]; cbn [app] in Update.
      * exfalso. apply NotTarget. congruence.
      * injection Update as Same Middle. subst first.
        destruct (IH middle others tail (eq_sym Middle) Accepted)
          as (left & appended & Consumed & Kept).
        exists left, appended. cbn [app]. now rewrite <- Consumed.
Qed.

Lemma head_only_prefix_has_no_starts g before tail word after :
  Q.queued before = g :: tail ->
  avoids g word ->
  Q.run Q.next before word = Some after ->
  starts word = [] /\ exists appended, Q.queued after = g :: (tail ++ appended).
Proof.
  intros Queue Avoided Run.
  pose proof (accepted_prefix_before_target_pops_original_predecessors
    g before [] tail word after Queue Avoided Run) as (rest & appended & Prefix & Kept).
  destruct (starts word); [|discriminate]. cbn [app] in Prefix. subst rest.
  split; [reflexivity|now exists appended].
Qed.

Theorem earlier_clean_starts_within_initial_fifo_predecessors
    g before ahead tail word after :
  Q.queued before = ahead ++ g :: tail ->
  avoids g word ->
  Q.run Q.next before word = Some after ->
  length (starts word) <= length ahead.
Proof.
  intros Queue Avoided Run.
  destruct (accepted_prefix_before_target_pops_original_predecessors
    g before ahead tail word after Queue Avoided Run) as (pending & _ & Earlier & _).
  rewrite Earlier, length_app. lia.
Qed.

Theorem first_target_clean_starts_after_exactly_its_original_predecessors
    g before ahead tail word ready after :
  Q.queued before = ahead ++ g :: tail -> ~ In g ahead ->
  avoids g word ->
  Q.run Q.next before word = Some ready ->
  Q.next ready (start g) = Some after ->
  starts word = ahead.
Proof.
  intros Queue First Avoided Run Start.
  destruct (accepted_prefix_before_target_pops_original_predecessors
    g before ahead tail word ready Queue Avoided Run) as (remaining & appended & Earlier & Kept).
  apply Q.accepted_clean_starts_the_oldest_queued_job in Start as [Head _].
  rewrite Kept in Head. destruct remaining as [|pre rest].
  - now rewrite app_nil_r in Earlier.
  - cbn [app] in Head. injection Head as Same _. subst pre.
    exfalso. apply First. rewrite Earlier. apply in_app_iff. now right; left.
Qed.

End FIFOProof.

Print Assumptions FIFOProof.accepted_queue_effect_exact.
Print Assumptions FIFOProof.a_reachable_queue_has_distinct_ids.
Print Assumptions FIFOProof.accepted_prefix_before_target_pops_original_predecessors.
Print Assumptions FIFOProof.earlier_clean_starts_within_initial_fifo_predecessors.
Print Assumptions FIFOProof.first_target_clean_starts_after_exactly_its_original_predecessors.
