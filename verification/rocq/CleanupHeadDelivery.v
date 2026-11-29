(** Eventual delivery behind a finite ready FIFO prefix. The host is
    asked only about the currently enabled head, while the checked
    schedule preserves other admitted offers until their start. *)
From Stdlib Require Import List PeanoNat Lia.
Require CleanupFIFO QueuedCleanHead QueuedCleanPersistence JointDirectProjection.
Import ListNotations.
Import QueuedCleanHead QueuedCleanPersistence JointDirectProjection.DirectProjection.

Module HeadDelivery.
Module F := CleanupFIFO.FIFOProof.
Module Q := F.Q.
Module P := F.P.

Definition protects_pending s event :=
  forall g, QueuedClean.pending g s ->
    F.started event <> Some g ->
    QueuedClean.command g event.

Definition enabled_head s g :=
  exists tail, Q.queued s = g :: tail /\ QueuedClean.publication_offer (Q.publication s) g.

Definition offers_for s generations :=
  forall g, In g generations -> QueuedClean.publication_offer (Q.publication s) g.

Lemma inside_prefix_is_in_queue (g a : nat) preceding tail :
  In a (preceding ++ [g]) -> In a (preceding ++ g :: tail).
Proof.
  rewrite !in_app_iff. intros [Before|[->|Absent]]; [now left|now right; left|contradiction].
Qed.

Lemma nodup_keeps_target_out_of_predecessors (g : nat) preceding tail :
  NoDup (preceding ++ g :: tail) -> ~ In g preceding.
Proof.
  induction preceding as [|head rest IH]; cbn [app In]; [intros _ Impossible; contradiction|].
  intros Unique [->|Earlier]; inversion Unique as [|? ? Outside Distinct]; subst.
  - apply Outside, in_app_iff. now right; left.
  - now apply (IH Distinct).
Qed.

Lemma empty_start_projection_avoids_every_generation word :
  F.starts word = [] -> forall g, F.avoids g word.
Proof.
  induction word as [|cmd rest IH]; cbn [F.starts]; intros Never g; [constructor|].
  destruct (F.started cmd) as [g'|] eqn:Start; [discriminate|].
  constructor; [congruence|now apply IH].
Qed.

Definition option_nat_eq (left right : option nat) : {left = right} + {left <> right}.
Proof. decide equality. apply Nat.eq_dec. Defined.

Section Observed.
Variable state_at : nat -> Q.State.
Variable event_at : nat -> Q.Command.
Hypothesis Actual : forall tick, Q.next (state_at tick) (event_at tick) = Some (state_at (S tick)).
Hypothesis Protected : forall tick, protects_pending (state_at tick) (event_at tick).

(** Finite-witness weak delivery only for the current enabled head. *)
Definition weakly_delivers_heads :=
  forall now head, enabled_head (state_at now) head ->
  exists deadline, now <= deadline /\
    (F.started (event_at deadline) = Some head \/ ~ enabled_head (state_at deadline) head).

Fixpoint window from count :=
  match count with 0 => [] | S rest => event_at from :: window (S from) rest end.

Lemma checked_window from count :
  Q.run Q.next (state_at from) (window from count) = Some (state_at (from + count)).
Proof.
  revert from. induction count as [|count IH]; intro from; cbn [window Q.run].
  - now rewrite Nat.add_0_r.
  - rewrite Actual. cbn [D.then_check]. replace (from + S count) with (S from + count) by lia.
    apply IH.
Qed.

Lemma window_snoc from count :
  window from (S count) = window from count ++ [event_at (from + count)].
Proof.
  revert from. induction count as [|count IH]; intro from.
  - change ([event_at from] = [event_at (from + 0)]). now rewrite Nat.add_0_r.
  - change (event_at from :: window (S from) (S count) =
      event_at from :: (window (S from) count ++ [event_at (from + S count)])).
    rewrite IH. replace (from + S count) with (S from + count) by lia. reflexivity.
Qed.

Lemma scan_for_first_start from count g :
  (exists offset, offset < count /\ F.started (event_at (from + offset)) = Some g /\
     F.avoids g (window from offset)) \/ F.avoids g (window from count).
Proof.
  revert from. induction count as [|count IH]; intro from.
  - right. constructor.
  - destruct (option_nat_eq (F.started (event_at from)) (Some g)) as [Here|Other].
    + left. exists 0. rewrite Nat.add_0_r. split; [lia|]. split; [exact Here|constructor].
    + destruct (IH (S from)) as [(offset & Within & Delivery & Prior)|All].
      * left. exists (S offset). split; [lia|].
        replace (from + S offset) with (S from + offset) by lia.
        split; [exact Delivery|now constructor].
      * right. now constructor.
Qed.

Lemma an_avoided_window_has_no_target_start from count g offset :
  F.avoids g (window from count) -> offset < count ->
  F.started (event_at (from + offset)) <> Some g.
Proof.
  revert from offset. induction count as [|count IH]; intros from offset Absent Within; [lia|].
  inversion Absent as [|? ? First Rest]; subst. destruct offset as [|offset].
  - now rewrite Nat.add_0_r.
  - replace (from + S offset) with (S from + offset) by lia.
    eapply IH; [exact Rest|lia].
Qed.

Lemma pending_offer_frames_its_avoided_window from count g :
  QueuedClean.pending g (state_at from) ->
  F.avoids g (window from count) ->
  Forall (QueuedClean.command g) (window from count) /\
  QueuedClean.pending g (state_at (from + count)).
Proof.
  revert from. induction count as [|count IH]; intros from Pending NoStart.
  - rewrite Nat.add_0_r. split; [constructor|exact Pending].
  - inversion NoStart as [|? ? Other Tail]; subst.
    pose proof (Protected from g Pending Other) as Profile.
    pose proof (QueuedClean.accepted_foreign_drain_step_preserves_queued_clean
      _ _ _ _ Profile (Actual from) Pending) as Kept.
    destruct (IH (S from) Kept Tail) as [Profiles End].
    split; [now constructor|].
    replace (from + S count) with (S from + count) by lia. exact End.
Qed.

Lemma a_head_offer_survives_before_its_start from count g :
  enabled_head (state_at from) g -> F.avoids g (window from count) ->
  enabled_head (state_at (from + count)) g.
Proof.
  intros (tail & Head & Ready) Avoided.
  assert (In g (Q.queued (state_at from))) as Queued by (rewrite Head; now left).
  destruct (pending_offer_frames_its_avoided_window from count g (conj Queued Ready) Avoided)
    as [Profile _].
  destruct (QueuedHead.ready_fifo_head_still_has_accepted_start_after_foreign_drain
    _ _ _ _ _ Head (conj Queued Ready) Profile (checked_window from count))
    as (extra & started & StillHead & Start & _).
  exists (tail ++ extra). split; [exact StillHead|].
  apply Q.accepted_clean_starts_the_oldest_queued_job in Start as [_ ReadyAfter].
  now exists (Q.publication started).
Qed.

Theorem weak_delivery_gives_a_first_start_of_the_current_head :
  weakly_delivers_heads ->
  forall now g,
    enabled_head (state_at now) g ->
    exists offset, F.started (event_at (now + offset)) = Some g /\
      F.avoids g (window now offset).
Proof.
  intros Fair now g Ready.
  destruct (Fair now g Ready) as (deadline & Later & Result).
  destruct (scan_for_first_start now (deadline - now) g) as [(offset & _ & Delivery & Before)|NoneEarlier].
  - now exists offset.
  - assert (now + (deadline - now) = deadline) as Exact by lia.
    destruct Result as [Here|Missing].
    + exists (deadline - now). now rewrite Exact.
    + pose proof (a_head_offer_survives_before_its_start _ _ _ Ready NoneEarlier) as Kept.
      rewrite Exact in Kept. contradiction.
Qed.

Theorem an_initial_ready_prefix_supplies_the_target_start :
  weakly_delivers_heads ->
  forall g preceding now tail,
    Q.queued (state_at now) = preceding ++ g :: tail ->
    NoDup (Q.queued (state_at now)) ->
    offers_for (state_at now) (preceding ++ [g]) ->
    exists tick, now <= tick /\ F.started (event_at tick) = Some g.
Proof.
  intros Fair g preceding. induction preceding as [|head rest IH]; intros now tail Queue Unique Ready.
  - assert (enabled_head (state_at now) g) as Head.
    { exists tail. split; [exact Queue|]. apply Ready. now left. }
    destruct (weak_delivery_gives_a_first_start_of_the_current_head Fair _ _ Head)
      as (offset & Receipt & _).
    exists (now + offset). split; [lia|exact Receipt].
  - assert (enabled_head (state_at now) head) as Head.
    { exists (rest ++ g :: tail). split; [exact Queue|]. apply Ready. now left. }
    destruct (weak_delivery_gives_a_first_start_of_the_current_head Fair _ _ Head)
      as (offset & Receipt & NoHeadYet).
    destruct (F.head_only_prefix_has_no_starts head (state_at now) (rest ++ g :: tail)
      _ _ Queue NoHeadYet (checked_window now offset)) as [NoStarts [appended Kept]].
    pose proof (Actual (now + offset)) as Start.
    pose proof (proj1 (F.started_exact _ _) Receipt) as WasHead. rewrite WasHead in Start.
    apply Q.accepted_clean_starts_the_oldest_queued_job in Start as [Popped _].
    rewrite Kept in Popped. injection Popped as AfterQueue.
    cbn [app] in Queue. rewrite Queue in Unique.
    inversion Unique as [|? ? AheadAbsent RestUnique]; subst.
    assert (forall a, In a (rest ++ [g]) -> a <> head) as Others.
    { intros a Member Equal. subst a. apply AheadAbsent. now apply inside_prefix_is_in_queue. }
    assert (forall a, In a (rest ++ [g]) -> F.avoids a (window now (S offset))) as OtherStarts.
    { intros a Member. rewrite window_snoc. apply Forall_app. split.
      - now apply empty_start_projection_avoids_every_generation.
      - constructor; [|constructor].
        intros At. rewrite Receipt in At.
        pose proof (Others a Member). congruence. }
    assert (now + S offset = S (now + offset)) as NextClock by lia.
    assert (offers_for (state_at (S (now + offset))) (rest ++ [g])) as NextReady.
    { intros a Member.
      assert (In a (Q.queued (state_at now))) as Had.
      { rewrite Queue. right. now apply inside_prefix_is_in_queue. }
      pose proof (Ready a ltac:(now right)) as Offered.
      destruct (pending_offer_frames_its_avoided_window now (S offset) a (conj Had Offered)
        (OtherStarts a Member)) as [_ [_ KeptOffer]].
      now rewrite NextClock in KeptOffer. }
    assert (Q.queued (state_at (S (now + offset))) = rest ++ g :: (tail ++ appended)) as NextQueue.
    { rewrite <- AfterQueue, <- app_assoc. reflexivity. }
    assert (NoDup (Q.queued (state_at (S (now + offset))))) as NextUnique.
    { pose proof (checked_window now (S offset)) as Run. rewrite NextClock in Run.
      eapply (F.accepted_queue_history_preserves_distinct_ids (state_at now)); [now rewrite Queue|exact Run]. }
    destruct (IH (S (now + offset)) (tail ++ appended) NextQueue NextUnique NextReady)
      as (tick & Later & Delivered).
    exists tick. split; [lia|exact Delivered].
Qed.

Theorem any_ready_fifo_entry_eventually_starts_after_exactly_its_predecessors
    now g preceding tail :
  weakly_delivers_heads ->
  Q.queued (state_at now) = preceding ++ g :: tail ->
  NoDup (Q.queued (state_at now)) ->
  offers_for (state_at now) (preceding ++ [g]) ->
  exists offset,
    F.avoids g (window now offset) /\
    Q.next (state_at (now + offset)) (F.start g) = Some (state_at (S (now + offset))) /\
    F.starts (window now offset) = preceding.
Proof.
  intros Fair Queue Unique Ready.
  destruct (an_initial_ready_prefix_supplies_the_target_start
    Fair g preceding now tail Queue Unique Ready) as (tick & Later & Receipt).
  destruct (scan_for_first_start now (S (tick - now)) g)
    as [(offset & _ & Here & First)|None].
  2:{ pose proof (an_avoided_window_has_no_target_start _ _ _ (tick-now) None ltac:(lia)) as Absent.
      replace (now + (tick - now)) with tick in Absent by lia. contradiction. }
  apply F.started_exact in Here as Event.
  assert (Q.next (state_at (now + offset)) (F.start g) = Some (state_at (S (now + offset))))
    as Taken by (rewrite <- Event; apply Actual).
  exists offset. split; [exact First|]. split; [exact Taken|].
  eapply F.first_target_clean_starts_after_exactly_its_original_predecessors;
    [exact Queue| |exact First|apply checked_window|exact Taken].
  apply (nodup_keeps_target_out_of_predecessors g preceding tail). now rewrite <- Queue.
Qed.

End Observed.

End HeadDelivery.

Print Assumptions HeadDelivery.pending_offer_frames_its_avoided_window.
Print Assumptions HeadDelivery.weak_delivery_gives_a_first_start_of_the_current_head.
Print Assumptions HeadDelivery.any_ready_fifo_entry_eventually_starts_after_exactly_its_predecessors.

