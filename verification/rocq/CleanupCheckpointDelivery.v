(** The host delivers an enabled head at checked block boundaries.
    Temporary loss of an offer inside a block supplies no delivery witness. *)
From Stdlib Require Import List PeanoNat Wf_nat Lia.
Require CleanupFIFO CleanupHeadDelivery RetirementBarrierFIFO
  RetirementPumpCoverage QueuedCleanPersistence JointDirectProjection.
Import ListNotations.
Import CleanupFIFO.FIFOProof CleanupHeadDelivery.HeadDelivery
  RetirementBarrierFIFO.BarrierFIFO RetirementPumpCoverage.PumpCoverage
  JointDirectProjection.DirectProjection.

Module CheckpointDelivery.

Definition keeps_pending before word after :=
  forall g, QueuedCleanPersistence.QueuedClean.pending g before ->
    avoids g word -> QueuedCleanPersistence.QueuedClean.pending g after.

Lemma starts_app left right :
  starts (left ++ right) = starts left ++ starts right.
Proof.
  induction left as [|event rest IH]; cbn [app starts]; [reflexivity|].
  now destruct (started event); rewrite IH.
Qed.

Lemma avoids_exact g word : avoids g word <-> ~ In g (starts word).
Proof.
  induction word as [|event rest [Forward Backward]]; cbn [starts].
  - split; [easy|constructor].
  - destruct (started event) as [first|] eqn:Start.
    + split.
      * intros All [Same|Later]; inversion All as [|? ? NotFirst Tail]; subst.
        -- congruence.
        -- exact (Forward Tail Later).
      * intros Outside. constructor.
        -- intro Same. rewrite Start in Same. injection Same as ->. apply Outside. now left.
        -- apply Backward. intro Later. apply Outside. now right.
    + split.
      * intro All. inversion All as [|? ? _ Tail]; subst. now apply Forward.
      * intro Outside. constructor; [rewrite Start; discriminate|now apply Backward].
Qed.

Lemma nodup_app_disjoint (left right : list nat) g :
  NoDup (left ++ right) -> In g left -> In g right -> False.
Proof.
  induction left as [|first rest IH]; cbn [app In]; [easy|].
  intros Unique [->|Here] There; inversion Unique as [|? ? Fresh Others]; subst.
  - apply Fresh, in_app_iff. now right.
  - now apply (IH Others Here).
Qed.

Section Observed.
Variable states : nat -> Q.State.
Variable blocks : nat -> list Q.Command.
Hypothesis Actual : forall tick, Q.run Q.next (states tick) (blocks tick) = Some (states (S tick)).
Hypothesis Protected : forall tick, keeps_pending (states tick) (blocks tick) (states (S tick)).

(** Loss of readiness is measured at a boundary, even when a finite
    transaction temporarily disables the direct Clean inside the block. *)
Definition weak_boundary_delivery :=
  forall now head, enabled_head (states now) head ->
  exists deadline, now <= deadline /\
    (In head (starts (blocks deadline)) \/ ~ enabled_head (states deadline) head).

Fixpoint checkpoint_window now count :=
  match count with
  | O => []
  | S rest => blocks now ++ checkpoint_window (S now) rest
  end.

Lemma checkpoint_window_app now first last :
  checkpoint_window now (first + last) =
    checkpoint_window now first ++ checkpoint_window (now + first) last.
Proof.
  revert now. induction first as [|first IH]; intro now; cbn [checkpoint_window].
  - now rewrite Nat.add_0_r.
  - change (blocks now ++ checkpoint_window (S now) (first + last) =
      (blocks now ++ checkpoint_window (S now) first) ++ checkpoint_window (now + S first) last).
    rewrite IH, app_assoc. replace (now + S first) with (S now + first) by lia. reflexivity.
Qed.

Lemma checkpoint_window_run now count :
  Q.run Q.next (states now) (checkpoint_window now count) = Some (states (now + count)).
Proof.
  revert now. induction count as [|count IH]; intro now; cbn [checkpoint_window].
  - cbn [Q.run]. now rewrite Nat.add_0_r.
  - eapply run_app; [apply Actual|].
    replace (now + S count) with (S now + count) by lia. apply IH.
Qed.

Lemma avoided_blocks_keep_pending now count g :
  QueuedCleanPersistence.QueuedClean.pending g (states now) ->
  avoids g (checkpoint_window now count) ->
  QueuedCleanPersistence.QueuedClean.pending g (states (now + count)).
Proof.
  revert now. induction count as [|count IH]; intros now Pending Avoided.
  - now rewrite Nat.add_0_r.
  - cbn [checkpoint_window] in Avoided.
    apply Forall_app in Avoided as [Block Rest].
    replace (now + S count) with (S now + count) by lia.
    apply IH; [eapply Protected; eassumption|exact Rest].
Qed.

Lemma avoided_blocks_keep_enabled_head now count g :
  enabled_head (states now) g -> avoids g (checkpoint_window now count) ->
  enabled_head (states (now + count)) g.
Proof.
  intros (tail & Head & Offered) Avoided.
  assert (QueuedCleanPersistence.QueuedClean.pending g (states now)) as Pending.
  { split; [rewrite Head; now left|exact Offered]. }
  pose proof (avoided_blocks_keep_pending _ _ _ Pending Avoided) as [_ OfferAfter].
  destruct (head_only_prefix_has_no_starts _ _ _ _ _ Head Avoided (checkpoint_window_run now count))
    as [_ [appended StillHead]].
  now exists (tail ++ appended).
Qed.

Lemma boundary_head_is_delivered :
  weak_boundary_delivery -> forall now g, enabled_head (states now) g ->
  exists count, In g (starts (checkpoint_window now count)).
Proof.
  intros Fair now g Head.
  destruct (Fair now g Head) as (deadline & Later & Delivery).
  assert (now + (deadline - now) = deadline) as Clock by lia.
  set (elapsed := deadline - now).
  destruct (in_dec Nat.eq_dec g (starts (checkpoint_window now elapsed))) as [Here|Absent].
  - now exists elapsed.
  - destruct Delivery as [Here|Disabled].
    + exists (elapsed + 1). rewrite checkpoint_window_app, starts_app. apply in_app_iff; right.
      unfold elapsed. rewrite Clock. cbn [checkpoint_window]. now rewrite app_nil_r.
    + exfalso. apply Disabled.
      apply avoids_exact in Absent.
      unfold elapsed in *. rewrite <- Clock.
      now apply (avoided_blocks_keep_enabled_head now (deadline - now) g).
Qed.

Theorem queued_ready_prefix_has_a_delivery :
  weak_boundary_delivery ->
  forall predecessor_count preceding now g tail,
    length preceding = predecessor_count ->
    Q.queued (states now) = preceding ++ g :: tail ->
    NoDup (Q.queued (states now)) ->
    offers_for (states now) (preceding ++ [g]) ->
    exists block_count, In g (starts (checkpoint_window now block_count)).
Proof.
  intro Fair. induction predecessor_count as [predecessor_count IH] using lt_wf_ind.
  intros preceding now g tail Count Queue Distinct Ready.
  destruct preceding as [|head rest].
  - apply boundary_head_is_delivered; [exact Fair|].
    exists tail. cbn [app] in Queue. split; [exact Queue|].
    apply Ready. now left.
  - assert (enabled_head (states now) head) as Head.
    { exists (rest ++ g :: tail). split; [exact Queue|apply Ready; now left]. }
    destruct (boundary_head_is_delivered Fair now head Head) as [blocks_until HeadStart].
    set (prefix := checkpoint_window now blocks_until).
    destruct (in_dec Nat.eq_dec g (starts prefix)) as [Here|Absent].
    + now exists blocks_until.
    + pose proof (proj2 (avoids_exact _ _) Absent) as Avoided.
      pose proof (checkpoint_window_run now blocks_until) as History.
      change (Q.run Q.next (states now) prefix = Some (states (now + blocks_until))) in History.
      destruct (accepted_prefix_before_target_pops_original_predecessors _ _ _ _ _ _ Queue Avoided History)
        as (remaining & appended & Popped & Kept).
      assert (length remaining < predecessor_count) as Fewer.
      { change (In head (starts prefix)) in HeadStart.
        apply in_split in HeadStart as [before [after Nonempty]].
        rewrite Popped, length_app in Count. rewrite Nonempty, length_app in Count. cbn in Count. lia. }
      assert (NoDup (Q.queued (states (now + blocks_until)))) as NextDistinct.
      { eapply accepted_queue_history_preserves_distinct_ids; eassumption. }
      assert (offers_for (states (now + blocks_until)) (remaining ++ [g])) as NextOffers.
      { intros a Member.
        assert (In a (remaining ++ g :: tail)) as OriginalTail.
        { now apply inside_prefix_is_in_queue. }
        assert (In a (Q.queued (states now))) as OriginalQueue.
        { rewrite Queue, Popped, <- app_assoc. apply in_app_iff. now right. }
        assert (In a ((head :: rest) ++ [g])) as OriginalPrefix.
        { rewrite Popped, <- app_assoc. apply in_app_iff. now right. }
        assert (~ In a (starts prefix)) as NotStarted.
        { rewrite Queue, Popped, <- app_assoc in Distinct.
          intro Started. eapply nodup_app_disjoint; eassumption. }
        assert (QueuedCleanPersistence.QueuedClean.pending a (states now)) as Past.
        { split; [exact OriginalQueue|now apply Ready]. }
        exact (proj2 (avoided_blocks_keep_pending now blocks_until a Past
          (proj2 (avoids_exact a prefix) NotStarted))). }
      destruct (IH _ Fewer remaining (now + blocks_until) g (tail ++ appended)
        eq_refl Kept NextDistinct NextOffers) as [future Arrived].
      exists (blocks_until + future). rewrite checkpoint_window_app, starts_app.
      now apply in_app_iff; right.
Qed.

Theorem delivery_at_boundaries_finds_first_accepted_clean now g preceding tail :
  weak_boundary_delivery ->
  Q.queued (states now) = preceding ++ g :: tail ->
  NoDup (Q.queued (states now)) ->
  offers_for (states now) (preceding ++ [g]) ->
  exists span before after ready started_state,
    checkpoint_window now span = before ++ start g :: after /\
    avoids g before /\
    starts before = preceding /\
    Q.run Q.next (states now) before = Some ready /\
    Q.next ready (start g) = Some started_state /\
    Q.run Q.next started_state after = Some (states (now + span)).
Proof.
  intros Fair Queue Unique Offered.
  destruct (queued_ready_prefix_has_a_delivery Fair _ _ now g tail eq_refl Queue Unique Offered)
    as [span Delivered].
  destruct (first_start_or_avoids g (checkpoint_window now span))
    as [Never|[before [after [Shape Prior]]]].
  - exfalso. exact (proj1 (avoids_exact _ _) Never Delivered).
  - pose proof (checkpoint_window_run now span) as History.
    rewrite Shape in History.
    destruct (accepted_split _ _ _ _ _ History) as [ready [Prefix Suffix]].
    cbn [Q.run] in Suffix. destruct (Q.next ready (start g)) as [started_state|] eqn:Start;
      cbn [D.then_check] in Suffix; [|discriminate].
    exists span, before, after, ready, started_state. repeat split; try assumption.
    eapply first_target_clean_starts_after_exactly_its_original_predecessors; try eassumption.
    apply nodup_keeps_target_out_of_predecessors with (tail := tail).
    now rewrite <- Queue.
Qed.

End Observed.

End CheckpointDelivery.
Print Assumptions CheckpointDelivery.delivery_at_boundaries_finds_first_accepted_clean.
