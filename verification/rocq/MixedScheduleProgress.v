(** Separate finite productive work from cleanup for actual accepted
    chronological schedules. The suffix witness assumption concerns the
    supplied schedule, rather than the replay relation. *)
From Stdlib Require Import List PeanoNat Lia.
Require RankedControlWork RankedComputationProgress JointDirectProjection.
Import ListNotations.
Import JointDirectProjection.DirectProjection RankedComputationProgress RankedControlWork.

Module MixedProgress.
Local Abbreviation Event := (@X.Command J.Command).
Local Abbreviation Timeline := (@X.State J.CombinedState).

Definition keep_productive (event : Event) :=
  match direct_action event with
  | Some (D.Ack _ | D.StartupDone _ | D.Clean _ | D.Claim _ _ | D.Undo _ _
          | D.Finish _ | D.Remove _) => false
  | _ => true
  end.

Definition major_weight watches word :=
  RankedControl.weighted_work watches (filter keep_productive word).

Lemma major_weight_additive watches left right :
  major_weight watches (left ++ right) = major_weight watches left + major_weight watches right.
Proof. unfold major_weight. now rewrite filter_app, RankedControl.weighted_work_additive. Qed.

Lemma major_weight_le_checked_weight watches word :
  major_weight watches word <= RankedControl.weighted_work watches word.
Proof.
  unfold major_weight. induction word as [|event rest IH]; [reflexivity|].
  cbn [filter]. change (RankedControl.weighted_work watches
    (if keep_productive event then [event] ++ filter keep_productive rest else filter keep_productive rest)
    <= RankedControl.weighted_work watches ([event] ++ rest)).
  rewrite RankedControl.weighted_work_additive with (left := [event]) (right := rest).
  destruct (keep_productive event); [rewrite RankedControl.weighted_work_additive|]; lia.
Qed.

Definition major_moves catalog watches :=
  RankedComputation.A.moves (RankedComputation.continuations catalog) (major_weight watches).

Lemma ranked_accessibility_descends_to_major_work catalog watches s :
  Acc (RankedComputation.A.moves (RankedComputation.continuations catalog) (RankedControl.weighted_work watches)) s ->
  Acc (major_moves catalog watches) s.
Proof.
  induction 1 as [s Smaller IH]. constructor.
  intros after (word & Run & Costs). apply IH.
  exists word. split; [exact Run|].
  pose proof (major_weight_le_checked_weight watches word). lia.
Qed.

Definition quiet_suffix watches (blocks : nat -> list Event) from :=
  forall tick, from <= tick -> major_weight watches (blocks tick) = 0.

(** Positive productivity has a finite witness. To select a last such
    block constructively, the scheduling contract also gives the alternative
    that all future blocks have zero major weight. *)
Definition suffix_evidence watches (blocks : nat -> list Event) :=
  forall from, quiet_suffix watches blocks from \/
    exists tick, from <= tick /\ 0 < major_weight watches (blocks tick).

Fixpoint segment (blocks : nat -> list Event) from count :=
  match count with
  | 0 => []
  | S previous => segment blocks from previous ++ blocks (from + previous)
  end.

Section ActualBlocks.
Variable catalog : D.Map D.Declaration.
Variable watches : list nat.
Variable timeline : nat -> Timeline.
Variable blocks : nat -> list Event.
Hypothesis actual : forall tick, RankedComputation.continuations catalog (timeline tick) (blocks tick) (timeline (S tick)).

Lemma nonempty_segment_is_an_accepted_continuation from previous :
  RankedComputation.continuations catalog (timeline from) (segment blocks from (S previous))
    (timeline (from + S previous)).
Proof.
  induction previous as [|previous IH].
  - cbn [segment app]. replace (from + 0) with from by lia.
    replace (from + 1) with (S from) by lia. apply actual.
  - cbn [segment]. replace (from + S (S previous)) with (S (from + S previous)) by lia.
    eapply RankedComputation.continuations_compose; [exact IH|apply actual].
Qed.

Lemma actual_segment_run from count :
  RankedComputation.run (timeline from) (segment blocks from count) = Some (timeline (from + count)).
Proof.
  destruct count as [|count].
  - cbn [segment RankedComputation.run X.run]. now rewrite Nat.add_0_r.
  - exact (proj1 (nonempty_segment_is_an_accepted_continuation from count)).
Qed.

Lemma last_positive_block_makes_segment_positive from offset :
  0 < major_weight watches (blocks (from + offset)) ->
  0 < major_weight watches (segment blocks from (S offset)).
Proof. cbn [segment]. rewrite major_weight_additive. lia. Qed.

Theorem accessible_schedule_has_zero_major_tail start :
  Acc (major_moves catalog watches) (timeline start) ->
  suffix_evidence watches blocks ->
  exists since, start <= since /\ quiet_suffix watches blocks since.
Proof.
  intros Access Evidence. remember (timeline start) as state eqn:At.
  revert start At.
  induction Access as [state Smaller IH]. intros start At.
  destruct (Evidence start) as [Quiet|(tick & Later & Cost)].
  - now exists start.
  - set (span := tick - start).
    replace tick with (start + span) in Cost by (unfold span; lia).
    assert (Moves : major_moves catalog watches (timeline (start + S span)) state).
    { rewrite At. exists (segment blocks start (S span)). split.
      - exact (nonempty_segment_is_an_accepted_continuation start span).
      - now apply last_positive_block_makes_segment_positive. }
    destruct (IH _ Moves (start + S span) eq_refl) as (since & Since & Quiet).
    exists since. split; [lia|exact Quiet].
Qed.

Theorem checked_ranked_schedule_has_zero_major_tail prefix prefix_order :
  RankedComputation.run Joined.initial prefix = Some (timeline 0) ->
  RankedRootViews.RootViewRank.Realm.fixed_catalog_order catalog = Some prefix_order ->
  suffix_evidence watches blocks ->
  exists since, quiet_suffix watches blocks since.
Proof.
  intros Prefix Order Evidence.
  pose proof (RankedControl.ranked_suffixes_spending_weighted_work_are_accessible _ _ _ _ watches Prefix Order) as Access.
  apply ranked_accessibility_descends_to_major_work in Access.
  destruct (accessible_schedule_has_zero_major_tail 0 Access Evidence) as (since & _ & Quiet).
  now exists since.
Qed.
End ActualBlocks.
End MixedProgress.

Print Assumptions MixedProgress.major_weight_le_checked_weight.
Print Assumptions MixedProgress.accessible_schedule_has_zero_major_tail.
Print Assumptions MixedProgress.checked_ranked_schedule_has_zero_major_tail.
