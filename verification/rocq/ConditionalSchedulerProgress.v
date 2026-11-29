(** Fair delivery of persistent offers with two levels of finite work.
    A major step may reset the minor potential. Fairness is a property
    of the supplied schedule and is separate from accepted transitions. *)
From Stdlib Require Import Arith.Wf_nat PeanoNat Bool Lia.

Module ConditionalProgress.

Inductive Work := Neutral | Major | Minor.

Definition rank_decreases (after before : nat * nat) :=
  fst after < fst before \/
  fst after = fst before /\ snd after < snd before.
Definition rank_nonincreasing after before :=
  after = before \/ rank_decreases after before.

Lemma rank_decreases_is_well_founded : well_founded rank_decreases.
Proof.
  intros [major minor]. revert minor.
  induction major as [major LessMajor] using lt_wf_ind.
  intro minor. induction minor as [minor LessMinor] using lt_wf_ind.
  constructor. intros [next remaining] [MajorDrop | [Same MinorDrop]];
    cbn in *; [now apply LessMajor|subst next; now apply LessMinor].
Qed.

Lemma rank_drop_then_le left middle right :
  rank_decreases left middle -> rank_nonincreasing middle right -> rank_decreases left right.
Proof.
  intros Drop [<- | Smaller]; [exact Drop|].
  unfold rank_decreases in *. destruct Drop as [|[]], Smaller as [|[]]; lia.
Qed.

Lemma rank_le_trans left middle right :
  rank_nonincreasing left middle -> rank_nonincreasing middle right -> rank_nonincreasing left right.
Proof.
  intros [-> | Drop] Tail; [exact Tail|]. right. exact (rank_drop_then_le _ _ _ Drop Tail).
Qed.

Section Schedule.
Context {State Event Job : Type}.
Variable step : State -> Event -> State -> Prop.
Variable classify : Event -> Work.
Variable minor_rank : State -> nat.
Variable quiet : State -> Prop.
Variable offered : State -> Job -> Prop.
Variable delivers : Event -> Job -> Prop.
Variable states : nat -> State.
Variable events : nat -> Event.
Variable major_limit : nat.

Fixpoint major_spent n :=
  match n with
  | 0 => 0
  | S i => major_spent i + match classify (events i) with Major => 1 | _ => 0 end
  end.

Definition rank n := (major_limit - major_spent n, minor_rank (states n)).

Hypothesis actual : forall i, step (states i) (events i) (states (S i)).
Hypothesis major_budget : forall i, major_spent i <= major_limit.
Hypothesis minor_spends : forall before event after,
  step before event after -> classify event = Minor -> minor_rank after < minor_rank before.
Hypothesis neutral_preserves_rank : forall before event after,
  step before event after -> classify event = Neutral -> minor_rank after <= minor_rank before.
Hypothesis neutral_keeps_offer : forall before event after job,
  step before event after -> classify event = Neutral -> offered before job ->
  quiet after \/ offered after job.
Hypothesis delivery_spends : forall event job, delivers event job -> classify event <> Neutral.

(** Readiness may arrive after the current tick. This is independent of
    the obligation to schedule a job once it has been offered. *)
Definition eventually_offers :=
  forall now, exists later, now <= later /\
    (quiet (states later) \/ exists job, offered (states later) job).

(** Finite-witness form of weak fairness. The schedule eventually delivers
    an offered job or reaches a state where that same offer is disabled. *)
Definition weakly_fair :=
  forall now job, offered (states now) job ->
  exists later, now <= later /\ (delivers (events later) job \/ ~ offered (states later) job).

Lemma productive_step_spends_rank i :
  classify (events i) <> Neutral -> rank_decreases (rank (S i)) (rank i).
Proof.
  intro Nonneutral. unfold rank, rank_decreases. cbn [fst snd major_spent].
  pose proof (major_budget (S i)) as Budget. cbn [major_spent] in Budget.
  destruct (classify (events i)) eqn:Class.
  - contradiction.
  - left. lia.
  - right. split; [lia|]. exact (minor_spends _ _ _ (actual i) Class).
Qed.

Lemma one_step_cannot_increase_rank i : rank_nonincreasing (rank (S i)) (rank i).
Proof.
  destruct (classify (events i)) eqn:Class.
  - pose proof (neutral_preserves_rank _ _ _ (actual i) Class) as Rank.
    unfold rank_nonincreasing, rank, rank_decreases. cbn [fst snd major_spent]. rewrite Class.
    destruct (Nat.eq_dec (minor_rank (states (S i))) (minor_rank (states i))) as [Same|Changed].
    + left. now rewrite Nat.add_0_r, Same.
    + right. right. lia.
  - right. apply productive_step_spends_rank. rewrite Class. discriminate.
  - right. apply productive_step_spends_rank. rewrite Class. discriminate.
Qed.

Lemma later_cannot_increase_rank i j : i <= j -> rank_nonincreasing (rank j) (rank i).
Proof.
  induction 1.
  - now left.
  - eapply rank_le_trans; [apply one_step_cannot_increase_rank|eassumption].
Qed.

Lemma scan_an_offered_job now span job :
  offered (states now) job ->
    (exists later, now <= later <= now + span /\
      (quiet (states later) \/ rank_decreases (rank later) (rank now))) \/
    offered (states (now + span)) job.
Proof.
  intro Offered. induction span as [|span IH].
  - right. now rewrite Nat.add_0_r.
  - replace (now + S span) with (S (now + span)) by lia.
    destruct IH as [(earlier & Window & Works)|Still].
    + left. exists earlier. split; [lia|exact Works].
    + destruct (classify (events (now + span))) eqn:Class.
      * destruct (neutral_keeps_offer _ _ _ _ (actual (now + span)) Class Still) as [Quiet|Stayed].
        -- left. exists (S (now + span)). split; [lia|now left].
        -- now right.
      * left. exists (S (now + span)). split; [lia|right].
        eapply rank_drop_then_le; [apply productive_step_spends_rank; rewrite Class; discriminate|].
        apply later_cannot_increase_rank. lia.
      * left. exists (S (now + span)). split; [lia|right].
        eapply rank_drop_then_le; [apply productive_step_spends_rank; rewrite Class; discriminate|].
        apply later_cannot_increase_rank. lia.
Qed.

Lemma fair_offer_reaches_quiet_or_spends_rank :
  weakly_fair -> forall now job,
  offered (states now) job ->
  exists later, now <= later /\ (quiet (states later) \/ rank_decreases (rank later) (rank now)).
Proof.
  intros Fair now job Offered.
  destruct (Fair now job Offered) as (deadline & After & [Delivery|Disabled]).
  - exists (S deadline). split; [lia|right].
    eapply rank_drop_then_le.
    + apply productive_step_spends_rank. exact (delivery_spends _ _ Delivery).
    + now apply later_cannot_increase_rank.
  - destruct (scan_an_offered_job now (deadline - now) job Offered) as [(later & Window & Progress)|Still].
    + exists later. split; [lia|exact Progress].
    + replace (now + (deadline - now)) with deadline in Still by lia. contradiction.
Qed.

Theorem fair_schedule_eventually_reaches_quiet :
  eventually_offers -> weakly_fair ->
  forall now, exists later, now <= later /\ quiet (states later).
Proof.
  intros Opportunities Fair.
  assert (forall budget now, rank now = budget -> exists later, now <= later /\ quiet (states later)) as Finish.
  { intro budget. induction budget as [budget Smaller] using
      (well_founded_induction rank_decreases_is_well_founded).
    intros now At. destruct (Opportunities now) as (since & Since & [Quiet | (job & Offered)]).
    - now exists since.
    - destruct (fair_offer_reaches_quiet_or_spends_rank Fair since job Offered)
        as (next & FromSince & [Quiet|Drop]).
      + exists next; split; [lia|exact Quiet].
      + assert (Lower : rank_decreases (rank next) budget).
        { rewrite <- At. eapply rank_drop_then_le; [exact Drop|].
          now apply later_cannot_increase_rank. }
        destruct (Smaller (rank next) Lower next eq_refl) as (later & Later & Final).
        exists later. split; [lia|exact Final]. }
  intro now. now apply (Finish (rank now) now).
Qed.

Corollary fair_schedule_stays_quiet :
  eventually_offers -> weakly_fair ->
  (forall i, quiet (states i) -> quiet (states (S i))) ->
  exists since, forall later, since <= later -> quiet (states later).
Proof.
  intros Offers Fair Closed.
  destruct (fair_schedule_eventually_reaches_quiet Offers Fair 0) as (since & _ & Quiet).
  exists since. intros later After. induction After; [exact Quiet|now apply Closed].
Qed.
End Schedule.
End ConditionalProgress.

Print Assumptions ConditionalProgress.rank_decreases_is_well_founded.
Print Assumptions ConditionalProgress.fair_offer_reaches_quiet_or_spends_rank.
Print Assumptions ConditionalProgress.fair_schedule_eventually_reaches_quiet.
Print Assumptions ConditionalProgress.fair_schedule_stays_quiet.
