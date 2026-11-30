(** The file handoff client joins an independent source judgment with four
    authenticated coverage checks. The finite IDs stand for full source slots
    (including calling context and relation) and evidence identities. In
    particular a private release's target identity includes its expected lease
    allocation. Source authentication and the source judgment for the
    supported fragment remain premises. The resulting certification is
    conditional on the source open and its contracts; it does not assert a
    successful physical close. *)
From Stdlib Require Import Bool List Lia PeanoNat.
Require JellyCoverageCertificate.
Import ListNotations.

Module HandoffDecision.
Module C := JellyCoverageCertificate.CoverageCertificate.

Inductive SourceEvidence := ProtectedSource | AuthoredViolation | UnresolvedSource.
Inductive Slot := Acquire | Factory | PrivateRelease | Close.
Inductive Decision :=
| VerifiedConditional
| RefusedByWitness
| UnknownSource
| UnknownCoverage (missing : Slot).

Record SlotObservation := slot_observation {
  expected : option (nat * nat);
  authenticated : bool;
  observed : list C.Fact
}.

Record Coverage := coverage {
  engine_complete : bool;
  acquire : SlotObservation;
  factory : SlotObservation;
  release : SlotObservation;
  close : SlotObservation
}.

Definition observation_at packet slot :=
  match slot with
  | Acquire => acquire packet
  | Factory => factory packet
  | PrivateRelease => release packet
  | Close => close packet
  end.

Definition exact_facts observations site target :=
  C.contains observations (C.fact site (C.Known target)) &&
  negb (C.contains observations (C.fact site C.Open)) &&
  forallb (Nat.eqb target) (C.retained_targets observations site).

Definition covered packet slot :=
  let row := observation_at packet slot in
  match expected row with
  | Some (site, target) =>
      engine_complete packet && authenticated row && exact_facts (observed row) site target
  | None => false
  end.

Lemma exact_facts_spec observations site target :
  exact_facts observations site target = true <->
  In (C.fact site (C.Known target)) observations /\
  ~ In (C.fact site C.Open) observations /\
  (forall retained, In (C.fact site (C.Known retained)) observations -> retained = target).
Proof.
  assert (Closed : negb (C.contains observations (C.fact site C.Open)) = true <->
    ~ In (C.fact site C.Open) observations).
  { rewrite negb_true_iff. destruct (C.contains observations (C.fact site C.Open)) eqn:Found.
    - split; [discriminate|]. intros Absent. exfalso. apply Absent, C.contains_spec. exact Found.
    - split; [|reflexivity]. intros _ Present. apply C.contains_spec in Present. congruence. }
  assert (Expected : forallb (Nat.eqb target) (C.retained_targets observations site) = true <->
    (forall retained, In (C.fact site (C.Known retained)) observations -> retained = target)).
  { rewrite forallb_forall. split; intros All retained Listed.
    - symmetry. apply Nat.eqb_eq, All, C.retained_targets_spec. exact Listed.
    - apply Nat.eqb_eq. symmetry. apply All, C.retained_targets_spec. exact Listed. }
  unfold exact_facts. rewrite !andb_true_iff, C.contains_spec, Closed, Expected. tauto.
Qed.

Theorem covered_has_authenticated_exact_target packet slot :
  covered packet slot = true <->
  engine_complete packet = true /\ authenticated (observation_at packet slot) = true /\
  exists site target, expected (observation_at packet slot) = Some (site, target) /\
    In (C.fact site (C.Known target)) (observed (observation_at packet slot)) /\
    ~ In (C.fact site C.Open) (observed (observation_at packet slot)) /\
    (forall retained,
      In (C.fact site (C.Known retained)) (observed (observation_at packet slot)) ->
      retained = target).
Proof.
  unfold covered. destruct (expected (observation_at packet slot)) as [[site target]|].
  - rewrite !andb_true_iff, exact_facts_spec. split.
    + intros ([Complete Authenticated] & Present & Closed & Exact).
      repeat split; try assumption. now exists site, target.
    + intros (Complete & Authenticated & found_site & found_target & Same & Present & Closed & Exact).
      injection Same as <- <-. tauto.
  - split; [discriminate|]. intros (_ & _ & site & target & Same & _). discriminate.
Qed.

Definition first_uncovered packet :=
  if covered packet Acquire then
    if covered packet Factory then
      if covered packet PrivateRelease then
        if covered packet Close then None else Some Close
      else Some PrivateRelease
    else Some Factory
  else Some Acquire.

Definition slot_order slot :=
  match slot with Acquire => 0 | Factory => 1 | PrivateRelease => 2 | Close => 3 end.

Lemma every_slot_covered packet :
  first_uncovered packet = None <-> forall slot, covered packet slot = true.
Proof.
  unfold first_uncovered.
  destruct (covered packet Acquire) eqn:AtAcquire; cycle 1.
  { split; [discriminate|]. intros All. specialize (All Acquire). congruence. }
  destruct (covered packet Factory) eqn:AtFactory; cycle 1.
  { split; [discriminate|]. intros All. specialize (All Factory). congruence. }
  destruct (covered packet PrivateRelease) eqn:AtRelease; cycle 1.
  { split; [discriminate|]. intros All. specialize (All PrivateRelease). congruence. }
  destruct (covered packet Close) eqn:AtClose.
  - split; [intros _ []; assumption|reflexivity].
  - split; [discriminate|]. intros All. specialize (All Close). congruence.
Qed.

Theorem first_gap_is_exact packet missing :
  first_uncovered packet = Some missing ->
  covered packet missing = false /\
  forall prior, slot_order prior < slot_order missing -> covered packet prior = true.
Proof.
  unfold first_uncovered.
  destruct (covered packet Acquire) eqn:AtAcquire,
    (covered packet Factory) eqn:AtFactory,
    (covered packet PrivateRelease) eqn:AtRelease, (covered packet Close) eqn:AtClose;
    intros Gap; try discriminate;
    inversion Gap; subst; split; try assumption;
    intros prior Earlier; destruct prior; cbn in Earlier; try lia; assumption.
Qed.

Definition decide (source : option SourceEvidence) packet :=
  match source with
  | Some ProtectedSource =>
      match first_uncovered packet with
      | None => VerifiedConditional
      | Some missing => UnknownCoverage missing
      end
  | Some AuthoredViolation => RefusedByWitness
  | Some UnresolvedSource | None => UnknownSource
  end.

Theorem verified_handoff_requires_protected_source_and_all_slots source packet :
  decide source packet = VerifiedConditional <->
  source = Some ProtectedSource /\ (forall slot, covered packet slot = true).
Proof.
  rewrite <- every_slot_covered.
  destruct source as [[| |]|], (first_uncovered packet) eqn:Gap;
    cbn [decide]; rewrite ?Gap; intuition discriminate.
Qed.

Theorem refusal_requires_authored_witness source packet :
  decide source packet = RefusedByWitness <-> source = Some AuthoredViolation.
Proof.
  destruct source as [[| |]|]; cbn [decide]; try (intuition discriminate).
  destruct (first_uncovered packet); intuition discriminate.
Qed.

Theorem unavailable_source_stays_unknown source packet :
  source = None \/ source = Some UnresolvedSource ->
  decide source packet = UnknownSource.
Proof. intros [-> | ->]; reflexivity. Qed.

Theorem uncovered_protected_source_reports_first_gap packet missing :
  decide (Some ProtectedSource) packet = UnknownCoverage missing <->
  first_uncovered packet = Some missing.
Proof.
  cbn [decide]. destruct (first_uncovered packet); intuition congruence.
Qed.

Module Examples.
  Definition valid site target := slot_observation (Some (site, target)) true [C.fact site (C.Known target)].
  Definition missing site target := slot_observation (Some (site, target)) true [].
  Definition complete := coverage true (valid 0 10) (valid 1 11) (valid 2 12) (valid 3 13).
  Definition absent_release := coverage true (valid 0 10) (valid 1 11) (missing 2 12) (valid 3 13).
  Definition other_release := coverage true (valid 0 10) (valid 1 11)
    (slot_observation (Some (2, 12)) true [C.fact 2 (C.Known 22)]) (valid 3 13).

  Example all_slots_and_protected_source_verify_conditionally :
    decide (Some ProtectedSource) complete = VerifiedConditional.
  Proof. reflexivity. Qed.

  Example close_cannot_discharge_an_absent_or_substituted_private_release :
    decide (Some ProtectedSource) absent_release = UnknownCoverage PrivateRelease /\
    decide (Some ProtectedSource) other_release = UnknownCoverage PrivateRelease.
  Proof. split; reflexivity. Qed.

  Example missing_source_and_authored_refusal_ignore_coverage :
    decide None complete = UnknownSource /\
    decide (Some UnresolvedSource) complete = UnknownSource /\
    decide (Some AuthoredViolation) absent_release = RefusedByWitness.
  Proof. repeat split; reflexivity. Qed.

  Example open_close_with_a_known_target_is_unknown :
    decide (Some ProtectedSource)
      (coverage true (valid 0 10) (valid 1 11) (valid 2 12)
        (slot_observation (Some (3, 13)) true [C.fact 3 (C.Known 13); C.fact 3 C.Open])) =
      UnknownCoverage Close.
  Proof. reflexivity. Qed.

  Example a_matching_target_without_authentication_is_unknown :
    decide (Some ProtectedSource)
      (coverage true (valid 0 10)
        (slot_observation (Some (1, 11)) false [C.fact 1 (C.Known 11)]) (valid 2 12) (valid 3 13)) =
      UnknownCoverage Factory.
  Proof. reflexivity. Qed.
End Examples.
End HandoffDecision.

Print Assumptions HandoffDecision.covered_has_authenticated_exact_target.
Print Assumptions HandoffDecision.first_gap_is_exact.
Print Assumptions HandoffDecision.verified_handoff_requires_protected_source_and_all_slots.
Print Assumptions HandoffDecision.refusal_requires_authored_witness.
Print Assumptions HandoffDecision.unavailable_source_stays_unknown.
Print Assumptions HandoffDecision.uncovered_protected_source_reports_first_gap.
