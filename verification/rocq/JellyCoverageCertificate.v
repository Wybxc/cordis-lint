(** The source frontend supplies an independent finite envelope for a demand.
    Slot identities include the context. A code target and an open source
    operation are different facts. The candidate graph is a proposed upper
    set of facts, and the checker validates the exact supplied envelope.
    Source authentication and coverage of the source lowering remain premises. *)
From Stdlib Require Import List Bool PeanoNat.
Require AffineEffectSummary AffineOpaqueBusiness.
Import ListNotations.

Module CoverageCertificate.
Module A := AffineEffectSummary.AffineSummary.
Module B := AffineOpaqueBusiness.OpaqueBusiness.

Inductive Target := Known (target_id : nat) | Open.

Record Fact := fact {
  slot : nat;
  target : Target
}.

Record Rule := rule {
  requires : list Fact;
  entails : Fact
}.

Definition target_eqb left right :=
  match left, right with
  | Known a, Known b => Nat.eqb a b
  | Open, Open => true
  | _, _ => false
  end.

Definition fact_eqb left right :=
  Nat.eqb (slot left) (slot right) && target_eqb (target left) (target right).

Lemma fact_eqb_spec left right : fact_eqb left right = true <-> left = right.
Proof.
  destruct left as [l [a|]], right as [r [b|]]; unfold fact_eqb; cbn [slot target target_eqb];
    rewrite ?andb_false_r, ?andb_true_r, ?andb_true_iff, ?Nat.eqb_eq;
    split; intros Equal; intuition congruence.
Qed.

Definition contains proposed observation :=
  existsb (fact_eqb observation) proposed.

Lemma contains_spec proposed observation :
  contains proposed observation = true <-> In observation proposed.
Proof.
  unfold contains. rewrite existsb_exists. split.
  - intros (entry & Listed & Same). apply fact_eqb_spec in Same. now subst entry.
  - intros Listed. exists observation. split; [exact Listed|now apply fact_eqb_spec].
Qed.

Definition validates_rule proposed row :=
  if forallb (contains proposed) (requires row)
  then contains proposed (entails row)
  else true.

Definition validate envelope proposed := forallb (validates_rule proposed) envelope.

Lemma validates_rule_spec proposed row :
  validates_rule proposed row = true <->
  ((forall required, In required (requires row) -> In required proposed) ->
    In (entails row) proposed).
Proof.
  unfold validates_rule.
  destruct (forallb (contains proposed) (requires row)) eqn:Premises.
  - rewrite contains_spec. split; [tauto|].
    intros Closed. apply Closed.
    rewrite forallb_forall in Premises. intros required Listed.
    apply contains_spec. now apply Premises.
  - split; [|reflexivity].
    intros _ Included. exfalso.
    assert (Unchecked : forallb (contains proposed) (requires row) = true).
    { apply forallb_forall. intros required Listed. apply contains_spec. now apply Included. }
    congruence.
Qed.

Inductive derived (envelope : list Rule) : Fact -> Prop :=
| through_rule row :
    In row envelope ->
    (forall required, In required (requires row) -> derived envelope required) ->
    derived envelope (entails row).

Theorem checked_solution_contains_every_source_derivation envelope proposed observation :
  validate envelope proposed = true ->
  derived envelope observation ->
  In observation proposed.
Proof.
  unfold validate. rewrite forallb_forall. intros Checked Deduced.
  induction Deduced as [row Row Premises IH].
  exact ((proj1 (validates_rule_spec proposed row) (Checked row Row)) IH).
Qed.

Definition retained_targets proposed sought :=
  flat_map (fun evidence =>
    if Nat.eqb (slot evidence) sought
    then match target evidence with Known id => [id] | Open => [] end
    else []) proposed.

Lemma retained_targets_spec proposed sought id :
  In id (retained_targets proposed sought) <-> In (fact sought (Known id)) proposed.
Proof.
  unfold retained_targets. rewrite in_flat_map. split.
  - intros ([actual [reported|]] & Listed & Same);
      cbn [slot target] in Same;
      destruct (actual =? sought) eqn:Matches; try contradiction.
    apply Nat.eqb_eq in Matches as ->. destruct Same as [->|[]]. exact Listed.
  - intros Listed. exists (fact sought (Known id)). cbn [slot target].
    rewrite Nat.eqb_refl. now split; [|left].
Qed.

Definition check_site proposed sought certify_target :=
  let candidates := retained_targets proposed sought in
  negb (contains proposed (fact sought Open)) &&
  (match candidates with [] => false | _ :: _ => true end) &&
  forallb certify_target candidates.

Theorem derived_open_cannot_certify envelope proposed sought certify_target :
  validate envelope proposed = true ->
  derived envelope (fact sought Open) ->
  check_site proposed sought certify_target = false.
Proof.
  intros Valid OpenSite.
  assert (OpenPresent : contains proposed (fact sought Open) = true).
  { apply contains_spec. eapply checked_solution_contains_every_source_derivation; eassumption. }
  unfold check_site. now rewrite OpenPresent.
Qed.

Theorem certified_site_uses_every_covered_target envelope proposed sought certify_target id :
  validate envelope proposed = true ->
  check_site proposed sought certify_target = true ->
  derived envelope (fact sought (Known id)) ->
  certify_target id = true.
Proof.
  intros Valid Site Covered.
  unfold check_site in Site. apply andb_true_iff in Site as [_ TargetChecks].
  rewrite forallb_forall in TargetChecks.
  apply TargetChecks, retained_targets_spec.
  eapply checked_solution_contains_every_source_derivation; eassumption.
Qed.

Section AffineCertification.
  Context {Phase Atom : Type}.

  (** An execution of the existing affine source fragment may use any target
      derived by the independent coverage judgment. Its selected body must
      be a sound projection for lifecycle actions before certification. *)
  Theorem certified_targets_bound_source_execution envelope proposed sought id
      (body : nat -> @A.Term Atom) (source : @A.Term Atom)
      (phase : Phase) env exit events :
    validate envelope proposed = true ->
    check_site proposed sought (fun id => A.affine_sealed (body id) phase env) = true ->
    derived envelope (fact sought (Known id)) ->
    B.projection (@B.authority_event Phase Atom) source (body id) ->
    A.execution phase env source exit events ->
    A.cost A.uses events <= 1 /\ A.cost A.escapes events = 0 /\ exit <> A.ReturningBorrow.
  Proof.
    intros Valid Site Covered Projection SourceRun.
    pose proof (certified_site_uses_every_covered_target _ _ _ _ _ Valid Site Covered) as SoundBody.
    destruct (Projection _ _ _ _ SourceRun) as (projected & BodyRun & Equal).
    destruct (A.affine_sealed_is_sound _ _ _ _ _ SoundBody BodyRun) as (Uses & Escapes & Borrow).
    pose proof (f_equal (A.cost A.uses) Equal) as SameUses.
    pose proof (f_equal (A.cost A.escapes) Equal) as SameEscapes.
    rewrite !B.observed_cost in SameUses by apply B.keeps_uses.
    rewrite !B.observed_cost in SameEscapes by apply B.keeps_escapes.
    now rewrite SameUses, SameEscapes.
  Qed.
End AffineCertification.

Module Examples.
  Definition original_export := fact 0 (Known 11).
  Definition original_call := fact 1 (Known 11).
  Definition decoy_export := fact 2 (Known 22).
  Definition decoy_call := fact 3 (Known 22).
  Definition external_head := fact 4 Open.
  Definition external_call := fact 5 Open.

  Definition envelope :=
    [rule [] original_export; rule [original_export] original_call;
     rule [] decoy_export; rule [decoy_export] decoy_call;
     rule [] external_head; rule [external_head] external_call].

  Definition least_example :=
    [original_export; original_call; decoy_export; decoy_call; external_head; external_call].

  Example missing_forwarded_target_refuses_coverage :
    validate envelope [original_export; decoy_export; decoy_call; external_head; external_call] = false.
  Proof. reflexivity. Qed.

  Example omitted_open_propagation_refuses_coverage :
    validate envelope [original_export; original_call; decoy_export; decoy_call; external_head] = false.
  Proof. reflexivity. Qed.

  Example closed_call_checks_its_original_target :
    validate envelope least_example = true /\ check_site least_example 1 (Nat.eqb 11) = true.
  Proof. auto. Qed.

  Example extra_candidate_participates_in_certification :
    let conservative := fact 1 (Known 22) :: least_example in
    validate envelope conservative = true /\ check_site conservative 1 (Nat.eqb 11) = false.
  Proof. auto. Qed.

  Example supplying_a_known_target_keeps_an_open_call_open :
    let optimistic := fact 5 (Known 11) :: least_example in
    validate envelope optimistic = true /\ check_site optimistic 5 (fun _ => true) = false.
  Proof. auto. Qed.

  Example added_decoy_requires_rechecking_open_consequences :
    let extra := fact 1 (Known 22) in
    let opaque := fact 1 Open in
    let expanded := rule [extra] opaque :: envelope in
    validate expanded (extra :: least_example) = false /\
    validate expanded (opaque :: extra :: least_example) = true /\
    check_site (opaque :: extra :: least_example) 1 (fun _ => true) = false.
  Proof. auto. Qed.

  Example an_empty_site_cannot_certify :
    check_site least_example 7 (fun _ => true) = false.
  Proof. reflexivity. Qed.
End Examples.

End CoverageCertificate.

Print Assumptions CoverageCertificate.checked_solution_contains_every_source_derivation.
Print Assumptions CoverageCertificate.derived_open_cannot_certify.
Print Assumptions CoverageCertificate.certified_site_uses_every_covered_target.
Print Assumptions CoverageCertificate.certified_targets_bound_source_execution.
