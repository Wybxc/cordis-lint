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

(** The caller supplies these facts and links independently of the proposed
    Jelly graph. A slot identifies one occurrence in its source context. *)
Record AdapterGraph := graph {
  grounds : list Fact;
  forwarding : list (nat * nat)
}.

Inductive adapter_reaches (g : AdapterGraph) : Fact -> Prop :=
| adapter_ground f :
    In f (grounds g) -> adapter_reaches g f
| adapter_forward origin destination value :
    In (origin, destination) (forwarding g) ->
    adapter_reaches g (fact origin value) ->
    adapter_reaches g (fact destination value).

Definition adapter_targets g := Open :: map target (grounds g).

Definition forwarding_rule (link : nat * nat) value :=
  rule [fact (fst link) value] (fact (snd link) value).

Definition adapter_envelope g :=
  map (rule []) (grounds g) ++
  flat_map (fun link => map (forwarding_rule link) (adapter_targets g))
    (forwarding g).

Lemma reachable_adapter_target_is_grounded g f :
  adapter_reaches g f -> In (target f) (adapter_targets g).
Proof.
  intros Reach. induction Reach as [f Ground | origin destination value Link Prior IH].
  - right. now apply in_map.
  - exact IH.
Qed.

Lemma adapter_path_entails g f :
  adapter_reaches g f -> derived (adapter_envelope g) f.
Proof.
  intros Reach. induction Reach as [f Ground | origin destination value Link Prior IH].
  - eapply through_rule with (row := rule [] f).
    + apply in_or_app. left. now apply in_map.
    + intros required [].
  - eapply through_rule with (row := forwarding_rule (origin, destination) value).
    + apply in_or_app. right. apply in_flat_map. exists (origin, destination). split.
      * exact Link.
      * apply in_map. exact (reachable_adapter_target_is_grounded _ _ Prior).
    + intros required [<-|[]]. exact IH.
Qed.

Lemma adapter_entailment_has_path g f :
  derived (adapter_envelope g) f -> adapter_reaches g f.
Proof.
  intros Deduced. induction Deduced as [row Row Premises IH].
  unfold adapter_envelope in Row. apply in_app_or in Row as [Ground | Forward].
  - apply in_map_iff in Ground as (f & <- & Listed). now apply adapter_ground.
  - apply in_flat_map in Forward as ([origin destination] & Link & Flow).
    apply in_map_iff in Flow as (value & <- & Listed).
    change (adapter_reaches g (fact destination value)).
    eapply adapter_forward; [exact Link|].
    apply IH. now left.
Qed.

Theorem adapter_envelope_exact g f :
  derived (adapter_envelope g) f <-> adapter_reaches g f.
Proof.
  split; [apply adapter_entailment_has_path | apply adapter_path_entails].
Qed.

Inductive AuditResult :=
| MissingFact (observation : Fact)
| OpenSite
| EmptySite
| UnprovedTarget (target_id : nat)
| Certified.

(** Failure reports the first violated rule in envelope order. An open site
    after coverage succeeds is different from an omitted open fact. *)
Definition audit envelope proposed sought certify_target :=
  match find (fun row => negb (validates_rule proposed row)) envelope with
  | Some row => MissingFact (entails row)
  | None =>
    if contains proposed (fact sought Open) then OpenSite else
    match retained_targets proposed sought with
    | [] => EmptySite
    | candidates =>
      match find (fun id => negb (certify_target id)) candidates with
      | Some id => UnprovedTarget id
      | None => Certified
      end
    end
  end.

Lemma find_rejected_none {Item : Type} (test : Item -> bool) items :
  find (fun x => negb (test x)) items = None <-> forallb test items = true.
Proof.
  induction items as [|item remaining IH]; cbn [find forallb].
  - tauto.
  - destruct (test item); cbn.
    + exact IH.
    + split; discriminate.
Qed.

Theorem audit_acceptance_exact envelope proposed sought certify_target :
  audit envelope proposed sought certify_target = Certified <->
  validate envelope proposed = true /\ check_site proposed sought certify_target = true.
Proof.
  unfold audit, validate, check_site.
  destruct (find (fun row => negb (validates_rule proposed row)) envelope)
    as [row|] eqn:Missing.
  - split; [discriminate|]. intros [Valid _].
    apply find_rejected_none in Valid. congruence.
  - apply find_rejected_none in Missing. rewrite Missing.
    destruct (contains proposed (fact sought Open)); cbn.
    + split; [discriminate|]. intros [_ Invalid]. discriminate.
    + destruct (retained_targets proposed sought) as [|id ids] eqn:Targets; cbn.
      * split; [discriminate|]. intros [_ Invalid]. discriminate.
      * change ((match find (fun id => negb (certify_target id)) (id :: ids) with
                 | Some id => UnprovedTarget id
                 | None => Certified
                 end = Certified) <->
                (true = true /\ forallb certify_target (id :: ids) = true)).
        rewrite <- find_rejected_none.
        destruct (find (fun id => negb (certify_target id)) (id :: ids)); intuition discriminate.
Qed.

Theorem audit_missing_fact_witness envelope proposed sought certify_target missing :
  audit envelope proposed sought certify_target = MissingFact missing ->
  exists row, In row envelope /\ entails row = missing /\
    (forall required, In required (requires row) -> In required proposed) /\
    ~ In missing proposed.
Proof.
  unfold audit.
  destruct (find (fun row => negb (validates_rule proposed row)) envelope)
    as [row|] eqn:Found.
  - intros Equal. injection Equal as <-. apply find_some in Found as [Listed Failed].
    apply negb_true_iff in Failed. unfold validates_rule in Failed.
    destruct (forallb (contains proposed) (requires row)) eqn:Premises; try discriminate.
    exists row. repeat split; try assumption.
    + intros required Member. apply contains_spec. now apply forallb_forall with (x := required) in Premises.
    + intros Present. apply contains_spec in Present. congruence.
  - destruct (contains proposed (fact sought Open)); try discriminate.
    destruct (retained_targets proposed sought) as [|id ids]; try discriminate.
    destruct (find (fun target => negb (certify_target target)) (id :: ids)); discriminate.
Qed.

Definition audit_adapter g proposed sought proved_targets :=
  audit (adapter_envelope g) proposed sought (fun id => existsb (Nat.eqb id) proved_targets).

Theorem audited_adapter_targets_are_proved g proposed sought proved_targets :
  audit_adapter g proposed sought proved_targets = Certified ->
  ~ adapter_reaches g (fact sought Open) /\
  forall id, adapter_reaches g (fact sought (Known id)) -> In id proved_targets.
Proof.
  unfold audit_adapter. rewrite audit_acceptance_exact. intros [Valid Site]. split.
  - intros Reach.
    assert (Denied : check_site proposed sought (fun id => existsb (Nat.eqb id) proved_targets) = false).
    { eapply derived_open_cannot_certify; eauto using adapter_path_entails. }
    congruence.
  - intros id Reach.
    pose proof (certified_site_uses_every_covered_target _ _ _ _ _ Valid Site
      (adapter_path_entails _ _ Reach)) as Proved.
    apply existsb_exists in Proved as (proved & Listed & Equal).
    now apply Nat.eqb_eq in Equal as ->.
Qed.

(** Candidate observations are usable only when the engine reported completion.
    The host establishes the flag; the finite certificate cannot infer it. *)
Definition audit_completed_adapter (complete : bool) g proposed sought proofs :=
  if complete then Some (audit_adapter g proposed sought proofs) else None.

Theorem completed_adapter_certificate_requires_completion complete g proposed sought proofs :
  audit_completed_adapter complete g proposed sought proofs = Some Certified ->
  complete = true /\
  (~ adapter_reaches g (fact sought Open) /\
   forall id, adapter_reaches g (fact sought (Known id)) -> In id proofs).
Proof.
  destruct complete; [cbn|discriminate].
  intros Accepted. split; [reflexivity|].
  apply (audited_adapter_targets_are_proved g proposed sought proofs).
  now injection Accepted.
Qed.

Theorem omitted_adapter_path_reports_missing_fact g proposed sought proofs missing :
  adapter_reaches g missing ->
  ~ In missing proposed ->
  exists explanation, audit_adapter g proposed sought proofs = MissingFact explanation.
Proof.
  intros Reach Absent. unfold audit_adapter, audit.
  destruct (find (fun row => negb (validates_rule proposed row)) (adapter_envelope g))
    as [row|] eqn:Found.
  - now exists (entails row).
  - exfalso. apply Absent.
    apply find_rejected_none in Found.
    eapply checked_solution_contains_every_source_derivation.
    + exact Found.
    + now apply adapter_path_entails.
Qed.

Corollary missing_selected_context_is_reported seeds proposed context target proofs :
  In (fact context (Known target)) seeds ->
  ~ In (fact context (Known target)) proposed ->
  exists explanation, audit_adapter (graph seeds []) proposed context proofs =
    MissingFact explanation.
Proof.
  intros Ground Absent.
  eapply (omitted_adapter_path_reports_missing_fact _ _ _ _ (fact context (Known target))).
  - apply adapter_ground. exact Ground.
  - exact Absent.
Qed.

Theorem audit_open_site_exact envelope proposed sought certify_target :
  audit envelope proposed sought certify_target = OpenSite <->
  validate envelope proposed = true /\ In (fact sought Open) proposed.
Proof.
  unfold audit, validate. rewrite <- contains_spec.
  destruct (find (fun row => negb (validates_rule proposed row)) envelope)
    as [row|] eqn:Found.
  - split; [discriminate|]. intros [Valid _].
    apply find_rejected_none in Valid. congruence.
  - apply find_rejected_none in Found. rewrite Found.
    destruct (contains proposed (fact sought Open)); [tauto|].
    destruct (retained_targets proposed sought) as [|id ids]; [|destruct (find _ _)].
    all: split; [discriminate | intros [_ Invalid]; discriminate].
Qed.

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

  Definition sample_adapter :=
    graph [original_export; decoy_export; external_head] [(0, 1); (2, 3); (4, 5)].

  Example audit_reports_missing_forwarded_known_fact :
    audit_adapter sample_adapter
      [original_export; decoy_export; decoy_call; external_head; external_call] 1 [11] =
      MissingFact original_call.
  Proof. reflexivity. Qed.

  Example audit_reports_missing_forwarded_open_fact :
    audit_adapter sample_adapter
      [original_export; original_call; decoy_export; decoy_call; external_head] 5 [11] =
      MissingFact external_call.
  Proof. reflexivity. Qed.

  Example audit_rejects_an_open_site_with_a_proved_candidate :
    audit_adapter sample_adapter (fact 5 (Known 11) :: least_example) 5 [11] = OpenSite.
  Proof. reflexivity. Qed.

  Example audit_requires_the_same_context_even_for_the_same_target :
    audit_adapter (graph [original_export; original_call] []) [original_export] 1 [11] =
      MissingFact original_call.
  Proof. reflexivity. Qed.

  Example audit_distinguishes_unproved_extra_and_certified_targets :
    audit_adapter sample_adapter (fact 1 (Known 22) :: least_example) 1 [11] =
      UnprovedTarget 22 /\
    audit_adapter sample_adapter least_example 1 [11] = Certified.
  Proof. auto. Qed.
End Examples.

End CoverageCertificate.

Print Assumptions CoverageCertificate.checked_solution_contains_every_source_derivation.
Print Assumptions CoverageCertificate.derived_open_cannot_certify.
Print Assumptions CoverageCertificate.certified_site_uses_every_covered_target.
Print Assumptions CoverageCertificate.certified_targets_bound_source_execution.

Print Assumptions CoverageCertificate.adapter_envelope_exact.
Print Assumptions CoverageCertificate.audit_acceptance_exact.
Print Assumptions CoverageCertificate.audit_missing_fact_witness.
Print Assumptions CoverageCertificate.audited_adapter_targets_are_proved.
Print Assumptions CoverageCertificate.omitted_adapter_path_reports_missing_fact.
Print Assumptions CoverageCertificate.missing_selected_context_is_reported.
Print Assumptions CoverageCertificate.audit_open_site_exact.

Print Assumptions CoverageCertificate.completed_adapter_certificate_requires_completion.
