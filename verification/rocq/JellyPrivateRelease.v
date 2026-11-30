(** The predicted callback from a managed acquisition belongs to the private
    driver result. Its authored release callback is a separate target from the
    JavaScript method that callback may call. A site-level solver token abstracts
    over dynamic values. Relating one such token to a particular acquired
    payload and physical invocation is a premise on the host observation. *)
From Stdlib Require Import List Bool PeanoNat.
Require JellyCoverageCertificate InvocationResourceTrace.
Import ListNotations.

Module PrivateRelease.
Import JellyCoverageCertificate InvocationResourceTrace.ScopedResourceTrace.

Record Endpoints := endpoints {
  scope_site : nat;
  acquire_entry : nat;
  release_entry : nat
}.

Inductive Status := FulfilledCandidate | Open | NoFulfillment.

Record Observation := observation {
  reported : Endpoints;
  status : Status
}.

Definition exact_endpoints expected actual :=
  (scope_site expected =? scope_site actual) &&
  (acquire_entry expected =? acquire_entry actual) &&
  (release_entry expected =? release_entry actual).

Lemma exact_endpoints_spec expected actual :
  exact_endpoints expected actual = true <-> expected = actual.
Proof.
  destruct expected, actual. unfold exact_endpoints. cbn.
  rewrite !andb_true_iff, !Nat.eqb_eq. split; intuition congruence.
Qed.

(** The slot is the independently interned (scope site, acquire callback,
    private release) context. A lease allocation hint may inform token
    selection. It does not change the three endpoints of the claim. *)
Definition release_fact slot expected := CoverageCertificate.fact slot (CoverageCertificate.Known (release_entry expected)).

Definition candidate_release slot expected observed :=
  match status observed with
  | FulfilledCandidate =>
      if exact_endpoints expected (reported observed)
      then Some (release_fact slot expected)
      else None
  | Open | NoFulfillment => None
  end.

Theorem candidate_release_uses_exact_private_endpoints slot expected observed fact :
  candidate_release slot expected observed = Some fact <->
  status observed = FulfilledCandidate /\
  reported observed = expected /\ fact = release_fact slot expected.
Proof.
  destruct observed as [actual [| |]]; cbn [candidate_release status reported].
  - destruct (exact_endpoints expected actual) eqn:Exact.
    + apply exact_endpoints_spec in Exact as ->. split; intuition congruence.
    + split; [discriminate|]. intros (_ & -> & _).
      assert (Same : exact_endpoints expected expected = true)
        by now apply exact_endpoints_spec.
      congruence.
  - intuition discriminate.
  - intuition discriminate.
Qed.

(** Allocation IDs encode authenticated authored spans. Equality here does
    not identify two concrete allocations evaluated at the same source span. *)
Definition binds_allocation expected claimed values :=
  match claimed, values with
  | Some allocation, _ :: _ =>
      (expected =? allocation) && forallb (Nat.eqb expected) values
  | _, _ => false
  end.

Lemma binds_allocation_spec expected claimed values :
  binds_allocation expected claimed values = true <->
  claimed = Some expected /\ values <> [] /\ Forall (eq expected) values.
Proof.
  assert (All : forallb (Nat.eqb expected) values = true <-> Forall (eq expected) values).
  { rewrite forallb_forall, Forall_forall. setoid_rewrite Nat.eqb_eq. reflexivity. }
  destruct claimed as [allocation|], values as [|value rest];
    try solve [split; [discriminate|intros (_ & Nonempty & _); now exfalso; apply Nonempty]];
    try solve [split; [discriminate|intros (Claimed & _); discriminate]].
  change ((expected =? allocation) && forallb (Nat.eqb expected) (value :: rest) = true <->
    Some allocation = Some expected /\ value :: rest <> [] /\ Forall (eq expected) (value :: rest)).
  rewrite andb_true_iff, Nat.eqb_eq, All. split; intuition congruence.
Qed.

Definition bound_candidate_release slot expected observed allocation claimed values :=
  if binds_allocation allocation claimed values
  then candidate_release slot expected observed
  else None.

Theorem bound_release_uses_exact_allocation slot expected observed allocation claimed values fact :
  bound_candidate_release slot expected observed allocation claimed values = Some fact <->
  candidate_release slot expected observed = Some fact /\
  claimed = Some allocation /\ values <> [] /\ Forall (eq allocation) values.
Proof.
  unfold bound_candidate_release.
  destruct (binds_allocation allocation claimed values) eqn:Bound.
  - apply binds_allocation_spec in Bound. tauto.
  - split; [discriminate|]. intros (_ & Exact).
    apply binds_allocation_spec in Exact. congruence.
Qed.

Corollary different_allocation_denies_bound_release slot expected observed allocation other values :
  other <> allocation ->
  bound_candidate_release slot expected observed allocation (Some other) values = None.
Proof.
  intros Different.
  destruct (bound_candidate_release slot expected observed allocation (Some other) values)
    as [fact|] eqn:Edge; [|reflexivity].
  apply bound_release_uses_exact_allocation in Edge as (_ & Claimed & _).
  congruence.
Qed.

(** These concrete origins are interpreted at the boundary of the modeled
    driver. A facade operation rejecting after a successful private transfer
    has no bearing on this classification. *)
Inductive Origin := PrivateDriverReturn | DriverRejection | PublicFacadeResult.

Definition origin_status origin :=
  match origin with
  | PrivateDriverReturn => FulfilledCandidate
  | DriverRejection | PublicFacadeResult => NoFulfillment
  end.

Corollary neither_rejection_nor_facade_supplies_release slot expected actual origin :
  origin <> PrivateDriverReturn ->
  candidate_release slot expected (observation actual (origin_status origin)) = None.
Proof.
  destruct origin; cbn; intuition.
Qed.

(** This optional trace corroboration uses the existing exact physical call
    and per-call ticket projection. The private driver fulfillment, not the
    public scope.acquire promise outcome, is what can transfer ownership. *)
Definition receipt_release slot expected observed call ticket word :=
  match ticket_actions call ticket word with
  | I.AcquisitionSucceeded _ :: _ => candidate_release slot expected observed
  | _ => None
  end.

Theorem refused_ticket_cannot_supply_private_release slot expected observed call ticket word :
  ticket_actions call ticket word = [I.AcquisitionRefused ticket] ->
  receipt_release slot expected observed call ticket word = None.
Proof. intros Refused. unfold receipt_release. now rewrite Refused. Qed.

Theorem corroborated_release_has_exact_managed_outcome
    before reserved word ready after call driver ticket view status0
    slot expected observed fact :
  scope_at (J.lifecycle before) call = Some (view, status0) ->
  J.next before (J.Local call (I.ReserveResource driver ticket)) = Some reserved ->
  J.AcceptedTrace reserved word ready ->
  J.next ready (J.Lifecycle (D.Ack call)) = Some after ->
  receipt_release slot expected observed call ticket word = Some fact ->
  reported observed = expected /\ status observed = FulfilledCandidate /\
  fact = release_fact slot expected /\
  In driver (I.permitted_resources view) /\
  exists local reason (leaked : bool),
    scope_at (J.lifecycle ready) call = Some (view, local) /\
    nth_error (I.resources local) ticket =
      Some (if leaked then I.Leaked else I.Released) /\
    ticket_actions call ticket word = transferred_cleanup ticket reason leaked.
Proof.
  intros At Reserve Trace Ack Edge.
  destruct (accepted_resource_handoff_partitions_exact_ticket_receipts
    _ _ _ _ _ _ _ _ _ _ At Reserve Trace Ack)
    as (Allowed & local & Ready & [[Refused Receipts] | (reason & leaked & Final & Receipts)]).
  - rewrite (refused_ticket_cannot_supply_private_release _ _ _ _ _ _ Receipts) in Edge.
    discriminate.
  - unfold receipt_release in Edge. rewrite Receipts in Edge. cbn [transferred_cleanup] in Edge.
    apply candidate_release_uses_exact_private_endpoints in Edge as (Kind & Exact & Fact).
    repeat split; try assumption.
    now exists local, reason, leaked.
Qed.

Corollary omitted_private_release_is_reported seeds proposed slot expected proved :
  In (release_fact slot expected) seeds ->
  ~ In (release_fact slot expected) proposed ->
  exists explanation, CoverageCertificate.audit_adapter (CoverageCertificate.graph seeds []) proposed slot proved =
    CoverageCertificate.MissingFact explanation.
Proof. unfold release_fact. apply CoverageCertificate.missing_selected_context_is_reported. Qed.

Module Examples.
  Definition resource := endpoints 10 11 12.
  Definition matching := observation resource FulfilledCandidate.

  Example exact_private_fulfillment :
    candidate_release 2 resource matching = Some (CoverageCertificate.fact 2 (CoverageCertificate.Known 12)).
  Proof. reflexivity. Qed.

  Example exact_bound_allocation :
    bound_candidate_release 2 resource matching 21 (Some 21) [21; 21] =
    Some (release_fact 2 resource).
  Proof. reflexivity. Qed.

  Example empty_fulfillment_values_deny_release :
    bound_candidate_release 2 resource matching 21 (Some 21) [] = None.
  Proof. reflexivity. Qed.

  Example same_callback_with_substituted_allocation_denies_release :
    bound_candidate_release 2 resource matching 21 (Some 22) [22] = None.
  Proof. reflexivity. Qed.

  Example a_matching_claim_cannot_hide_a_different_value :
    bound_candidate_release 2 resource matching 21 (Some 21) [21; 22] = None.
  Proof. reflexivity. Qed.

  Example open_rejection_and_facade_have_no_release_edge :
    candidate_release 2 resource (observation resource Open) = None /\
    candidate_release 2 resource (observation resource (origin_status DriverRejection)) = None /\
    candidate_release 2 resource (observation resource (origin_status PublicFacadeResult)) = None.
  Proof. repeat split; reflexivity. Qed.

  Example wrong_scope_driver_or_release_never_matches :
    candidate_release 2 resource (observation (endpoints 0 11 12) FulfilledCandidate) = None /\
    candidate_release 2 resource (observation (endpoints 10 0 12) FulfilledCandidate) = None /\
    candidate_release 2 resource (observation (endpoints 10 11 0) FulfilledCandidate) = None.
  Proof. repeat split; reflexivity. Qed.

  Example a_fulfillment_claim_cannot_override_a_refusal_receipt :
    receipt_release 2 resource matching 0 0 [J.Local 0 (I.AcquisitionRefused 0)] = None.
  Proof. reflexivity. Qed.

  Example a_different_call_cannot_supply_private_fulfillment :
    receipt_release 2 resource matching 0 0 [J.Local 1 (I.AcquisitionSucceeded 0)] = None.
  Proof. reflexivity. Qed.

  Example a_different_ticket_cannot_supply_private_fulfillment :
    receipt_release 2 resource matching 0 0 [J.Local 0 (I.AcquisitionSucceeded 1)] = None.
  Proof. reflexivity. Qed.

  Example a_transferred_value_remains_owned_even_when_delivery_is_revoked :
    receipt_release 2 resource matching 0 0
      [J.Local 0 (I.AcquisitionSucceeded 0);
       J.Local 0 (I.ClaimCleanup 0 I.SignalRevoked);
       J.Local 0 (I.FinishCleanup 0 false)] = Some (CoverageCertificate.fact 2 (CoverageCertificate.Known 12)).
  Proof. reflexivity. Qed.

  Example ordinary_close_target_does_not_discharge_the_release_callback :
    CoverageCertificate.audit_adapter (CoverageCertificate.graph [release_fact 2 resource; CoverageCertificate.fact 3 (CoverageCertificate.Known 13)] [])
      [CoverageCertificate.fact 3 (CoverageCertificate.Known 13)] 2 [12; 13] = CoverageCertificate.MissingFact (release_fact 2 resource).
  Proof. reflexivity. Qed.
End Examples.

End PrivateRelease.

Print Assumptions PrivateRelease.candidate_release_uses_exact_private_endpoints.
Print Assumptions PrivateRelease.neither_rejection_nor_facade_supplies_release.
Print Assumptions PrivateRelease.refused_ticket_cannot_supply_private_release.
Print Assumptions PrivateRelease.corroborated_release_has_exact_managed_outcome.
Print Assumptions PrivateRelease.omitted_private_release_is_reported.
Print Assumptions PrivateRelease.binds_allocation_spec.
Print Assumptions PrivateRelease.bound_release_uses_exact_allocation.
Print Assumptions PrivateRelease.different_allocation_denies_bound_release.
