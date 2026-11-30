(** Ownership between successful native allocation and driver completion.
    Read each word starting after the selected allocation. An independent
    interpretation connects events to actual identities and to the release
    settlement observed by the driver. A solver's allocation site does not
    identify a concrete resource. *)
From Stdlib Require Import Bool List PeanoNat.
Import ListNotations.

Module NativeHandoff.

Section Lifecycle.
Context {Resource Site Release Ticket : Type}.
Variable resource_eq : forall x y : Resource, {x = y} + {x <> y}.
Variable release_eq : forall x y : Release, {x = y} + {x <> y}.

Record Allocation := allocation {
  identity : Resource;
  site : Site
}.

Inductive Settlement := Succeeded | Failed.
Inductive Completion := Resolved | Rejected.

Inductive Event :=
| Allocate (resource : Allocation)
| BeginRelease (resource : Resource) (release : Release)
| JoinRelease (resource : Resource) (release : Release) (settlement : Settlement)
| Transfer (resource : Resource) (ticket : Ticket)
| OpenBehavior.

Inductive Local :=
| AllocatedAgain
| ReleaseBegan (release : Release)
| ReleaseJoined (release : Release) (settlement : Settlement)
| Transferred (ticket : Ticket)
| OpenLocal.

Definition at_resource resource target (event : Local) :=
  if resource_eq resource target then Some event else None.

Definition local resource event :=
  match event with
  | Allocate other => at_resource resource (identity other) AllocatedAgain
  | BeginRelease target call => at_resource resource target (ReleaseBegan call)
  | JoinRelease target call outcome => at_resource resource target (ReleaseJoined call outcome)
  | Transfer target ticket => at_resource resource target (Transferred ticket)
  | OpenBehavior => Some OpenLocal
  end.

Fixpoint projection resource word :=
  match word with
  | [] => []
  | event :: rest =>
      match local resource event with
      | None => projection resource rest
      | Some action => action :: projection resource rest
      end
  end.

Record Path := path {
  events : list Event;
  completion : Completion
}.

Inductive Decision :=
| ExactCompensation (release : Release) (outcome : Settlement)
| ExactTransfer (ticket : Ticket)
| Abandoned
| Unknown.

Definition decide resource row :=
  match completion row, projection resource (events row) with
  | Rejected, [ReleaseBegan started; ReleaseJoined joined outcome] =>
      if release_eq started joined then ExactCompensation joined outcome else Unknown
  | Resolved, [Transferred ticket] => ExactTransfer ticket
  | Rejected, [] => Abandoned
  | _, _ => Unknown
  end.

Definition exact resource row :=
  match decide resource row with
  | ExactCompensation _ _ | ExactTransfer _ => true
  | _ => false
  end.

Theorem exact_compensation_joins_one_release resource row release outcome :
  decide resource row = ExactCompensation release outcome <->
  completion row = Rejected /\
  projection resource (events row) = [ReleaseBegan release; ReleaseJoined release outcome].
Proof.
  unfold decide. destruct (completion row) eqn:End.
  - destruct (projection resource (events row)) as [|[] [|? ?]]; intuition discriminate.
  - destruct (projection resource (events row)) as [|first rest]; [intuition discriminate|].
    destruct rest as [|second rest]; [destruct first; intuition discriminate|].
    destruct rest as [|? ?]; [|destruct first, second; intuition discriminate].
    destruct first, second; try solve [intuition discriminate].
    destruct (release_eq release0 release1) as [-> | Different].
    + intuition congruence.
    + split; [discriminate|intros (_ & Eq); congruence].
Qed.

Theorem exact_transfer_hands_off_one_ticket resource row ticket :
  decide resource row = ExactTransfer ticket <->
  completion row = Resolved /\ projection resource (events row) = [Transferred ticket].
Proof.
  unfold decide; destruct (completion row) eqn:End.
  - destruct (projection resource (events row)) as [|[] [|? ?]];
      try solve [intuition discriminate].
    intuition congruence.
  - destruct (projection resource (events row)) as [|first [|second [|? ?]]];
      try solve [destruct first; intuition discriminate];
      try solve [intuition discriminate].
    all: destruct first, second; try solve [intuition discriminate].
    all: destruct release_eq; intuition discriminate.
Qed.

Theorem abandonment_requires_rejection_and_no_ownership_action resource row :
  decide resource row = Abandoned <->
  completion row = Rejected /\ projection resource (events row) = [].
Proof.
  unfold decide; destruct (completion row) eqn:End.
  - destruct (projection resource (events row)) as [|[] [|? ?]]; intuition discriminate.
  - destruct (projection resource (events row)) as [|first [|second [|? ?]]]; try tauto;
      try solve [destruct first; intuition discriminate].
    all: destruct first, second; try solve [intuition discriminate].
    all: destruct release_eq; intuition discriminate.
Qed.

Lemma projection_app resource first second :
  projection resource (first ++ second) =
  projection resource first ++ projection resource second.
Proof.
  induction first as [|event rest IH]; [reflexivity|].
  cbn. rewrite IH. now destruct (local resource event).
Qed.

Lemma open_behavior_cannot_disappear resource prefix suffix :
  projection resource (prefix ++ OpenBehavior :: suffix) =
  projection resource prefix ++ OpenLocal :: projection resource suffix.
Proof. rewrite projection_app. reflexivity. Qed.

Theorem unresolved_behavior_remains_unknown resource prefix suffix completion :
  decide resource (path (prefix ++ OpenBehavior :: suffix) completion) = Unknown.
Proof.
  remember (path (prefix ++ OpenBehavior :: suffix) completion) as row eqn:Row.
  assert (Open : In OpenLocal (projection resource (events row))).
  { subst row. cbn [events]. rewrite open_behavior_cannot_disappear. apply in_or_app. right. now left. }
  destruct (decide resource row) eqn:Decision; [| | |reflexivity].
  - apply exact_compensation_joins_one_release in Decision as [_ Word].
    rewrite Word in Open. cbn in Open. intuition discriminate.
  - apply exact_transfer_hands_off_one_ticket in Decision as [_ Word].
    rewrite Word in Open. cbn in Open. intuition discriminate.
  - apply abandonment_requires_rejection_and_no_ownership_action in Decision as [_ Word].
    now rewrite Word in Open.
Qed.

Theorem release_of_same_site_peer_leaves_selected_allocation_abandoned selected peer call outcome :
  site selected = site peer -> identity selected <> identity peer ->
  decide (identity selected)
    (path [BeginRelease (identity peer) call; JoinRelease (identity peer) call outcome] Rejected) =
  Abandoned.
Proof.
  intros _ Different. apply abandonment_requires_rejection_and_no_ownership_action.
  split; [reflexivity|]. cbn [events projection local]. unfold at_resource.
  destruct (resource_eq (identity selected) (identity peer)); congruence.
Qed.

Definition verified resource rows :=
  match rows with [] => false | _ :: _ => forallb (exact resource) rows end.

Definition matches resource candidate actual :=
  completion candidate = completion actual /\
  projection resource (events candidate) = projection resource (events actual).

Lemma matches_decision resource candidate actual :
  matches resource candidate actual -> decide resource candidate = decide resource actual.
Proof. intros [End Word]. unfold decide. now rewrite End, Word. Qed.

Lemma verified_contains_only_exact_paths resource rows candidate :
  verified resource rows = true -> In candidate rows -> exact resource candidate = true.
Proof.
  destruct rows; [discriminate|].
  intros Verified Included. unfold verified in Verified.
  eapply forallb_forall; eassumption.
Qed.

(** The interpretation connects the finite artifact to terminating concrete
    driver executions and their successful selected allocation. In particular
    an interpreted JoinRelease must represent a join before driver completion.
    The static truth of this relation is an obligation for the source checker. *)
Context {Execution : Type}.
Variable completes : Execution -> Allocation -> Path -> Prop.

Definition covers selected rows :=
  forall execution actual, completes execution selected actual ->
  exists candidate, In candidate rows /\ matches (identity selected) candidate actual.

Theorem covered_verified_paths_discharge_exact_ownership selected rows :
  covers selected rows -> verified (identity selected) rows = true ->
  forall execution actual, completes execution selected actual ->
    (exists release outcome,
      completion actual = Rejected /\
      projection (identity selected) (events actual) =
        [ReleaseBegan release; ReleaseJoined release outcome]) \/
    (exists ticket,
      completion actual = Resolved /\
      projection (identity selected) (events actual) = [Transferred ticket]).
Proof.
  intros Covers Verified execution actual Completed.
  destruct (Covers execution actual Completed) as (candidate & Included & Same).
  pose proof (verified_contains_only_exact_paths _ _ _ Verified Included) as Exact.
  unfold exact in Exact. rewrite (matches_decision _ _ _ Same) in Exact.
  destruct (decide (identity selected) actual) eqn:Decision; try discriminate.
  - left. apply exact_compensation_joins_one_release in Decision. eauto.
  - right. apply exact_transfer_hands_off_one_ticket in Decision. eauto.
Qed.

Theorem witnessed_abandonment_requires_feasible_exception selected candidate :
  decide (identity selected) candidate = Abandoned ->
  (exists execution actual, completes execution selected actual /\
    matches (identity selected) candidate actual) ->
  exists execution actual, completes execution selected actual /\
    completion actual = Rejected /\ projection (identity selected) (events actual) = [].
Proof.
  intros Decision (execution & actual & Completed & Same).
  rewrite (matches_decision _ _ _ Same) in Decision.
  apply abandonment_requires_rejection_and_no_ownership_action in Decision.
  now exists execution, actual.
Qed.

(** A synchronous successful return and an awaited successful fulfillment
    can both instantiate this host contract. A joined failure keeps its
    failure outcome and carries no physical closure conclusion. *)
Variable physically_closed : Execution -> Resource -> Prop.

Definition release_contract :=
  forall execution selected actual release,
    completes execution selected actual ->
    decide (identity selected) actual = ExactCompensation release Succeeded ->
    physically_closed execution (identity selected).

Theorem physical_compensation_requires_host_evidence selected candidate release :
  release_contract ->
  decide (identity selected) candidate = ExactCompensation release Succeeded ->
  forall execution actual, completes execution selected actual ->
    matches (identity selected) candidate actual ->
    physically_closed execution (identity selected).
Proof.
  intros Contract Decision execution actual Completed Same.
  rewrite (matches_decision _ _ _ Same) in Decision.
  eapply Contract; eassumption.
Qed.

End Lifecycle.

Module Examples.
  Definition selected : @Allocation nat nat := allocation 11 0.
  Definition peer : @Allocation nat nat := allocation 12 0.
  Definition decision := @decide nat nat nat nat Nat.eq_dec Nat.eq_dec.

  Example synchronous_and_async_release_share_the_join_judgment :
    decision (identity selected)
      (path [BeginRelease 11 5; JoinRelease 11 5 Succeeded] Rejected) =
    ExactCompensation 5 Succeeded.
  Proof. reflexivity. Qed.

  Example throwing_cleanup_is_joined_but_records_failure :
    decision (identity selected)
      (path [BeginRelease 11 5; JoinRelease 11 5 Failed] Rejected) =
    ExactCompensation 5 Failed.
  Proof. reflexivity. Qed.

  Example detachment_and_wrong_release_occurrence_are_unknown :
    decision (identity selected) (path [BeginRelease 11 5] Rejected) = Unknown /\
    decision (identity selected)
      (path [BeginRelease 11 5; JoinRelease 11 6 Succeeded] Rejected) = Unknown.
  Proof. split; reflexivity. Qed.

  Example closing_another_instance_at_the_same_site_is_abandonment :
    decision (identity selected)
      (path [BeginRelease (identity peer) 5; JoinRelease (identity peer) 5 Succeeded] Rejected) =
    Abandoned.
  Proof. reflexivity. Qed.

  Example exact_handoff_records_the_runtime_ticket :
    decision (identity selected) (path [Transfer 11 99] Resolved) = ExactTransfer 99.
  Proof. reflexivity. Qed.

  Example a_transfer_cannot_discharge_exceptional_completion :
    decision (identity selected) (path [Transfer 11 99] Rejected) = Unknown.
  Proof. reflexivity. Qed.

  Example closure_and_transfer_cannot_discharge_the_same_allocation :
    decision (identity selected)
      (path [BeginRelease 11 5; JoinRelease 11 5 Succeeded; Transfer 11 99] Resolved) =
    Unknown.
  Proof. reflexivity. Qed.
End Examples.

End NativeHandoff.

Print Assumptions NativeHandoff.exact_compensation_joins_one_release.
Print Assumptions NativeHandoff.exact_transfer_hands_off_one_ticket.
Print Assumptions NativeHandoff.abandonment_requires_rejection_and_no_ownership_action.
Print Assumptions NativeHandoff.unresolved_behavior_remains_unknown.
Print Assumptions NativeHandoff.release_of_same_site_peer_leaves_selected_allocation_abandoned.
Print Assumptions NativeHandoff.covered_verified_paths_discharge_exact_ownership.
Print Assumptions NativeHandoff.witnessed_abandonment_requires_feasible_exception.
Print Assumptions NativeHandoff.physical_compensation_requires_host_evidence.
