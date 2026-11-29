(** Instantiate mandatory contribution preservation on the two actual managed
    Report C2 activation intervals. Source selection remains a premise of
    the generic theorem, while the controlled recipe below is closed. *)
From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Calculus Contrib Confluence Termination.
Require Import Extract TokenErasure EffectElaboration MandatoryContribution ReportRouteRecoveryBoundary.
Import ListNotations.

Module C2RouteAuthority.
Module R := ReportRouteRecoveryBoundary.ReportRecovery.
Module A := MandatoryContribution.ContributionRecovery.

Definition before_consumer (retry : bool) : list RLabel :=
  if retry
  then R.first_install ++ R.old_route_unwind ++ R.provider_replace
  else firstn 5 R.first_install.

Definition body_effects := [RecordContribute R.web R.settings_route].
Definition state_or_initial labels :=
  match R.managed_run labels with Some s => s | None => rinit end.
Definition consumer (s : RState) :=
  match fibers reference_service s 1 with
  | Some f => f
  | None => mkFiber reference_service 1 None false (Inactive reference_service None)
  end.

Lemma report_table_bounded component :
  Bounded reference_service 1 (body reference_service (R.managed_table component)).
Proof. destruct component as [|[|other]]; cbn [R.managed_table rcomponent];
  repeat constructor; auto. Qed.

Lemma report_table_total component key :
  In key (provs reference_service (R.managed_table component)) ->
  AllDoneProv reference_service key (body reference_service (R.managed_table component)).
Proof.
  destruct component as [|[|other]]; cbn [R.managed_table rcomponent provs body In];
    [|contradiction|contradiction].
  intros [<-|[]]. apply adp_here.
Qed.

Theorem actual_report_recovery_selects_mandatory_route retry :
  let prefix := before_consumer retry in
  let after := state_or_initial (prefix ++ R.consumer_reactivate) in
  let provider := if retry then 4 else 2 in
  exists binding token,
    token = (if retry then 5 else 3) /\
    binds reference_service after R.web = Some binding /\
    visible reference_service after R.web = Some provider /\
    In (live_entry R.settings_route token) (bst reference_service binding) /\
    observe_slot (bst reference_service binding) (put_slot R.settings_route) =
      ROne 1 (put_data R.settings_route).
Proof.
  cbn zeta.
  set (prefix := before_consumer retry).
  set (before := state_or_initial prefix).
  set (began := state_or_initial (prefix ++ [LBegin 1])).
  set (after := state_or_initial (prefix ++ R.consumer_reactivate)).
  set (provider := if retry then 4 else 2).
  set (view := [(R.web, provider)]).
  set (acc := acc_of reference_service (life reference_service (consumer after))).
  assert (Ready : quiet Nat.eq_dec reference_service R.managed_table after).
  { apply (A.reachable_empty_enabled_is_quiet _ _ (prefix ++ R.consumer_reactivate)).
    all: destruct retry; vm_compute; reflexivity. }
  assert (Route := A.settled_successful_activation_serves_mandatory_contribution
      R.managed_table 1 prefix before began after 1 (consumer before) (consumer after)
      body_effects 2 acc view R.web R.settings_route view provider report_table_bounded report_table_total).
  assert (Startup : R.managed_run prefix = Some before) by (destruct retry; vm_compute; reflexivity).
  assert (Actor : fibers reference_service before 1 = Some (consumer before)) by
    (destruct retry; vm_compute; reflexivity).
  assert (Target : target reference_service R.managed_table before 1 = Some view) by
    (destruct retry; vm_compute; reflexivity).
  assert (Captured : lookup_view Nat.eq_dec R.web view = Some provider) by
    (destruct retry; vm_compute; reflexivity).
  assert (Program : body reference_service (R.managed_table (comp reference_service (consumer before))) =
    compile_effects body_effects) by (destruct retry; vm_compute; reflexivity).
  assert (Present : In (RecordContribute R.web R.settings_route) body_effects) by (left; reflexivity).
  assert (Start : rstep R.managed_table before (LBegin 1) = Some began) by
    (destruct retry; vm_compute; reflexivity).
  assert (Loaded : run_labels Nat.eq_dec reference_service R.managed_table began
    (repeat (LStep 1) 2) = Some after) by (destruct retry; vm_compute; reflexivity).
  assert (Current : fibers reference_service after 1 = Some (consumer after)) by
    (destruct retry; vm_compute; reflexivity).
  assert (ActiveLife : life reference_service (consumer after) = Active reference_service acc view) by
    (destruct retry; vm_compute; reflexivity).
  assert (Sole : forall binding, binds reference_service after R.web = Some binding ->
    length (A.dynamic_candidates (put_slot R.settings_route) (bst reference_service binding)) <= 1).
  { destruct retry; intros binding At; vm_compute in At; injection At as <-; vm_compute; lia. }
  specialize (Route Startup Actor Target Captured Program Present Start Loaded Ready Current ActiveLife Sole).
  destruct Route as (binding & token & Bound & Visible & _ & ExactUndo & Registered & Selected).
  exists binding, token. repeat split; try assumption.
  destruct retry; vm_compute in ExactUndo; intuition congruence.
Qed.
End C2RouteAuthority.

Print Assumptions C2RouteAuthority.actual_report_recovery_selects_mandatory_route.
