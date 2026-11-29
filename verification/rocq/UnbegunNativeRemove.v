(** Constructive native retirement of an unbegun attachment. The checked
    cancel and remove are enabled by actual native WF and the existing hold
    invariant. No future oracle step is supplied. *)
From Stdlib Require Import List Bool PeanoNat.
From Cordis Require Import Service Calculus Preservation Progress Ext.Intersect.
Require PendingIntersectAttachment.
Import ListNotations.

Module ConstructiveRemoval.
Module P := PendingIntersectAttachment.PendingIntersect.

Section Native.
  Context {K C E : Type} (key_eq : forall a b : K, {a = b} + {a <> b}).
  Context (sigma : Service) (table : C -> @IComponent K sigma C E).
  Local Abbreviation S := (@P.State K C sigma).
  Local Abbreviation Step := (P.step key_eq sigma table).
  Local Abbreviation Valid := (P.valid key_eq sigma).
  Local Abbreviation Native s := (P.native sigma s).
  Local Abbreviation Edges s := (P.edges sigma s).
  Local Abbreviation Begun s := (P.begun sigma s).
  Local Abbreviation WF0 := (WF key_eq sigma (progE sigma table None)).

  Definition info (g : @Calculus.State K sigma C) n :=
    option_map (fun f => (parent sigma f, life sigma f)) (fibers sigma g n).

  Lemma edge_local_frame (s : S) after row :
    info (Native after) (P.owner_fiber row) = info (Native s) (P.owner_fiber row) ->
    info (Native after) (P.subject_fiber row) = info (Native s) (P.subject_fiber row) ->
    info (Native after) (P.child_fiber row) = info (Native s) (P.child_fiber row) ->
    binds sigma (Native after) (P.subject_key row) = binds sigma (Native s) (P.subject_key row) ->
    P.member (P.child_fiber row) (Begun after) = P.member (P.child_fiber row) (Begun s) ->
    P.edge_valid key_eq sigma after row = P.edge_valid key_eq sigma s row.
  Proof.
    intros Owner Subject Child Binding Phase.
    unfold info in Owner, Subject, Child.
    assert (Installed : forall n, info (Native after) n = info (Native s) n ->
      P.installed_at sigma (Native after) n = P.installed_at sigma (Native s) n).
    { unfold info, P.installed_at. intros n Same.
      destruct (fibers sigma (Native after) n), (fibers sigma (Native s) n);
        cbn in Same; try discriminate; [congruence|reflexivity]. }
    unfold P.edge_valid, P.binding_at. rewrite Binding, Phase.
    rewrite (Installed _ Owner), (Installed _ Subject), (Installed _ Child).
    unfold P.real_child, P.unbegun_child, P.has_capture.
    destruct (fibers sigma (Native after) (P.child_fiber row)) as [new|],
             (fibers sigma (Native s) (P.child_fiber row)) as [old|];
      cbn in Child; try discriminate; [|reflexivity].
    injection Child as Parent Life. now rewrite Parent, Life.
  Qed.

  Lemma inactive_actor_has_no_hold (s : S) n f :
    Valid s = true -> fibers sigma (Native s) n = Some f ->
    is_installed sigma (life sigma f) = false -> P.protects sigma s n = false.
  Proof.
    intros Validity At Inactive.
    destruct (P.protects sigma s n) eqn:Protected; [|reflexivity].
    unfold P.protects in Protected.
    apply existsb_exists in Protected as (row & Present & Endpoint).
    apply orb_true_iff in Endpoint as [Owner|Subject]; apply Nat.eqb_eq in Owner || apply Nat.eqb_eq in Subject.
    all: unfold P.valid in Validity; apply forallb_forall with (x := row) in Validity; [|exact Present].
    all: unfold P.edge_valid in Validity; rewrite !andb_true_iff in Validity;
      destruct Validity as [[[[OwnerInstalled SubjectInstalled] _] _] _].
    - rewrite <- Owner in OwnerInstalled. unfold P.installed_at in OwnerInstalled.
      rewrite At, Inactive in OwnerInstalled. discriminate.
    - rewrite <- Subject in SubjectInstalled. unfold P.installed_at in SubjectInstalled.
      rewrite At, Inactive in SubjectInstalled. discriminate.
  Qed.

  Lemma unbegun_row_is_inactive (s : S) child row :
    Valid s = true -> P.edge_at sigma s child = Some row -> P.member child (Begun s) = false ->
    exists f, fibers sigma (Native s) child = Some f /\ life sigma f = Inactive sigma None.
  Proof.
    intros Validity Row Pending.
    apply P.found_edge in Row as [Present Child].
    unfold P.valid in Validity. apply forallb_forall with (x := row) in Validity; [|exact Present].
    unfold P.edge_valid in Validity. rewrite Child, Pending in Validity.
    apply andb_true_iff in Validity as [_ Inactive].
    unfold P.unbegun_child in Inactive. rewrite Child in Inactive.
    destruct (fibers sigma (Native s) child) as [f|]; [|discriminate].
    destruct (life sigma f) as [[?|]| | |] eqn:Life; try discriminate.
    now exists f.
  Qed.

  Lemma cancel_frames_validity (s : S) child f :
    Valid s = true -> fibers sigma (Native s) child = Some f ->
    let canceled := set_fiber sigma (Native s) child
      (mkFiber sigma (comp sigma f) (parent sigma f) true (life sigma f)) in
    Valid (P.with_ledger sigma s canceled) = true.
  Proof.
    intros Validity At canceled. unfold P.valid.
    apply forallb_forall. intros row InRow. cbn [P.with_ledger P.edges] in InRow.
    assert (Same : forall n, info canceled n = info (Native s) n).
    { intro n. unfold info, canceled, set_fiber, with_fibers, fupd.
      cbn [fibers]. destruct (Nat.eqb_spec n child) as [->|]; [now rewrite At|reflexivity]. }
    rewrite (edge_local_frame s (P.with_ledger sigma s canceled) row);
      try exact (Same _); try reflexivity.
    exact (proj1 (forallb_forall _ _) Validity row InRow).
  Qed.

  Lemma member_removal_preserves_other x child xs :
    x <> child ->
    P.member x (filter (fun n => negb (Nat.eqb child n)) xs) = P.member x xs.
  Proof.
    intro Different. unfold P.member. induction xs as [|n rest IH]; [reflexivity|].
    cbn [filter existsb]. destruct (Nat.eqb child n) eqn:Hit; cbn [negb existsb].
    - apply Nat.eqb_eq in Hit as <-.
      rewrite (proj2 (Nat.eqb_neq _ _) Different). exact IH.
    - now rewrite IH.
  Qed.

  Lemma removal_frames_validity (s : S) n :
    Valid s = true -> P.protects sigma s n = false ->
    let removed := with_fibers sigma (Native s) (fupd sigma (fibers sigma (Native s)) n None) in
    Valid (P.without_child sigma s removed n) = true.
  Proof.
    intros Validity NoHold removed. unfold P.valid. apply forallb_forall.
    intros row Retained. cbn [P.without_child P.edges] in Retained.
    apply filter_In in Retained as [Before Different].
    apply negb_true_iff, Nat.eqb_neq in Different.
    destruct (P.recorded_edge_protects_endpoints sigma s row Before) as [Owner Subject].
    assert (OwnerOther : P.owner_fiber row <> n) by congruence.
    assert (SubjectOther : P.subject_fiber row <> n) by congruence.
    assert (Same : forall x, x <> n -> info removed x = info (Native s) x).
    { intros x Distinct. unfold info, removed, with_fibers, fupd.
      cbn [fibers]. now rewrite (proj2 (Nat.eqb_neq _ _) Distinct). }
    rewrite (edge_local_frame s (P.without_child sigma s removed n) row).
    - exact (proj1 (forallb_forall _ _) Validity row Before).
    - now apply Same.
    - now apply Same.
    - apply Same. congruence.
    - reflexivity.
    - cbn [P.without_child P.begun]. apply member_removal_preserves_other. congruence.
  Qed.

  Theorem unbegun_attachment_can_cancel_and_remove (s : S) child row :
    Valid s = true -> WF0 (Native s) ->
    P.edge_at sigma s child = Some row -> P.member child (Begun s) = false ->
    exists canceled removed,
      Step s (P.Cancel child) = Some canceled /\
      Step canceled (P.Remove child) = Some removed /\
      fibers sigma (Native removed) child = None /\
      binds sigma (Native removed) = binds sigma (Native s) /\
      Edges removed = filter (fun r => negb (Nat.eqb child (P.child_fiber r))) (Edges s).
  Proof.
    intros Validity WellFormed Row Pending.
    destruct (unbegun_row_is_inactive _ _ _ Validity Row Pending) as (f & At & Life).
    set (canceled_fiber := mkFiber sigma (comp sigma f) (parent sigma f) true (life sigma f)).
    set (canceled_core := set_fiber sigma (Native s) child canceled_fiber).
    set (canceled := P.with_ledger sigma s canceled_core).
    assert (Dispose : istep key_eq sigma table (Native s) (ICore (ODispose child)) = Some canceled_core).
    { unfold canceled_core, canceled_fiber. cbn [istep Calculus.step]. now rewrite At. }
    assert (Still : P.edge_at sigma canceled child = Some row) by exact Row.
    assert (CanceledValid : Valid canceled = true)
      by exact (cancel_frames_validity s child f Validity At).
    assert (Cancel : Step s (P.Cancel child) = Some canceled).
    { unfold P.step. cbn [P.project]. rewrite Dispose. cbn [P.and_then P.check_receipt].
      unfold P.has_child_edge. rewrite Row. cbn [P.guard]. fold canceled. cbn [P.and_then]. now rewrite CanceledValid. }
    assert (CanceledWF : WF0 (Native canceled)).
    { exact (ipreservation key_eq sigma table _ _ _ WellFormed Dispose). }
    assert (AtCanceled : fibers sigma (Native canceled) child = Some canceled_fiber).
    { unfold canceled, canceled_core, P.with_ledger, set_fiber, with_fibers, fupd.
      cbn [P.native fibers]. now rewrite Nat.eqb_refl. }
    assert (Idle : is_installed sigma (life sigma canceled_fiber) = false).
    { unfold canceled_fiber. cbn [life]. now rewrite Life. }
    pose proof (inactive_actor_has_no_hold canceled child canceled_fiber CanceledValid AtCanceled Idle) as Unheld.
    pose proof (has_child_inactive key_eq sigma (progE sigma table None) _ _ _
      CanceledWF AtCanceled Idle) as NoChildren.
    set (removed_core := with_fibers sigma (Native canceled)
      (fupd sigma (fibers sigma (Native canceled)) child None)).
    set (removed := P.without_child sigma canceled removed_core child).
    assert (NativeRemove : istep key_eq sigma table (Native canceled) (ICore (LRemove child)) =
      Some removed_core).
    { cbn [istep Calculus.step]. rewrite AtCanceled, NoChildren.
      unfold canceled_fiber. cbn [life disposed]. now rewrite Life. }
    assert (Absent : fibers sigma removed_core child = None).
    { unfold removed_core, with_fibers, fupd. cbn [fibers]. now rewrite Nat.eqb_refl. }
    assert (RemovedValid : Valid removed = true)
      by exact (removal_frames_validity canceled child CanceledValid Unheld).
    assert (Remove : Step canceled (P.Remove child) = Some removed).
    { unfold P.step. cbn [P.project]. rewrite NativeRemove.
      cbn [P.and_then P.check_receipt]. unfold P.has_child_edge. rewrite Still, Unheld.
      unfold P.absent_at. rewrite Absent. cbn [P.guard andb negb]. fold removed. cbn [P.and_then]. now rewrite RemovedValid. }
    exists canceled, removed. repeat split; assumption || reflexivity.
  Qed.
End Native.
End ConstructiveRemoval.

Print Assumptions ConstructiveRemoval.unbegun_attachment_can_cancel_and_remove.
