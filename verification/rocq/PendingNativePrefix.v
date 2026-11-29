(** Exact native pending-row reachability across accepted Intersect words. *)
From Stdlib Require Import List Bool PeanoNat.
From Cordis Require Import Service Calculus Preservation Ext.Intersect.
Require PendingIntersectAttachment UnbegunNativeRemove.
Import ListNotations.

Module PendingPrefix.
Module P := PendingIntersectAttachment.PendingIntersect.
Module N := UnbegunNativeRemove.ConstructiveRemoval.

Section Trace.
  Context {K C E : Type} (eq_key : forall a b : K, {a = b} + {a <> b}).
  Context (sigma : Service) (table : C -> @IComponent K sigma C E).
  Local Abbreviation S := (@P.State K C sigma).
  Local Abbreviation Command := (@P.Command K C E).
  Local Abbreviation Step := (P.step eq_key sigma table).
  Local Abbreviation Run := (P.run eq_key sigma table).
  Local Abbreviation Valid := (P.valid eq_key sigma).
  Local Abbreviation WF0 := (WF eq_key sigma (progE sigma table None)).
  Local Abbreviation native s := (P.native sigma s).
  Local Abbreviation clock s := (Calculus.next sigma (native s)).
  Local Abbreviation edge_at := (P.edge_at sigma).
  Local Abbreviation begun s n := (P.member n (P.begun sigma s)).

  Definition keeps_unbegun child (command : Command) : Prop :=
    command <> P.Begin child /\ command <> P.Remove child.

  Lemma find_without_other child removed rows :
    child <> removed ->
    find (fun row : @P.Edge K => Nat.eqb child (P.child_fiber row))
      (filter (fun row => negb (Nat.eqb removed (P.child_fiber row))) rows) =
    find (fun row => Nat.eqb child (P.child_fiber row)) rows.
  Proof.
    intro Other. induction rows as [|row rest IH]; [reflexivity|].
    cbn [find filter]. destruct (Nat.eqb removed (P.child_fiber row)) eqn:Removed;
      cbn [negb find].
    - apply Nat.eqb_eq in Removed as <-.
      now rewrite (proj2 (Nat.eqb_neq _ _) Other).
    - now rewrite IH.
  Qed.

  Lemma accepted_step_frames_pending_row (s : S) command after child row :
    Step s command = Some after -> edge_at s child = Some row ->
    begun s child = false -> keeps_unbegun child command ->
    edge_at after child = Some row /\ begun after child = false.
  Proof.
    intros Accepted Found Pending [NoBegin NoRemove].
    pose proof (P.step_checks_receipt eq_key sigma table _ _ _ Accepted) as Shape.
    destruct command as [label|owner index event key subject pid|other|other|removed];
      cbn [P.check_receipt] in Shape.
    - apply P.accepted_guard in Shape as [_ ->]. now split.
    - destruct (fibers sigma (native after) (clock s)); cbn [P.and_then] in Shape;
        [|discriminate].
      apply P.accepted_guard in Shape as [Checks ->].
      rewrite !andb_true_iff in Checks. destruct Checks as [[[[_ Fresh] _] _] _].
      apply negb_true_iff in Fresh.
      assert (Other : child <> clock s).
      { intros ->. unfold P.has_child_edge in Fresh. rewrite Found in Fresh. discriminate. }
      split; [|exact Pending].
      unfold P.edge_at. cbn [P.edges P.child_fiber find].
      now rewrite (proj2 (Nat.eqb_neq _ _) Other).
    - destruct (edge_at s other); cbn [P.and_then] in Shape; [|discriminate].
      apply P.accepted_guard in Shape as [_ ->]. split; [exact Found|].
      cbn [P.note_begin P.begun].
      destruct (begun s other); [exact Pending|].
      assert (Other : child <> other) by congruence.
      unfold P.member. cbn [existsb].
      rewrite (proj2 (Nat.eqb_neq _ _) Other). exact Pending.
    - apply P.accepted_guard in Shape as [_ ->]. now split.
    - apply P.accepted_guard in Shape as [_ ->].
      assert (Other : child <> removed) by congruence.
      split.
      + unfold P.edge_at, P.without_child. cbn [P.edges].
        now rewrite find_without_other by exact Other.
      + cbn [P.without_child P.begun].
        now rewrite N.member_removal_preserves_other by exact Other.
  Qed.

  Theorem accepted_word_frames_pending_row (s : S) word after child row :
    Run s word = Some after -> edge_at s child = Some row ->
    begun s child = false -> Forall (keeps_unbegun child) word ->
    edge_at after child = Some row /\ begun after child = false.
  Proof.
    revert s. induction word as [|head rest IH]; intros s Accepted Found Pending Safe;
      cbn [P.run] in Accepted.
    - now injection Accepted as <-.
    - destruct (Step s head) as [mid|] eqn:Move; cbn [P.and_then] in Accepted; [|discriminate].
      inversion Safe as [|? ? Head Tail]; subst.
      destruct (accepted_step_frames_pending_row _ _ _ _ _ Move Found Pending Head) as [At Still].
      exact (IH mid Accepted At Still Tail).
  Qed.

  Lemma run_append (s : S) first second :
    Run s (first ++ second) = P.and_then (Run s first) (fun mid => Run mid second).
  Proof.
    revert s. induction first as [|head rest IH]; intro s; [reflexivity|].
    cbn [app P.run]. destruct (Step s head); cbn [P.and_then]; [apply IH|reflexivity].
  Qed.

  Lemma native_reachable_wf (s : S) prefix :
    Run (P.initial sigma) prefix = Some s -> WF0 (native s).
  Proof.
    intros Accepted. apply (iwf_reachable eq_key sigma table).
    exists (map P.project prefix).
    exact (P.run_projects eq_key sigma table _ _ _ Accepted).
  Qed.

  Lemma accepted_attach_has_new_exact_lookup s owner index event key subject pid attached :
    Step s (P.Attach owner index event key subject pid) = Some attached ->
    let child := clock s in
    edge_at attached child = Some (P.edge owner key subject pid child) /\
    begun attached child = false.
  Proof.
    intros Accepted child.
    destruct (P.accepted_attach_records_exact_edge eq_key sigma table _ _ _ _ _ _ _ _ Accepted)
      as (Rows & _ & Unbegun & _).
    change (begun attached child = false) in Unbegun.
    split; [|exact Unbegun]. unfold P.edge_at. rewrite Rows.
    cbn [find P.child_fiber]. unfold child. now rewrite Nat.eqb_refl.
  Qed.

  Theorem native_attach_prefix_constructs_unbegun_frontier
      prefix before owner index event key subject pid attached word boundary :
    Run (P.initial sigma) prefix = Some before ->
    Step before (P.Attach owner index event key subject pid) = Some attached ->
    Run attached word = Some boundary ->
    Forall (keeps_unbegun (clock before)) word ->
    let child := clock before in
    let row := P.edge owner key subject pid child in
    edge_at boundary child = Some row /\ begun boundary child = false /\
    Valid boundary = true /\ WF0 (native boundary).
  Proof.
    intros Prefix Attach Word Safe child row.
    destruct (accepted_attach_has_new_exact_lookup _ _ _ _ _ _ _ _ Attach) as [Found Pending].
    destruct (accepted_word_frames_pending_row _ _ _ _ _ Word Found Pending Safe) as [At Still].
    split; [exact At|]. split; [exact Still|].
    split.
    - apply (P.accepted_run_valid eq_key sigma table attached word boundary); [|exact Word].
      exact (proj2 (P.step_projects_and_validates eq_key sigma table _ _ _ Attach)).
    - apply (native_reachable_wf boundary (prefix ++ P.Attach owner index event key subject pid :: word)).
      rewrite run_append, Prefix. cbn [P.and_then P.run]. now rewrite Attach.
  Qed.
End Trace.
End PendingPrefix.

Print Assumptions PendingPrefix.accepted_word_frames_pending_row.
Print Assumptions PendingPrefix.native_attach_prefix_constructs_unbegun_frontier.
