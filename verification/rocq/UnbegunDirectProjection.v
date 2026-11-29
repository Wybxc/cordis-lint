(** One checked direct removal expands to native cancellation and removal
    once the exact unbegun attachment has a corresponding native row. *)
From Stdlib Require Import List Bool PeanoNat.
From Cordis Require Import Service Calculus Preservation Ext.Intersect.
Require ReactionLifetimeTrace QualifiedIntersectCapture UnbegunNativeRemove
  PendingIntersectAttachment.
Import ListNotations.

Module DirectUnbegun.
Module R := ReactionReplay.ReactionCheck.
Module T := ReactionLifetimeTrace.AttachmentTrace.
Module Q := QualifiedIntersectCapture.QualifiedIntersect.
Module P := PendingIntersectAttachment.PendingIntersect.
Module N := UnbegunNativeRemove.ConstructiveRemoval.
Module D := DirectLifecycle.DirectReplay.

Section Bridge.
  Context (sigma : Service) {C E : Type}
    (table : C -> @IComponent Q.Key sigma C E).
  Local Abbreviation Overlay := (@P.State Q.Key C sigma).
  Local Abbreviation Native s := (P.native sigma s).
  Local Abbreviation Step := (P.step Q.key_eq sigma table).

  (** A generation map and an instance map are separate coordinates. The
      native PID is obtained from the physical native provision, while the
      subject lane and direct generation determine the key. *)
  Record pending_link (generation_fiber instance_fiber : nat -> option nat)
      (direct : R.State) (overlay : Overlay) instance child := link {
    direct_row : R.Attachment;
    native_row : @P.Edge Q.Key;
    direct_at : R.attached_instance direct instance = Some direct_row;
    instance_at : instance_fiber instance = Some child;
    native_at : P.edge_at sigma overlay child = Some native_row;
    owner_at : generation_fiber (R.owner_generation direct_row) = Some (P.owner_fiber native_row);
    subject_at : generation_fiber (R.subject_generation direct_row) = Some (P.subject_fiber native_row);
    key_at : P.subject_key native_row = (R.attached_service direct_row, R.subject_generation direct_row);
    unbegun : P.member child (P.begun sigma overlay) = false
  }.

  Theorem accepted_direct_remove_expands_unbegun_native_cancel
      generation_fiber instance_fiber direct direct_after overlay instance child :
    R.next direct (T.removal instance) = Some direct_after ->
    pending_link generation_fiber instance_fiber direct overlay instance child ->
    P.valid Q.key_eq sigma overlay = true ->
    WF Q.key_eq sigma (progE sigma table None) (Native overlay) ->
    exists canceled removed binding,
      D.get (D.instances (R.direct direct_after)) instance = None /\
      R.attached_instance direct_after instance = None /\
      Step overlay (P.Cancel child) = Some canceled /\
      Step canceled (P.Remove child) = Some removed /\
      irun Q.key_eq sigma table (Native overlay) [ICore (ODispose child); ICore (LRemove child)] =
        Some (Native removed) /\
      fibers sigma (Native removed) child = None /\
      (exists direct_asset,
        R.attached_instance direct instance = Some direct_asset /\
        binds sigma (Native removed)
          (R.attached_service direct_asset, R.subject_generation direct_asset) = Some binding /\
        generation_fiber (R.subject_generation direct_asset) = Some (owner sigma binding)).
  Proof.
    intros Direct Related Valid WellFormed.
    destruct Related as [raw row At Instance NativeAt Owner Subject Key Unbegun].
    pose proof (T.accepted_attachment_removal_is_physical _ _ _ Direct)
      as (_ & Before & DirectGone & EdgeGone).
    destruct (N.unbegun_attachment_can_cancel_and_remove Q.key_eq sigma table overlay child row
      Valid WellFormed NativeAt Unbegun) as (canceled & removed & Canceled & Removed & Gone & Bindings & _).
    assert (Accepted : P.run Q.key_eq sigma table overlay [P.Cancel child; P.Remove child] = Some removed).
    { cbn [P.run]. rewrite Canceled. cbn [P.and_then]. now rewrite Removed. }
    pose proof (P.run_projects Q.key_eq sigma table _ _ _ Accepted) as Projection.
    destruct (P.valid_binding_exact Q.key_eq sigma overlay row Valid
      (proj1 (P.found_edge sigma overlay child row NativeAt))) as (binding & Bound & ExactOwner & ExactPID).
    exists canceled, removed, binding. repeat split; try assumption.
    exists raw. split; [exact At|]. split.
    - now rewrite Bindings, <- Key.
    - now rewrite ExactOwner.
  Qed.
End Bridge.
End DirectUnbegun.

Print Assumptions DirectUnbegun.accepted_direct_remove_expands_unbegun_native_cancel.
