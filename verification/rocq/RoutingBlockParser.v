(** Compute checked cleanup boundaries from runtime commands in their original order. *)
From Stdlib Require Import List Bool PeanoNat.
Require JointDirectProjection RetirementReceiptBridge RoutingBatchClean RoutedCleanupDelivery
  CheckedRetirementProfile RouteBoundaryClean.
Import ListNotations JointDirectProjection.DirectProjection RetirementReceiptBridge.ReceiptBridge
  RouteBoundaryClean.RouteBoundary RoutingBatchClean.BatchClean RoutedCleanupDelivery.RoutedQueue CheckedRetirementProfile.DrainProfile.

Module BlockParser.

Definition routing_command command :=
  match command with
  | Q.Receipt (P.Ordinary (X.Lifecycle (J.Lifecycle event))) => Some event
  | _ => None
  end.

Lemma routing_command_exact command event :
  routing_command command = Some event <-> command = receipt event.
Proof.
  split; [|intros ->; reflexivity].
  destruct command as [publication| |]; cbn [routing_command]; try discriminate.
  destruct publication as [chronology| | | |]; cbn [routing_command]; try discriminate.
  destruct chronology; cbn [routing_command]; try discriminate.
  match goal with
  | combined : J.Command |- _ => destruct combined; cbn [routing_command]
  end; try discriminate.
  now intros [= ->].
Qed.

Definition requested_callb request event :=
  match event with
  | D.CallEvent other _ _ _ _ _ => Nat.eqb other request
  | _ => false
  end.

Lemma requested_callb_exact request event :
  requested_callb request event = true <-> requested_call request event.
Proof.
  split.
  - destruct event; try discriminate. cbn [requested_callb].
    intro Same. apply Nat.eqb_eq in Same. subst. constructor.
  - destruct 1. cbn [requested_callb]. apply Nat.eqb_refl.
Qed.

Fixpoint routing_tailb request word :=
  match word with
  | [] => false
  | command :: rest =>
      match routing_command command with
      | Some (D.RouteEnd other true) => Nat.eqb other request &&
          match rest with [] => true | _ => false end
      | Some event => requested_callb request event && routing_tailb request rest
      | None => false
      end
  end.

Lemma routing_tailb_exact request word :
  routing_tailb request word = true <->
  exists calls, Forall (requested_call request) calls /\
    word = map receipt (calls ++ [D.RouteEnd request true]).
Proof.
  split.
  - induction word as [|command rest IH]; cbn [routing_tailb]; [discriminate|].
    destruct (routing_command command) as [event|] eqn:Routed; [|discriminate].
    apply routing_command_exact in Routed. subst command.
    destruct event; cbn [requested_callb]; try discriminate.
    + rewrite andb_true_iff. intros [Same Tail].
      apply Nat.eqb_eq in Same. subst.
      destruct (IH Tail) as (calls & Requests & ->).
      eexists. split; [constructor; [constructor|exact Requests]|reflexivity].
    + destruct successful; [|discriminate].
      rewrite andb_true_iff. intros [Same End].
      apply Nat.eqb_eq in Same. subst. destruct rest; [|discriminate].
      exists []. split; [constructor|reflexivity].
  - intros (calls & Requests & ->).
    induction Requests as [|event calls Request Requests IH]; cbn [app map routing_tailb routing_command receipt].
    + now rewrite Nat.eqb_refl.
    + destruct Request; cbn [requested_callb]. now rewrite Nat.eqb_refl, IH.
Qed.

Definition routing_blockb word :=
  match word with
  | command :: rest =>
      match routing_command command with
      | Some (D.Select request _ _ _) => routing_tailb request rest
      | _ => false
      end
  | [] => false
  end.

Lemma routing_blockb_exact word :
  routing_blockb word = true <->
  exists req slot decision reported calls,
    Forall (requested_call req) calls /\ word = routing_receipts req slot decision reported calls.
Proof.
  split.
  - destruct word as [|command rest]; cbn [routing_blockb]; [discriminate|].
    destruct (routing_command command) as [event|] eqn:Routed; [|discriminate].
    destruct event; try discriminate.
    apply routing_command_exact in Routed. subst command.
    rewrite routing_tailb_exact. intros (calls & Callers & ->).
    do 5 eexists. split; [exact Callers|reflexivity].
  - intros (req & slot & decision & reported & calls & Callers & ->).
    change (routing_tailb req (map receipt (calls ++ [D.RouteEnd req true])) = true).
    apply routing_tailb_exact. eauto.
Qed.

Definition singleton_blockb before word :=
  match word with
  | [event] =>
      match Q.queued before with [] => true | _ => event_drainb event || route_boundaryb event end
  | _ => false
  end.

Definition check_block before word :=
  if singleton_blockb before word || routing_blockb word
  then Q.run Q.next before word else None.

Theorem check_block_exact before word after :
  check_block before word = Some after <-> checked_block before word after.
Proof.
  split.
  - unfold check_block.
    destruct (singleton_blockb before word || routing_blockb word) eqn:Shape; [|discriminate].
    apply orb_true_iff in Shape as [Singleton|Routing].
    + destruct word as [|event [|other rest]]; cbn [singleton_blockb Q.run] in *; try discriminate.
      destruct (Q.next before event) as [actual|] eqn:Accepted; cbn [D.then_check]; [|discriminate].
      intros [= <-].
      destruct (Q.queued before) eqn:Queue; [now apply empty_single|].
      apply orb_true_iff in Singleton as [Drain|Boundary]; [now apply drain_single|now apply route_boundary_single].
    + apply routing_blockb_exact in Routing as (req & pos & dec & reported & calls & Callers & ->).
      now apply completed_routing.
  - intro Block.
    assert (Found : singleton_blockb before word || routing_blockb word = true).
    { destruct Block as [event after Empty Step|event after Drain Step|event after Boundary Step|req pos dec reported calls after Callers Run].
      - cbn [singleton_blockb]. now rewrite Empty.
      - cbn [singleton_blockb]. now destruct (Q.queued before); rewrite ?Drain.
      - cbn [singleton_blockb]. destruct (Q.queued before); [reflexivity|]. now rewrite Boundary, !orb_true_r.
      - apply orb_true_iff. right. apply routing_blockb_exact. do 5 eexists; split; eauto. }
    unfold check_block. rewrite Found. now apply checked_block_is_actual.
Qed.

End BlockParser.

Print Assumptions BlockParser.routing_blockb_exact.
Print Assumptions BlockParser.check_block_exact.
