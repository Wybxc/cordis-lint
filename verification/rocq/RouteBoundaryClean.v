(** The checked route opening and pre-selection failure edit routing metadata
    at an unlocked boundary. Both preserve the checked retirement queue. *)
From Stdlib Require Import List.
Require RoutingBatchClean RetirementReceiptBridge PublicationProjection
  QueuedCleanPersistence JointDirectProjection.
Import RetirementReceiptBridge ReceiptBridge PublicationProjection
  QueuedCleanPersistence JointDirectProjection.DirectProjection ListNotations.
Import RoutingBatchClean.

Module RouteBoundary.
Local Abbreviation timeline s := (P.timeline (Q.publication s)).
Local Abbreviation direct s := (P.direct (Q.publication s)).

Inductive route_metadata : D.Command -> Prop :=
| opening request caller lane mode result provider :
    route_metadata (D.Route request caller lane mode result provider)
| failed_before_selection request : route_metadata (D.RouteEnd request false).

Lemma accepted_metadata_stays_unlocked d command after :
  route_metadata command -> D.next d command = Some after ->
  D.active_batch (D.routing_state after) = None /\
  forall g, BatchClean.latent_clean d g -> BatchClean.latent_clean after g.
Proof.
  intros Kind Step. destruct Kind.
  - cbn [D.next] in Step. destruct (D.active_batch (D.routing_state d)); [discriminate|].
    cbn [D.ordinary_next] in Step. unfold D.start_route in Step.
    destruct (D.route_binding d caller lane) as [[actual selected]|]; cbn [D.then_check] in Step; [|discriminate].
    apply D.guarded_accept in Step as [_ ->]. split; [reflexivity|].
    intro g. now rewrite BatchClean.latent_clean_ignores_routing.
  - cbn [D.next] in Step. unfold D.finish_route in Step.
    destruct (D.active_batch (D.routing_state d)); [discriminate|].
    apply D.guarded_accept in Step as [_ ->]. split; [reflexivity|].
    intro g. now rewrite BatchClean.latent_clean_ignores_routing.
Qed.

Definition receipt raw := Q.Receipt (P.Ordinary (X.Lifecycle raw)).

Inductive route_boundary : J.Command -> Prop :=
| plain request caller work lane mode result provider :
    route_boundary (J.Route request caller work lane mode result provider)
| projected request caller work lane mode result provider alias member :
    route_boundary (J.ProjectedRoute request caller work lane mode result provider alias member)
| realm realm_id request lane mode result provider authority :
    route_boundary (J.RealmRoute realm_id request lane mode result provider authority)
| failed_end request :
    route_boundary (J.Lifecycle (D.RouteEnd request false)).

Definition route_boundaryb event :=
  match event with
  | Q.Receipt (P.Ordinary (X.Lifecycle raw)) =>
      match raw with
      | J.Route _ _ _ _ _ _ _ | J.ProjectedRoute _ _ _ _ _ _ _ _ _
      | J.RealmRoute _ _ _ _ _ _ _ | J.Lifecycle (D.RouteEnd _ false) => true
      | _ => false
      end
  | _ => false
  end.

Lemma route_boundaryb_exact event : route_boundaryb event = true <->
  exists raw, event = receipt raw /\ route_boundary raw.
Proof.
  split.
  - destruct event as [publication| |]; try discriminate.
    destruct publication as [chronological| | | |]; try discriminate.
    destruct chronological as [raw| | | | | | | |]; try discriminate.
    destruct raw; try solve [discriminate|intros _; eexists; split; [reflexivity|constructor]].
    destruct command; try discriminate. destruct successful; [discriminate|].
    intros _. eexists. split; [reflexivity|constructor].
  - intros (raw & -> & Kind). now destruct Kind.
Qed.

Theorem accepted_route_boundary_keeps_cleanup_offers before event after :
  route_boundaryb event = true -> Q.next before event = Some after ->
  Q.queued after = Q.queued before /\
  forall g, QueuedClean.publication_offer (Q.publication before) g ->
    QueuedClean.publication_offer (Q.publication after) g.
Proof.
  intros Allowed Taken. apply route_boundaryb_exact in Allowed as (raw & -> & Boundary).
  split.
  { apply (QueuedClean.accepted_receipt_has_queue_update before _ after) in Taken.
    destruct Boundary; now inversion Taken. }
  apply (accepted_queue_receipt_projects before _ after) in Taken.
  assert (P.live_scopes (Q.publication after) = true) as Live
    by (eapply P.next_is_validated_candidate in Taken; exact (proj2 Taken)).
  apply ExpandedPublication.ordinary_accepted_projects_exact_chronological_step in Taken.
  assert (D.active_batch (D.routing_state (direct after)) = None /\
    forall g, BatchClean.latent_clean (direct before) g -> BatchClean.latent_clean (direct after) g)
    as (Unlocked & Restore).
  { pose proof (chronological_step_keeps_exact_direct_state _ _ _ Taken) as Direct.
    destruct Boundary;
      (eapply accepted_metadata_stays_unlocked; [|exact Direct]); constructor. }
  intros g Offered.
  destruct (BatchClean.supports_offered_clean before g Offered) as (Idle & Managed & Latent).
  apply BatchClean.restore_publication_offer; [|exact Unlocked|exact Live].
  assert (D.then_check (J.next (X.base (timeline before)) raw)
    (fun joined => Some (X.with_base (timeline before) joined X.Idle)) = Some (timeline after)) as Step.
  { unfold X.next in Taken. rewrite Idle in Taken. destruct Boundary; exact Taken. }
  destruct (J.next (X.base (timeline before)) raw); cbn [D.then_check] in Step; [|discriminate].
  unfold BatchClean.offer_support. split.
  - now injection Step as <-.
  - split; [now injection Step as <-|now apply Restore].
Qed.
End RouteBoundary.

Print Assumptions RouteBoundary.route_boundaryb_exact.
Print Assumptions RouteBoundary.accepted_metadata_stays_unlocked.
Print Assumptions RouteBoundary.accepted_route_boundary_keeps_cleanup_offers.
