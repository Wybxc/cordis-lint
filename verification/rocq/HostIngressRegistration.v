(** Join an independently authenticated registration observation to the actual
    physical callback selected by a captured host ingress. Here authenticity
    means that the host has already associated its source mark with the
    accepted Own command. This file uses only the existing Joint words. *)
From Stdlib Require Import List.
Require HostIngress JointDirectProjection StagedRegistrationRollback OrderedWitnessAuthority
  SourceScopeRefinement.
Import ListNotations.

Module IngressRegistration.
Module H := HostIngress.ExactIngress.
Module J := H.J.
Module D := H.D.
Module P := JointDirectProjection.DirectProjection.
Module R := StagedRegistrationRollback.StagedRollback.
Module W := OrderedWitnessAuthority.OrderedWitness.
Module S := SourceScopeRefinement.SourceFork.

Definition source_origin (mark : H.Identity) :=
  S.origin (H.owner mark) (H.provider mark) (H.token mark).

Local Lemma route_end_keeps_calls before after request :
  J.next before (J.Lifecycle (D.RouteEnd request true)) = Some after ->
  D.calls (J.direct after) = D.calls (J.direct before).
Proof.
  intros End. apply P.combined_step_keeps_exact_direct_state in End.
  cbn [P.direct_label J.plain_command P.labeled_step D.next] in End.
  destruct (D.active_batch (D.routing_state (J.direct before)));
    cbn [D.ordinary_next] in End; unfold D.finish_route in End;
    apply D.guarded_accept in End as [_ ->]; reflexivity.
Qed.

(** The frame premise excludes an intervening cleanup claim of this exact
    minted entry. Other owners and other work may change between Own and
    selection. RouteEnd preserves the admitted call and its captured view. *)
Theorem captured_dispatch_uses_original_owned_registration
    history before staged prefix ready after location fence request call pins rank :
  let mark := H.captured fence in
  let owner := H.owner mark in
  let provider := H.provider mark in
  let token := H.token mark in
  let item := D.owned D.Registry (Some (H.lane location, provider))
    (Some (H.key location)) (Some rank) in
  J.AcceptedTrace J.initial history before ->
  J.next before (J.Lifecycle (D.Own owner token item)) = Some staged ->
  J.AcceptedTrace staged prefix ready ->
  ~ In (D.Claim owner token) (R.direct_word prefix) ->
  H.dispatch ready location (Some fence) request call pins = Some after ->
  ~ In token (D.used_tokens (J.direct before)) /\
  exists selected admitted episode pending,
    J.AcceptedTrace ready
      [H.route location request provider;
       J.Lifecycle (D.Select request (H.key location) D.RouteValue [token])] selected /\
    J.next selected (J.Lifecycle (D.CallEvent request call owner provider token pins)) =
      Some admitted /\
    J.next admitted (J.Lifecycle (D.RouteEnd request true)) = Some after /\
    D.episode_at (J.direct selected) owner = Some episode /\
    D.get (D.journal episode) token = Some item /\
    D.kind item = D.Registry /\ D.binding item = Some (H.lane location, provider) /\
    W.pending (J.direct after) call = Some pending /\
    D.handler_owner pending = owner /\ D.registry_generation pending = provider /\
    D.registration_token pending = token /\
    S.selected_origin after call (source_origin mark) = true.
Proof.
  cbn zeta. intros History Own Prefix NoClaim Dispatch.
  set (item := D.owned D.Registry (Some (H.lane location, H.provider (H.captured fence)))
    (Some (H.key location)) (Some rank)) in *.
  apply H.fenced_dispatch_is_conservative in Dispatch as (_ & _ & Capture & Ordinary).
  apply H.dispatch_erases_to_existing_word in Ordinary as (winner & Winner & _ & Word).
  rewrite Capture in Winner. injection Winner as <-.
  unfold H.dispatch_word in Word.
  inversion Word as [|b label rest routed final Routed Rest]; subst.
  inversion Rest as [|b label rest selected final Selected Calls]; subst.
  inversion Calls as [|b label rest admitted final CallStep Closing]; subst.
  inversion Closing as [|b label rest closed final Ended Empty]; subst.
  inversion Empty; subst.

  assert (DirectOwn : D.next (J.direct before)
    (D.Own (H.owner (H.captured fence)) (H.token (H.captured fence)) item) =
      Some (J.direct staged)).
  { exact (P.combined_step_keeps_exact_direct_state _ _ _ Own). }
  destruct (D.own_records_exact_binding_and_fresh_token _ _ _ _ _ DirectOwn)
    as (original & Original & Fresh & _).
  split; [exact Fresh|].
  destruct (R.accepted_joint_prefix_has_journal_invariants _ _ History)
    as (Invariant & Covered & _).
  destruct (R.accepted_own_writes_only_its_exact_physical_key
    _ _ _ _ _ Invariant Covered DirectOwn) as (_ & Minted).
  assert (Reachable : J.AcceptedTrace J.initial
      (history ++ [J.Lifecycle (D.Own (H.owner (H.captured fence))
        (H.token (H.captured fence)) item)]) staged).
  { eapply W.accepted_trace_append; [exact History|now apply W.accepted_singleton]. }

  assert (Selection : J.AcceptedTrace ready
      [H.route location request (H.provider (H.captured fence));
       J.Lifecycle (D.Select request (H.key location) D.RouteValue [H.token (H.captured fence)])] selected).
  { repeat econstructor; eassumption. }
  assert (SameRow : R.journal_at (J.direct selected)
      (H.owner (H.captured fence)) (H.token (H.captured fence)) = Some item).
  { eapply R.accepted_joint_trace_frames_unclaimed_foreign_entry; [exact Reachable| |exact Minted|].
    - eapply W.accepted_trace_append; eassumption.
    - unfold R.direct_word. rewrite flat_map_app, in_app_iff.
      intros [InPrefix|InSelection]; [exact (NoClaim InPrefix)|].
      unfold H.route in InSelection. destruct (H.realm location); cbn in InSelection;
        destruct InSelection as [Wrong|[Wrong|[]]]; discriminate. }

  pose proof (P.combined_step_keeps_exact_direct_state _ _ _ Selected) as DirectSelection.
  apply D.selected_admission_batch_is_exact in DirectSelection
    as (req & chosen & Pending & Choice & Tokens & Locked).
  destruct (W.accepted_admission_has_owned_registration
    _ _ _ _ _ _ _ _ _ Locked CallStep)
    as (entry & entries & episode & row & lane & pending & _ & _ & _ & _ & _ &
      Episode & Row & Registry & Binding & _ & Held & Owner & Provider & Token).
  unfold R.journal_at in SameRow. rewrite Episode in SameRow. cbn [D.then_check] in SameRow.
  rewrite Row in SameRow. injection SameRow as ->.

  assert (PendingAfter : W.pending (J.direct after) call = Some pending).
  { unfold W.pending. now rewrite (route_end_keeps_calls _ _ _ Ended). }
  assert (Origin : S.selected_origin after call (source_origin (H.captured fence)) = true).
  { apply S.selected_origin_spec. now exists pending. }
  exists selected, admitted, episode, pending. repeat split; assumption || reflexivity.
Qed.

End IngressRegistration.

Print Assumptions IngressRegistration.captured_dispatch_uses_original_owned_registration.
