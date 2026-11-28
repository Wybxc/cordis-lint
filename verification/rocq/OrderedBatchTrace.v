From Stdlib Require Import List.
Require DirectLifecycle JointLifecycle.
Import ListNotations.

Module D := DirectLifecycle.DirectReplay.
Module J := JointLifecycle.JointReplay.

Definition reserved_bodies : list D.Command -> list J.OrderedReceipt :=
  flat_map (fun event => match event with
    | D.CallEvent _ call _ _ _ _ => [J.ordered_receipt call J.ReservedBody None]
    | _ => []
    end).

Theorem accepted_admission_prefix_seals_exact_reserved_body_vector
    request provider queue events before after prior :
  D.AdmissionPrefix request provider queue events ->
  J.ordered_chain_at (J.pending_ordered before) request = Some (J.ordered_chain false prior) ->
  J.AcceptedTrace before
    (map J.Lifecycle events ++ [J.Lifecycle (D.RouteEnd request true)]) after ->
  J.ordered_chain_at (J.pending_ordered after) request =
    Some (J.ordered_chain true (prior ++ reserved_bodies events)).
Proof.
  intros Prefix. revert before after prior.
  induction Prefix as [|entry remaining id reported events _ _ IH]; intros before after prior Chain Run.
  - cbn [map app] in Run.
    inversion Run as [|? ? ? middle ? Accepted End]; subst; inversion End; subst.
    apply J.accepted_ordered_projection in Accepted as [_ Book].
    cbn [J.plain_command J.ordered_plan] in Book. unfold J.seal_ordered in Book. rewrite Chain in Book.
    injection Book as <-. unfold J.update_ordered, J.ordered_chain_at.
    cbn [J.ordered_chains J.ordered_receipts reserved_bodies flat_map].
    now rewrite D.get_put_same, app_nil_r.
  - cbn [map app] in Run.
    inversion Run as [|? ? ? middle ? Accepted Tail]; subst.
    pose proof (J.ordered_admission_reserves_actual_call_at_next_slot _ _ _ _ _ _ _ _ _ Chain Accepted)
      as [Joined _].
    specialize (IH _ _ _ Joined Tail). cbn [J.ordered_receipts] in IH.
    cbn [reserved_bodies flat_map app] in *. rewrite <- app_assoc in IH. exact IH.
Qed.

Print Assumptions accepted_admission_prefix_seals_exact_reserved_body_vector.
