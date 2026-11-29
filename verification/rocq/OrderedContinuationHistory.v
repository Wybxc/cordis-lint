(** Retain the exact redeemed continuation slot through actual checked
    interleavings. This concerns successful receipts, not source attempts. *)
From Stdlib Require Import List Bool PeanoNat.
Require JointLifecycle JointDirectProjection DirectTableDomain.
Import ListNotations.

Module OrderedHistory.
Module J := JointLifecycle.JointReplay.
Module D := DirectLifecycle.DirectReplay.
Module I := InvocationLifetime.Invocation.
Module B := PublishedObservation.SealedReads.
Module DP := JointDirectProjection.DirectProjection.
Module DK := DirectTableDomain.DirectTableKeys.

Definition seen d request := In request (D.used_requests (D.routing_state d)).

Lemma raw_route_records_request s request caller lane mode result provider after :
  D.next s (D.Route request caller lane mode result provider) = Some after ->
  D.used_requests (D.routing_state after) = request :: D.used_requests (D.routing_state s).
Proof.
  cbn [D.next]. destruct (D.active_batch (D.routing_state s)); [discriminate|].
  cbn [D.ordinary_next]. unfold D.start_route.
  destruct (D.route_binding s caller lane) as [[decision found]|]; [|discriminate].
  cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [_ ->].
  reflexivity.
Qed.

Lemma raw_step_preserves_seen s command after request :
  D.next s command = Some after -> seen s request -> seen after request.
Proof.
  intros Step Before. unfold seen in *.
  destruct command; try solve [erewrite raw_route_records_request by exact Step; right; exact Before].
  all: try solve [
    apply D.atomic_close_checks_exact_tree in Step as [_ ->]; exact Before].
  all: DK.expose_direct_write s Step.
  all: exact Before.
Qed.

Lemma joined_step_preserves_seen s command after request :
  J.next s command = Some after -> seen (J.direct s) request -> seen (J.direct after) request.
Proof.
  intros Run Seen. apply DP.combined_step_keeps_exact_direct_state in Run.
  destruct (DP.direct_label command) as [raw|].
  - exact (raw_step_preserves_seen _ _ _ _ Run Seen).
  - unfold DP.labeled_step in Run. congruence.
Qed.

Definition opens_request command request :=
  exists caller work lane mode result provider,
    J.plain_command command = J.Route request caller work lane mode result provider.

Lemma joined_route_is_fresh s command after request :
  J.next s command = Some after -> opens_request command request -> ~ seen (J.direct s) request.
Proof.
  intros Run (caller & work & lane & mode & result & provider & Shape).
  apply DP.combined_step_keeps_exact_direct_state in Run.
  unfold DP.direct_label in Run. rewrite Shape in Run. cbn [DP.labeled_step] in Run.
  exact (proj2 (D.route_checks_exact_origin _ _ _ _ _ _ _ _ Run)).
Qed.

Lemma joined_route_records_request s command after request :
  J.next s command = Some after -> opens_request command request -> seen (J.direct after) request.
Proof.
  intros Run (caller & work & lane & mode & result & provider & Shape).
  apply DP.combined_step_keeps_exact_direct_state in Run.
  unfold DP.direct_label in Run. rewrite Shape in Run. cbn [DP.labeled_step] in Run.
  unfold seen. rewrite (raw_route_records_request _ _ _ _ _ _ _ _ Run). now left.
Qed.

Definition redeemed book request index call work :=
  exists chain,
    J.ordered_chain_at book request = Some chain /\
    J.route_sealed chain = true /\
    J.receipt_at chain index = Some (J.ordered_receipt call J.EnteredBody (Some work)).

Lemma replace_at_other {A} data (value : A) query changed :
  query <> changed -> nth_error (I.replace_at changed value data) query = nth_error data query.
Proof.
  revert query changed. induction data as [|x rest IH]; intros [|query] [|changed] Different;
    cbn [I.replace_at nth_error]; try reflexivity; try contradiction.
  apply IH. congruence.
Qed.

Lemma update_other book req new_chain request index call work :
  request <> req -> redeemed book request index call work ->
  redeemed (J.update_ordered book req new_chain) request index call work.
Proof.
  intros Other (chain & At & Sealed & Receipt). exists chain. repeat split; try assumption.
  unfold J.update_ordered, J.ordered_chain_at in *. cbn [J.ordered_chains].
  now rewrite B.get_put_other.
Qed.

Lemma update_other_index book request chain index changed value call work :
  J.ordered_chain_at book request = Some chain ->
  index <> changed ->
  redeemed book request index call work ->
  redeemed (J.replace_receipt book request chain changed value) request index call work.
Proof.
  intros At Other (prior & Same & Sealed & Entry). rewrite At in Same. injection Same as <-.
  eexists. split.
  - unfold J.replace_receipt, J.update_ordered, J.ordered_chain_at. cbn [J.ordered_chains].
    apply D.get_put_same.
  - cbn [J.route_sealed]. split; [exact Sealed|].
    unfold J.receipt_at in *. cbn [J.ordered_receipts]. now rewrite replace_at_other.
Qed.

Lemma redeem_reserve_keeps book request call index member work after :
  J.reserve_ordered book request call = Some after ->
  redeemed book request index member work -> redeemed after request index member work.
Proof.
  intros Step Held. destruct Held as (chain & At & Sealed & Entry).
  unfold J.reserve_ordered in Step. rewrite At, Sealed in Step. discriminate.
Qed.

Lemma redeem_seal_keeps book req request index call work :
  redeemed book request index call work ->
  redeemed (J.seal_ordered book req) request index call work.
Proof.
  intro Held. unfold J.seal_ordered.
  destruct (J.ordered_chain_at book req) as [found|] eqn:Found; [|exact Held].
  destruct (Nat.eq_dec request req) as [->|Other]; [|now apply update_other].
  destruct Held as (chain & At & Sealed & Entry).
  rewrite Found in At. injection At as <-.
  replace (J.ordered_chain true (J.ordered_receipts found)) with found
    by (destruct found; cbn [J.route_sealed J.ordered_receipts] in *; now subst).
  exists found. repeat split; try assumption.
  unfold J.update_ordered, J.ordered_chain_at. cbn [J.ordered_chains]. apply D.get_put_same.
Qed.

Lemma redeem_replace_keeps book req chain changed updated request index call work :
  J.ordered_chain_at book req = Some chain ->
  (req = request -> changed = index ->
    J.receipt_at chain changed <> Some (J.ordered_receipt call J.EnteredBody (Some work))) ->
  redeemed book request index call work ->
  redeemed (J.replace_receipt book req chain changed updated) request index call work.
Proof.
  intros At Different Held.
  destruct (Nat.eq_dec request req) as [->|Other]; [|now apply update_other].
  destruct (Nat.eq_dec index changed) as [->|Other].
  - destruct Held as (prior & Prior & _ & Receipt).
    rewrite At in Prior. injection Prior as <-.
    exact (False_rect _ (Different eq_refl eq_refl Receipt)).
  - now apply update_other_index.
Qed.

Lemma forward_redeems_exact_slot state book request index call work after :
  J.forward_ordered state book request index call work = Some after ->
  redeemed after request index call work.
Proof.
  unfold J.forward_ordered.
  destruct (J.order_slot book request index call) as [[chain entry]|] eqn:At; [|discriminate].
  cbn [D.then_check]. destruct (J.body_phase entry), (J.forwarded_work entry); try discriminate.
  intros Accepted. apply D.guarded_accept in Accepted as [_ ->].
  apply J.checked_ordered_slot in At as (_ & Entry & Sealed & _).
  eexists. split.
  - unfold J.replace_receipt, J.update_ordered, J.ordered_chain_at. cbn [J.ordered_chains].
    apply D.get_put_same.
  - cbn [J.route_sealed]. split; [exact Sealed|].
    unfold J.receipt_at in *. cbn [J.ordered_receipts]. eapply I.replace_at_same; exact Entry.
Qed.

Lemma redeemed_forbids_same_slot state book request index call work another ticket :
  redeemed book request index call work ->
  J.forward_ordered state book request index another ticket = None.
Proof.
  intros (chain & At & Sealed & Entry).
  unfold J.forward_ordered, J.order_slot. rewrite At. cbn [D.then_check].
  rewrite Entry. cbn [J.ordered_call]. rewrite Sealed.
  unfold D.guarded. cbn [D.then_check andb J.ordered_call].
  destruct (Nat.eqb call another); reflexivity.
Qed.

Lemma ordered_plan_keeps_redeemed state book command after request index call work :
  J.ordered_plan state book command = Some after ->
  (forall caller binding lane mode result selected,
    command <> J.Route request caller binding lane mode result selected) ->
  redeemed book request index call work -> redeemed after request index call work.
Proof.
  intros Step NoOpen Held. destruct command; cbn [J.ordered_plan] in Step.
  all: try solve [injection Step as <-; exact Held].
  all: try solve [apply D.guarded_accept in Step as [_ ->]; exact Held].
  - destruct command; cbn [J.ordered_plan] in Step.
    all: try solve [injection Step as <-; exact Held].
    all: try solve [apply D.guarded_accept in Step as [_ ->]; exact Held].
    + destruct (Nat.eq_dec request request0) as [->|Other].
      * eapply redeem_reserve_keeps; eassumption.
      * unfold J.reserve_ordered in Step.
        destruct (J.ordered_chain_at book request0) as [prior|] eqn:Prior;
          [|injection Step as <-; exact Held].
        apply D.guarded_accept in Step as [_ ->].
        destruct Held as (old & Lookup & Sealed & Entry).
        exists old. split; [|auto].
        unfold J.ordered_chain_at in *. cbn [J.ordered_chains].
        now rewrite B.get_put_other.
    + injection Step as <-. now apply redeem_seal_keeps.
  - apply D.guarded_accept in Step as [_ ->].
    destruct mode, result; try exact Held.
    apply update_other; [intros ->; eapply NoOpen; reflexivity|exact Held].
  - unfold J.enter_ordered in Step.
    destruct (J.order_slot book request0 index0 call0) as [[chain entry]|] eqn:Slot in Step;
      [|discriminate]. cbn [D.then_check] in Step.
    apply D.guarded_accept in Step as [Guard ->].
    apply J.checked_ordered_slot in Slot as (At & Entry & Sealed & _).
    apply andb_true_iff in Guard as [Guard _]. apply andb_true_iff in Guard as [Pending _].
    eapply redeem_replace_keeps; [exact At| |exact Held].
    intros _ _ Same. rewrite Entry in Same. injection Same as ->. discriminate.
  - unfold J.forward_ordered in Step.
    destruct (J.order_slot book request0 index0 call0) as [[chain entry]|] eqn:Slot in Step;
      [|discriminate]. cbn [D.then_check] in Step.
    destruct (J.body_phase entry) eqn:Phase, (J.forwarded_work entry) eqn:Forward; try discriminate.
    apply D.guarded_accept in Step as [_ ->].
    apply J.checked_ordered_slot in Slot as (At & Entry & _ & _).
    eapply redeem_replace_keeps; [exact At| |exact Held].
    intros _ _ Same. rewrite Entry in Same. injection Same as ->. discriminate.
  - unfold J.discard_ordered in Step.
    destruct (J.order_slot book request0 index0 call0) as [[chain entry]|] eqn:Slot in Step;
      [|discriminate]. cbn [D.then_check] in Step.
    apply D.guarded_accept in Step as [Guard ->].
    apply J.checked_ordered_slot in Slot as (At & Entry & _ & _).
    apply andb_true_iff in Guard as [Pending _].
    eapply redeem_replace_keeps; [exact At| |exact Held].
    intros _ _ Same. rewrite Entry in Same. injection Same as ->. discriminate.
Qed.

Lemma joined_step_keeps_redeemed s command after request index call work :
  J.next s command = Some after ->
  seen (J.direct s) request ->
  redeemed (J.pending_ordered s) request index call work ->
  redeemed (J.pending_ordered after) request index call work.
Proof.
  intros Accepted PreviouslyOpened Held.
  pose proof (proj2 (J.accepted_ordered_projection _ _ _ Accepted)) as Book.
  eapply ordered_plan_keeps_redeemed; [exact Book| |exact Held].
  intros caller binding lane mode result selected Shape.
  eapply joined_route_is_fresh with (command := command); [exact Accepted| |exact PreviouslyOpened].
  repeat eexists; exact Shape.
Qed.

Theorem accepted_history_preserves_exact_redemption s word after request index call work :
  J.AcceptedTrace s word after ->
  seen (J.direct s) request ->
  redeemed (J.pending_ordered s) request index call work ->
  redeemed (J.pending_ordered after) request index call work.
Proof.
  intros Run. induction Run; intros Opened Held; [exact Held|].
  eapply IHRun.
  - eapply joined_step_preserves_seen; eassumption.
  - eapply joined_step_keeps_redeemed; eassumption.
Qed.

Lemma accepted_next_records_redemption s after request index call work :
  J.next s (J.OrderedNext request index call work) = Some after ->
  redeemed (J.pending_ordered after) request index call work.
Proof.
  intros Accepted. apply J.accepted_ordered_projection in Accepted as [_ Book].
  cbn [J.plain_command J.ordered_plan] in Book. eapply forward_redeems_exact_slot. exact Book.
Qed.

(** This observes the already-used reason without admitting a new call or
    modifying the state. The runtime's execution-owner check precedes the
    used branch and is outside this receipt observation. *)
Definition observed_redemption s request index call :=
  match J.order_slot (J.pending_ordered s) request index call with
  | Some (_, receipt) =>
      match J.body_phase receipt with J.EnteredBody => J.forwarded_work receipt | _ => None end
  | None => None
  end.

Lemma observed_redemption_exact s request index call work :
  observed_redemption s request index call = Some work <->
  redeemed (J.pending_ordered s) request index call work.
Proof.
  unfold observed_redemption. split.
  - destruct (J.order_slot (J.pending_ordered s) request index call)
      as [[chain entry]|] eqn:Slot; [|discriminate].
    apply J.checked_ordered_slot in Slot as (At & Resolved & Sealed & Matched).
    destruct entry as [reported phase attempted]; cbn [J.ordered_call J.body_phase J.forwarded_work] in *.
    destruct phase; try discriminate.
    intros ->. subst reported.
    exists chain. auto.
  - intros (chain & At & Seal & Entry). unfold J.order_slot.
    rewrite At. cbn [D.then_check]. rewrite Entry. cbn [D.then_check J.ordered_call].
    rewrite Seal, Nat.eqb_refl. reflexivity.
Qed.

Theorem observed_redemption_refuses_a_second_success s request index call work other new_work :
  observed_redemption s request index call = Some work ->
  J.next s (J.OrderedNext request index other new_work) = None.
Proof.
  intros Observed. apply observed_redemption_exact in Observed.
  destruct (J.next s (J.OrderedNext request index other new_work)) as [accepted|] eqn:Next;
    [|reflexivity].
  apply J.accepted_ordered_projection in Next as [_ Plan].
  cbn [J.plain_command J.ordered_plan] in Plan.
  rewrite (redeemed_forbids_same_slot _ _ _ _ _ _ _ _ Observed) in Plan. discriminate.
Qed.

Lemma accepted_history_keeps_used_request s word after request :
  J.AcceptedTrace s word after -> seen (J.direct s) request -> seen (J.direct after) request.
Proof.
  intros Run. induction Run; [auto|].
  intro Opened. apply IHRun. eapply joined_step_preserves_seen; eassumption.
Qed.

(** A real open, any accepted prefix up to its first forward, and any accepted
    suffix afterward retain the exact recorded work. Even a substituted call
    ID cannot admit work through the redeemed slot. *)
Theorem opened_route_next_is_one_shot_through_accepted_history
    s opening opened pre before after post final request index call work :
  opens_request opening request ->
  J.next s opening = Some opened ->
  J.AcceptedTrace opened pre before ->
  J.next before (J.OrderedNext request index call work) = Some after ->
  J.AcceptedTrace after post final ->
  observed_redemption final request index call = Some work /\
  forall other new_work, J.next final (J.OrderedNext request index other new_work) = None.
Proof.
  intros Opened OpenStep Pre Forward Post.
  assert (Seen : seen (J.direct after) request).
  { eapply joined_step_preserves_seen; [exact Forward|].
    eapply accepted_history_keeps_used_request; [exact Pre|].
    eapply joined_route_records_request; eassumption. }
  assert (Recorded : observed_redemption final request index call = Some work).
  { apply observed_redemption_exact. eapply accepted_history_preserves_exact_redemption;
      [exact Post|exact Seen|].
    eapply accepted_next_records_redemption. exact Forward. }
  split; [exact Recorded|].
  intros other new_work. eapply observed_redemption_refuses_a_second_success. exact Recorded.
Qed.
End OrderedHistory.

Print Assumptions OrderedHistory.observed_redemption_exact.
Print Assumptions OrderedHistory.observed_redemption_refuses_a_second_success.
Print Assumptions OrderedHistory.opened_route_next_is_one_shot_through_accepted_history.
