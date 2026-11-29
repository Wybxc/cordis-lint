(** Executable approval of already-reported retirement work. Outer Ack
    occurs only after the local scope-close receipt is in Joint state. *)
From Stdlib Require Import List Bool PeanoNat.
Require PhysicalRetirementOffers JointDirectProjection FairAcknowledgedRetirement
  FairDrainCompletion.
Import ListNotations.
Import PhysicalRetirementOffers JointDirectProjection.DirectProjection
  FairAcknowledgedRetirement FairDrainCompletion.

Module CheckedOffers.
Local Abbreviation Timeline := (@X.State J.CombinedState).
Local Abbreviation direct s := (J.direct (X.base s)).

Definition ack_ids joint :=
  match D.active_batch (D.routing_state (J.direct joint)) with
  | Some _ => []
  | None =>
      map fst (filter (fun row => J.scope_closed (J.invocation (J.lifecycle joint)) (fst row))
        (D.calls (J.direct joint)))
  end.

Lemma recorded_id_has_lookup {Entry} (rows : D.Map Entry) id entry :
  In (id, entry) rows -> exists value, D.get rows id = Some value.
Proof.
  induction rows as [|[key head] rest IH]; cbn [In]; [contradiction|].
  intros [Same|Tail].
  - inversion Same; subst. eexists. unfold D.get. simpl find. now rewrite Nat.eqb_refl.
  - destruct (Nat.eqb id key) eqn:Key.
    + exists head. unfold D.get. simpl find. now rewrite Key.
    + destruct (IH Tail) as [value At]. exists value. unfold D.get in *.
      simpl find. now rewrite Key.
Qed.

Theorem ack_ids_exact joint id :
  In id (ack_ids joint) <->
    D.active_batch (D.routing_state (J.direct joint)) = None /\
    (exists call, D.get (D.calls (J.direct joint)) id = Some call) /\
    J.scope_closed (J.invocation (J.lifecycle joint)) id = true.
Proof.
  unfold ack_ids. destruct (D.active_batch (D.routing_state (J.direct joint))) eqn:Batch.
  { split; [contradiction|intros [Impossible _]; discriminate]. }
  rewrite in_map_iff. split.
  - intros ([key call] & <- & Member). apply filter_In in Member as [At Closed].
    cbn [fst] in Closed. split; [reflexivity|]. split; [|exact Closed].
    eapply recorded_id_has_lookup; exact At.
  - intros (_ & [call At] & Closed). exists (id, call). split; [reflexivity|].
    apply filter_In. split; [now apply D.get_recorded|exact Closed].
Qed.

Definition chronological_accepts (s : Timeline) command :=
  match X.next Joined.adapter s (X.Lifecycle (J.Lifecycle command)) with
  | Some _ => true
  | None => false
  end.

Definition next_commands {Outcome} (reports : PhysicalOffers.Reports Outcome) (s : Timeline) :=
  match X.frame s with
  | X.Idle =>
      filter (chronological_accepts s)
        (map D.Ack (ack_ids (X.base s)) ++ PhysicalOffers.offers reports (direct s))
  | _ => []
  end.

Theorem next_commands_exact {Outcome} (reports : PhysicalOffers.Reports Outcome) s command :
  In command (next_commands reports s) <->
  X.frame s = X.Idle /\
  ((exists id, command = D.Ack id /\ In id (ack_ids (X.base s))) \/
    exists generation, PhysicalOffers.is_offer reports (direct s) generation command) /\
  exists after, X.next Joined.adapter s (X.Lifecycle (J.Lifecycle command)) = Some after.
Proof.
  unfold next_commands. destruct (X.frame s); try (split; [contradiction|intros [Impossible _]; discriminate]).
  rewrite filter_In, in_app_iff, in_map_iff, PhysicalOffers.offers_exact.
  unfold chronological_accepts.
  destruct (X.next Joined.adapter s (X.Lifecycle (J.Lifecycle command))) as [after|].
  - split.
    + intros [Possible _]. split; [reflexivity|]. split; [|now exists after].
      destruct Possible as [(id & <- & At)|Other]; [left; now exists id|now right].
    + intros (_ & Possible & _). split; [|reflexivity].
      destruct Possible as [(id & -> & At)|Other]; [left; now exists id|now right].
  - split; [intros [_ Impossible]; discriminate|intros (_ & _ & ? & Impossible); discriminate].
Qed.

Theorem idle_closed_outer_call_is_offered {Outcome} (reports : PhysicalOffers.Reports Outcome) s id :
  X.frame s = X.Idle ->
  In id (ack_ids (X.base s)) ->
  In (D.Ack id) (next_commands reports s).
Proof.
  intros Idle Member.
  destruct (proj1 (ack_ids_exact _ _) Member) as (NoBatch & [call At] & Closed).
  destruct (FairAckDrain.idle_closed_call_enables_actual_joined_ack _ _ _ NoBatch At Closed)
    as [joint Step].
  apply next_commands_exact. split; [exact Idle|]. split; [left; now exists id|].
  exists (X.with_base s joint X.Idle).
  assert (Profile : DrainCompletion.in_drain_profile (J.Lifecycle (D.Ack id)))
    by (split; reflexivity).
  exact (DrainCompletion.idle_drain_step_obeys_exact_clean_gate s _ _ Idle Profile Step).
Qed.
End CheckedOffers.

Print Assumptions CheckedOffers.ack_ids_exact.
Print Assumptions CheckedOffers.next_commands_exact.
Print Assumptions CheckedOffers.idle_closed_outer_call_is_offered.
