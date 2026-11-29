(** Audit the runtime's physical-cleanup queue with the publication checker.
    Enqueuing and observing the pump do not execute application transitions. *)
From Stdlib Require Import List Bool PeanoNat.
Require Import JointLifecycle ChronologicalPhysicalClean.
Import ListNotations.

Module RetirementScheduling.
Module P := PublicationReplay.
Module X := P.X.
Module J := P.J.
Module D := P.D.
Local Notation "'let?' x ':=' value 'in' body" :=
  (D.then_check value (fun x => body))
  (at level 10, x name, value at level 100, body at level 200).

Record State := state {
  publication : P.State;
  queued : list nat
}.
Definition initial := state P.initial [].

Inductive Command :=
| Receipt (event : P.Command)
| EnqueueClean (generation : nat)
| PumpEnd.

Definition clean generation := P.Ordinary (PhysicalClean.chronological_clean generation).
Definition clean_enabled s generation := P.present (P.next (publication s) (clean generation)).
Definition unqueued_clean_enabled s generation :=
  negb (D.member generation (queued s)) && clean_enabled s generation.
Definition unqueued_frontier s :=
  filter (unqueued_clean_enabled s) (map fst (D.episodes (P.direct (publication s)))).

Definition at_pump_boundary s :=
  match X.frame (P.timeline (publication s)),
        D.active_batch (D.routing_state (P.direct (publication s))) with
  | X.Idle, None => true
  | _, _ => false
  end.

Definition consume_clean queue generation :=
  match queue with
  | first :: rest => D.guarded (Nat.eqb first generation) rest
  | [] => None
  end.

Definition receipt_queue s event :=
  match event with
  | P.Ordinary (X.Lifecycle J.JointComplete) =>
      D.guarded (negb (D.nonempty (queued s))) []
  | P.Ordinary (X.Lifecycle command) =>
      match P.Chron.physical_label command with
      | Some (D.Clean generation) => consume_clean (queued s) generation
      | _ => Some (queued s)
      end
  | _ => Some (queued s)
  end.

Definition next s command :=
  match command with
  | Receipt event =>
      let? queue := (receipt_queue s event) in
      let? checked := (P.next (publication s) event) in
      Some (state checked queue)
  | EnqueueClean generation =>
      D.guarded (unqueued_clean_enabled s generation)
        (state (publication s) (queued s ++ [generation]))
  | PumpEnd =>
      D.guarded (at_pump_boundary s && negb (D.nonempty (unqueued_frontier s))) s
  end.

Definition replay_one s command :=
  match next s command with Some after => (true, after) | None => (false, s) end.

Definition project event rest :=
  match event with Receipt command => command :: rest | _ => rest end.

Fixpoint run {S E : Type} (step : S -> E -> option S) s commands :=
  match commands with
  | [] => Some s
  | command :: rest => let? after := (step s command) in run step after rest
  end.

Lemma recorded_clean_generation s generation after :
  P.next (publication s) (clean generation) = Some after ->
  In generation (map fst (D.episodes (P.direct (publication s)))).
Proof.
  intros Accepted.
  apply P.next_is_validated_candidate in Accepted as [Candidate _].
  unfold clean in Candidate. cbn [P.candidate] in Candidate.
  destruct (P.ordinary_allowed (publication s) (PhysicalClean.chronological_clean generation));
    [|discriminate].
  destruct (X.next P.Chron.adapter (P.timeline (publication s))
    (PhysicalClean.chronological_clean generation)) as [timeline|] eqn:Step;
    cbn [D.then_check] in Candidate; [|discriminate].
  apply PhysicalClean.chronological_clean_exact in Step as (_ & _ & joint & Physical & _).
  rewrite PhysicalClean.joint_clean_is_exact_direct_step in Physical.
  change (option_map (PhysicalClean.joint_with_direct (P.joint (publication s)))
    (D.next (P.direct (publication s)) (D.Clean generation)) = Some joint)
    in Physical.
  destruct (D.next (P.direct (publication s)) (D.Clean generation)) as [direct|] eqn:Clean;
    [|discriminate].
  apply PhysicalClean.direct_clean_iff_ready in Clean as (_ & episode & Located & _).
  apply D.get_recorded in Located. now apply (in_map fst) in Located.
Qed.

Theorem accepted_enqueue_has_a_fresh_guarded_offer s generation after :
  next s (EnqueueClean generation) = Some after ->
  ~ In generation (queued s) /\
  (exists target, P.next (publication s) (clean generation) = Some target) /\
  after = state (publication s) (queued s ++ [generation]).
Proof.
  cbn [next]. intros Accepted.
  apply D.guarded_accept in Accepted as [Guard ->].
  unfold unqueued_clean_enabled, clean_enabled in Guard.
  apply andb_true_iff in Guard as [Fresh Enabled].
  apply negb_true_iff in Fresh.
  split.
  - intros InQueue. apply D.member_spec in InQueue. congruence.
  - destruct (P.next (publication s) (clean generation)) as [target|]; [eauto|discriminate].
Qed.

Theorem accepted_pump_end_has_no_unqueued_offer s after :
  next s PumpEnd = Some after ->
  after = s /\ X.frame (P.timeline (publication s)) = X.Idle /\
  D.active_batch (D.routing_state (P.direct (publication s))) = None /\
  forall generation target, P.next (publication s) (clean generation) = Some target ->
    In generation (queued s).
Proof.
  cbn [next]. intros Accepted. apply D.guarded_accept in Accepted as [Guard ->].
  apply andb_true_iff in Guard as [Boundary Empty]. unfold at_pump_boundary in Boundary.
  destruct (X.frame (P.timeline (publication s))) eqn:Frame; try discriminate.
  destruct (D.active_batch (D.routing_state (P.direct (publication s)))) eqn:Batch;
    [discriminate|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  apply negb_true_iff in Empty.
  intros generation target Ready.
  destruct (D.member generation (queued s)) eqn:Member.
  - now apply D.member_spec.
  - exfalso.
    assert (Present : In generation (unqueued_frontier s)).
    { unfold unqueued_frontier. apply filter_In.
      split; [eapply recorded_clean_generation; exact Ready|].
      unfold unqueued_clean_enabled, clean_enabled. now rewrite Member, Ready. }
    destruct (unqueued_frontier s); cbn [D.nonempty In] in *; contradiction || discriminate.
Qed.

Theorem locked_routing_batch_refuses_pump_end s batch :
  D.active_batch (D.routing_state (P.direct (publication s))) = Some batch ->
  next s PumpEnd = None.
Proof.
  intro Batch. cbn [next]. unfold at_pump_boundary. rewrite Batch.
  now destruct (X.frame (P.timeline (publication s))).
Qed.

Lemma consumed_clean_is_at_head queue generation rest :
  consume_clean queue generation = Some rest -> queue = generation :: rest.
Proof.
  destruct queue as [|first tail]; [discriminate|].
  unfold consume_clean, D.guarded.
  destruct (Nat.eqb first generation) eqn:Same; [|discriminate].
  intros [= ->]. now apply Nat.eqb_eq in Same as ->.
Qed.

Theorem accepted_clean_starts_the_oldest_queued_job s generation after :
  next s (Receipt (clean generation)) = Some after ->
  queued s = generation :: queued after /\
  P.next (publication s) (clean generation) = Some (publication after).
Proof.
  intro Accepted.
  change (D.then_check (consume_clean (queued s) generation)
    (fun queue => D.then_check (P.next (publication s) (clean generation))
      (fun checked => Some (state checked queue))) = Some after) in Accepted.
  destruct (consume_clean (queued s) generation) as [queue|] eqn:Queue;
    cbn [D.then_check] in Accepted; [|discriminate].
  destruct (P.next (publication s) (clean generation)) as [checked|] eqn:Step;
    cbn [D.then_check] in Accepted; [|discriminate].
  injection Accepted as <-. split; [now apply consumed_clean_is_at_head|reflexivity].
Qed.

Theorem accepted_schedule_projects_exact_publication_trace s commands after :
  run next s commands = Some after ->
  run P.next (publication s) (fold_right project [] commands) = Some (publication after).
Proof.
  revert s. induction commands as [|command rest IH]; intros s Accepted.
  - now inversion Accepted.
  - destruct command as [event|generation|]; cbn [run next] in Accepted.
    + destruct (receipt_queue s event) as [queue|]; [|discriminate].
      cbn [D.then_check] in Accepted.
      destruct (P.next (publication s) event) as [checked|] eqn:Step; [|discriminate].
      cbn [D.then_check] in Accepted. cbn [fold_right project run].
      rewrite Step. now apply (IH (state checked queue)).
    + destruct (unqueued_clean_enabled s generation); cbn [D.guarded D.then_check] in Accepted;
        [|discriminate]. cbn [fold_right project].
      now apply (IH (state (publication s) (queued s ++ [generation]))).
    + destruct (at_pump_boundary s && negb (D.nonempty (unqueued_frontier s)));
        cbn [D.guarded D.then_check] in Accepted; [|discriminate].
      cbn [fold_right project]. now apply (IH s).
Qed.

Theorem accepted_schedule_completion_checks_empty_queue s after :
  next s (Receipt (P.Ordinary (X.Lifecycle J.JointComplete))) = Some after ->
  queued s = [] /\ queued after = [] /\
  P.next (publication s) (P.Ordinary (X.Lifecycle J.JointComplete)) = Some (publication after).
Proof.
  cbn [next receipt_queue].
  destruct (queued s) as [|first rest]; cbn [D.nonempty D.guarded D.then_check]; [|discriminate].
  destruct (P.next (publication s) _) as [checked|] eqn:Step; [|discriminate].
  intros [= <-]. auto.
Qed.
End RetirementScheduling.

Print Assumptions RetirementScheduling.accepted_enqueue_has_a_fresh_guarded_offer.
Print Assumptions RetirementScheduling.accepted_pump_end_has_no_unqueued_offer.
Print Assumptions RetirementScheduling.locked_routing_batch_refuses_pump_end.
Print Assumptions RetirementScheduling.accepted_clean_starts_the_oldest_queued_job.
Print Assumptions RetirementScheduling.accepted_schedule_projects_exact_publication_trace.
Print Assumptions RetirementScheduling.accepted_schedule_completion_checks_empty_queue.
