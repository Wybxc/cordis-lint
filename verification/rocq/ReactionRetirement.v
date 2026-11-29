(** Schedule physical cleanup only after the reaction-aware publication
    transition offers it. FIFO order and live drain barriers are observable. *)
From Stdlib Require Import List Bool PeanoNat.
Require ReactionPublication ReactionStartupReplay RetirementScheduling RetirementBarrier ChronologicalPhysicalClean.
Import ListNotations.

Module ReactionRetirement.
Module P := ReactionPublication.ReactionPublication.
Module Q := RetirementScheduling.RetirementScheduling.
Module B := RetirementBarrier.RetirementBarrier.
Module A := P.A.
Module X := P.X.
Module J := P.J.
Module D := P.D.

Local Notation "'let?' x ':=' a 'in' b" :=
  (D.then_check a (fun x => b)) (at level 10, x name, a at level 100, b at level 200).

Record State := state {
  publication : P.State;
  queued : list nat
}.

Definition initial := state P.initial [].
Definition reaction_state s := X.base (P.timeline (publication s)).
Definition direct s := P.direct (publication s).

Inductive Command :=
| Receipt (event : P.Command)
| EnqueueClean (generation : nat)
| PumpEnd
| DrainBarrier.

Definition episode_quiet physical e :=
  let d := A.direct physical in
  D.active e && A.current physical e &&
    D.fault_free d e && negb (D.startup_pending e).

Definition quiet_instance physical '(id, instance) :=
  let d := A.direct physical in
  D.is_wanted instance &&
  match D.definition_of d instance with
  | None => false
  | Some _ =>
      match D.current_generation instance with
      | Some g =>
          match D.episode_at d g with
          | Some e => Nat.eqb (D.owner_instance e) id && episode_quiet physical e
          | None => false
          end
      | None =>
          match A.compute_view d instance (A.recorded_subject physical id) with
          | Some expected => negb (D.new_attempt instance expected)
          | None => true
          end
      end
  end.

Definition quiet_link physical '(g, e) :=
  match D.instance_of (A.direct physical) e with
  | Some instance =>
      match D.current_generation instance with
      | Some current => Nat.eqb g current && episode_quiet physical e
      | None => false
      end
  | None => false
  end.

Definition base_quiet physical :=
  forallb (quiet_instance physical) (D.instances (A.direct physical)) &&
  forallb (quiet_link physical) (D.episodes (A.direct physical)).

Definition clean generation :=
  P.Ordinary (X.Lifecycle (A.Ordinary (J.Lifecycle (D.Clean generation)))).

Definition clean_enabled s g := P.P.present (P.next (publication s) (clean g)).
Definition unqueued_clean_enabled s g := negb (D.member g (queued s)) && clean_enabled s g.

Definition remove_attachment instance :=
  P.Ordinary (X.Lifecycle (A.Ordinary (J.Lifecycle (D.Remove instance)))).
Definition attachment_removal_enabled s instance :=
  P.P.present (P.next (publication s) (remove_attachment instance)).
Definition pending_attachment_removal s :=
  existsb (attachment_removal_enabled s) (map fst (A.attachments (reaction_state s))).

Definition pump_boundary s :=
  match X.frame (P.timeline (publication s)), D.active_batch (D.routing_state (direct s)) with
  | X.Idle, None => true
  | _, _ => false
  end.

Definition drain_ready s :=
  pump_boundary s && negb (D.nonempty (queued s)) && base_quiet (reaction_state s) &&
  forallb (fun '(_, watch) => B.live_watch_drained watch) (X.managed (P.timeline (publication s))).

Definition receipt_queue s event :=
  match event with
  | P.Ordinary (X.Lifecycle (A.Ordinary J.JointComplete)) =>
      D.guarded (negb (D.nonempty (queued s))) []
  | P.Ordinary (X.Lifecycle (A.Ordinary command)) =>
      match P.P.Chron.physical_label command with
      | Some (D.Clean g) => Q.consume_clean (queued s) g
      | _ => Some (queued s)
      end
  | _ => Some (queued s)
  end.

Definition next s command :=
  match command with
  | Receipt event =>
      let? queue := (receipt_queue s event) in
      let? after := (P.next (publication s) event) in
      Some (state after queue)
  | EnqueueClean g =>
      D.guarded (unqueued_clean_enabled s g)
        (state (publication s) (queued s ++ [g]))
  | PumpEnd =>
      D.guarded (pump_boundary s &&
        negb (existsb (unqueued_clean_enabled s) (map fst (D.episodes (direct s)))) &&
        negb (pending_attachment_removal s)) s
  | DrainBarrier => D.guarded (drain_ready s) s
  end.

Definition replay_one s command :=
  match next s command with Some after => (true, after) | None => (false, s) end.

Theorem accepted_enqueue_records_actual_cleanup_offer s g after :
  next s (EnqueueClean g) = Some after ->
  ~ In g (queued s) /\ after = state (publication s) (queued s ++ [g]) /\
  exists target, P.next (publication s) (clean g) = Some target.
Proof.
  cbn [next]. intros Accepted. apply D.guarded_accept in Accepted as [Guard ->].
  unfold unqueued_clean_enabled, clean_enabled in Guard.
  apply andb_true_iff in Guard as [Fresh Ready]. apply negb_true_iff in Fresh.
  split.
  - intro InQueue. now apply D.member_spec in InQueue; rewrite Fresh in InQueue.
  - split; [reflexivity|]. destruct (P.next _ _); eauto; discriminate.
Qed.

Theorem accepted_cleanup_requires_exact_FIFO_head s g after :
  next s (Receipt (clean g)) = Some after ->
  queued s = g :: queued after /\ P.next (publication s) (clean g) = Some (publication after).
Proof.
  change (D.then_check (Q.consume_clean (queued s) g)
    (fun rest => D.then_check (P.next (publication s) (clean g))
      (fun after => Some (state after rest))) = Some after ->
    queued s = g :: queued after /\ P.next (publication s) (clean g) = Some (publication after)).
  destruct (Q.consume_clean (queued s) g) as [rest|] eqn:Queue; cbn [D.then_check]; [|discriminate].
  destruct (P.next (publication s) (clean g)) as [target|] eqn:Step;
    cbn [D.then_check]; [|discriminate].
  intros [= <-]. split; [now apply Q.consumed_clean_is_at_head|reflexivity].
Qed.

Lemma accepted_cleanup_offer_is_located s g after :
  P.next (publication s) (clean g) = Some after ->
  In g (map fst (D.episodes (direct s))).
Proof.
  intro Accepted. apply P.accepted_candidate_checks_actual_scopes in Accepted as [Candidate _].
  cbn [clean P.candidate] in Candidate.
  remember (P.timeline (publication s)) as t.
  remember (A.Ordinary (J.Lifecycle (D.Clean g))) as raw.
  destruct (P.ordinary_allowed (publication s) (X.Lifecycle raw));
    [|discriminate].
  destruct (P.R.next t (X.Lifecycle raw)) as [target|] eqn:Chronological;
    cbn [D.then_check] in Candidate; [|discriminate].
  subst raw. unfold P.R.next, X.next in Chronological.
  destruct (X.frame t) as [|root rest seen|cut|[|event rest] [[watch draft]|]];
    cbn [P.R.adapter X.physical_label P.R.label P.P.Chron.physical_label J.plain_command]
      in Chronological; try discriminate.
  destruct (X.physical_guard P.R.adapter t
    (A.Ordinary (J.Lifecycle (D.Clean g))) (Some (D.Clean g))); [|discriminate].
  cbn [P.R.adapter X.physical_step P.R.guarded_step] in Chronological.
  destruct (ReactionStartupReplay.ReactionStartup.next (X.base t)
    (A.Ordinary (J.Lifecycle (D.Clean g)))) as [physical|] eqn:Actual;
    cbn [D.then_check] in Chronological; [|discriminate].
  cbn [ReactionStartupReplay.ReactionStartup.next ReactionStartupReplay.ReactionStartup.startup_actor
    A.next A.ordinary] in Actual.
  destruct (A.has_attachment (X.base t) g); [discriminate|].
  change (option_map (A.with_joined (X.base t))
    (J.next (A.joined (X.base t)) (ChronologicalPhysicalClean.PhysicalClean.joint_clean g)) =
      Some physical) in Actual.
  rewrite ChronologicalPhysicalClean.PhysicalClean.joint_clean_is_exact_direct_step in Actual.
  destruct (D.next (J.direct (A.joined (X.base t))) (D.Clean g)) as [step|] eqn:Ready;
    [|discriminate].
  apply ChronologicalPhysicalClean.PhysicalClean.direct_clean_iff_ready in Ready
    as (_ & episode & Located & _).
  apply D.get_recorded in Located. subst t. now apply (in_map fst) in Located.
Qed.

Theorem accepted_pump_covers_cleanup_offers s after :
  next s PumpEnd = Some after ->
  after = s /\ pump_boundary s = true /\
  forall g target, P.next (publication s) (clean g) = Some target -> In g (queued s).
Proof.
  cbn [next]. intros Accepted. apply D.guarded_accept in Accepted as [Guard ->].
  apply andb_true_iff in Guard as [Guard _].
  apply andb_true_iff in Guard as [Boundary Complete]. apply negb_true_iff in Complete.
  split; [reflexivity|]. split; [exact Boundary|].
  intros g target Enabled.
  pose proof (accepted_cleanup_offer_is_located _ _ _ Enabled) as Located.
  destruct (D.member g (queued s)) eqn:Membership.
  - now apply D.member_spec.
  - assert (existsb (unqueued_clean_enabled s) (map fst (D.episodes (direct s))) = true) as Missing.
    { apply existsb_exists. exists g. split; [exact Located|].
      unfold unqueued_clean_enabled, clean_enabled. now rewrite Membership, Enabled. }
    congruence.
Qed.

(** The check asks the same reaction publication reducer whether Remove is
    admissible. A pre-Begin cancellation and a previously begun attachment
    whose episode has drained both need physical removal before PumpEnd. *)
Theorem accepted_pump_has_no_removable_attachment s after instance row :
  next s PumpEnd = Some after ->
  A.attached_instance (reaction_state s) instance = Some row ->
  P.next (publication s) (remove_attachment instance) = None.
Proof.
  cbn [next]. intros Accepted Attached.
  apply D.guarded_accept in Accepted as [Guard _].
  apply andb_true_iff in Guard as [_ NoRemove]. apply negb_true_iff in NoRemove.
  unfold A.attached_instance in Attached. apply D.get_recorded in Attached.
  pose proof (in_map fst _ _ Attached) as Member. cbn [fst] in Member.
  unfold pending_attachment_removal in NoRemove.
  destruct (P.next (publication s) (remove_attachment instance)) as [target|] eqn:Enabled;
    [|reflexivity].
  assert (Found : existsb (attachment_removal_enabled s)
      (map fst (A.attachments (reaction_state s))) = true).
  { apply existsb_exists. exists instance. split; [exact Member|].
    unfold attachment_removal_enabled. now rewrite Enabled. }
  congruence.
Qed.

Theorem accepted_drain_barrier_is_quiet_and_does_not_step s after :
  next s DrainBarrier = Some after ->
  after = s /\ pump_boundary s = true /\ queued s = [] /\
  base_quiet (reaction_state s) = true /\
  forall id watch, In (id, watch) (X.managed (P.timeline (publication s))) ->
    B.live_watch_drained watch = true.
Proof.
  cbn [next]. intros Accepted. apply D.guarded_accept in Accepted as [Ready ->].
  unfold drain_ready in Ready. rewrite !andb_true_iff, negb_true_iff, forallb_forall in Ready.
  destruct Ready as [[[Boundary Empty] Direct] Watches].
  assert (queued s = []) by (destruct (queued s); [reflexivity|discriminate]).
  repeat split; try assumption.
  intros id watch. exact (Watches (id, watch)).
Qed.
End ReactionRetirement.

Print Assumptions ReactionRetirement.accepted_enqueue_records_actual_cleanup_offer.
Print Assumptions ReactionRetirement.accepted_cleanup_requires_exact_FIFO_head.
Print Assumptions ReactionRetirement.accepted_pump_covers_cleanup_offers.
Print Assumptions ReactionRetirement.accepted_pump_has_no_removable_attachment.
Print Assumptions ReactionRetirement.accepted_drain_barrier_is_quiet_and_does_not_step.
