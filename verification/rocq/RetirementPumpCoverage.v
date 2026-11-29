(** PumpEnd certifies admission coverage at a checked boundary. Delivery
    of even an enabled queue head remains outside this audit. *)
From Stdlib Require Import List Bool PeanoNat.
Require RetirementReceiptBridge RetirementScheduling CheckedRetirementOffers
  PhysicalRetirementOffers ChronologicalPhysicalClean PublicationProjection
  JointDirectProjection.
Import ListNotations.
Import RetirementReceiptBridge CheckedRetirementOffers
  PhysicalRetirementOffers ChronologicalPhysicalClean PublicationProjection
  JointDirectProjection.DirectProjection.

Module PumpCoverage.
Module Q := ReceiptBridge.Q.
Module P := ReceiptBridge.P.
Local Abbreviation Timeline := (@X.State J.CombinedState).

Lemma run_app {A E : Type} (step : A -> E -> option A) initial word middle tail after :
  Q.run step initial word = Some middle ->
  Q.run step middle tail = Some after ->
  Q.run step initial (word ++ tail) = Some after.
Proof.
  revert initial. induction word as [|event rest IH]; intros initial Prefix Suffix;
    cbn [Q.run app] in *.
  - now injection Prefix as ->.
  - destruct (step initial event) as [next|]; cbn [D.then_check] in *; [|discriminate].
    exact (IH next Prefix Suffix).
Qed.

Theorem accepted_pump_can_repeat_without_delivery s :
  Q.next s Q.PumpEnd = Some s ->
  forall count, Q.run Q.next s (repeat Q.PumpEnd count) = Some s.
Proof.
  intro Pump. induction count as [|count IH]; [reflexivity|].
  cbn [repeat Q.run]. now rewrite Pump.
Qed.

Definition lifecycle command := Q.Receipt (P.Ordinary (X.Lifecycle (J.Lifecycle command))).
Definition cut event := Q.Receipt (P.Ordinary event).

Definition queued_prefix :=
  [Q.Receipt (P.Ordinary (X.Lifecycle (J.Declare 1 (D.declaration 0 [] [] []) [])));
   lifecycle (D.Root 2 1 0); lifecycle (D.Begin 2 10 []);
   lifecycle (D.Publish 10);
   cut (X.VisibilityBegin (X.Published 10)); cut X.VisibilityEnd;
   lifecycle (D.Request 2 D.Dispose); lifecycle (D.Close 10 [10]);
   cut (X.VisibilityBegin (X.Closed [10])); cut X.VisibilityEnd;
   Q.EnqueueClean 10].

Lemma actual_queued_prefix_has_both_poll_and_start :
  match Q.run Q.next Q.initial queued_prefix with
  | None => False
  | Some state =>
      Q.queued state = [10] /\
      Q.next state Q.PumpEnd = Some state /\
      exists after, Q.next state (Q.Receipt (Q.clean 10)) = Some after
  end.
Proof. vm_compute. repeat split; eauto. Qed.

Theorem actual_queued_head_can_stall_through_any_number_of_pump_ends :
  exists state,
    Q.run Q.next Q.initial queued_prefix = Some state /\
    Q.queued state = [10] /\
    (exists after, Q.next state (Q.Receipt (Q.clean 10)) = Some after) /\
    (forall count,
      Q.run Q.next Q.initial (queued_prefix ++ repeat Q.PumpEnd count) = Some state).
Proof.
  pose proof actual_queued_prefix_has_both_poll_and_start as Computed.
  destruct (Q.run Q.next Q.initial queued_prefix) as [state|] eqn:Prefix; [|contradiction].
  destruct Computed as (Head & Pump & Start).
  exists state. split; [reflexivity|]. split; [exact Head|]. split; [exact Start|].
  intro count. eapply run_app; [exact Prefix|now apply accepted_pump_can_repeat_without_delivery].
Qed.

Lemma accepted_publication_run_preserves_valid_scope_rows before word after :
  P.live_scopes before = true ->
  Q.run P.next before word = Some after ->
  P.live_scopes after = true.
Proof.
  revert before. induction word as [|event rest IH]; intros before Holds Accepted;
    cbn [Q.run] in Accepted.
  - now injection Accepted as <-.
  - destruct (P.next before event) as [middle|] eqn:Step;
      cbn [D.then_check] in Accepted; [|discriminate].
    apply P.next_is_validated_candidate in Step as [_ Live].
    exact (IH middle Live Accepted).
Qed.

Theorem reachable_queue_has_valid_publication_scope_rows word s :
  Q.run Q.next Q.initial word = Some s ->
  P.live_scopes (Q.publication s) = true.
Proof.
  intro Accepted. apply Q.accepted_schedule_projects_exact_publication_trace in Accepted.
  eapply (accepted_publication_run_preserves_valid_scope_rows (Q.publication Q.initial));
    [reflexivity|exact Accepted].
Qed.

Lemma chronological_clean_frames_publication_lease_fields (s : Timeline) g after :
  X.next Joined.adapter s (PhysicalClean.chronological_clean g) = Some after ->
  X.managed after = X.managed s /\
  D.calls (J.direct (X.base after)) = D.calls (J.direct (X.base s)) /\
  J.invocation (J.lifecycle (X.base after)) = J.invocation (J.lifecycle (X.base s)) /\
  J.linkage (J.lifecycle (X.base after)) = J.linkage (J.lifecycle (X.base s)).
Proof.
  intro Accepted.
  apply PhysicalClean.chronological_clean_exact in Accepted as (_ & _ & joint & Joint & ->).
  rewrite PhysicalClean.joint_clean_is_exact_direct_step in Joint.
  destruct (D.next (J.direct (X.base s)) (D.Clean g)) as [direct|] eqn:Direct; [|discriminate].
  injection Joint as <-.
  apply PhysicalClean.direct_clean_iff_ready in Direct as (_ & episode & _ & _ & ->).
  repeat split.
Qed.

Lemma chronological_clean_frames_live_publication_lease (s : Timeline) g after :
  X.next Joined.adapter s (PhysicalClean.chronological_clean g) = Some after ->
  forall scope lease, P.live_lease after scope lease = P.live_lease s scope lease.
Proof.
  intros Accepted scope lease.
  destruct (chronological_clean_frames_publication_lease_fields _ _ _ Accepted)
    as (Managed & Calls & Invocation & Links).
  unfold P.live_lease, P.draft_hold, P.managed_draft, P.scope_hold, P.exact_link.
  cbn zeta. now rewrite Managed, Calls, Invocation, Links.
Qed.

Theorem checked_clean_lifts_to_publication_without_an_extra_guard prior g after :
  P.live_scopes prior = true ->
  X.next Joined.adapter (P.timeline prior) (PhysicalClean.chronological_clean g) = Some after ->
  P.next prior (Q.clean g) = Some (P.state after (P.schemas prior) (P.scopes prior) None).
Proof.
  intros Before Accepted.
  unfold Q.clean, P.next. cbn [P.candidate].
  change (D.then_check
      (D.then_check (X.next Joined.adapter (P.timeline prior) (PhysicalClean.chronological_clean g))
        (fun timeline => Some (P.state timeline (P.schemas prior) (P.scopes prior) None)))
      (fun state => D.guarded (P.live_scopes state) state) =
    Some (P.state after (P.schemas prior) (P.scopes prior) None)).
  rewrite Accepted. cbn [D.then_check].
  assert (P.live_scopes (P.state after (P.schemas prior) (P.scopes prior) None) = true) as Valid.
  { unfold P.live_scopes in *. rewrite forallb_forall in *.
    intros [scope lease] Member. cbn [P.timeline P.scopes] in Member |- *.
    rewrite (chronological_clean_frames_live_publication_lease _ _ _ Accepted).
    exact (Before (scope, lease) Member). }
  now unfold D.guarded; rewrite Valid.
Qed.

Theorem reachable_checked_clean_is_exactly_a_publication_offer {Outcome}
    (reports : PhysicalOffers.Reports Outcome) word s g :
  Q.run Q.next Q.initial word = Some s ->
  In (D.Clean g) (CheckedOffers.next_commands reports (P.timeline (Q.publication s))) <->
  exists target, P.next (Q.publication s) (Q.clean g) = Some target.
Proof.
  intro Reach. split.
  - intro Offered. apply CheckedOffers.next_commands_exact in Offered as (_ & _ & after & Exact).
    eexists. eapply checked_clean_lifts_to_publication_without_an_extra_guard;
      [now apply (reachable_queue_has_valid_publication_scope_rows word)|exact Exact].
  - intros [target Accepted].
    apply ExpandedPublication.ordinary_accepted_projects_exact_chronological_step in Accepted.
    eapply ReceiptBridge.checked_chronological_clean_produces_local_offer; exact Accepted.
Qed.

Theorem reachable_pump_end_covers_every_checked_clean {Outcome}
    (reports : PhysicalOffers.Reports Outcome) word s s' g :
  Q.run Q.next Q.initial word = Some s ->
  Q.next s Q.PumpEnd = Some s' ->
  In (D.Clean g) (CheckedOffers.next_commands reports (P.timeline (Q.publication s))) ->
  In g (Q.queued s).
Proof.
  intros Reach Pump Offer.
  apply Q.accepted_pump_end_has_no_unqueued_offer in Pump as (_ & _ & _ & Covered).
  apply (reachable_checked_clean_is_exactly_a_publication_offer reports word s g Reach) in Offer
    as [target Exact].
  now apply (Covered g target).
Qed.
Theorem reachable_pump_end_is_exact_checked_coverage {Outcome}
    (reports : PhysicalOffers.Reports Outcome) word s :
  Q.run Q.next Q.initial word = Some s ->
  Q.next s Q.PumpEnd = Some s <->
    X.frame (P.timeline (Q.publication s)) = X.Idle /\
    D.active_batch (D.routing_state (P.direct (Q.publication s))) = None /\
    (forall g,
      In (D.Clean g) (CheckedOffers.next_commands reports (P.timeline (Q.publication s))) ->
      In g (Q.queued s)).
Proof.
  intro Reach. split.
  - intro Pump.
    pose proof (Q.accepted_pump_end_has_no_unqueued_offer _ _ Pump) as (_ & Idle & Unlocked & _).
    split; [exact Idle|]. split; [exact Unlocked|].
    intros g Offer. eapply reachable_pump_end_covers_every_checked_clean; eassumption.
  - intros (Idle & Unlocked & Coverage).
    assert (Q.unqueued_frontier s = []) as Empty.
    { destruct (Q.unqueued_frontier s) as [|g rest] eqn:List; [reflexivity|].
      assert (In g (Q.unqueued_frontier s)) as Present by (rewrite List; now left).
      unfold Q.unqueued_frontier in Present. apply filter_In in Present as [_ Enabled].
      unfold Q.unqueued_clean_enabled, Q.clean_enabled in Enabled.
      apply andb_true_iff in Enabled as [Unqueued Allowed]. apply negb_true_iff in Unqueued.
      destruct (P.next (Q.publication s) (Q.clean g)) as [target|] eqn:Step; [|discriminate].
      assert (In (D.Clean g) (CheckedOffers.next_commands reports (P.timeline (Q.publication s)))) as Offer.
      { apply (reachable_checked_clean_is_exactly_a_publication_offer reports word s g Reach).
        now exists target. }
      pose proof (Coverage g Offer) as Queued. apply D.member_spec in Queued. congruence. }
    cbn [Q.next]. unfold Q.at_pump_boundary. rewrite Idle, Unlocked, Empty. reflexivity.
Qed.

Theorem reachable_clean_start_is_exact_queue_head_and_offer {Outcome}
    (reports : PhysicalOffers.Reports Outcome) word s g :
  Q.run Q.next Q.initial word = Some s ->
  (exists target, Q.next s (Q.Receipt (Q.clean g)) = Some target) <->
    (exists rest, Q.queued s = g :: rest) /\
    In (D.Clean g) (CheckedOffers.next_commands reports (P.timeline (Q.publication s))).
Proof.
  intro Reach. split.
  - intros [after Accepted]. apply Q.accepted_clean_starts_the_oldest_queued_job in Accepted
      as [Head Step].
    split; [now exists (Q.queued after)|].
    apply (reachable_checked_clean_is_exactly_a_publication_offer reports word s g Reach).
    now exists (Q.publication after).
  - intros [[rest Head] Offer].
    apply (reachable_checked_clean_is_exactly_a_publication_offer reports word s g Reach)
      in Offer as [target Step].
    exists (Q.state target rest).
    change (D.then_check (Q.consume_clean (Q.queued s) g)
      (fun queue => D.then_check (P.next (Q.publication s) (Q.clean g))
        (fun checked => Some (Q.state checked queue))) = Some (Q.state target rest)).
    rewrite Head. cbn [Q.consume_clean]. rewrite Nat.eqb_refl. cbn [D.guarded D.then_check].
    now rewrite Step.
Qed.

End PumpCoverage.

Print Assumptions PumpCoverage.actual_queued_prefix_has_both_poll_and_start.
Print Assumptions PumpCoverage.actual_queued_head_can_stall_through_any_number_of_pump_ends.
Print Assumptions PumpCoverage.reachable_queue_has_valid_publication_scope_rows.
Print Assumptions PumpCoverage.checked_clean_lifts_to_publication_without_an_extra_guard.
Print Assumptions PumpCoverage.reachable_checked_clean_is_exactly_a_publication_offer.
Print Assumptions PumpCoverage.reachable_pump_end_covers_every_checked_clean.
Print Assumptions PumpCoverage.reachable_pump_end_is_exact_checked_coverage.
Print Assumptions PumpCoverage.reachable_clean_start_is_exact_queue_head_and_offer.
