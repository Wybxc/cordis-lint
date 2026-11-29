(** Routing can mask an offered Clean for the length of one synchronous
    admission batch. The exact admitted pins cannot introduce a holder of
    an already draining generation, and the accepted End restores the offer. *)
From Stdlib Require Import List Bool PeanoNat.
Require JointDirectProjection ChronologicalPhysicalClean ForeignRetirementFrame
  RetirementReceiptBridge RetirementPumpCoverage PublicationProjection QueuedCleanPersistence.
Import ListNotations JointDirectProjection.DirectProjection.
Import ChronologicalPhysicalClean ForeignRetirementFrame RetirementReceiptBridge
  RetirementPumpCoverage PublicationProjection QueuedCleanPersistence.

Module BatchClean.
Import ReceiptBridge.

Local Abbreviation timeline s := (P.timeline (Q.publication s)).
Local Abbreviation direct s := (P.direct (Q.publication s)).
Definition receipt event := Q.Receipt (P.Ordinary (X.Lifecycle (J.Lifecycle event))).

Definition latent_clean d g :=
  exists episode, D.episode_at d g = Some episode /\ D.clean_ready d g episode = true.

Lemma latent_clean_ignores_routing d g routing :
  latent_clean (D.with_routing d routing) g <-> latent_clean d g.
Proof. reflexivity. Qed.

Lemma latent_clean_excludes_new_active_pins d g pins :
  latent_clean d g -> forallb (D.active_id d) pins = true -> D.member g pins = false.
Proof.
  intros (episode & At & Clean) Active. apply D.member_false_spec. intro Pin.
  rewrite forallb_forall in Active. specialize (Active g Pin).
  unfold D.active_id in Active. rewrite At in Active.
  unfold D.clean_ready in Clean. rewrite !andb_true_iff in Clean.
  destruct Clean as (((((Draining & _) & _) & _) & _) & _).
  unfold D.draining, D.active in *. now destruct (D.phase episode).
Qed.

Lemma admitted_call_preserves_latent_clean d g id owner provider token reported after :
  D.admit_call d id owner provider token reported = Some after ->
  latent_clean d g -> latent_clean after g.
Proof.
  unfold D.admit_call.
  destruct (D.episode_at d owner) as [actor|]; cbn [D.then_check]; [|discriminate].
  intro Accepted. apply D.guarded_accept in Accepted as [Guard ->].
  rewrite !andb_true_iff in Guard. destruct Guard as [[[_ _] Active] _].
  pose proof (latent_clean_excludes_new_active_pins d g (D.call_pins d owner provider actor)) as Excluded.
  intros (episode & At & Ready).
  specialize (Excluded (ex_intro _ episode (conj At Ready)) Active).
  assert (D.invocation_held d g = false) as Before.
  { unfold D.clean_ready in Ready. rewrite !andb_true_iff, !negb_true_iff in Ready. tauto. }
  assert (D.invocation_held (D.add_call d id
    (D.call owner provider token (D.merged_view owner actor) (D.call_pins d owner provider actor))) g = false)
    as After.
  { change (existsb (ForeignRetirement.invocation_mark g)
      ((id, D.call owner provider token (D.merged_view owner actor) (D.call_pins d owner provider actor))
        :: D.drop (D.calls d) id) = false).
    cbn [existsb]. unfold ForeignRetirement.invocation_mark at 1. cbn [snd D.pins].
    rewrite Excluded. cbn [orb].
    apply ForeignRetirement.no_mark_exact. apply ForeignRetirement.drop_no_mark.
    now apply ForeignRetirement.no_mark_exact. }
  exists episode. split; [exact At|].
  unfold D.clean_ready in Ready |- *. rewrite After. now rewrite Before in Ready.
Qed.

Inductive routing_atom : D.Command -> Prop :=
| selected request slot decision reported : routing_atom (D.Select request slot decision reported)
| routed request id owner provider token pins : routing_atom (D.CallEvent request id owner provider token pins)
| ended request : routing_atom (D.RouteEnd request true).

Lemma routing_atom_preserves_latent_clean d event after g :
  routing_atom event -> D.next d event = Some after -> latent_clean d g -> latent_clean after g.
Proof.
  intros Shape Step. destruct Shape.
  - cbn [D.next] in Step. destruct (D.active_batch (D.routing_state d)); [discriminate|].
    cbn [D.ordinary_next] in Step. unfold D.select_registrations in Step.
    destruct (D.get (D.pending_routes (D.routing_state d)) request) as [pending|];
      cbn [D.then_check] in Step; [|discriminate].
    destruct (D.choose_routed_registrations d pending slot).
    apply D.guarded_accept in Step as [_ ->]. now rewrite latent_clean_ignores_routing.
  - cbn [D.next] in Step. unfold D.admit_routed_call in Step.
    destruct (D.active_batch (D.routing_state d)) as [batch|]; cbn [D.then_check] in Step; [|discriminate].
    destruct (D.remaining_admissions batch) as [|next rest]; [discriminate|].
    destruct (Nat.eqb request (D.batch_request batch) &&
      Nat.eqb owner (D.registered_owner (D.admitted_registration next)) &&
      Nat.eqb provider (D.batch_generation batch) &&
      Nat.eqb token (D.registered_token (D.admitted_registration next)) &&
      D.equal_set pins (D.admitted_pins next)); [|discriminate].
    destruct (D.admit_call d id owner provider token pins) as [admitted|] eqn:Called;
      cbn [D.then_check] in Step; [|discriminate].
    injection Step as <-. rewrite latent_clean_ignores_routing.
    eapply admitted_call_preserves_latent_clean. exact Called.
  - cbn [D.next] in Step. unfold D.finish_route in Step.
    destruct (D.active_batch (D.routing_state d)); [|discriminate].
    apply D.guarded_accept in Step as [_ ->]. now rewrite latent_clean_ignores_routing.
Qed.

Lemma successful_route_end_unlocks d request after :
  D.next d (D.RouteEnd request true) = Some after -> D.active_batch (D.routing_state after) = None.
Proof.
  cbn [D.next]. unfold D.finish_route. destruct (D.active_batch (D.routing_state d)); [|discriminate].
  intro Step. apply D.guarded_accept in Step as [_ ->]. reflexivity.
Qed.

Definition offer_support s g := X.frame (timeline s) = X.Idle /\
  X.active_watch_drained (timeline s) g = true /\ latent_clean (direct s) g.

Lemma accepted_routing_receipt_frames_clean s event after :
  routing_atom event -> Q.next s (receipt event) = Some after ->
  Q.queued after = Q.queued s /\ D.next (direct s) event = Some (direct after) /\
  P.live_scopes (Q.publication after) = true /\
  forall g, offer_support s g -> offer_support after g.
Proof.
  intros Shape Checked.
  assert (Queue : Q.queued after = Q.queued s).
  { apply (QueuedClean.accepted_receipt_has_queue_update s _ after) in Checked.
    destruct Shape; now inversion Checked. }
  apply (ReceiptBridge.accepted_queue_receipt_projects s _ after) in Checked.
  assert (Live : P.live_scopes (Q.publication after) = true)
    by (eapply P.next_is_validated_candidate in Checked; exact (proj2 Checked)).
  apply ExpandedPublication.ordinary_accepted_projects_exact_chronological_step in Checked.
  assert (Physical : D.next (direct s) event = Some (direct after)).
  { pose proof (chronological_step_keeps_exact_direct_state _ _ _ Checked) as Step. exact Step. }
  split; [exact Queue|]. split; [exact Physical|]. split; [exact Live|].
  intros g (_ & Managed & Latent).
  assert (Idle : X.frame (timeline after) = X.Idle /\
    X.active_watch_drained (timeline after) g = X.active_watch_drained (timeline s) g).
  { unfold X.next in Checked. destruct (X.frame (timeline s)) as [|root rest seen|[one|many]|[|one many] [[watch draft]|]];
      destruct Shape; try discriminate.
    all: match type of Checked with context [J.Lifecycle ?command] =>
      let op := constr:(J.next (X.base (timeline s)) (J.Lifecycle command)) in
      change (D.then_check op (fun joint => Some (X.with_base (timeline s) joint X.Idle)) =
        Some (timeline after)) in Checked;
      destruct op; cbn [D.then_check] in Checked; [|discriminate]
    end.
    all: injection Checked as <-; split; reflexivity. }
  destruct Idle as [Unchanged Frame]. unfold offer_support. split; [exact Unchanged|].
  split; [now rewrite Frame|]. eapply routing_atom_preserves_latent_clean; eassumption.
Qed.

Lemma accepted_routing_word_frames_clean s word after :
  Forall routing_atom word -> Q.run Q.next s (map receipt word) = Some after ->
  Q.queued after = Q.queued s /\ D.run_checked (direct s) word = Some (direct after) /\
  (word <> [] -> P.live_scopes (Q.publication after) = true) /\
  forall g, offer_support s g -> offer_support after g.
Proof.
  intro Shape. revert s. induction Shape as [|event rest Atom Tail IH]; intros s Taken;
    cbn [map Q.run] in Taken.
  - injection Taken as <-. split; [reflexivity|]. split; [reflexivity|].
    split; [congruence|intros g Ready; exact Ready].
  - destruct (Q.next s (receipt event)) as [middle|] eqn:Step;
      cbn [D.then_check] in Taken; [|discriminate].
    destruct (accepted_routing_receipt_frames_clean _ _ _ Atom Step)
      as (Queue & Physical & Live & Frame).
    destruct (IH middle Taken) as (Same & Continued & Valid & Preserved).
    split; [congruence|]. split; [cbn [D.run_checked]; now rewrite Physical|].
    split.
    + intros _. destruct rest as [|c tail]; [cbn [map Q.run] in Taken; now injection Taken as <-|].
      apply Valid. discriminate.
    + intros g Ready. apply Preserved, Frame, Ready.
Qed.

Inductive requested_call request : D.Command -> Prop :=
| make_call id owner provider token pins : requested_call request (D.CallEvent request id owner provider token pins).

Lemma accepted_calls_through_end_exact request provider remaining d calls after :
  Forall (requested_call request) calls ->
  D.active_batch (D.routing_state d) = Some (D.batch request provider remaining) ->
  D.run_checked d (calls ++ [D.RouteEnd request true]) = Some after ->
  length calls = length remaining /\ D.active_batch (D.routing_state after) = None.
Proof.
  intro Shape. revert d remaining. induction Shape as [|event rest Call Tail IH]; intros d remaining Batch Run.
  - cbn [app D.run_checked] in Run.
    destruct (D.next d (D.RouteEnd request true)) as [finish|] eqn:End;
      cbn [D.then_check] in Run; [|discriminate].
    injection Run as <-. split.
    + apply D.successful_route_end_requires_exhaustion in End as (selected & Locked & _ & Exhausted).
      rewrite Batch in Locked. injection Locked as <-. now cbn [D.remaining_admissions] in Exhausted; rewrite Exhausted.
    + exact (successful_route_end_unlocks d request finish End).
  - destruct Call as [id owner chosen token pins]. cbn [app D.run_checked] in Run.
    destruct (D.next d (D.CallEvent request id owner chosen token pins)) as [middle|] eqn:Step;
      cbn [D.then_check] in Run; [|discriminate].
    apply (D.routed_admission_consumes_exact_head _ _ _ _ _ _ _ _ _ Batch) in Step
      as (entry & waiting & actor & Shape & _ & _ & Provider & _ & _ & Next & _).
    cbn [D.remaining_admissions D.batch_generation] in Shape, Provider. subst remaining chosen.
    destruct (IH middle waiting Next Run) as [Count Unlocked]. split; [now cbn [length]; rewrite Count|exact Unlocked].
Qed.

Lemma supports_offered_clean s g : QueuedClean.publication_offer (Q.publication s) g -> offer_support s g.
Proof.
  intros [target Offered].
  apply ExpandedPublication.ordinary_accepted_projects_exact_chronological_step in Offered.
  pose proof (QueuedClean.chronological_offer_projects_direct (timeline s) g
    (ex_intro _ (P.timeline target) Offered)) as (Idle & Managed & [next Step]).
  apply PhysicalClean.direct_clean_iff_ready in Step as (_ & episode & At & Ready & _).
  exact (conj Idle (conj Managed (ex_intro _ episode (conj At Ready)))).
Qed.

Lemma restore_publication_offer s g :
  offer_support s g -> D.active_batch (D.routing_state (direct s)) = None ->
  P.live_scopes (Q.publication s) = true -> QueuedClean.publication_offer (Q.publication s) g.
Proof.
  intros (Idle & Managed & [episode [At Ready]]) Unlocked Live.
  assert (QueuedClean.chron_offer (timeline s) g) as Offer.
  { apply QueuedClean.chronological_clean_can_be_rebuilt; try assumption.
    exists (D.set_episode (direct s) g (D.set_phase episode D.Cleaning false)).
    apply PhysicalClean.direct_clean_iff_ready. split; [exact Unlocked|].
    exists episode. now repeat split. }
  destruct Offer as [target Accepted].
  eexists. eapply PumpCoverage.checked_clean_lifts_to_publication_without_an_extra_guard; eassumption.
Qed.

Definition batch_word request slot decision reported calls :=
  D.Select request slot decision reported :: calls ++ [D.RouteEnd request true].

Theorem accepted_synchronous_routing_batch_restores_queued_offers
    s request slot decision reported calls after :
  Forall (requested_call request) calls ->
  Q.run Q.next s (map receipt (batch_word request slot decision reported calls)) = Some after ->
  Q.queued after = Q.queued s /\
  length (map receipt (batch_word request slot decision reported calls)) = 2 + length reported /\
  forall g, QueuedClean.publication_offer (Q.publication s) g ->
    QueuedClean.publication_offer (Q.publication after) g.
Proof.
  intros Calls Accepted.
  assert (Forall routing_atom (batch_word request slot decision reported calls)) as Atoms.
  { constructor; [constructor|]. apply Forall_app. split.
    - eapply Forall_impl; [|exact Calls]. intros event IsCall. destruct IsCall. constructor.
    - repeat constructor. }
  destruct (accepted_routing_word_frames_clean _ _ _ Atoms Accepted)
    as (Queue & Direct & Live & Support).
  unfold batch_word in Direct. cbn [D.run_checked] in Direct.
  destruct (D.next (direct s) (D.Select request slot decision reported)) as [select|] eqn:Selected;
    cbn [D.then_check] in Direct; [|discriminate].
  apply D.selected_admission_batch_is_exact in Selected as (req & chosen & _ & _ & Report & Lock).
  destruct (accepted_calls_through_end_exact _ _ _ _ _ _ Calls Lock Direct) as [Count Unlocked].
  split; [exact Queue|]. split.
  - rewrite length_map. cbn [batch_word length]. rewrite length_app, Count, Report.
    unfold D.admission_tokens. rewrite length_map, Nat.add_comm. reflexivity.
  - intros g Offer. apply restore_publication_offer; [apply Support, supports_offered_clean, Offer|exact Unlocked|].
    apply Live. discriminate.
Qed.
End BatchClean.

Print Assumptions BatchClean.admitted_call_preserves_latent_clean.
Print Assumptions BatchClean.accepted_routing_receipt_frames_clean.
Print Assumptions BatchClean.accepted_calls_through_end_exact.
Print Assumptions BatchClean.accepted_synchronous_routing_batch_restores_queued_offers.
