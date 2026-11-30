(** Finite source coverage identifies the authored startup callback, the
    acquire driver and its private fulfilled lease, the paired release, and
    the provision staged through that startup scope. Byte identities, fresh
    record fulfillment and the source judgment are checked independently.
    A source occurrence supplies no runtime generation, job, ticket, token
    or outcome. The bridge needs an independently identified runtime
    reservation and accepted receipts. A ledger release is an observed
    completion outcome under the host contract. *)
From Stdlib Require Import Bool List PeanoNat Lia.
Require JellyHandoffDecision JointLifecycle.
Import ListNotations.

Module StartupDecision.
Module J := JointLifecycle.JointReplay.
Module P := J.P.
Module I := J.I.
Module D := J.D.
Module H := JellyHandoffDecision.HandoffDecision.
Module C := H.C.

Inductive Role := StartupTask | StartupAcquire | StartupRelease | StartupProvision.

Definition role_eq (x y : Role) : {x = y} + {x <> y}.
Proof. decide equality. Defined.

Record Route := route {
  component_site : nat;
  start_site : nat;
  task_entry : nat;
  acquire_site : nat;
  driver_entry : nat;
  lease_site : nat;
  release_entry : nat;
  provision_site : nat;
  service_site : nat
}.

Definition route_eq (x y : Route) : {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Record Source := source {
  source_supported : bool;
  source_route : Route;
  source_key : Role -> nat
}.

Record Observation := observation {
  observed_role : Role;
  observed_route : Route;
  facts : H.SlotObservation
}.

Definition source_target source role :=
  let path := source_route source in
  match role with
  | StartupTask => task_entry path
  | StartupAcquire => driver_entry path
  | StartupRelease => release_entry path
  | StartupProvision => service_site path
  end.

Definition covers source role row :=
  if role_eq (observed_role row) role then
    if route_eq (observed_route row) (source_route source) then
      match H.expected (facts row) with
      | Some (key, target) =>
          (key =? source_key source role) && (target =? source_target source role) &&
          H.authenticated (facts row) && H.exact_facts (H.observed (facts row)) key target
      | None => false
      end
    else false
  else false.

Definition verified complete source task acquire release provision :=
  complete && source_supported source &&
  covers source StartupTask task && covers source StartupAcquire acquire &&
  covers source StartupRelease release && covers source StartupProvision provision.

Theorem coverage_requires_exact_startup_role_and_route source role row :
  covers source role row = true ->
  observed_role row = role /\ observed_route row = source_route source /\
  H.expected (facts row) = Some (source_key source role, source_target source role) /\
  H.authenticated (facts row) = true /\
  In (C.fact (source_key source role) (C.Known (source_target source role))) (H.observed (facts row)) /\
  ~ In (C.fact (source_key source role) C.Open) (H.observed (facts row)) /\
  (forall kept, In (C.fact (source_key source role) (C.Known kept)) (H.observed (facts row)) ->
    kept = source_target source role).
Proof.
  unfold covers.
  destruct (role_eq (observed_role row) role) as [Role|]; [|discriminate].
  destruct (route_eq (observed_route row) (source_route source)) as [Route|]; [|discriminate].
  destruct (H.expected (facts row)) as [[key target]|] eqn:Found; [|discriminate].
  rewrite !andb_true_iff, !Nat.eqb_eq, H.exact_facts_spec.
  intros (((Key & Target) & Authenticated) & Exact).
  subst key target. tauto.
Qed.

Theorem verified_requires_all_startup_roles complete source task acquire release provision :
  verified complete source task acquire release provision = true ->
  complete = true /\ source_supported source = true /\
  covers source StartupTask task = true /\ covers source StartupAcquire acquire = true /\
  covers source StartupRelease release = true /\ covers source StartupProvision provision = true.
Proof. unfold verified. rewrite !andb_true_iff. tauto. Qed.

Record Coordinate := coordinate {
  generation : nat;
  job : nat;
  ticket : nat;
  token : nat
}.

Definition reservation (receipt : Coordinate) :=
  J.Lifecycle (D.StartupLease (generation receipt) (job receipt) (ticket receipt) (token receipt)).

Definition physical_component state generation :=
  D.then_check (D.episode_at (J.direct state) generation)
    (fun episode => option_map D.component (D.instance_of (J.direct state) episode)).

(** These observations are external to Jelly and the startup ledger.
    They identify the application occurrence and concrete admitted
    reservation, or the exact provision staging issued by that job. *)
Record Interpretation := interpretation {
  component_id : nat -> nat;
  service_id : nat -> nat;
  reservation_observed : Route -> J.CombinedState -> Coordinate -> Prop;
  provision_observed : Route -> J.CombinedState -> Coordinate -> Prop
}.

Definition matches_component meaning source state receipt :=
  physical_component state (generation receipt) =
    Some (component_id meaning (component_site (source_route source))).

Definition stages meaning source receipt :=
  J.Lifecycle (D.StartupProvide (generation receipt) (job receipt)
    (service_id meaning (service_site (source_route source)))).

Lemma accepted_reservation_projects_exact_token state receipt after :
  J.next state (reservation receipt) = Some after ->
  J.ticket_token after (generation receipt) (ticket receipt) = Some (token receipt) /\
  exists attempt, P.lookup (J.startup_ledger after) (generation receipt) = Some attempt.
Proof.
  intros Accepted.
  apply J.accepted_startup_projection in Accepted as (_ & actions & Plan & Steps).
  cbn [reservation J.startup_plan J.lifecycle_plan] in Plan.
  unfold J.lease_plan in Plan.
  destruct (D.episode_at (J.direct state) (generation receipt)) as [episode|]; [|discriminate].
  cbn [D.then_check] in Plan.
  destruct (D.get (J.reservation_tokens state) (generation receipt)) as [prior|] eqn:Prior.
  - apply D.guarded_accept in Plan as [Index Equal].
    apply Nat.eqb_eq in Index. injection Equal as Tokens Actions; subst actions.
    split.
    + unfold J.ticket_token. rewrite Tokens, D.get_put_same. cbn [D.then_check].
      rewrite Index, nth_error_app2 by lia. now rewrite Nat.sub_diag.
    + apply J.single_startup_projection in Steps.
      inversion Steps; subst. eexists. apply J.startup_get_same.
  - apply D.guarded_accept in Plan as [Exact Equal]. injection Equal as Tokens Actions; subst actions.
    apply andb_true_iff in Exact as [Index _]. apply Nat.eqb_eq in Index.
    split.
    + unfold J.ticket_token. rewrite Tokens, D.get_put_same. cbn [D.then_check].
      now rewrite Index.
    + inversion Steps as [|? middle ? ? ? Start Reserve]; subst.
      apply J.single_startup_projection in Reserve.
      inversion Reserve; subst. eexists. apply J.startup_get_same.
Qed.

Lemma accepted_reservation_uses_current_startup_job state receipt after :
  J.next state (reservation receipt) = Some after ->
  exists episode scoped,
    D.episode_at (J.direct state) (generation receipt) = Some episode /\
    D.current_job episode (job receipt) = Some scoped /\
    D.current_startup (J.direct state) episode = true.
Proof.
  intros Accepted.
  apply J.accepted_startup_projection in Accepted as (Base & _).
  unfold J.direct.
  cbn [reservation J.lifecycle_projection J.plain_command J.next_lifecycle J.lifecycle_next] in Base.
  destruct (D.next (J.base (J.lifecycle state))
    (D.StartupLease (generation receipt) (job receipt) (ticket receipt) (token receipt))) as [next|] eqn:Lease.
  2: discriminate.
  clear Base. cbn [D.next] in Lease.
  destruct (D.active_batch (D.routing_state (J.base (J.lifecycle state)))); [discriminate|].
  cbn [D.ordinary_next] in Lease.
  destruct (D.episode_at (J.base (J.lifecycle state)) (generation receipt)) as [episode|] eqn:Episode.
  2: discriminate.
  cbn [D.then_check] in Lease. unfold D.reserve_startup_lease in Lease.
  destruct (D.current_job episode (job receipt)) as [scoped|] eqn:Job; [|discriminate].
  cbn [D.then_check] in Lease. apply D.guarded_accept in Lease as [Guard _].
  rewrite !andb_true_iff in Guard. exists episode, scoped; intuition.
Qed.

Theorem verified_reservation_has_exact_runtime_ticket
    complete source task acquire release provision meaning before receipt after :
  verified complete source task acquire release provision = true ->
  reservation_observed meaning (source_route source) before receipt ->
  matches_component meaning source before receipt ->
  J.next before (reservation receipt) = Some after ->
  covers source StartupAcquire acquire = true /\ covers source StartupRelease release = true /\
  exists episode scoped,
    D.episode_at (J.direct before) (generation receipt) = Some episode /\
    option_map D.component (D.instance_of (J.direct before) episode) =
      Some (component_id meaning (component_site (source_route source))) /\
    D.current_job episode (job receipt) = Some scoped /\
    D.current_startup (J.direct before) episode = true /\
    J.ticket_token after (generation receipt) (ticket receipt) = Some (token receipt) /\
    (exists attempt, P.lookup (J.startup_ledger after) (generation receipt) = Some attempt).
Proof.
  intros Checked Observed Matches Accepted.
  pose proof (verified_requires_all_startup_roles _ _ _ _ _ _ Checked) as (_ & _ & _ & Acquire & Release & _).
  destruct (accepted_reservation_uses_current_startup_job _ _ _ Accepted) as (episode & scoped & Episode & Job & Startup).
  pose proof (accepted_reservation_projects_exact_token _ _ _ Accepted) as (Token & Ledger).
  unfold matches_component, physical_component in Matches. rewrite Episode in Matches.
  split; [exact Acquire|]. split; [exact Release|]. exists episode, scoped. intuition.
Qed.

Theorem verified_provision_stages_only_in_exact_scoped_job
    complete source task acquire release provision meaning before receipt after :
  verified complete source task acquire release provision = true ->
  provision_observed meaning (source_route source) before receipt ->
  matches_component meaning source before receipt ->
  J.next before (stages meaning source receipt) = Some after ->
  covers source StartupProvision provision = true /\
  exists episode updated,
    D.episode_at (J.direct before) (generation receipt) = Some episode /\
    option_map D.component (D.instance_of (J.direct before) episode) =
      Some (component_id meaning (component_site (source_route source))) /\
    D.current_job episode (job receipt) = Some true /\
    D.current_startup (J.direct before) episode = true /\
    D.episode_at (J.direct after) (generation receipt) = Some updated /\
    In (service_id meaning (service_site (source_route source))) (D.staged updated).
Proof.
  intros Checked Observed Matches Accepted.
  pose proof (verified_requires_all_startup_roles _ _ _ _ _ _ Checked) as (_ & _ & _ & _ & _ & Stage).
  split; [exact Stage|].
  apply J.accepted_startup_projection in Accepted as (Base & _).
  unfold J.direct in *. cbn [stages J.lifecycle_projection J.plain_command J.next_lifecycle J.lifecycle_next] in Base.
  destruct (D.next (J.base (J.lifecycle before))
    (D.StartupProvide (generation receipt) (job receipt) (service_id meaning (service_site (source_route source)))))
    as [next|] eqn:Provide; [|discriminate].
  cbn [D.then_check] in Base. injection Base as <-.
  cbn [J.with_base J.base].
  cbn [D.next] in Provide.
  destruct (D.active_batch (D.routing_state (J.base (J.lifecycle before)))); [discriminate|].
  cbn [D.ordinary_next] in Provide.
  destruct (D.episode_at (J.base (J.lifecycle before)) (generation receipt)) as [episode|] eqn:Episode.
  2: discriminate.
  cbn [D.then_check] in Provide. unfold D.provide_from_startup in Provide.
  destruct (D.current_job episode (job receipt)) as [[|]|] eqn:Job; [| |discriminate].
  all: cbn [D.then_check] in Provide;
    destruct (D.episode_definition (J.base (J.lifecycle before)) episode) as [definition|];
    try discriminate;
    apply D.guarded_accept in Provide as [Guard ->];
    rewrite !andb_true_iff in Guard.
  2: intuition discriminate.
  unfold matches_component, physical_component, J.direct in Matches. rewrite Episode in Matches.
  unfold D.episode_at, D.set_episode. cbn [D.with_episodes D.episodes].
  rewrite D.get_put_same. eexists _, _. intuition. now left.
Qed.

Lemma accepted_tracked_publish_projects_exact_attempt state after g attempt :
  J.tracked state g = true ->
  P.lookup (J.startup_ledger state) g = Some attempt ->
  J.next state (J.Lifecycle (D.Publish g)) = Some after ->
  exists published, P.lookup (J.startup_ledger after) g = Some published /\
    P.local_step attempt P.Publish published.
Proof.
  intros Tracked Before Accepted.
  apply J.accepted_startup_projection in Accepted as (_ & actions & Plan & Steps).
  cbn [J.startup_plan J.lifecycle_plan] in Plan.
  unfold J.project_lifecycle in Plan. rewrite Tracked in Plan. inversion Plan; subst actions.
  apply J.single_startup_projection in Steps. inversion Steps; subst.
  assert (Same : attempt = before) by congruence. subst before.
  eexists. split; [apply J.startup_get_same|eassumption].
Qed.

Theorem accepted_tracked_publication_requires_prepared_resources state after g attempt :
  J.tracked state g = true ->
  P.lookup (J.startup_ledger state) g = Some attempt ->
  J.next state (J.Lifecycle (D.Publish g)) = Some after ->
  P.phase attempt = P.Starting /\ P.tickets attempt <> [] /\ P.prepared (P.tickets attempt).
Proof.
  intros Tracked Before Accepted.
  destruct (accepted_tracked_publish_projects_exact_attempt _ _ _ _ Tracked Before Accepted)
    as (published & _ & Step).
  apply P.publication_requires_preparation in Step. tauto.
Qed.

Lemma project_accepted_acquire state after receipt attempt :
  P.lookup (J.startup_ledger state) (generation receipt) = Some attempt ->
  J.next state (J.StartupEvent (generation receipt) (ticket receipt) J.TicketAcquired) = Some after ->
  exists owned, P.lookup (J.startup_ledger after) (generation receipt) = Some owned /\
    P.local_step attempt (P.Acquired (ticket receipt)) owned.
Proof.
  intros Before Accepted.
  apply J.accepted_ticket_checks_base_and_ledger in Accepted as (_ & _ & _ & _ & _ & _ & _ & Steps).
  cbn [J.ticket_action] in Steps. apply J.owned_attempt_step in Steps as (prior & owned & At & Found & Taken).
  assert (Same : attempt = prior) by congruence. subst prior. eauto.
Qed.

Theorem accepted_release_checks_physically_claimed_token
    state receipt after (leaked : bool) :
  J.ticket_token state (generation receipt) (ticket receipt) = Some (token receipt) ->
  J.next state (J.StartupEvent (generation receipt) (ticket receipt)
    (if leaked then J.TicketLeaked else J.TicketReleased)) = Some after ->
  exists episode,
    D.episode_at (J.direct state) (generation receipt) = Some episode /\
    D.cleaning episode = true /\ D.claimed episode = Some (token receipt) /\
    P.step (J.startup_ledger state)
      (P.Perform (generation receipt) (P.CompleteCleanup (ticket receipt) leaked)) (J.startup_ledger after).
Proof.
  intros Token Accepted.
  apply J.accepted_ticket_checks_base_and_ledger in Accepted as (episode & actual & At & Found & Guard & _ & _ & Step).
  assert (Same : actual = token receipt) by congruence. subst actual.
  destruct leaked; cbn [J.admissible_ticket J.ticket_action] in *;
    apply andb_true_iff in Guard as [Cleaning Claimed];
    destruct (D.claimed episode) as [actual|] eqn:Owned; [|discriminate| |discriminate];
    apply Nat.eqb_eq in Claimed; subst actual; eauto 8.
Qed.

(** Closure persists along every accepted prefix. Since [Publish g] is
    projected to the same retained attempt, it is refused at its endpoint. *)
Theorem accepted_closed_startup_prefix_refuses_publication initial commands state after g attempt t resource :
  P.lookup (J.startup_ledger initial) g = Some attempt ->
  P.phase attempt = P.Closing ->
  J.ticket_token initial g t = Some resource ->
  J.AcceptedTrace initial commands state ->
  J.next state (J.Lifecycle (D.Publish g)) <> Some after.
Proof.
  intros Before Closed Token Trace Publish.
  pose proof (J.accepted_trace_keeps_attempt_token _ _ _ _ _ _ _ Trace Before Token) as Held.
  assert (TrackedState : J.tracked state g = true).
  { unfold J.ticket_token in Held. unfold J.tracked, D.has.
    destruct (D.get (J.reservation_tokens state) g); [reflexivity|discriminate]. }
  apply J.accepted_trace_projects_startup_ledger in Trace as (word & Projects).
  destruct (J.startup_execution_projects_existing_attempt _ _ _ _ _ Projects Before)
    as (current & Current & Evaluated).
  destruct (accepted_tracked_publish_projects_exact_attempt _ _ _ _ TrackedState Current Publish)
    as (published & _ & Step).
  eapply P.closed_attempt_cannot_publish; [exact Evaluated|now left|exact Step].
Qed.

Theorem verified_late_fulfillment_keeps_exact_ticket_and_requires_terminal_cleanup
    complete source task acquire release provision meaning opening receipt reserved
    prefix before_fulfillment closing fulfilled suffix before_finish disposed :
  verified complete source task acquire release provision = true ->
  reservation_observed meaning (source_route source) opening receipt ->
  matches_component meaning source opening receipt ->
  J.next opening (reservation receipt) = Some reserved ->
  J.AcceptedTrace reserved prefix before_fulfillment ->
  P.lookup (J.startup_ledger before_fulfillment) (generation receipt) = Some closing ->
  P.phase closing = P.Closing ->
  J.next before_fulfillment (J.StartupEvent (generation receipt) (ticket receipt) J.TicketAcquired) = Some fulfilled ->
  J.AcceptedTrace fulfilled suffix before_finish ->
  J.next before_finish (J.Lifecycle (D.Finish (generation receipt))) = Some disposed ->
  covers source StartupRelease release = true /\
  J.ticket_token disposed (generation receipt) (ticket receipt) = Some (token receipt) /\
  (forall after, J.next before_finish (J.Lifecycle (D.Publish (generation receipt))) <> Some after) /\
  exists attempt, P.lookup (J.startup_ledger disposed) (generation receipt) = Some attempt /\
    (nth_error (P.tickets attempt) (ticket receipt) = Some (P.ResourceTicket I.Released) \/
     nth_error (P.tickets attempt) (ticket receipt) = Some (P.ResourceTicket I.Leaked)).
Proof.
  intros Checked Observed Component Reserve Prefix Ledger Closed Fulfill Suffix Finish.
  destruct (verified_reservation_has_exact_runtime_ticket _ _ _ _ _ _ _ _ _ _
    Checked Observed Component Reserve)
    as (_ & Release & episode & scoped & Episode & OwnerDefinition & Job & Current & Reserved & prior & Prior).
  pose proof (J.accepted_trace_keeps_attempt_token _ _ _ _ _ _ _ Prefix Prior Reserved) as Exact.
  pose proof (J.acquired_startup_ticket_has_exact_token_outcome
    _ _ _ _ _ _ _ _ Fulfill Suffix Finish Exact) as (After & Outcome).
  split; [exact Release|]. split; [exact After|]. split; [|exact Outcome].
  intros after Publish.
  destruct (project_accepted_acquire _ _ _ _ Ledger Fulfill) as (owned & Owned & Took).
  assert (OwnedClosed : P.phase owned = P.Closing).
  { inversion Took; subst. exact Closed. }
  assert (AtFulfillment : J.ticket_token fulfilled (generation receipt) (ticket receipt) = Some (token receipt)).
  { apply J.accepted_ticket_checks_base_and_ledger in Fulfill as (_ & _ & _ & _ & _ & _ & Same & _).
    unfold J.ticket_token in *. now rewrite Same. }
  eapply accepted_closed_startup_prefix_refuses_publication; eassumption.
Qed.

Module Examples.
  Definition path := route 10 11 12 13 14 15 16 17 18.
  Definition authored := source true path
    (fun role => match role with StartupTask => 0 | StartupAcquire => 1 |
      StartupRelease => 2 | StartupProvision => 3 end).
  Definition exact route role :=
    let key := source_key authored role in
    let target := source_target authored role in
    observation role route (H.slot_observation (Some (key, target)) true [C.fact key (C.Known target)]).

  Example all_four_roles_are_required :
    verified true authored (exact path StartupTask) (exact path StartupAcquire)
      (exact path StartupRelease) (exact path StartupProvision) = true /\
    verified true authored (exact path StartupTask) (exact path StartupAcquire)
      (exact path StartupAcquire) (exact path StartupProvision) = false.
  Proof. split; reflexivity. Qed.

  Example another_lease_allocation_does_not_validate_the_same_release :
    verified true authored (exact path StartupTask) (exact path StartupAcquire)
      (exact (route 10 11 12 13 14 99 16 17 18) StartupRelease) (exact path StartupProvision) = false.
  Proof. reflexivity. Qed.
End Examples.
End StartupDecision.

Print Assumptions StartupDecision.coverage_requires_exact_startup_role_and_route.
Print Assumptions StartupDecision.verified_requires_all_startup_roles.
Print Assumptions StartupDecision.verified_reservation_has_exact_runtime_ticket.
Print Assumptions StartupDecision.verified_provision_stages_only_in_exact_scoped_job.
Print Assumptions StartupDecision.accepted_tracked_publication_requires_prepared_resources.
Print Assumptions StartupDecision.accepted_release_checks_physically_claimed_token.
Print Assumptions StartupDecision.accepted_closed_startup_prefix_refuses_publication.
Print Assumptions StartupDecision.verified_late_fulfillment_keeps_exact_ticket_and_requires_terminal_cleanup.
