(** Finite source coverage identifies an ordered pair of installation
    occurrences and a declared activation on one runtime. A source occurrence
    can execute more than once. Its authentication supplies no generation
    number or successful admission. An independent observation interprets
    the exact call and both handles into a concrete replay receipt. *)
From Stdlib Require Import Bool List PeanoNat.
Require JellyHandoffDecision ReactionStartupLifetimeTrace QualifiedIntersectCapture.
Import ListNotations.

Module ReactionDecision.
Module H := JellyHandoffDecision.HandoffDecision.
Module C := H.C.
Module R := ReactionReplay.ReactionCheck.
Module J := JointLifecycle.JointReplay.
Module D := J.D.
Module A := ReactionLifetimeTrace.AttachmentTrace.
Module S := ReactionStartupLifetimeTrace.StartupLifetimeTrace.

Inductive Role := OwnerInstall | SubjectInstall | Activation.

Definition role_eq (x y : Role) : {x = y} + {x <> y}.
Proof. decide equality. Defined.

Record Route := route {
  call_site : nat;
  caller_site : nat;
  runtime_site : nat;
  (* These occurrence IDs include the enclosing helper path. *)
  owner_install : nat;
  subject_install : nat;
  edge_site : nat;
  service_site : nat;
  projection_site : option nat
}.

Definition route_eq (x y : Route) : {x = y} + {x <> y}.
Proof. decide equality; try apply Nat.eq_dec. decide equality; apply Nat.eq_dec. Defined.

Record Expectation := expectation { slot_key : nat; target_key : nat }.

Record Observation := observation {
  observed_role : Role;
  observed_route : Route;
  facts : H.SlotObservation
}.

Record Envelope := envelope {
  supported : bool;
  source_route : Route;
  source_owner : nat;
  source_subject : nat;
  source_child : nat;
  source_activation : nat;
  owner_key : nat;
  subject_key : nat;
  activation_key : nat
}.

Definition owner_slot source := expectation (owner_key source) (source_owner source).
Definition subject_slot source := expectation (subject_key source) (source_subject source).
Definition activation_slot source := expectation (activation_key source) (source_activation source).

Definition covers source role (expected : Expectation) observed :=
  if role_eq (observed_role observed) role then
    if route_eq (observed_route observed) (source_route source) then
      match H.expected (facts observed) with
      | Some (slot, target) =>
          (slot =? slot_key expected) && (target =? target_key expected) &&
          H.authenticated (facts observed) &&
          H.exact_facts (H.observed (facts observed)) slot target
      | None => false
      end
    else false
  else false.

Definition verified complete source owner subject activation :=
  complete && supported source &&
  covers source OwnerInstall (owner_slot source) owner &&
  covers source SubjectInstall (subject_slot source) subject &&
  covers source Activation (activation_slot source) activation.

Theorem covers_requires_exact_role_route_and_target source role expected observed :
  covers source role expected observed = true ->
  observed_role observed = role /\ observed_route observed = source_route source /\
  H.expected (facts observed) = Some (slot_key expected, target_key expected) /\
  H.authenticated (facts observed) = true /\
  In (C.fact (slot_key expected) (C.Known (target_key expected))) (H.observed (facts observed)) /\
  ~ In (C.fact (slot_key expected) C.Open) (H.observed (facts observed)) /\
  (forall kept,
    In (C.fact (slot_key expected) (C.Known kept)) (H.observed (facts observed)) ->
    kept = target_key expected).
Proof.
  unfold covers.
  destruct (role_eq (observed_role observed) role) as [Role|]; [|discriminate].
  destruct (route_eq (observed_route observed) (source_route source)) as [Route|]; [|discriminate].
  destruct (H.expected (facts observed)) as [[slot target]|] eqn:Found; [|discriminate].
  rewrite !andb_true_iff, !Nat.eqb_eq, H.exact_facts_spec.
  intros (((Key & Target) & Authenticated) & Exact).
  subst slot target. tauto.
Qed.

Theorem verified_requires_all_roles complete source owner subject activation :
  verified complete source owner subject activation = true ->
  complete = true /\ supported source = true /\
  covers source OwnerInstall (owner_slot source) owner = true /\
  covers source SubjectInstall (subject_slot source) subject = true /\
  covers source Activation (activation_slot source) activation = true.
Proof. unfold verified. rewrite !andb_true_iff. tauto. Qed.

Record Receipt := receipt {
  owner_generation : nat;
  subject_generation : nat;
  lane : nat;
  edge_index : nat;
  child_component : nat;
  child_instance : nat
}.

Definition attach event :=
  R.AttachReaction (owner_generation event) (subject_generation event)
    (lane event) (edge_index event) (child_component event) (child_instance event).

Definition physical_component s generation :=
  D.then_check (D.episode_at (R.direct s) generation)
    (fun episode => option_map D.component (D.instance_of (R.direct s) episode)).

Definition physical_grant s event :=
  D.then_check (D.episode_at (R.direct s) (owner_generation event))
    (fun parent => option_map R.subject_projection
      (R.exact_edge s parent (child_component event) (lane event) (edge_index event))).

(** Local catalogue maps use the realm and backend numbering of this
    replay. [delivered] supplies the independent observation that this call
    through this runtime used the handles from the two source occurrences. *)
Record Interpretation := interpretation {
  component_id : nat -> nat;
  lane_id : nat -> nat;
  edge_id : nat -> nat;
  projection_id : nat -> nat;
  delivered : Route -> R.State -> Receipt -> Prop
}.

Definition expected_grant interpretation source :=
  option_map (projection_id interpretation) (projection_site (source_route source)).

Record aligned interpretation source before event : Prop := aligns {
  delivered_origin : delivered interpretation (source_route source) before event;
  owner_matches : physical_component before (owner_generation event) =
    Some (component_id interpretation (source_owner source));
  subject_matches : physical_component before (subject_generation event) =
    Some (component_id interpretation (source_subject source));
  child_matches : child_component event = component_id interpretation (source_child source);
  lane_matches : lane event = lane_id interpretation (service_site (source_route source));
  edge_matches : edge_index event = edge_id interpretation (edge_site (source_route source));
  grant_matches : physical_grant before event = Some (expected_grant interpretation source)
}.

Definition held interpretation source event :=
  R.attachment (owner_generation event) (subject_generation event)
    (lane event) (edge_index event) (expected_grant interpretation source).

Theorem verified_and_accepted_attachment_records_exact_pair
    complete source owner subject activation interpretation before event after :
  verified complete source owner subject activation = true ->
  aligned interpretation source before event ->
  R.next before (attach event) = Some after ->
  (covers source OwnerInstall (owner_slot source) owner = true /\
   covers source SubjectInstall (subject_slot source) subject = true /\
   covers source Activation (activation_slot source) activation = true) /\
  lane event = lane_id interpretation (service_site (source_route source)) /\
  edge_index event = edge_id interpretation (edge_site (source_route source)) /\
  D.get (D.instances (R.direct after)) (child_instance event) =
    Some (D.new_instance (component_id interpretation (source_child source))
      (D.AtSpawn (owner_generation event) (child_instance event))) /\
  R.attached_instance after (child_instance event) = Some (held interpretation source event) /\
  exists parent target declared view,
    D.episode_at (R.direct before) (owner_generation event) = Some parent /\
    D.episode_at (R.direct before) (subject_generation event) = Some target /\
    option_map D.component (D.instance_of (R.direct before) parent) =
      Some (component_id interpretation (source_owner source)) /\
    option_map D.component (D.instance_of (R.direct before) target) =
      Some (component_id interpretation (source_subject source)) /\
    R.exact_edge before parent (child_component event) (lane event) (edge_index event) =
      Some declared /\
    R.subject_projection declared = expected_grant interpretation source /\
    R.compute_view (R.direct before)
      (D.new_instance (child_component event) (D.AtSpawn (owner_generation event) (child_instance event)))
      (Some (lane event, subject_generation event)) = Some view /\
    D.active parent = true /\ D.active target = true /\
    R.current before parent = true /\ R.current before target = true /\
    R.exported_binding (R.direct before) (subject_generation event) (lane event) = true.
Proof.
  intros Verified Names Accepted.
  pose proof (verified_requires_all_roles _ _ _ _ _ Verified) as (_ & _ & Roles).
  destruct (R.accepted_attachment_records_exact_subject_and_owner _ _ _ _ _ _ _ _ Accepted)
    as (Child & parent & target & declared & view & Held & Parent & Target & Edge & View &
      OwnerActive & SubjectActive & OwnerCurrent & SubjectCurrent & Exported).
  destruct Names as [_ OwnerDefinition SubjectDefinition ChildDefinition LaneDefinition EdgeDefinition Grant].
  unfold physical_component in OwnerDefinition, SubjectDefinition.
  unfold physical_grant in Grant. rewrite Parent in OwnerDefinition, Grant. rewrite Target in SubjectDefinition.
  cbn [D.then_check] in OwnerDefinition, SubjectDefinition, Grant.
  rewrite Edge in Grant. injection Grant as Projection.
  split; [exact Roles|]. split; [exact LaneDefinition|]. split; [exact EdgeDefinition|]. split.
  - now rewrite <- ChildDefinition.
  - split.
    + unfold held. now rewrite <- Projection.
    + exists parent, target, declared, view. tauto.
Qed.

Theorem accepted_begin_checks_both_current_endpoints_and_exact_subject
    interpretation source event before generation reported after :
  R.attached_instance before (child_instance event) = Some (held interpretation source event) ->
  R.next before (A.physical (D.Begin (child_instance event) generation reported)) = Some after ->
  (exists owner subject,
    D.episode_at (R.direct before) (owner_generation event) = Some owner /\
    D.episode_at (R.direct before) (subject_generation event) = Some subject /\
    R.live_lineage (R.direct before) (owner_generation event) = true /\
    R.current before owner = true /\
    R.live_lineage (R.direct before) (subject_generation event) = true /\
    R.current before subject = true) /\
  (exists actor, D.episode_at (R.direct after) generation = Some actor /\
    D.view actor = reported /\
    forall provider, In (lane event, provider) reported -> provider = subject_generation event).
Proof.
  intros Held Begin.
  split.
  - exact (R.accepted_reaction_begin_requires_current_endpoints _ _ _ _ _ _ Held Begin).
  - exact (R.accepted_reaction_begin_uses_exact_subject _ _ _ _ _ _ Held Begin).
Qed.

Theorem verified_attachment_then_begin_captures_nominated_subject
    complete source owner subject activation interpretation before event attached generation reported after :
  verified complete source owner subject activation = true ->
  aligned interpretation source before event ->
  R.next before (attach event) = Some attached ->
  R.next attached (A.physical (D.Begin (child_instance event) generation reported)) = Some after ->
  In (lane_id interpretation (service_site (source_route source)), subject_generation event) reported /\
  R.attached_instance attached (child_instance event) = Some (held interpretation source event).
Proof.
  intros Verified Names Attach Begin.
  pose proof (verified_and_accepted_attachment_records_exact_pair
    _ _ _ _ _ _ _ _ _ Verified Names Attach) as (_ & Lane & _ & _ & Held & _).
  split; [|exact Held]. rewrite <- Lane.
  exact (QualifiedIntersectCapture.QualifiedIntersect.checked_attachment_then_begin_contains_subject
    before (owner_generation event) (subject_generation event) (lane event) (edge_index event)
    (child_component event) (child_instance event) attached generation reported after Attach Begin).
Qed.

Theorem accepted_close_of_either_endpoint_marks_its_reaction_unwanted
    interpretation source event before root reported after endpoint instance :
  R.attached_instance before (child_instance event) = Some (held interpretation source event) ->
  (endpoint = owner_generation event \/ endpoint = subject_generation event) ->
  In endpoint reported -> D.get (D.instances (R.direct before)) (child_instance event) = Some instance ->
  R.next before (A.physical (D.Close root reported)) = Some after ->
  exists marked, D.get (D.instances (R.direct after)) (child_instance event) = Some marked /\
    D.is_wanted marked = false.
Proof.
  intros Held Endpoint Closed Instance Accepted.
  exact (R.accepted_close_marks_attachment_unwanted _ _ _ _ _ _ _ _
    Accepted Held Endpoint Closed Instance).
Qed.

Theorem verified_accepted_attachment_requires_physical_child_removal
    complete source owner subject activation interpretation before event attached
    prefix boundary command after :
  verified complete source owner subject activation = true ->
  aligned interpretation source before event ->
  R.next before (attach event) = Some attached ->
  S.observed_run attached prefix = Some boundary ->
  A.endpoint_cleanup (held interpretation source event) command ->
  S.observed_step boundary (command, true) = Some after ->
  In (A.removal (child_instance event), true) prefix.
Proof.
  intros Verified Names Accepted History Cleanup Step.
  pose proof (verified_and_accepted_attachment_records_exact_pair
    _ _ _ _ _ _ _ _ _ Verified Names Accepted) as (_ & _ & _ & _ & Held & _).
  eapply S.accepted_async_endpoint_cleanup_requires_a_prior_accepted_physical_remove;
    eassumption.
Qed.

Corollary a_stale_endpoint_refuses_attachment
    before event after generation endpoint :
  (generation = owner_generation event \/ generation = subject_generation event) ->
  D.episode_at (R.direct before) generation = Some endpoint ->
  R.current before endpoint = false ->
  R.next before (attach event) <> Some after.
Proof.
  intros Endpoint Found Stale Accepted.
  destruct (R.accepted_attachment_records_exact_subject_and_owner _ _ _ _ _ _ _ _ Accepted)
    as (_ & parent & target & declared & view & _ & Parent & Target & _ & _ & _ & _ &
      OwnerCurrent & SubjectCurrent & _).
  destruct Endpoint as [->| ->]; congruence.
Qed.

Corollary a_missing_endpoint_refuses_attachment before event after generation :
  (generation = owner_generation event \/ generation = subject_generation event) ->
  D.episode_at (R.direct before) generation = None ->
  R.next before (attach event) <> Some after.
Proof.
  intros Endpoint Missing Accepted.
  destruct (R.accepted_attachment_records_exact_subject_and_owner _ _ _ _ _ _ _ _ Accepted)
    as (_ & parent & target & declared & view & _ & Parent & Target & _).
  destruct Endpoint as [->| ->]; congruence.
Qed.

Module Examples.
  Definition exact slot target :=
    H.slot_observation (Some (slot, target)) true [C.fact slot (C.Known target)].
  Definition selected := route 0 1 2 3 4 5 6 (Some 7).
  Definition reversed := route 0 1 2 4 3 5 6 (Some 7).
  Definition authored :=
    envelope true selected 11 13 16 15 10 12 14.
  Definition owner := observation OwnerInstall selected (exact 10 11).
  Definition subject := observation SubjectInstall selected (exact 12 13).
  Definition activate := observation Activation selected (exact 14 15).

  Example exact_three_roles_verify : verified true authored owner subject activate = true.
  Proof. reflexivity. Qed.

  Example matching_targets_on_reversed_endpoints_do_not_verify :
    verified true authored (observation OwnerInstall reversed (exact 10 11)) subject activate = false.
  Proof. reflexivity. Qed.

  Example missing_subject_cannot_be_filled_by_the_owner_role :
    verified true authored owner (observation OwnerInstall selected (exact 12 13)) activate = false.
  Proof. reflexivity. Qed.

  Example another_caller_cannot_reuse_the_same_activation_target :
    verified true authored owner subject
      (observation Activation (route 0 99 2 3 4 5 6 (Some 7)) (exact 14 15)) = false.
  Proof. reflexivity. Qed.

  Example another_projection_cannot_reuse_the_same_activation_target :
    verified true authored owner subject
      (observation Activation (route 0 1 2 3 4 5 6 None) (exact 14 15)) = false.
  Proof. reflexivity. Qed.

  Example known_target_with_open_source_does_not_verify :
    verified true authored owner subject
      (observation Activation selected
        (H.slot_observation (Some (14, 15)) true [C.fact 14 (C.Known 15); C.fact 14 C.Open])) = false.
  Proof. reflexivity. Qed.
End Examples.
End ReactionDecision.

Print Assumptions ReactionDecision.covers_requires_exact_role_route_and_target.
Print Assumptions ReactionDecision.verified_requires_all_roles.
Print Assumptions ReactionDecision.verified_and_accepted_attachment_records_exact_pair.
Print Assumptions ReactionDecision.accepted_begin_checks_both_current_endpoints_and_exact_subject.
Print Assumptions ReactionDecision.verified_attachment_then_begin_captures_nominated_subject.
Print Assumptions ReactionDecision.accepted_close_of_either_endpoint_marks_its_reaction_unwanted.
Print Assumptions ReactionDecision.verified_accepted_attachment_requires_physical_child_removal.
Print Assumptions ReactionDecision.a_stale_endpoint_refuses_attachment.
Print Assumptions ReactionDecision.a_missing_endpoint_refuses_attachment.
