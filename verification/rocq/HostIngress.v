(** An optional identity check for host callback dispatch. The host supplies
    the canonical position and the liveness of the ingress and signal. The
    existing Joint transitions still authorize the route and admit the call. *)
From Stdlib Require Import List Bool PeanoNat.
Require JointLifecycle JointDirectProjection.
Import ListNotations.

Module ExactIngress.
Module J := JointLifecycle.JointReplay.
Module D := J.D.

Record Position := position {
  realm : option nat;
  lane : nat;
  key : nat
}.

Record Identity := identity {
  provider : nat;
  owner : nat;
  token : nat
}.

Definition identity_eq (left right : Identity) : {left = right} + {left <> right}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition route location request generation :=
  match realm location with
  | None => J.Route request None None (lane location) D.Selection D.RouteValue (Some generation)
  | Some r => J.RealmRoute r request (lane location) D.Selection D.RouteValue (Some generation) None
  end.

Definition capture (s : J.CombinedState) (location : Position) : option Identity :=
  match D.export_route (J.direct s) (lane location) with
  | (D.RouteValue, Some generation) =>
      match J.realm_plan s (route location 0 generation),
        D.choose_routed_registrations (J.direct s)
          (D.route_request (lane location) generation D.Selection) (key location) with
      | Some _, (D.RouteValue, [winner]) =>
          let registration := D.admitted_registration winner in
          Some (identity generation (D.registered_owner registration) (D.registered_token registration))
      | _, _ => None
      end
  | _ => None
  end.

Definition check_capture s r service slot generation registrar registration :=
  match capture s (position r service slot) with
  | None => false
  | Some selected =>
      if identity_eq selected (identity generation registrar registration) then true else false
  end.

Theorem check_capture_is_exact s r service slot generation registrar registration :
  check_capture s r service slot generation registrar registration = true <->
  capture s (position r service slot) = Some (identity generation registrar registration).
Proof.
  unfold check_capture.
  destruct (capture s (position r service slot)) as [selected|]; [|intuition discriminate].
  destruct (identity_eq selected (identity generation registrar registration)) as [->|Different].
  - split; reflexivity.
  - split; [discriminate|]. intros [= Equal]. contradiction.
Qed.

Local Lemma rerouting_keeps_pins state routing generation provider episode :
  D.call_pins (D.with_routing state routing) generation provider episode =
  D.call_pins state generation provider episode.
Proof.
  assert (Lineage : forall fuel g,
    D.lineage (D.with_routing state routing) fuel g = D.lineage state fuel g).
  { induction fuel as [|fuel IH]; [reflexivity|].
    intros g. cbn [D.lineage].
    unfold D.episode_at, D.episode_parent, D.instance_of.
    cbn [D.with_routing D.instances D.episodes].
    destruct (D.get (D.episodes state) g) as [current|]; [|reflexivity].
    destruct (D.then_check (D.get (D.instances state) (D.owner_instance current))
      D.parent_generation); now rewrite ?IH. }
  unfold D.call_pins. f_equal. apply flat_map_ext. intros g. apply Lineage.
Qed.

Local Lemma rerouting_keeps_selection state routing service generation slot :
  D.choose_routed_registrations (D.with_routing state routing)
    (D.route_request service generation D.Selection) slot =
  D.choose_routed_registrations state (D.route_request service generation D.Selection) slot.
Proof.
  cbn [D.choose_routed_registrations D.route_mode].
  assert (Candidates : forall row,
    D.registration_candidates (D.with_routing state routing)
      (D.route_request service generation D.Selection) slot (fst row) (snd row) =
    D.registration_candidates state (D.route_request service generation D.Selection)
      slot (fst row) (snd row)).
  { intros row. unfold D.registration_candidates. now rewrite rerouting_keeps_pins. }
  unfold D.eligible_registrations.
  assert (Entries : forall rows,
    flat_map (fun '(owner, episode) =>
      D.registration_candidates (D.with_routing state routing)
        (D.route_request service generation D.Selection) slot owner episode) rows =
    flat_map (fun '(owner, episode) =>
      D.registration_candidates state (D.route_request service generation D.Selection)
        slot owner episode) rows).
  { intros rows. apply flat_map_ext. intros [owner episode]. apply (Candidates (owner, episode)). }
  cbn [D.with_routing D.used_tokens D.episodes]. now rewrite Entries.
Qed.

(** The native adapter may sample its dispatch mark immediately after the
    route proposal. At that prefix, before selection, the same query applies. *)
Lemma route_preserves_capture before after location request generation :
  J.next before (route location request generation) = Some after ->
  capture after location = capture before location.
Proof.
  intros Accepted.
  assert (Direct :
    D.next (J.direct before)
      (D.Route request None (lane location) D.Selection D.RouteValue (Some generation)) =
        Some (J.direct after)).
  { apply JointDirectProjection.DirectProjection.combined_step_keeps_exact_direct_state in Accepted.
    unfold route in Accepted. now destruct (realm location). }
  assert (Routing : exists routing, J.direct after = D.with_routing (J.direct before) routing).
  { cbn [D.next] in Direct.
    destruct (D.active_batch (D.routing_state (J.direct before))); [discriminate|].
    cbn [D.ordinary_next] in Direct. unfold D.start_route in Direct.
    destruct (D.route_binding (J.direct before) None (lane location)) as [choice|];
      [|discriminate].
    cbn [D.then_check] in Direct. apply D.guarded_accept in Direct as [_ ->]. eauto. }
  assert (Realms : J.realm_book after = J.realm_book before).
  { apply J.accepted_realm_plan in Accepted as Book.
    unfold route in Book. destruct (realm location);
      cbn [J.realm_plan] in Book; unfold J.R.host_allowed in Book;
      apply D.guarded_accept in Book as [_ <-]; reflexivity. }
  assert (Grants : J.projection_book after = J.projection_book before).
  { apply J.accepted_projection_plan in Accepted as Book.
    unfold route in Book. destruct (realm location);
      cbn [J.projection_plan J.direct_route D.then_check] in Book;
      congruence. }
  destruct Routing as (routing & DirectAfter).
  unfold capture. rewrite DirectAfter.
  destruct location as [[r|] service slot]; cbn [realm lane key route J.realm_plan];
    rewrite Realms, ?Grants;
    replace (D.export_route (D.with_routing (J.direct before) routing) service) with
      (D.export_route (J.direct before) service) by reflexivity;
    destruct (D.export_route (J.direct before) service) as [[| |] [g|]]; try reflexivity;
    now rewrite rerouting_keeps_selection.
Qed.

Record Fence := fence {
  captured : Identity;
  ingress_open : bool;
  signal_live : bool
}.

Definition permits (guard : option Fence) (winner : Identity) : bool :=
  match guard with
  | None => true
  | Some mark =>
      ingress_open mark && signal_live mark &&
      if identity_eq winner (captured mark) then true else false
  end.

Definition dispatch_word location winner request call pins :=
  [route location request (provider winner);
    J.Lifecycle (D.Select request (key location) D.RouteValue [token winner]);
    J.Lifecycle (D.CallEvent request call (owner winner) (provider winner) (token winner) pins);
    J.Lifecycle (D.RouteEnd request true)].

Local Definition run_word s word :=
  fold_right
    (fun command continue current => D.then_check (J.next current command) continue)
    (@Some J.CombinedState) word s.

Local Lemma run_word_spec before word after :
  run_word before word = Some after <-> J.AcceptedTrace before word after.
Proof.
  revert before. induction word as [|command rest IH]; intros before; cbn [run_word fold_right].
  - split; [intros [= <-]; constructor|inversion 1; reflexivity].
  - destruct (J.next before command) as [middle|] eqn:Step; cbn [D.then_check].
    + change (run_word middle rest = Some after <-> J.AcceptedTrace before (command :: rest) after).
      rewrite IH. split; [econstructor; eassumption|].
      inversion 1; congruence.
    + split; [discriminate|]. inversion 1; congruence.
Qed.

Definition dispatch s location guard request call pins :=
  D.then_check (capture s location) (fun winner =>
    if permits guard winner
    then run_word s (dispatch_word location winner request call pins)
    else None).

Lemma capture_has_exact_selected_registration s location found :
  capture s location = Some found ->
  D.export_route (J.direct s) (lane location) = (D.RouteValue, Some (provider found)) /\
  exists winner realms,
    J.realm_plan s (route location 0 (provider found)) = Some realms /\
    D.choose_routed_registrations (J.direct s)
      (D.route_request (lane location) (provider found) D.Selection) (key location) =
        (D.RouteValue, [winner]) /\
    D.admitted_registration winner = D.registered (owner found) (token found).
Proof.
  unfold capture.
  destruct (D.export_route (J.direct s) (lane location)) as [[| |] [generation|]];
    try discriminate.
  destruct (J.realm_plan s (route location 0 generation)) as [realms|] eqn:Allowed;
    [|discriminate].
  destruct (D.choose_routed_registrations (J.direct s)
    (D.route_request (lane location) generation D.Selection) (key location))
    as [[| |] [|winner [|peer rest]]] eqn:Choice; try discriminate.
  intros [= <-]. cbn [provider owner token].
  split; [reflexivity|]. exists winner, realms. repeat split; try assumption.
  now destruct (D.admitted_registration winner).
Qed.

Lemma permits_captured mark winner :
  permits (Some mark) winner = true <->
    ingress_open mark = true /\ signal_live mark = true /\ winner = captured mark.
Proof.
  unfold permits. rewrite !andb_true_iff.
  destruct (identity_eq winner (captured mark)); intuition discriminate.
Qed.

Theorem dispatch_erases_to_existing_word before location guard request call pins after :
  dispatch before location guard request call pins = Some after <->
  exists winner,
    capture before location = Some winner /\ permits guard winner = true /\
    J.AcceptedTrace before (dispatch_word location winner request call pins) after.
Proof.
  unfold dispatch.
  destruct (capture before location) as [winner|]; cbn [D.then_check].
  2: split; [discriminate|intros (found & Impossible & _); discriminate].
  destruct (permits guard winner) eqn:Permitted.
  2: {
    split; [discriminate|].
    intros (found & Exact & Wrong & _); injection Exact as Same; subst found.
    now rewrite Permitted in Wrong.
  }
  rewrite run_word_spec. split.
  - intros Trace. now exists winner.
  - intros (found & [= <-] & _ & Trace). exact Trace.
Qed.

Theorem fenced_dispatch_is_conservative before location mark request call pins after :
  dispatch before location (Some mark) request call pins = Some after <->
  ingress_open mark = true /\ signal_live mark = true /\
  capture before location = Some (captured mark) /\
  dispatch before location None request call pins = Some after.
Proof.
  split.
  - intros Accepted. apply dispatch_erases_to_existing_word in Accepted
      as (winner & Capture & Permitted & Word).
    apply permits_captured in Permitted as (Open & Live & ->).
    repeat split; try assumption.
    apply dispatch_erases_to_existing_word. now exists (captured mark).
  - intros (Open & Live & Capture & Accepted).
    apply dispatch_erases_to_existing_word in Accepted as (winner & Winner & _ & Word).
    rewrite Capture in Winner. injection Winner as <-.
    apply dispatch_erases_to_existing_word. exists (captured mark). split; [exact Capture|].
    split; [|exact Word]. apply permits_captured. auto.
Qed.

Corollary closed_stale_or_cancelled_ingress_refuses before location mark request call pins :
  ingress_open mark = false \/ signal_live mark = false \/
    capture before location <> Some (captured mark) ->
  dispatch before location (Some mark) request call pins = None.
Proof.
  intros Refused.
  destruct (dispatch before location (Some mark) request call pins) as [after|] eqn:Result;
    [|reflexivity].
  apply fenced_dispatch_is_conservative in Result as (Open & Live & Capture & _).
  destruct Refused as [Closed|[Cancelled|Stale]]; [congruence|congruence|contradiction].
Qed.

(** This query checks an optional captured dispatch without advancing the
    caller's ordinary replay state. *)
Definition check_dispatch s r service slot generation registrar registration
    accepting unrevoked request call pins :=
  let mark := fence (identity generation registrar registration) accepting unrevoked in
  match dispatch s (position r service slot) (Some mark) request call pins with
  | Some _ => true
  | None => false
  end.

Theorem check_dispatch_is_conservative s r service slot generation registrar registration
    accepting unrevoked request call pins :
  check_dispatch s r service slot generation registrar registration
    accepting unrevoked request call pins = true <->
  accepting = true /\ unrevoked = true /\
  check_capture s r service slot generation registrar registration = true /\
  exists after, J.AcceptedTrace s
    (dispatch_word (position r service slot) (identity generation registrar registration)
      request call pins) after.
Proof.
  unfold check_dispatch.
  set (location := position r service slot).
  set (expected := identity generation registrar registration).
  set (mark := fence expected accepting unrevoked).
  assert (ExistsAfter :
    (match dispatch s location (Some mark) request call pins with
     | Some _ => true
     | None => false
     end) = true <->
    exists after, dispatch s location (Some mark) request call pins = Some after).
  { destruct (dispatch s location (Some mark) request call pins) as [after|].
    - split; [intros _; now exists after|intros _; reflexivity].
    - split; [discriminate|intros (? & Impossible); discriminate]. }
  rewrite ExistsAfter, check_capture_is_exact.
  split.
  - intros (after & Accepted). apply fenced_dispatch_is_conservative in Accepted
      as (Open & Live & Capture & Ordinary).
    apply dispatch_erases_to_existing_word in Ordinary as (winner & Winner & _ & Trace).
    change (capture s location = Some expected) in Capture.
    rewrite Capture in Winner. injection Winner as <-.
    repeat split; eauto.
  - intros (Open & Live & Capture & after & Trace). exists after.
    apply fenced_dispatch_is_conservative. repeat split; try assumption.
    apply dispatch_erases_to_existing_word. now exists expected.
Qed.

Module Examples.

Definition location := position None 0 0.
Definition original := identity 0 1 0.
Definition later := identity 0 2 1.

Definition callback_owner id rank registration :=
  map J.Lifecycle
    [D.Root id 1 id; D.Begin id id [(0, 0)]; D.Effect id;
     D.Own id registration (D.owned D.Registry (Some (0, 0)) (Some 0) (Some rank));
     D.EffectEnd id true; D.Publish id].

Definition ready := run_word J.initial
  ([J.Declare 0 (D.declaration 1 [] [(0, Some 0)] []) []] ++
   map J.Lifecycle
     [D.Root 0 0 0; D.Begin 0 0 []; D.Effect 0; D.Provide 0 0 false;
      D.EffectEnd 0 true; D.Publish 0] ++
   [J.Declare 1 (D.declaration 1 [D.dependency 0 false false] [] []) []] ++
   callback_owner 1 0 0).

Definition draw s candidate allowed unrevoked :=
  check_dispatch s None 0 0 (provider candidate) (owner candidate) (token candidate)
    allowed unrevoked 0 0 [owner candidate; provider candidate].

Example open_current_accepts_and_closed_aborted_or_wrong_token_refuse :
  option_map (fun s =>
    [draw s original true true; draw s original false true;
     draw s original true false; draw s (identity 0 1 1) true true]) ready =
  Some [true; false; false; false].
Proof. vm_compute. reflexivity. Qed.

Definition shadowed := D.then_check ready (fun s => run_word s (callback_owner 2 1 1)).
Definition restored := D.then_check shadowed (fun s => run_word s
  (map J.Lifecycle [D.Request 2 D.Dispose; D.Close 2 [2]])).

Example captured_identity_is_never_retargeted_to_a_new_winner :
  option_map (fun s => (capture s location, draw s original true true, draw s later true true))
    shadowed = Some (Some later, false, true) /\
  option_map (fun s => (capture s location, draw s original true true))
    restored = Some (Some original, true).
Proof. vm_compute. split; reflexivity. Qed.

Example tie_cannot_supply_the_previously_captured_identity :
  let tied := D.then_check ready (fun s => run_word s (callback_owner 2 0 1)) in
  option_map (fun s => (capture s location, draw s original true true)) tied =
    Some (None, false).
Proof. vm_compute. reflexivity. Qed.

End Examples.

End ExactIngress.

Print Assumptions ExactIngress.check_capture_is_exact.
Print Assumptions ExactIngress.capture_has_exact_selected_registration.
Print Assumptions ExactIngress.route_preserves_capture.
Print Assumptions ExactIngress.dispatch_erases_to_existing_word.
Print Assumptions ExactIngress.fenced_dispatch_is_conservative.
Print Assumptions ExactIngress.closed_stale_or_cancelled_ingress_refuses.
Print Assumptions ExactIngress.check_dispatch_is_conservative.
