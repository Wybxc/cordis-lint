(** The accepted combined chronology projects to the direct checker,
    preserving every command that writes direct state. *)
From Stdlib Require Import List Bool PeanoNat.
Require JointLifecycle.
Import ListNotations.

Module DirectProjection.
Module Joined := JointLifecycle.ChronologicalReplay.
Module J := Joined.J.
Module X := Joined.X.
Module M := X.M.
Module D := Joined.D.

Local Abbreviation State := (@X.State J.CombinedState).
Local Abbreviation Command := (@X.Command J.Command).

Definition physical_command (command : Command) :=
  match command with
  | X.Lifecycle raw => Some raw
  | X.OwnData owner token target _ auth => Some (Joined.physical_own owner token target auth)
  | X.DeriveProvide owner target _ _ => Some (Joined.physical_provide owner target)
  | _ => None
  end.

Definition direct_label raw :=
  match J.plain_command raw with
  | J.Lifecycle command => Some command
  | J.Declare component row _ => Some (D.Declare component row)
  | J.Route request caller _ service mode result chosen => Some (D.Route request caller service mode result chosen)
  | J.JointComplete => Some D.RoutingComplete
  | _ => None
  end.

Definition labeled_step before label after :=
  match label with Some command => D.next before command = Some after | None => after = before end.

Lemma chronological_step_keeps_physical_state (s after : State) (command : Command) :
  X.next Joined.adapter s command = Some after ->
  match physical_command command with
  | Some raw => J.next (X.base s) raw = Some (X.base after)
  | None => X.base after = X.base s
  end.
Proof.
  destruct command as [label|owner token target data auth|owner output id sources
    | |boundary| |announcement|watch revision draft values|action]; cbn [physical_command].
  - unfold X.next. destruct (X.frame s) as [|root passed seen|[g|closing]|[|e rest] [[w d]|]];
      try discriminate.
    + destruct (X.physical_label Joined.adapter label) as [physical|]; [destruct physical|];
        try discriminate.
      all: destruct (X.physical_guard Joined.adapter s label _) eqn:Guard; [|discriminate].
      all: destruct (X.physical_step Joined.adapter (X.base s) label) as [physical|] eqn:Step;
        cbn [D.then_check]; [|discriminate].
      all: intros [= <-]; exact Step.
    + destruct (X.physical_label Joined.adapter label) as [physical|]; [destruct physical|];
        try discriminate.
      destruct (root =? generation); [|discriminate].
      destruct (X.physical_step Joined.adapter (X.base s) label) as [physical|] eqn:Step;
        cbn [D.then_check]; [|discriminate].
      intros [= <-]. exact Step.
  - intro Accepted. exact (proj1 (X.accepted_data_keeps_joint_step_position_and_payload _ _ _ _ _ _ _ _ Accepted)).
  - intro Accepted. destruct (X.accepted_derive_is_an_authorized_physical_provision _ _ _ _ _ _ _ Accepted)
      as (_ & _ & Step & _). exact Step.
  - unfold X.next. destruct (X.frame s) as [|root passed seen|[g|closing]|[|e rest] [[w d]|]];
      try discriminate.
    destruct (X.Sweep.itinerary (X.physical_state Joined.adapter (X.base s))); [discriminate|].
    intros [= <-]. reflexivity.
  - unfold X.next. destruct (X.frame s) as [|root passed seen|pending|[|e rest] [[w d]|]];
      try discriminate.
    destruct pending; destruct (X.visibility_eq _ boundary); try discriminate; intros [= <-]; reflexivity.
  - unfold X.next. destruct (X.frame s) as [|root passed seen|[g|closing]|[|e rest] [[w d]|]];
      try discriminate. intros [= <-]. reflexivity.
  - unfold X.next. destruct (X.frame s) as [|root passed seen|[g|closing]|remaining [[w d]|]];
      try discriminate.
    + destruct remaining; discriminate.
    + unfold X.accept_announcement. destruct remaining as [|item rest]; [discriminate|].
      destruct (X.take announcement (item :: rest)); [|discriminate].
      cbn [D.then_check]. destruct (M.next (X.managed s) (X.projected_command announcement)); [|discriminate].
      intros [= <-]. reflexivity.
  - unfold X.next. destruct (X.frame s) as [|root passed seen|[g|closing]|[|e rest] [[w d]|]];
      try discriminate.
    unfold X.checked_attempt. destruct (X.watch_at s watch) as [[intent active]|]; [|discriminate].
    cbn [D.then_check]. match goal with |- context [if ?test then _ else _] => destruct test end;
      [|discriminate].
    destruct (M.next (X.managed s) (M.Attempt watch revision draft)); [|discriminate].
    intros [= <-]. reflexivity.
  - unfold X.next. destruct (X.frame s) as [|root passed seen|[g|closing]|remaining [[w d]|]];
      try discriminate.
    + destruct action; try discriminate.
      all: destruct (X.reactive_guard Joined.adapter s _) eqn:Allowed; [|discriminate].
      all: destruct (M.next (X.managed s) _); [|discriminate].
      all: intros [= <-]; reflexivity.
    + destruct remaining, action; try discriminate; destruct event; try discriminate.
      all: match goal with |- context [if ?test then _ else _] => destruct test end; [|discriminate].
      all: destruct (M.next (X.managed s) _); [|discriminate].
      all: intros [= <-]; reflexivity.
    + destruct remaining, action; discriminate.
Qed.

Lemma lifecycle_next_preserves_exact_direct_step s command after :
  J.lifecycle_next s command = Some after ->
  D.next (J.base s) command = Some (J.base after).
Proof.
  destruct command; cbn [J.lifecycle_next]; try discriminate;
    match goal with
    | |- context [D.next ?direct ?event] => destruct (D.next direct event) as [d|]
    end;
    cbn [D.then_check]; try discriminate;
    unfold J.admit, J.admit_provider, J.admit_local_scope, D.guarded;
    repeat match goal with
    | |- context [D.then_check ?decision _] =>
        destruct decision; cbn [D.then_check]; try discriminate
    | |- context [if ?decision then _ else _] =>
        destruct decision; try discriminate
    end;
    intros [= <-]; reflexivity.
Qed.

Lemma local_preserves_base s call action after :
  J.local_next s call action = Some after -> J.base after = J.base s.
Proof.
  unfold J.local_next. destruct (D.active_batch (D.routing_state (J.base s))); [discriminate|].
  destruct (D.has (D.calls (J.base s)) call), (J.local_authority s call action); try discriminate.
  destruct (J.advance_work (J.linkage s) call action); [|discriminate].
  cbn [D.then_check]. destruct (J.checked (J.base s) (J.invocation s) _); [|discriminate].
  intros [= <-]. reflexivity.
Qed.

Lemma outside_batch_preserves_base s after :
  J.outside_admission_batch s = Some after -> J.base after = J.direct s.
Proof.
  unfold J.outside_admission_batch. destruct (D.active_batch (D.routing_state (J.direct s)));
    [discriminate|]. intros [= <-]. reflexivity.
Qed.

Lemma declaration_keeps_exact_direct s component row resources after :
  J.declare s component row resources = Some after ->
  D.next (J.base s) (D.Declare component row) = Some (J.base after).
Proof.
  unfold J.declare.
  destruct (D.next (J.base s) (D.Declare component row)) as [d|] eqn:Step; [|discriminate].
  cbn [D.then_check]. unfold D.guarded. destruct (D.unique_ids resources); [|discriminate].
  intros [= <-]. reflexivity.
Qed.

Lemma route_keeps_exact_direct s request caller work service mode result selected after :
  J.start_route s request caller work service mode result selected = Some after ->
  D.next (J.base s) (D.Route request caller service mode result selected) = Some (J.base after).
Proof.
  unfold J.start_route.
  destruct (D.next (J.base s) (D.Route request caller service mode result selected)) as [d|] eqn:Step;
    [|discriminate].
  cbn [D.then_check]. destruct (J.bind_route (J.linkage s) request caller work service selected); [|discriminate].
  intros [= <-]. reflexivity.
Qed.

Lemma complete_keeps_exact_direct s after :
  J.complete s = Some after ->
  D.next (J.base s) D.RoutingComplete = Some (J.base after).
Proof.
  unfold J.complete. destruct (D.next (J.base s) D.RoutingComplete) as [d|] eqn:Step; [|discriminate].
  cbn [D.then_check]. unfold D.guarded. destruct (_ && (_ && _)); [|discriminate].
  intros [= <-]. reflexivity.
Qed.

Lemma combined_step_keeps_exact_direct_state s raw after :
  J.next s raw = Some after ->
  labeled_step (J.direct s) (direct_label raw) (J.direct after).
Proof.
  intros Accepted. apply J.accepted_ordered_projection in Accepted as [Step _].
  destruct raw; cbn [J.lifecycle_projection J.plain_command J.next_lifecycle] in Step;
    unfold direct_label; cbn [J.plain_command labeled_step].
  all: try solve [now apply lifecycle_next_preserves_exact_direct_step in Step].
  all: try solve [now apply declaration_keeps_exact_direct in Step].
  all: try solve [now apply route_keeps_exact_direct in Step].
  all: try solve [now apply complete_keeps_exact_direct in Step].
  all: try solve [now apply local_preserves_base in Step].
  all: try solve [now apply outside_batch_preserves_base in Step].
  all: unfold J.direct; injection Step as <-; reflexivity.
Qed.

Definition direct_action (event : Command) :=
  match physical_command event with Some raw => direct_label raw | None => None end.

Definition only_direct (word : list Command) :=
  flat_map (fun event => match direct_action event with Some command => [command] | None => [] end) word.

Lemma chronological_step_keeps_exact_direct_state (s after : State) event :
  X.next Joined.adapter s event = Some after ->
  labeled_step (J.direct (X.base s)) (direct_action event) (J.direct (X.base after)).
Proof.
  intros Accepted. apply chronological_step_keeps_physical_state in Accepted.
  unfold direct_action. destruct (physical_command event) as [raw|].
  - now apply combined_step_keeps_exact_direct_state.
  - now rewrite Accepted.
Qed.

Theorem accepted_chronology_projects_exact_direct_run s word after :
  X.run Joined.adapter s word = Some after ->
  D.run_checked (J.direct (X.base s)) (only_direct word) = Some (J.direct (X.base after)).
Proof.
  revert s. induction word as [|action rest IH]; intros s Accepted; cbn [X.run] in Accepted.
  - inversion Accepted. reflexivity.
  - destruct (X.next Joined.adapter s action) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted. specialize (IH _ Accepted).
    apply chronological_step_keeps_exact_direct_state in Step.
    unfold only_direct in *. cbn [flat_map].
    destruct (direct_action action) as [command|]; cbn [labeled_step app D.run_checked] in *.
    + now rewrite Step.
    + now rewrite <- Step.
Qed.

End DirectProjection.

Print Assumptions DirectProjection.accepted_chronology_projects_exact_direct_run.
