(** Reads generation phase and allocation changes from the same
    chronological replay that checks the managed projection. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require JointLifecycle ReactiveCutJoint DirectGenerationBudget.
Import ListNotations.

Module ChronologicalGenerationBudget.
Module Joined := JointLifecycle.ChronologicalReplay.
Module J := Joined.J.
Module X := Joined.X.
Module M := X.M.
Module D := Joined.D.
Module G := DirectGenerationBudget.DirectBudget.
Module Bound := ReactiveCutJoint.JointCutBound.
Module B := Bound.B.

Local Abbreviation State := (@X.State J.CombinedState).
Local Abbreviation Command := (@X.Command J.Command).

Definition projected_command raw :=
  match Joined.physical_label raw with Some action => action | None => D.RoutingComplete end.

Definition physical_command (command : Command) :=
  match command with
  | X.Lifecycle raw => Some raw
  | X.OwnData owner token target _ auth => Some (Joined.physical_own owner token target auth)
  | X.DeriveProvide owner target _ _ => Some (Joined.physical_provide owner target)
  | _ => None
  end.

Definition projection command :=
  match physical_command command with Some raw => projected_command raw | None => D.RoutingComplete end.

Lemma relabel_phase_stutter before command replacement after :
  G.observation before command after ->
  G.birth command = [] -> G.birth replacement = [] ->
  G.admitted_phase before replacement ->
  (forall g, G.advance_phase before command g = G.phase_at before g) ->
  (forall g, G.advance_phase before replacement g = G.phase_at before g) ->
  G.observation before replacement after.
Proof.
  intros (History & _ & Phase) Old New Admitted SameOld SameNew.
  unfold G.observation in *. rewrite Old in History. rewrite New. repeat split; try assumption.
  intro g. now rewrite Phase, SameOld, SameNew.
Qed.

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

Lemma declaration_preserves_observation s component row resources after :
  J.declare s component row resources = Some after ->
  G.observation (J.base s) D.RoutingComplete (J.base after).
Proof.
  unfold J.declare.
  destruct (D.next (J.base s) (D.Declare component row)) as [d|] eqn:Step; [|discriminate].
  cbn [D.then_check]. unfold D.guarded. destruct (D.unique_ids resources); [|discriminate].
  intros [= <-]. cbn [J.base].
  eapply relabel_phase_stutter.
  - exact (G.accepted_direct_step_projects_generation_observation _ _ _ Step).
  - reflexivity.
  - reflexivity.
  - exact I.
  - reflexivity.
  - reflexivity.
Qed.

Lemma route_preserves_observation s request caller work service mode result selected after :
  J.start_route s request caller work service mode result selected = Some after ->
  G.observation (J.base s) D.RoutingComplete (J.base after).
Proof.
  unfold J.start_route.
  destruct (D.next (J.base s) (D.Route request caller service mode result selected)) as [d|] eqn:Step;
    [|discriminate].
  cbn [D.then_check]. destruct (J.bind_route (J.linkage s) request caller work service selected); [|discriminate].
  intros [= <-]. cbn [J.base].
  eapply relabel_phase_stutter.
  - exact (G.accepted_direct_step_projects_generation_observation _ _ _ Step).
  - reflexivity.
  - reflexivity.
  - exact I.
  - reflexivity.
  - reflexivity.
Qed.

Lemma complete_preserves_observation s after :
  J.complete s = Some after ->
  G.observation (J.base s) D.RoutingComplete (J.base after).
Proof.
  unfold J.complete. destruct (D.next (J.base s) D.RoutingComplete) as [d|] eqn:Step; [|discriminate].
  cbn [D.then_check]. unfold D.guarded. destruct (_ && (_ && _)); [|discriminate].
  intros [= <-]. now apply G.accepted_direct_step_projects_generation_observation in Step.
Qed.

Lemma accepted_combined_projects_generation_observation s raw after :
  J.next s raw = Some after ->
  G.observation (J.direct s) (projected_command raw) (J.direct after).
Proof.
  intros Accepted. apply J.accepted_ordered_projection in Accepted as [Step _].
  destruct raw; cbn [J.lifecycle_projection J.plain_command J.next_lifecycle] in Step;
    unfold projected_command, Joined.physical_label; cbn [J.plain_command].
  all: try solve [apply G.accepted_direct_step_projects_generation_observation;
    now apply lifecycle_next_preserves_exact_direct_step in Step].
  all: try solve [now apply declaration_preserves_observation in Step].
  all: try solve [now apply route_preserves_observation in Step].
  all: try solve [now apply complete_preserves_observation in Step].
  all: try solve [apply local_preserves_base in Step; unfold J.direct; rewrite Step;
    now apply G.unchanged_generation_projection_is_neutral].
  all: try solve [apply outside_batch_preserves_base in Step; unfold J.direct at 2; rewrite Step;
    now apply G.unchanged_generation_projection_is_neutral].
  all: unfold J.direct; injection Step as <-; now apply G.unchanged_generation_projection_is_neutral.
Qed.

Lemma accepted_chronological_projects_generation_observation s action after :
  X.next Joined.adapter s action = Some after ->
  G.observation (J.direct (X.base s)) (projection action) (J.direct (X.base after)).
Proof.
  intro Accepted. apply chronological_step_keeps_physical_state in Accepted.
  unfold projection. destruct (physical_command action) as [raw|].
  - now apply accepted_combined_projects_generation_observation.
  - rewrite Accepted. now apply G.unchanged_generation_projection_is_neutral.
Qed.

Theorem accepted_chronological_trace_has_generation_observation s word after :
  X.run Joined.adapter s word = Some after ->
  G.ObservedRun (J.direct (X.base s)) (map projection word) (J.direct (X.base after)).
Proof.
  revert s. induction word as [|action rest IH]; intros s Accepted; cbn [X.run map] in *.
  - inversion Accepted. constructor.
  - destruct (X.next Joined.adapter s action) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted. econstructor.
    + exact (accepted_chronological_projects_generation_observation _ _ _ Step).
    + now apply IH.
Qed.

Lemma physical_sources_agree_with_generation_observation word :
  G.physical_cut_count (map projection word) = B.actual_sources Joined.adapter word.
Proof.
  induction word as [|action rest IH]; [reflexivity|].
  cbn [map G.physical_cut_count B.actual_sources]. rewrite IH.
  destruct action; try reflexivity.
  - unfold projection, physical_command, projected_command, B.physical_source.
    change (X.physical_label Joined.adapter command) with (Joined.physical_label command).
    destruct (Joined.physical_label command) as [label|]; [destruct label|]; reflexivity.
  - destruct authority as [[alias member]|]; reflexivity.
Qed.


Definition actual_birth (action : Command) :=
  match action with X.Lifecycle (J.Lifecycle (D.Begin _ generation _)) => [generation] | _ => [] end.

Definition actual_begins (word : list Command) := flat_map actual_birth word.

Lemma observed_birth_matches_actual_action action :
  G.birth (projection action) = actual_birth action.
Proof.
  destruct action; try reflexivity.
  - destruct command; cbn [projection physical_command projected_command Joined.physical_label J.plain_command];
      try reflexivity.
    destruct order_key; reflexivity.
  - destruct authority as [[alias member]|]; reflexivity.
Qed.

Lemma observed_births_match_actual_begins word :
  G.births (map projection word) = actual_begins word.
Proof.
  induction word as [|action rest IH]; [reflexivity|].
  unfold G.births, actual_begins in *. cbn [map flat_map].
  now rewrite observed_birth_matches_actual_action, IH.
Qed.

Theorem accepted_chronological_trace_records_actual_begins word after :
  X.run Joined.adapter Joined.initial word = Some after ->
  D.used_generations (J.direct (X.base after)) = rev (actual_begins word) /\
  NoDup (actual_begins word).
Proof.
  intro Trace. apply accepted_chronological_trace_has_generation_observation in Trace.
  pose proof (G.observed_run_records_each_begin_exactly_once _ _ _ Trace) as [History Unique].
  rewrite observed_births_match_actual_begins in History.
  change (D.used_generations (J.direct (X.base after)) = rev (actual_begins word) ++ []) in History.
  rewrite app_nil_r in History. split; [exact History|].
  rewrite <- (rev_involutive (actual_begins word)).
  apply NoDup_rev. rewrite <- History. apply Unique. constructor.
Qed.

Theorem accepted_chronological_sources_at_most_twice_begins word after :
  X.run Joined.adapter Joined.initial word = Some after ->
  B.actual_sources Joined.adapter word <= 2 * length (actual_begins word).
Proof.
  intros Trace. rewrite <- physical_sources_agree_with_generation_observation, <- observed_births_match_actual_begins.
  apply G.observed_cut_commands_at_most_twice_begins with (after := J.direct (X.base after)).
  now apply accepted_chronological_trace_has_generation_observation in Trace.
Qed.

Theorem accepted_joint_endpoint_bounds_grouped_attempts_by_physical_begins word after sealed watch :
  X.run Joined.adapter Joined.initial word = Some after ->
  X.next Joined.adapter after (X.Lifecycle J.JointComplete) = Some sealed ->
  length (B.R.attempts_at watch (B.managed_word word)) <= 2 * length (actual_begins word).
Proof.
  intros Trace Complete.
  pose proof (Bound.accepted_joint_endpoint_bounds_grouped_attempts _ _ _ watch Trace Complete) as Cuts.
  pose proof (accepted_chronological_sources_at_most_twice_begins _ _ Trace) as Sources. lia.
Qed.

End ChronologicalGenerationBudget.

Print Assumptions ChronologicalGenerationBudget.accepted_chronological_trace_has_generation_observation.
Print Assumptions ChronologicalGenerationBudget.accepted_chronological_trace_records_actual_begins.
Print Assumptions ChronologicalGenerationBudget.accepted_chronological_sources_at_most_twice_begins.
Print Assumptions ChronologicalGenerationBudget.accepted_joint_endpoint_bounds_grouped_attempts_by_physical_begins.
