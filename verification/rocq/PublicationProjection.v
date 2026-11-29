(** Expanding checked publication receipts into the exact chronological
    interpreter. Refused wrapper commands leave both timelines unchanged. *)
From Stdlib Require Import List Bool.
Require JointLifecycle.
Import ListNotations.

Module ExpandedPublication.
Import JointLifecycle.
Import PublicationReplay.
Local Abbreviation Event := (@X.Command J.Command).
Local Abbreviation Word := (list Event).

Definition reactive watch draft event : Event := X.Reactive (M.DraftEventAt watch draft event).
Definition outer event : Event := X.Lifecycle (J.Lifecycle event).
Definition local scope event : Event := X.Lifecycle (J.Local scope event).

Definition expansion s command : Word :=
  match command with
  | PublicationReplay.Ordinary event => [event]
  | PublicationReplay.DeclarePublication _ _ _ _ => []
  | PublicationReplay.OpenPublication watch draft id parent work scope _ _ _ =>
      [reactive watch draft (M.Call id); outer (D.LocalScope parent work scope)]
  | PublicationReplay.StartPublicationMember scope work _ _ _ _ _ member =>
      match D.get (PublicationReplay.scopes s) scope with
      | Some l => [X.Lifecycle (PublicationReplay.member_command scope work l member)]
      | None => []
      end
  | PublicationReplay.ClosePublication scope watch draft id =>
      [local scope I.Acknowledge; outer (D.Ack scope); reactive watch draft (M.Ack id)]
  end.

Lemma chronological_run_app s first rest :
  X.run Chron.adapter s (first ++ rest) =
  D.then_check (X.run Chron.adapter s first) (fun middle => X.run Chron.adapter middle rest).
Proof.
  revert s. induction first as [|command tail IH]; intro s; [reflexivity|].
  cbn [app X.run]. destruct (X.next Chron.adapter s command) as [middle|]; [exact (IH middle)|reflexivity].
Qed.

Lemma chronological_run_cons s command middle rest after :
  X.next Chron.adapter s command = Some middle -> X.run Chron.adapter middle rest = Some after ->
  X.run Chron.adapter s (command :: rest) = Some after.
Proof. intros Step Run. cbn [X.run]. now rewrite Step. Qed.

Lemma ordinary_accepted_projects_exact_chronological_step s event after :
  PublicationReplay.next s (PublicationReplay.Ordinary event) = Some after ->
  X.next Chron.adapter (PublicationReplay.timeline s) event = Some (PublicationReplay.timeline after).
Proof.
  intro Accepted. apply PublicationReplay.next_is_validated_candidate in Accepted as [Candidate _].
  cbn [PublicationReplay.candidate] in Candidate.
  destruct (PublicationReplay.ordinary_allowed s event); [|discriminate].
  destruct (X.next Chron.adapter (PublicationReplay.timeline s) event) as [forwarded|] eqn:Step; [|discriminate].
  cbn [D.then_check] in Candidate. injection Candidate as <-. reflexivity.
Qed.

Theorem accepted_publication_step_expands_to_actual_chronology s command after :
  PublicationReplay.next s command = Some after ->
  X.run Chron.adapter (PublicationReplay.timeline s) (expansion s command) = Some (PublicationReplay.timeline after).
Proof.
  intro Accepted.
  destruct command as [event|watch lane provider schema|watch draft id parent work scope lane provider projection
    |scope work watch draft id lane provider member|scope watch draft id].
  - apply ordinary_accepted_projects_exact_chronological_step in Accepted.
    cbn [expansion]. eapply chronological_run_cons; [exact Accepted|reflexivity].
  - apply PublicationReplay.next_is_validated_candidate in Accepted as [Candidate _].
    cbn [PublicationReplay.candidate] in Candidate.
    destruct (PublicationReplay.immediately_derived s) as [[prior [service generation]]|]; [|discriminate].
    apply D.guarded_accept in Candidate as [_ ->]. reflexivity.
  - apply PublicationReplay.accepted_open_joins_exact_draft_call_and_scope_fork in Accepted as
      (_ & pinned & Pin & Fork & _).
    cbn [expansion]. eapply chronological_run_cons; [exact Pin|].
    eapply chronological_run_cons; [exact Fork|reflexivity].
  - apply PublicationReplay.accepted_member_uses_only_exact_pinned_publication in Accepted as
      (l & _ & Scope & _ & _ & _ & _ & _ & _ & _ & _ & Step & _).
    cbn [expansion]. rewrite Scope. eapply chronological_run_cons; [exact Step|reflexivity].
  - apply PublicationReplay.accepted_close_joins_local_drain_outer_ack_and_exact_draft_ack in Accepted as
      (_ & drained & acknowledged & _ & _ & _ & _ & Drain & Ack & Retire & _).
    cbn [expansion]. eapply chronological_run_cons; [exact Drain|].
    eapply chronological_run_cons; [exact Ack|].
    eapply chronological_run_cons; [exact Retire|reflexivity].
Qed.

Definition accepted_fragment s command (accepted : bool) : Word :=
  if accepted then expansion s command else [].

Lemma refused_publication_step_stutters s command after :
  PublicationReplay.replay_one s command = (false, after) ->
  after = s /\ accepted_fragment s command false = [].
Proof.
  unfold PublicationReplay.replay_one. destruct (PublicationReplay.next s command);
    [discriminate|now intros [= <-]].
Qed.

Lemma wrapper_replay_one_expands s command accepted after :
  PublicationReplay.replay_one s command = (accepted, after) ->
  X.run Chron.adapter (PublicationReplay.timeline s) (accepted_fragment s command accepted) = Some (PublicationReplay.timeline after).
Proof.
  unfold PublicationReplay.replay_one. destruct (PublicationReplay.next s command) as [next|] eqn:Step; intros [= <- <-];
    [exact (accepted_publication_step_expands_to_actual_chronology _ _ _ Step)|reflexivity].
Qed.

Record ExpandedTrace := expanded_trace {
  replies : list bool;
  word : Word;
  endpoint : PublicationReplay.State
}.

Fixpoint expand_replay s commands :=
  match commands with
  | [] => expanded_trace [] [] s
  | command :: rest =>
      let '(accepted, next) := PublicationReplay.replay_one s command in
      let trace := expand_replay next rest in
      expanded_trace (accepted :: replies trace)
        (accepted_fragment s command accepted ++ word trace) (endpoint trace)
  end.

Theorem expanded_replay_is_exact_chronological_execution s commands :
  let trace := expand_replay s commands in
  X.run Chron.adapter (PublicationReplay.timeline s) (word trace) = Some (PublicationReplay.timeline (endpoint trace)).
Proof.
  revert s. induction commands as [|command rest IH]; intro s; [reflexivity|].
  cbn [expand_replay]. destruct (PublicationReplay.replay_one s command) as [accepted after] eqn:Step.
  cbn [word endpoint]. rewrite chronological_run_app, (wrapper_replay_one_expands _ _ _ _ Step).
  exact (IH after).
Qed.

Definition ordinary_fragment (command : PublicationReplay.Command) : Word :=
  match command with PublicationReplay.Ordinary event => [event] | _ => [] end.

Fixpoint accepted_ordinary_word (commands : list PublicationReplay.Command) (outcomes : list bool) : Word :=
  match commands, outcomes with
  | command :: rest, accepted :: replies =>
      (if accepted then ordinary_fragment command else []) ++ accepted_ordinary_word rest replies
  | _, _ => []
  end.

Inductive bookkeeping : @X.Command J.Command -> Prop :=
| managed_call watch draft id : bookkeeping (reactive watch draft (M.Call id))
| managed_ack watch draft id : bookkeeping (reactive watch draft (M.Ack id))
| fork_scope parent work scope : bookkeeping (outer (D.LocalScope parent work scope))
| bare_member scope lane provider work : bookkeeping (local scope (I.StartCall lane provider work))
| projected_member scope lane provider work alias member :
    bookkeeping (X.Lifecycle (J.ProjectedStartCall scope lane provider work alias member))
| drained_scope scope : bookkeeping (local scope I.Acknowledge)
| detach_scope scope : bookkeeping (outer (D.Ack scope)).

Section NeutralObservation.
  Context {Report : Type}.
  Variable observe : @X.Command J.Command -> list Report.
  Hypothesis bookkeeping_is_invisible : forall event, bookkeeping event -> observe event = [].

  Lemma publication_expansion_preserves_neutral_observation s command accepted :
    flat_map observe (accepted_fragment s command accepted) =
    flat_map observe (if accepted then ordinary_fragment command else []).
  Proof.
    destruct accepted; [|reflexivity].
    destruct command as [ event | watch lane provider members
      | watch draft leased parent work scope lane provider projection
      | scope work watch draft leased lane provider member | scope watch draft leased ];
      cbn [accepted_fragment expansion ordinary_fragment flat_map]; try reflexivity.
    - now rewrite (bookkeeping_is_invisible _ (managed_call watch draft leased)),
        (bookkeeping_is_invisible _ (fork_scope parent work scope)).
    - destruct (D.get (PublicationReplay.scopes s) scope) as [l|]; [|reflexivity].
      unfold PublicationReplay.member_command. destruct (PublicationReplay.lease_projection l) as [alias|]; cbn [flat_map].
      + now rewrite (bookkeeping_is_invisible _ (projected_member scope (PublicationReplay.lease_lane l)
          (PublicationReplay.lease_provider l) work alias member)).
      + change (observe (local scope (I.StartCall (PublicationReplay.lease_lane l) (PublicationReplay.lease_provider l) work)) ++ [] = []).
        now rewrite (bookkeeping_is_invisible _ (bare_member scope (PublicationReplay.lease_lane l)
          (PublicationReplay.lease_provider l) work)).
    - now rewrite (bookkeeping_is_invisible _ (drained_scope scope)),
        (bookkeeping_is_invisible _ (detach_scope scope)), (bookkeeping_is_invisible _ (managed_ack watch draft leased)).
  Qed.

  Theorem expanded_replay_preserves_neutral_observation s commands :
    let trace := expand_replay s commands in
    flat_map observe (word trace) = flat_map observe (accepted_ordinary_word commands (replies trace)).
  Proof.
    revert s. induction commands as [|command rest IH]; intro s; [reflexivity|].
    cbn [expand_replay]. destruct (PublicationReplay.replay_one s command) as [accepted after].
    cbn [word replies accepted_ordinary_word].
    now rewrite !flat_map_app, publication_expansion_preserves_neutral_observation, IH.
  Qed.
End NeutralObservation.

End ExpandedPublication.
Print Assumptions ExpandedPublication.accepted_publication_step_expands_to_actual_chronology.
Print Assumptions ExpandedPublication.refused_publication_step_stutters.
Print Assumptions ExpandedPublication.expanded_replay_is_exact_chronological_execution.
Print Assumptions ExpandedPublication.expanded_replay_preserves_neutral_observation.
