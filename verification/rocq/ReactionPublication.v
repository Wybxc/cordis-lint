(** Evaluate the publication guards against the actual joined and managed
    rows. Execute their transitions on the reaction timeline. *)
From Stdlib Require Import List Bool PeanoNat.
Require JointLifecycle ReactionReplay ReactionChronology.
Import ListNotations.

Module ReactionPublication.
Module P := JointLifecycle.PublicationReplay.
Module X := P.X.
Module J := P.J.
Module D := P.D.
Module M := X.M.
Module R := ReactionChronology.ReactionChron.
Module A := ReactionReplay.ReactionCheck.

Local Notation "'let?' x ':=' a 'in' b" :=
  (D.then_check a (fun x => b)) (at level 10, x name, a at level 100, b at level 200).

Definition Timeline := @X.State A.State.
Definition timeline_command := @X.Command A.Command.

Record State := state {
  timeline : Timeline;
  schemas : D.Map P.Schema;
  scopes : D.Map P.Lease;
  immediately_derived : option (nat * (nat * nat))
}.

Definition initial := state R.initial [] [] None.
Definition joined s := A.joined (X.base (timeline s)).
Definition direct s := J.direct (joined s).

Definition project_timeline (t : Timeline) : P.Timeline :=
  X.state (A.joined (X.base t)) (X.positions t) (X.payloads t) (X.intents t)
    (X.managed t) (X.frame t).

Definition project s := P.state (project_timeline (timeline s)) (schemas s)
  (scopes s) (immediately_derived s).

Inductive Command :=
| Ordinary (event : timeline_command)
| LeaseEvent (event : P.Command).

Definition lift_timeline (event : @X.Command J.Command) : timeline_command :=
  match event with
  | X.Lifecycle raw => X.Lifecycle (A.Ordinary raw)
  | X.OwnData owner token target data grant => X.OwnData owner token target data grant
  | X.DeriveProvide owner output watch sources => X.DeriveProvide owner output watch sources
  | X.StartSweep => X.StartSweep
  | X.VisibilityBegin cut => X.VisibilityBegin cut
  | X.VisibilityEnd => X.VisibilityEnd
  | X.Announce announcement => X.Announce announcement
  | X.AttemptInput watch revision draft values => X.AttemptInput watch revision draft values
  | X.Reactive action => X.Reactive action
  end.

Definition lift (event : P.Command) : Command :=
  match event with
  | P.Ordinary raw => Ordinary (lift_timeline raw)
  | _ => LeaseEvent event
  end.

Definition project_event (event : timeline_command) : option (@X.Command J.Command) :=
  match event with
  | X.Lifecycle (A.Ordinary raw) => Some (X.Lifecycle raw)
  | X.Lifecycle (A.DeclareReactions _ _ | A.AttachReaction _ _ _ _ _ _) => None
  | X.OwnData owner token target data grant => Some (X.OwnData owner token target data grant)
  | X.DeriveProvide owner output watch sources => Some (X.DeriveProvide owner output watch sources)
  | X.StartSweep => Some X.StartSweep
  | X.VisibilityBegin cut => Some (X.VisibilityBegin cut)
  | X.VisibilityEnd => Some X.VisibilityEnd
  | X.Announce announcement => Some (X.Announce announcement)
  | X.AttemptInput watch revision draft values => Some (X.AttemptInput watch revision draft values)
  | X.Reactive action => Some (X.Reactive action)
  end.

Definition physical (t : Timeline) (command : J.Command) :=
  R.next t (X.Lifecycle (A.Ordinary command)).

Definition draft_event (t : Timeline) watch draft event :=
  R.next t (X.Reactive (M.DraftEventAt watch draft event)).

Definition ordinary_allowed s event :=
  match project_event event with
  | Some original => P.ordinary_allowed (project s) original
  | None => true
  end.

Definition new_derivation event :=
  match project_event event with Some original => P.attached_derive original | None => None end.

Definition candidate s command :=
  let t := timeline s in
  let prior := project s in
  match command with
  | Ordinary event =>
      if ordinary_allowed s event then
        let? after := (R.next t event) in
        Some (state after (schemas s) (scopes s) (new_derivation event))
      else None
  | LeaseEvent event =>
      match event with
      | P.Ordinary _ => None
      | P.DeclarePublication _ _ _ _ =>
          (* A schema declaration does not execute a timeline transition. *)
          let? declared := (P.candidate prior event) in
          Some (state t (P.schemas declared) (P.scopes declared) (P.immediately_derived declared))
      | P.OpenPublication watch draft id parent work scope lane provider projection =>
          let? _ := (P.opened_from prior parent watch lane provider projection) in
          let? pinned := (draft_event t watch draft (M.Call id)) in
          let? forked := (physical pinned (J.Lifecycle (D.LocalScope parent work scope))) in
          Some (state forked (schemas s)
            (D.put (scopes s) scope (P.lease watch draft id parent work lane provider projection)) None)
      | P.StartPublicationMember scope work watch draft id lane provider member =>
          let? l := (D.get (scopes s) scope) in
          let? schema := (D.get (schemas s) watch) in
          if P.receipt_matches l watch draft id && Nat.eqb lane (P.lease_lane l) &&
            Nat.eqb provider (P.lease_provider l) && P.live_lease (P.timeline prior) scope l &&
            D.member member (P.output_members schema) then
            let? after := (physical t (P.member_command scope work l member)) in
            Some (state after (schemas s) (scopes s) None)
          else None
      | P.ClosePublication scope watch draft id =>
          let? l := (D.get (scopes s) scope) in
          if P.receipt_matches l watch draft id && P.live_lease (P.timeline prior) scope l then
            let? drained := (physical t (J.Local scope P.I.Acknowledge)) in
            let? acknowledged := (physical drained (J.Lifecycle (D.Ack scope))) in
            let? released := (draft_event acknowledged watch draft (M.Ack id)) in
            Some (state released (schemas s) (D.drop (scopes s) scope) None)
          else None
      end
  end.

Definition next s command :=
  let? after := (candidate s command) in D.guarded (P.live_scopes (project after)) after.

Lemma project_lift_event event : project_event (lift_timeline event) = Some event.
Proof. now destruct event. Qed.

Lemma accepted_candidate_checks_actual_scopes s command after :
  next s command = Some after ->
  candidate s command = Some after /\ P.live_scopes (project after) = true.
Proof.
  unfold next. destruct (candidate s command) as [target|] eqn:Candidate;
    cbn [D.then_check]; [|discriminate].
  intro Accepted. apply D.guarded_accept in Accepted as [Scopes ->]. auto.
Qed.

Theorem accepted_scope_has_actual_draft_and_subject_pins s command after scope lease :
  next s command = Some after -> D.get (scopes after) scope = Some lease ->
  exists draft call,
    P.managed_draft (project_timeline (timeline after)) lease = Some draft /\
    In (P.lease_id lease) (M.calls draft) /\
    D.get (D.calls (direct after)) scope = Some call /\
    D.get (D.captured_view call) (P.lease_lane lease) = Some (P.lease_provider lease) /\
    In (P.lease_provider lease) (D.pins call) /\
    D.get (J.child_parents (J.linkage (J.lifecycle (joined after)))) scope =
      Some (P.parent_call lease, P.parent_work lease).
Proof.
  intros Accepted Found.
  apply accepted_candidate_checks_actual_scopes in Accepted as [_ Live].
  pose proof (P.tracked_scope_satisfies_pin_checks _ _ _ Live Found) as Held.
  change (P.live_lease (project_timeline (timeline after)) scope lease = true) in Held.
  unfold P.live_lease in Held. apply andb_true_iff in Held as [Draft Scope].
  unfold P.draft_hold in Draft.
  destruct (P.managed_draft (project_timeline (timeline after)) lease) as [draft|] eqn:At;
    [|discriminate]. apply D.member_spec in Draft.
  let joint := constr:(joined after) in
  change (match D.get (D.calls (direct after)) scope,
    P.I.invocations (P.C.model (J.invocation (J.lifecycle joint))) scope,
    P.I.invocations (P.C.model (J.invocation (J.lifecycle joint))) (P.parent_call lease) with
  | Some call, Some (view, local), Some (_, parent) =>
      J.inherited_scope_matches call view && P.C.liveb local &&
      P.nat_at (D.get (D.captured_view call) (P.lease_lane lease)) (P.lease_provider lease) &&
      D.member (P.lease_provider lease) (D.pins call) &&
      P.C.lookup_matches bool_dec (nth_error (P.I.running_work parent) (P.parent_work lease)) true &&
      P.exact_link joint scope lease
  | _, _, _ => false
  end = true) in Scope.
  destruct (D.get (D.calls (direct after)) scope) as [call|] eqn:Call; [|discriminate].
  destruct (P.I.invocations _ scope) as [[view local]|]; [|discriminate].
  destruct (P.I.invocations _ (P.parent_call lease)) as [[parent_view actor]|]; [|discriminate].
  rewrite !andb_true_iff in Scope. destruct Scope as [[[[[_ _] Binding] Pins] _] Link].
  unfold P.nat_at in Binding. apply P.C.lookup_matches_spec in Binding.
  apply D.member_spec in Pins.
  unfold P.exact_link in Link.
  destruct (D.get (J.child_parents _) scope) as [[actor_id work]|] eqn:Parent; [|discriminate].
  apply andb_true_iff in Link as [Actor Work].
  apply Nat.eqb_eq in Actor as ->. apply Nat.eqb_eq in Work as ->. now exists draft, call.
Qed.
End ReactionPublication.

Print Assumptions ReactionPublication.project_lift_event.
Print Assumptions ReactionPublication.accepted_scope_has_actual_draft_and_subject_pins.
