(** Joins the direct scheduler and invocation lifetime on one event stream.
    Owners, provider generations, and readiness come from the direct checker. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
Require Import DirectLifecycle InvocationLifetime InvocationReplay.
Import ListNotations.

Module JointReplay.
Module D := DirectReplay.
Module I := Invocation.
Module C := Checker.

Local Notation "'let?' x ':=' value 'in' body" :=
  (D.then_check value (fun x => body))
  (at level 10, x name, value at level 100, body at level 200).

Record Work := work {
  service : nat;
  generation : nat;
  route : option nat
}.
Record Links := links {
  provider_work : D.Map (D.Map Work);
  route_parents : D.Map (nat * nat);
  child_parents : D.Map (nat * nat)
}.
Record State := state {
  base : D.State;
  invocation : C.CheckedState;
  resource_authority : D.Map (list nat);
  linkage : Links
}.
Definition initial := state D.initial C.start [] (links [] [] []).

Inductive Command :=
| Lifecycle (command : D.Command)
| Declare (component : nat) (row : D.Declaration) (resources : list nat)
| Route (request : nat) (caller work : option nat) (service : nat)
    (mode : D.RouteMode) (result : D.RouteResult) (generation : option nat)
| Local (call : nat) (action : I.LocalAction)
| JointComplete.

Definition authority s g :=
  let? e := (D.episode_at (base s) g) in
  let? owner := (D.instance_of (base s) e) in
  D.get (resource_authority s) (D.component owner).

Definition primary_pins (call : D.Call) :=
  D.handler_owner call :: D.registry_generation call :: map snd (D.captured_view call).

Definition snapshot s (call : D.Call) :=
  let? resources := (authority s (D.handler_owner call)) in
  let ancestors := filter (fun g => negb (D.member g (primary_pins call))) (D.pins call) in
  Some (I.capture (D.handler_owner call) (D.registry_generation call)
    (D.captured_view call) ancestors resources).

Definition no_dispatch (_ : I.State) (_ : nat) : option I.Snapshot := None.
Definition resolve request (view : I.Snapshot) (_ : I.State) id :=
  if Nat.eqb id request then Some view else None.

(** Invocation holders are checked independently by the invocation overlay.
    This predicate contains the base journal, worker, and child guards. *)
Definition base_ready d g :=
  exists e, D.episode_at d g = Some e /\ D.phase e = D.Cleaning /\
    D.journal e = [] /\ D.claimed e = None /\ D.startup_pending e = false /\
    ~ D.direct_dependent d g /\ D.child_instances d g = [].

Definition base_readyb d (_ : I.State) g :=
  match D.episode_at d g with
  | Some e => D.cleaning e && D.both_empty e &&
      negb (D.dependent_held d g) && negb (D.nonempty (D.child_instances d g))
  | None => false
  end.
Definition checked d := C.next no_dispatch (base_readyb d).

Definition phase_is i g phase :=
  C.matches C.generation_eq_dec (I.generation_phase (C.model i) g) phase.

Fixpoint close_published d generations i :=
  match generations with
  | [] => Some i
  | g :: rest =>
      let? closed := (if D.active_id d g then checked d i (I.CloseGeneration g)
        else D.guarded (phase_is i g I.Unpublished) i) in
      close_published d rest closed
  end.

Definition finish_published d g i :=
  match I.generation_phase (C.model i) g with
  | I.Unpublished => Some i
  | I.Closing => checked d i (I.DisposeGeneration g)
  | _ => None
  end.

Definition work_of l caller ticket :=
  let? jobs := (D.get (provider_work l) caller) in D.get jobs ticket.
Definition store_work l caller ticket value :=
  let old := match D.get (provider_work l) caller with Some jobs => jobs | None => [] end in
  links (D.put (provider_work l) caller (D.put old ticket value))
    (route_parents l) (child_parents l).
Definition drop_work l caller ticket :=
  let remaining := match D.get (provider_work l) caller with
    | Some jobs => D.drop jobs ticket | None => [] end in
  links (D.put (provider_work l) caller remaining) (route_parents l) (child_parents l).
Definition link_route l request caller ticket job :=
  let updated := store_work l caller ticket (work (service job) (generation job) (Some request)) in
  links (provider_work updated) (D.put (route_parents l) request (caller, ticket)) (child_parents l).
Definition close_route l request :=
  links (provider_work l) (D.drop (route_parents l) request) (child_parents l).
Definition link_child l request call :=
  match D.get (route_parents l) request with
  | Some parent => links (provider_work l) (route_parents l) (D.put (child_parents l) call parent)
  | None => l
  end.
Definition drop_child l call :=
  links (provider_work l) (route_parents l) (D.drop (child_parents l) call).

Definition child_work l caller ticket :=
  existsb (fun '(_, (parent, work_ticket)) => Nat.eqb parent caller && Nat.eqb work_ticket ticket)
    (child_parents l).

Definition drained_work l caller ticket :=
  negb (child_work l caller ticket) &&
  match work_of l caller ticket with
  | Some job =>
      match route job with
      | Some request => negb (D.has (route_parents l) request)
      | None => true
      end
  | None => true
  end.

Definition advance_work l call action :=
  match action with
  | I.StartCall service generation ticket =>
      Some (store_work l call ticket (work service generation None))
  | I.FinishWork ticket => D.guarded (drained_work l call ticket) (drop_work l call ticket)
  | _ => Some l
  end.

Definition bind_route l request caller ticket name provider :=
  match caller, ticket with
  | None, None => Some l
  | Some caller_id, Some work_ticket =>
      let? job := (work_of l caller_id work_ticket) in
      match route job, provider with
      | None, Some g =>
          D.guarded (Nat.eqb (service job) name && Nat.eqb (generation job) g)
            (link_route l request caller_id work_ticket job)
      | _, _ => None
      end
  | _, _ => None
  end.

Definition scope_closed i call :=
  match I.invocations (C.model i) call with
  | Some (_, status) => C.matches C.phase_eq_dec (I.phase status) I.Acknowledged
  | None => false
  end.

Definition declare s c row resources :=
  let? d := (D.next (base s) (D.Declare c row)) in
  D.guarded (D.unique_ids resources)
    (state d (invocation s) (D.put (resource_authority s) c resources) (linkage s)).

Definition start_route s request caller ticket name mode decision provider :=
  let? d := (D.next (base s) (D.Route request caller name mode decision provider)) in
  let? l := (bind_route (linkage s) request caller ticket name provider) in
  Some (state d (invocation s) (resource_authority s) l).

Definition admit s d request call :=
  let? admitted := (D.get (D.calls d) call) in
  let? view := (snapshot s admitted) in
  let? i := (C.next (resolve request view) (base_readyb (base s)) (invocation s) (I.Admit call request)) in
  Some (state d i (resource_authority s) (link_child (linkage s) request call)).

Definition local_next s call action :=
  match D.active_batch (D.routing_state (base s)) with
  | Some _ => None
  | None =>
      if D.has (D.calls (base s)) call then
        let? l := (advance_work (linkage s) call action) in
        let? i := (checked (base s) (invocation s) (I.Perform call action)) in
        Some (state (base s) i (resource_authority s) l)
      else None
  end.

Definition with_base s d := state d (invocation s) (resource_authority s) (linkage s).
Definition with_invocation s d i := state d i (resource_authority s) (linkage s).

Definition lifecycle_next s command :=
  match command with
  | D.Declare _ _ | D.Route _ _ _ _ _ _ => None
  | _ =>
      let? d := (D.next (base s) command) in
      match command with
      | D.Publish g =>
          let? i := (checked (base s) (invocation s) (I.PublishGeneration g)) in
          Some (with_invocation s d i)
      | D.Close _ generations =>
          let? i := (close_published (base s) generations (invocation s)) in
          Some (with_invocation s d i)
      | D.Finish g =>
          let? i := (finish_published (base s) g (invocation s)) in
          Some (with_invocation s d i)
      | D.CallEvent request call _ _ _ _ => admit s d request call
      | D.RouteEnd request _ =>
          Some (state d (invocation s) (resource_authority s) (close_route (linkage s) request))
      | D.Ack call =>
          D.guarded (scope_closed (invocation s) call)
            (state d (invocation s) (resource_authority s) (drop_child (linkage s) call))
      | _ => Some (with_base s d)
      end
  end.

Definition complete s :=
  let? d := (D.next (base s) D.RoutingComplete) in
  D.guarded (negb (D.nonempty (D.calls d))) (with_base s d).

Definition next s command :=
  match command with
  | Lifecycle action => lifecycle_next s action
  | Declare c row resources => declare s c row resources
  | Route request caller ticket name mode decision provider =>
      start_route s request caller ticket name mode decision provider
  | Local call action => local_next s call action
  | JointComplete => complete s
  end.

Definition replay_one s command :=
  match next s command with Some after => (true, after) | None => (false, s) end.

Lemma nonempty_false {A} (rows : list A) :
  D.nonempty rows = false <-> rows = [].
Proof. destruct rows; intuition discriminate. Qed.

Lemma base_readyb_spec d i g :
  base_readyb d i g = true <-> base_ready d g.
Proof.
  unfold base_readyb, base_ready.
  destruct (D.episode_at d g) as [e|]; [|split; [discriminate | intros (e & Impossible & _); discriminate]].
  unfold D.both_empty, D.journal_empty.
  rewrite !andb_true_iff, !negb_true_iff, !nonempty_false.
  assert (Phase : D.cleaning e = true <-> D.phase e = D.Cleaning)
    by (unfold D.cleaning; destruct (D.phase e); intuition discriminate).
  assert (Claim : D.no_claim e = true <-> D.claimed e = None)
    by (unfold D.no_claim; destruct (D.claimed e); intuition discriminate).
  assert (NoDep : D.dependent_held d g = false <-> ~ D.direct_dependent d g).
  { split.
    - intros Empty Held; apply D.dependent_spec in Held; congruence.
    - intros Empty. destruct (D.dependent_held d g) eqn:Held; [|reflexivity].
      apply D.dependent_spec in Held; contradiction. }
  rewrite Phase, Claim, NoDep.
  split.
  - intros Guard. exists e; intuition.
  - intros (episode & Equal & Facts). inversion Equal; now subst episode; intuition.
Qed.

Lemma checked_transition d resolver before action after :
  C.covers before ->
  C.next resolver (base_readyb d) before action = Some after ->
  I.step resolver (fun _ => base_ready d) (C.model before) action (C.model after) /\ C.covers after.
Proof.
  intros Cover Accepted.
  apply C.next_sound in Accepted as [Transition After]; [|exact Cover].
  split; [|exact After].
  destruct Transition; econstructor; try eassumption.
  match goal with Ready : base_readyb _ _ _ = true |- _ => now apply base_readyb_spec in Ready end.
Qed.

Theorem direct_finish_proves_invocation_readiness d d' g :
  D.next d (D.Finish g) = Some d' ->
  base_ready d g /\ ~ D.direct_invocation_holder d g /\ D.episode_at d' g = None.
Proof.
  intros Finished. apply D.finish_removes_only_unheld_empty_generation in Finished
    as (e & Episode & Phase & Journal & Claim & Pending & Dependent & Invocation & Children & Removed).
  split; [|tauto]. exists e; tauto.
Qed.

Lemma primary_pins_in_call d owner provider e g :
  In g (owner :: provider :: map snd (D.merged_view owner e)) ->
  In g (D.call_pins d owner provider e).
Proof.
  intros Primary. unfold D.call_pins. rewrite nodup_In.
  apply in_flat_map. exists g; split; [exact Primary|].
  cbn [D.lineage]; now left.
Qed.

Lemma derived_snapshot_has_exact_pins d owner provider e allowed :
  let view := D.merged_view owner e in
  let needed := D.call_pins d owner provider e in
  let ancestors := filter (fun g => negb (D.member g (owner :: provider :: map snd view))) needed in
  Permutation (I.pins (I.capture owner provider view ancestors allowed)) needed.
Proof.
  cbn zeta. unfold I.pins. cbn [I.owner_generation I.registry_generation I.provider_view I.ancestor_generations].
  apply NoDup_Permutation.
  - apply NoDup_nodup.
  - apply NoDup_nodup.
  - intro g.
    set (primary := owner :: provider :: map snd (D.merged_view owner e)).
    change (In g (nodup Nat.eq_dec (primary ++
      filter (fun p => negb (D.member p primary)) (D.call_pins d owner provider e))) <->
      In g (D.call_pins d owner provider e)).
    rewrite nodup_In, in_app_iff, filter_In, negb_true_iff, D.member_false_spec.
    split.
    + intros [Primary|[Pinned _]]; [now apply primary_pins_in_call | exact Pinned].
    + intros Pinned.
      destruct (in_dec Nat.eq_dec g (owner :: provider :: map snd (D.merged_view owner e)));
        [now left | now right].
Qed.

Theorem joint_admit_derives_exact_snapshot s after request id owner provider token reported :
  C.covers (invocation s) ->
  next s (Lifecycle (D.CallEvent request id owner provider token reported)) = Some after ->
  exists e allowed view,
    D.episode_at (base s) owner = Some e /\ authority s owner = Some allowed /\
    I.owner_generation view = owner /\ I.registry_generation view = provider /\
    I.provider_view view = D.merged_view owner e /\ I.permitted_resources view = allowed /\
    Permutation (I.pins view) reported /\
    I.step (resolve request view) (fun _ => base_ready (base s))
      (C.model (invocation s)) (I.Admit id request) (C.model (invocation after)).
Proof.
  intros Cover. cbn [next lifecycle_next].
  destruct (D.next (base s) (D.CallEvent request id owner provider token reported)) as [d|] eqn:Base;
    [|discriminate].
  cbn [D.then_check]. unfold admit.
  assert (Open : exists b, D.active_batch (D.routing_state (base s)) = Some b).
  { move Base at bottom. revert Base. cbn [D.next]. unfold D.admit_routed_call.
    destruct (D.active_batch (D.routing_state (base s))) as [b|]; [eauto|discriminate]. }
  destruct Open as [b Batch].
  pose proof (D.routed_admission_consumes_exact_head _ _ _ _ _ _ _ _ _ Batch Base)
    as (entry & rest & e & _ & _ & _ & _ & _ & _ & _ & Episode & _ & Pins & _ & Recorded).
  rewrite Recorded. cbn [D.then_check]. unfold snapshot.
  unfold primary_pins.
  cbn [D.handler_owner D.registry_generation D.captured_view D.pins].
  destruct (authority s owner) as [allowed|] eqn:Resources; [|discriminate].
  cbn [D.then_check].
  set (view := I.capture owner provider (D.merged_view owner e)
    (filter (fun g => negb (D.member g (owner :: provider :: map snd (D.merged_view owner e))))
      (D.call_pins (base s) owner provider e)) allowed).
  fold view.
  destruct (C.next (resolve request view) (base_readyb (base s)) (invocation s) (I.Admit id request))
    as [i|] eqn:Overlay; [|discriminate].
  cbn [D.then_check]. intros Equal; inversion Equal; subst after.
  apply checked_transition in Overlay as [Step _]; [|exact Cover].
  exists e, allowed, view. repeat split; try assumption.
  transitivity (D.call_pins (base s) owner provider e).
  - unfold view. apply derived_snapshot_has_exact_pins.
  - now apply Permutation_sym.
Qed.

Theorem joint_finish_derives_readiness s after g :
  C.covers (invocation s) ->
  next s (Lifecycle (D.Finish g)) = Some after ->
  base_ready (base s) g /\ ~ D.direct_invocation_holder (base s) g /\
  D.episode_at (base after) g = None /\
  (I.generation_phase (C.model (invocation s)) g = I.Unpublished /\ invocation after = invocation s \/
   I.step no_dispatch (fun _ => base_ready (base s))
     (C.model (invocation s)) (I.DisposeGeneration g) (C.model (invocation after))).
Proof.
  intros Cover. cbn [next lifecycle_next].
  destruct (D.next (base s) (D.Finish g)) as [d|] eqn:Finished; [|discriminate].
  apply direct_finish_proves_invocation_readiness in Finished as (Ready & Unheld & Gone).
  cbn [D.then_check]. unfold finish_published.
  destruct (I.generation_phase (C.model (invocation s)) g) eqn:Phase;
    try discriminate.
  - intros Equal; inversion Equal; subst after. cbn [with_invocation base invocation]. repeat split; try assumption. now left.
  - destruct (checked (base s) (invocation s) (I.DisposeGeneration g)) as [i|] eqn:Disposed;
      [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst after.
    unfold checked in Disposed. apply checked_transition in Disposed as [Step _]; [|exact Cover].
    cbn [with_invocation base invocation]. repeat split; try assumption. now right.
Qed.

Theorem joint_publish_uses_same_generation s after g :
  C.covers (invocation s) ->
  next s (Lifecycle (D.Publish g)) = Some after ->
  D.next (base s) (D.Publish g) = Some (base after) /\
  I.step no_dispatch (fun _ => base_ready (base s))
    (C.model (invocation s)) (I.PublishGeneration g) (C.model (invocation after)).
Proof.
  intros Cover. cbn [next lifecycle_next].
  destruct (D.next (base s) (D.Publish g)) as [d|]; [|discriminate].
  cbn [D.then_check].
  destruct (checked (base s) (invocation s) (I.PublishGeneration g)) as [i|] eqn:Published;
    [|discriminate].
  cbn [D.then_check]. intros Equal; inversion Equal; subst after. split; [reflexivity|].
  unfold checked in Published. now apply checked_transition in Published as [? _].
Qed.

Lemma close_published_sound d members i target :
  C.covers i ->
  close_published d members i = Some target ->
  I.execution no_dispatch (fun _ => base_ready d) (C.model i)
    (map I.CloseGeneration (filter (D.active_id d) members)) (C.model target) /\ C.covers target.
Proof.
  revert i. induction members as [|g rest IH]; intros i Cover; cbn [close_published filter map].
  - intros Equal; inversion Equal; subst target. split; [constructor | exact Cover].
  - destruct (D.active_id d g).
    + cbn [map]. destruct (checked d i (I.CloseGeneration g)) as [closed|] eqn:Closed;
        [|discriminate].
      cbn [D.then_check]. intros Remaining. unfold checked in Closed.
      apply checked_transition in Closed as [Step Cover']; [|exact Cover].
      apply (IH closed Cover') in Remaining as [Trace Covered]. split; [econstructor; eassumption|exact Covered].
    + unfold D.guarded. destruct (phase_is i g I.Unpublished); [|discriminate].
      cbn [D.then_check]. now apply IH.
Qed.

Theorem joint_close_projects_atomic_published_batch s after g members :
  C.covers (invocation s) ->
  next s (Lifecycle (D.Close g members)) = Some after ->
  Permutation members (D.closing_tree (base s) (S (length (D.instances (base s)))) g) /\
  I.execution no_dispatch (fun _ => base_ready (base s)) (C.model (invocation s))
    (map I.CloseGeneration (filter (D.active_id (base s)) members)) (C.model (invocation after)).
Proof.
  intros Cover. cbn [next lifecycle_next].
  destruct (D.next (base s) (D.Close g members)) as [d|] eqn:Base; [|discriminate].
  cbn [D.then_check].
  destruct (close_published (base s) members (invocation s)) as [i|] eqn:Closed; [|discriminate].
  cbn [D.then_check]. intros Equal; inversion Equal; subst after.
  apply D.atomic_close_checks_exact_tree in Base as [Tree _].
  apply close_published_sound in Closed as [Trace _]; [|exact Cover]. now split.
Qed.

Theorem scoped_route_requires_exact_provider_work s after request caller ticket name mode decision provider :
  next s (Route request (Some caller) (Some ticket) name mode decision provider) = Some after ->
  exists scope job,
    D.get (D.calls (base s)) caller = Some scope /\
    D.get (D.captured_view scope) name = provider /\
    work_of (linkage s) caller ticket = Some job /\
    route job = None /\ service job = name /\ provider = Some (generation job) /\
    D.get (route_parents (linkage after)) request = Some (caller, ticket) /\
    work_of (linkage after) caller ticket = Some (work name (generation job) (Some request)).
Proof.
  cbn [next]. unfold start_route, bind_route.
  destruct (D.next (base s) (D.Route request (Some caller) name mode decision provider)) as [d|] eqn:Base;
    [|discriminate].
  apply D.scoped_route_checks_captured_generation in Base as (scope & g & Scope & Bound & _ & -> & ->).
  cbn [D.then_check].
  destruct (work_of (linkage s) caller ticket) as [job|] eqn:Work; [|discriminate].
  cbn [D.then_check]. destruct (route job) eqn:Unlinked; [discriminate|].
  destruct (Nat.eqb (service job) name && Nat.eqb (generation job) g) eqn:Exact;
    [|discriminate].
  cbn [D.guarded D.then_check]. intros Equal; inversion Equal; subst after.
  rewrite andb_true_iff, !Nat.eqb_eq in Exact. destruct Exact as [Service Generation].
  exists scope, job. repeat split; try assumption.
  - now rewrite Generation.
  - cbn [linkage link_route route_parents]. apply D.get_put_same.
  - unfold work_of, link_route, store_work.
    cbn [linkage provider_work]. rewrite D.get_put_same. cbn [D.then_check]. rewrite D.get_put_same, Service.
    reflexivity.
Qed.

Theorem linked_call_records_exact_parent s after request id owner provider registration pins caller ticket :
  D.get (route_parents (linkage s)) request = Some (caller, ticket) ->
  next s (Lifecycle (D.CallEvent request id owner provider registration pins)) = Some after ->
  D.get (child_parents (linkage after)) id = Some (caller, ticket).
Proof.
  intros Linked. cbn [next lifecycle_next].
  destruct (D.next (base s) (D.CallEvent request id owner provider registration pins)) as [d|]; [|discriminate].
  cbn [D.then_check]. unfold admit.
  destruct (D.get (D.calls d) id) as [entry|]; [|discriminate].
  cbn [D.then_check]. destruct (snapshot s entry) as [view|]; [|discriminate].
  cbn [D.then_check].
  destruct (C.next (resolve request view) (base_readyb (base s)) (invocation s) (I.Admit id request));
    [|discriminate].
  cbn [D.then_check]. intros Equal; inversion Equal; subst after.
  cbn [linkage]. unfold link_child. rewrite Linked. apply D.get_put_same.
Qed.

Lemma accepted_local_checks_lifetime s after id action :
  C.covers (invocation s) ->
  next s (Local id action) = Some after ->
  base after = base s /\
  I.step no_dispatch (fun _ => base_ready (base s))
    (C.model (invocation s)) (I.Perform id action) (C.model (invocation after)) /\
  C.covers (invocation after).
Proof.
  intros Cover. cbn [next]. unfold local_next.
  destruct (D.active_batch (D.routing_state (base s))); [discriminate|].
  destruct (D.has (D.calls (base s)) id); [|discriminate].
  destruct (advance_work (linkage s) id action); [|discriminate].
  cbn [D.then_check].
  destruct (checked (base s) (invocation s) (I.Perform id action)) as [i|] eqn:Overlay; [|discriminate].
  cbn [D.then_check]. intros Equal; inversion Equal; subst after.
  unfold checked in Overlay. apply checked_transition in Overlay; [now split|exact Cover].
Qed.

Corollary scope_close_requires_drained_local_work s after id :
  C.covers (invocation s) ->
  next s (Local id I.Acknowledge) = Some after ->
  exists view status,
    I.invocations (C.model (invocation s)) id = Some (view, status) /\
    I.drained status /\ scope_closed (invocation after) id = true.
Proof.
  intros Cover Accepted. apply (accepted_local_checks_lifetime _ _ _ _ Cover) in Accepted as (_ & Step & _).
  inversion Step as [| | | |before invocation_id view status action updated At Live LocalStep];
    subst before invocation_id action.
  pose proof (I.acknowledgment_requires_drain _ _ _ LocalStep) as (Draining & Drained & Acknowledged).
  exists view, status. split; [exact At|]. split; [exact Drained|].
  unfold scope_closed.
  match goal with
  | Target : I.at_invocation _ _ _ _ = C.model (invocation after) |- _ => rewrite <- Target
  end.
  cbn [I.at_invocation I.invocations]. rewrite I.update_same.
  apply C.matches_spec. exact Acknowledged.
Qed.

Theorem outer_ack_requires_local_scope_closed s after id :
  next s (Lifecycle (D.Ack id)) = Some after ->
  exists view status,
    I.invocations (C.model (invocation s)) id = Some (view, status) /\
    I.phase status = I.Acknowledged /\
    D.get (D.calls (base after)) id = None /\
    D.get (child_parents (linkage after)) id = None.
Proof.
  cbn [next lifecycle_next].
  destruct (D.next (base s) (D.Ack id)) as [d|] eqn:Base; [|discriminate].
  cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [Closed ->].
  unfold scope_closed in Closed.
  destruct (I.invocations (C.model (invocation s)) id) as [[view status]|] eqn:At; [|discriminate].
  apply C.matches_spec in Closed. exists view, status. repeat split; try assumption.
  - cbn [D.next] in Base.
    destruct (D.active_batch (D.routing_state (base s))); [discriminate|].
    cbn [D.ordinary_next] in Base. apply D.guarded_accept in Base as [_ ->].
    cbn [base D.with_calls D.calls]. apply D.get_drop_same.
  - cbn [linkage drop_child child_parents]. apply D.get_drop_same.
Qed.

Theorem provider_work_finish_requires_no_linked_child s after caller ticket :
  next s (Local caller (I.FinishWork ticket)) = Some after ->
  forall child, D.get (child_parents (linkage s)) child <> Some (caller, ticket).
Proof.
  cbn [next]. unfold local_next.
  destruct (D.active_batch (D.routing_state (base s))); [discriminate|].
  destruct (D.has (D.calls (base s)) caller); [|discriminate].
  cbn [advance_work]. unfold drained_work.
  destruct (child_work (linkage s) caller ticket) eqn:Children; [discriminate|].
  intros _ child Link. apply D.get_recorded in Link.
  assert (Busy : child_work (linkage s) caller ticket = true).
  { unfold child_work. apply existsb_exists. exists (child, (caller, ticket)).
    split; [assumption|]. cbn; now rewrite !Nat.eqb_refl. }
  congruence.
Qed.

Theorem routed_work_finish_requires_closed_route s after caller ticket job request :
  work_of (linkage s) caller ticket = Some job -> route job = Some request ->
  next s (Local caller (I.FinishWork ticket)) = Some after ->
  D.get (route_parents (linkage s)) request = None.
Proof.
  cbn [next]. unfold local_next. intros Work Route.
  destruct (D.active_batch (D.routing_state (base s))); [discriminate|].
  destruct (D.has (D.calls (base s)) caller); [|discriminate].
  cbn [advance_work]. unfold drained_work. rewrite Work, Route.
  destruct (D.get (route_parents (linkage s)) request) eqn:Resolved; [|reflexivity].
  unfold D.has. rewrite Resolved, andb_false_r. discriminate.
Qed.

Theorem joint_complete_has_no_open_route_or_outer_call s after :
  next s JointComplete = Some after ->
  D.active_batch (D.routing_state (base s)) = None /\
  D.pending_routes (D.routing_state (base s)) = [] /\ D.calls (base s) = [] /\ after = s.
Proof.
  cbn [next]. unfold complete.
  destruct (D.next (base s) D.RoutingComplete) as [d|] eqn:Done; [|discriminate].
  apply D.routing_complete_has_no_open_work in Done as (Batch & Routes & ->).
  cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [Calls ->].
  apply negb_true_iff, nonempty_false in Calls.
  repeat split; try assumption. now destruct s.
Qed.

Definition lifetime_safe i := C.covers i /\ I.pins_present (C.model i).

Lemma accepted_invocation_step_is_safe d resolver before action after :
  lifetime_safe before ->
  C.next resolver (base_readyb d) before action = Some after ->
  lifetime_safe after.
Proof.
  intros [Cover Pins] Accepted. apply (checked_transition _ _ _ _ _ Cover) in Accepted as [Step Covered].
  split; [exact Covered|]. eapply I.no_early_disposal; eassumption.
Qed.

Lemma accepted_close_batch_is_safe d generations before after :
  lifetime_safe before -> close_published d generations before = Some after -> lifetime_safe after.
Proof.
  revert before. induction generations as [|g rest IH]; intros before Safe; cbn [close_published].
  - intros Equal; inversion Equal; now subst after.
  - destruct (D.active_id d g).
    + destruct (checked d before (I.CloseGeneration g)) as [closed|] eqn:Closed; [|discriminate].
      cbn [D.then_check]. apply IH. unfold checked in Closed. eauto using accepted_invocation_step_is_safe.
    + unfold D.guarded. destruct (phase_is before g I.Unpublished); [apply IH; exact Safe|discriminate].
Qed.

Lemma accepted_finish_is_safe d g before after :
  lifetime_safe before -> finish_published d g before = Some after -> lifetime_safe after.
Proof.
  intros Safe. unfold finish_published.
  destruct (I.generation_phase (C.model before) g); try discriminate.
  - intros Equal; inversion Equal; now subst after.
  - unfold checked. eauto using accepted_invocation_step_is_safe.
Qed.

Lemma accepted_admit_is_safe s d request id after :
  lifetime_safe (invocation s) -> admit s d request id = Some after -> lifetime_safe (invocation after).
Proof.
  intros Safe. unfold admit.
  destruct (D.get (D.calls d) id) as [call|]; [|discriminate].
  cbn [D.then_check]. destruct (snapshot s call) as [view|]; [|discriminate].
  cbn [D.then_check].
  destruct (C.next (resolve request view) (base_readyb (base s)) (invocation s) (I.Admit id request))
    as [i|] eqn:Admitted; [|discriminate].
  cbn [D.then_check]. intros Equal; inversion Equal; subst after. cbn [invocation].
  eauto using accepted_invocation_step_is_safe.
Qed.

Lemma accepted_lifecycle_is_safe s command after :
  lifetime_safe (invocation s) -> lifecycle_next s command = Some after ->
  lifetime_safe (invocation after).
Proof.
  intros Safe. destruct command; cbn [lifecycle_next]; try discriminate.
  all: match goal with
       | |- context [D.next _ ?command] => destruct (D.next (base s) command) as [d|]; [cbn [D.then_check]|discriminate]
       end.
  all: try solve [intros Equal; inversion Equal; subst after; exact Safe].
  - destruct (checked (base s) (invocation s) (I.PublishGeneration generation0))
      as [i|] eqn:Published; [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst after.
    cbn [with_invocation invocation]. unfold checked in Published.
    eauto using accepted_invocation_step_is_safe.
  - destruct (close_published (base s) newly_closed (invocation s)) as [i|] eqn:Closed; [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst after.
    cbn [with_invocation invocation]. eauto using accepted_close_batch_is_safe.
  - now apply accepted_admit_is_safe.
  - intros Accepted. apply D.guarded_accept in Accepted as [_ ->]. exact Safe.
  - destruct (finish_published (base s) generation0 (invocation s)) as [i|] eqn:Finished; [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst after.
    cbn [with_invocation invocation]. eauto using accepted_finish_is_safe.
Qed.

Theorem joint_next_preserves_lifetime s command after :
  lifetime_safe (invocation s) -> next s command = Some after -> lifetime_safe (invocation after).
Proof.
  intros Safe. destruct command; cbn [next].
  - now apply accepted_lifecycle_is_safe.
  - unfold declare. destruct (D.next (base s) (D.Declare component row)); [|discriminate].
    cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [_ ->]. exact Safe.
  - unfold start_route.
    destruct (D.next (base s) (D.Route request caller service0 mode result generation0)); [|discriminate].
    cbn [D.then_check]. destruct (bind_route (linkage s) request caller work0 service0 generation0); [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst after. exact Safe.
  - intros Accepted. destruct Safe as [Cover Pins].
    apply (accepted_local_checks_lifetime _ _ _ _ Cover) in Accepted as (_ & Step & Covered).
    split; [exact Covered|]. eapply I.no_early_disposal; eassumption.
  - intros Accepted. apply joint_complete_has_no_open_route_or_outer_call in Accepted as (_ & _ & _ & ->).
    exact Safe.
Qed.

Fixpoint replay s commands : list bool * State :=
  match commands with
  | [] => ([], s)
  | command :: tail =>
      let '(accepted, after) := replay_one s command in
      let '(replies, final) := replay after tail in
      (accepted :: replies, final)
  end.

Theorem joint_replay_preserves_lifetime s commands replies final :
  lifetime_safe (invocation s) ->
  replay s commands = (replies, final) ->
  lifetime_safe (invocation final).
Proof.
  revert s replies final. induction commands as [|command tail IH]; intros s replies final Safe Accepted.
  - cbn in Accepted. now inversion Accepted; subst final.
  - cbn [replay] in Accepted. unfold replay_one in Accepted.
    destruct (next s command) as [after|] eqn:Step.
    + destruct (replay after tail) as [replies' final'] eqn:Tail.
      inversion Accepted; subst final.
      eapply IH; [eapply joint_next_preserves_lifetime; eassumption|exact Tail].
    + destruct (replay s tail) as [replies' final'] eqn:Tail.
      inversion Accepted; subst final. eapply IH; eassumption.
Qed.

Theorem joint_replay_from_initial_preserves_lifetime commands replies final :
  replay initial commands = (replies, final) -> lifetime_safe (invocation final).
Proof.
  apply joint_replay_preserves_lifetime. split; [exact C.start_covers|].
  intros g (i & view & status & At & _). discriminate.
Qed.

End JointReplay.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "joint_reference.ml" JointReplay.initial JointReplay.replay_one.
