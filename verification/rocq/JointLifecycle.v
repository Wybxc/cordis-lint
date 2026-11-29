(** Joins the direct scheduler and invocation lifetime on one event stream.
    Owners, provider generations, and readiness come from the direct checker. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
Require Import DirectLifecycle InvocationLifetime InvocationReplay StartupLifetime.
Require CapabilityProjection PublishedObservation RealmReplay ReactiveFinalQuiet.

Module Quiet := ReactiveFinalQuiet.FinalQuiet.
Import ListNotations.

Module JointReplay.
Module D := DirectReplay.
Module I := Invocation.
Module C := Checker.
Module P := Startup.
Module A := CapabilityProjection.CapabilityProjection.
Module B := PublishedObservation.SealedReads.
Module R := RealmReplay.RealmCheck.

Local Notation "'let?' x ':=' value 'in' body" :=
  (D.then_check value (fun x => body))
  (at level 10, x name, value at level 100, body at level 200).

Record Work := work {
  service : nat;
  generation : nat;
  route : option nat;
  provider_started : bool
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
Definition initial_lifecycle := state D.initial C.start [] (links [] [] []).

Inductive TicketEvent :=
| TicketStarted | TicketAcquired | TicketRefused | TicketPrepared
| TicketClaimed | TicketReleased | TicketLeaked.

Inductive Command :=
| Lifecycle (command : D.Command)
| Declare (component : nat) (row : D.Declaration) (resources : list nat)
| Route (request : nat) (caller work : option nat) (service : nat)
    (mode : D.RouteMode) (result : D.RouteResult) (generation : option nat)
| Local (call : nat) (action : I.LocalAction)
| JointComplete
| StartupEvent (generation ticket : nat) (event : TicketEvent)
| OrderedEnter (request index call : nat)
| OrderedNext (request index call work : nat)
| OrderedDiscard (request index call : nat)
| Projection (alias service : nat) (activation invocation : list nat)
| DeclareProjected (component : nat) (row : D.Declaration) (resources projections bases : list nat)
| ProjectedOwn (generation token : nat) (item : D.Owned) (order_key : option (list nat)) (alias member : nat)
| ProjectedStartCall (call service provider ticket alias member : nat)
| ProjectedRoute (request : nat) (caller work : option nat) (service : nat)
    (mode : D.RouteMode) (result : D.RouteResult) (provider : option nat) (alias member : nat)
| ProjectedObserve (service : nat) (result : D.RouteResult) (provider : option nat) (alias member : nat)
| ProjectionStartup (alias service : nat) (activation invocation startup : list nat)
| DeclarePublished (component : nat) (row : D.Declaration) (resources : list nat)
    (grants : option (list nat * list nat)) (published : D.Map (list nat))
| SnapshotSeal (generation service member : nat) (value : list nat)
| SnapshotRead (generation job provider service member : nat) (value : list nat) (authority : option (nat * nat))
| RealmDeclare (realm : nat) (imports : list R.ImportRow)
| LaneDeclare (lane realm protocol : nat)
| RealmPlacement (component realm definition : nat)
| RealmAdmit (roots : list nat)
| RealmRoot (instance component root realm : nat)
| RealmRoute (realm request service : nat) (mode : D.RouteMode) (result : D.RouteResult)
    (provider : option nat) (authority : option (nat * nat))
| RealmObserve (realm service : nat) (result : D.RouteResult) (provider : option nat)
    (authority : option (nat * nat)).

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
  let updated := store_work l caller ticket (work (service job) (generation job) (Some request) false) in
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

(** Links cover structured and routed children. Check each still-linked
    ancestor before new capability entry, even if that ancestor's signal
    has not yet forwarded to the child's local signal event. *)
Fixpoint ancestors_allow fuel (l : Links) i child : bool :=
  match D.get (child_parents l) child with
  | None => true
  | Some (parent, _) =>
      match fuel, I.invocations (C.model i) parent with
      | S remaining, Some (_, status) =>
          negb (I.revoked status) && ancestors_allow remaining l i parent
      | _, _ => false
      end
  end.

Definition ancestor_authority s i :=
  ancestors_allow (length (child_parents (linkage s))) (linkage s) (invocation s) i.

Definition opens_authority action :=
  match action with
  | I.StartCall _ _ _ | I.StartTracked _ | I.ReserveResource _ _ => true
  | _ => false
  end.

Definition local_authority s i action :=
  if opens_authority action then ancestor_authority s i else true.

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
      Some (store_work l call ticket (work service generation None false))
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
          D.guarded (negb (provider_started job) && Nat.eqb (service job) name && Nat.eqb (generation job) g)
            (link_route l request caller_id work_ticket job)
      | _, _ => None
      end
  | _, _ => None
  end.

(** An operational call consumes exactly one live provider work ticket.
    The parent link is removed by the ordinary outer acknowledgment. *)
Definition start_provider_work l caller ticket child job :=
  let updated := store_work l caller ticket (work (service job) (generation job) None true) in
  links (provider_work updated) (route_parents l)
    (D.put (child_parents l) child (caller, ticket)).

Definition authorize_provider_work s caller ticket child name provider :=
  if ancestor_authority s caller then
  let? job := (work_of (linkage s) caller ticket) in
  let? parent := (I.invocations (C.model (invocation s)) caller) in
  let '(view, status) := parent in
  match route job with
  | Some _ => None
  | None =>
      D.guarded (negb (provider_started job) && Nat.eqb (service job) name &&
        Nat.eqb (generation job) provider && C.enterb status &&
        C.lookup_matches bool_dec (nth_error (I.running_work status) ticket) true &&
        C.lookup_matches Nat.eq_dec (I.selected_provider view name) provider)
        (start_provider_work (linkage s) caller ticket child job)
  end
  else None.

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

Definition admit_provider s d caller ticket child name provider :=
  let? l := (authorize_provider_work s caller ticket child name provider) in
  let? admitted := (D.get (D.calls d) child) in
  let? view := (snapshot s admitted) in
  let? i := (C.next (resolve child view) (base_readyb (base s)) (invocation s) (I.Admit child child)) in
  Some (state d i (resource_authority s) l).

Definition inherited_scope_matches (call : D.Call) (captured : I.Snapshot) :=
  Nat.eqb (D.handler_owner call) (I.owner_generation captured) &&
  Nat.eqb (D.registry_generation call) (I.registry_generation captured) &&
  D.eq_view (D.captured_view call) (I.provider_view captured) &&
  D.equal_set (D.pins call) (I.pins captured).

Definition fork_invocation (before : C.CheckedState) parent ticket child : option C.CheckedState :=
  let model := C.model before in
  match I.invocations model parent, I.invocations model child with
  | Some (captured, status), None =>
      let? started := (C.local_next captured status (I.StartTracked ticket)) in
      let tracked := I.at_invocation model parent captured started in
      Some (C.checked (I.at_invocation tracked child captured I.running)
        (child :: C.admitted before))
  | _, _ => None
  end.

Definition link_local_scope l parent ticket child :=
  links (provider_work l) (route_parents l) (D.put (child_parents l) child (parent, ticket)).

Definition admit_local_scope s d parent ticket child :=
  if ancestor_authority s parent then
    let? outer := (D.get (D.calls (base s)) parent) in
    let? model_scope := (I.invocations (C.model (invocation s)) parent) in
    if inherited_scope_matches outer (fst model_scope) then
      let? i := (fork_invocation (invocation s) parent ticket child) in
      Some (state d i (resource_authority s) (link_local_scope (linkage s) parent ticket child))
    else None
  else None.

Definition local_next s call action :=
  match D.active_batch (D.routing_state (base s)) with
  | Some _ => None
  | None =>
      if D.has (D.calls (base s)) call then
        if local_authority s call action then
          let? l := (advance_work (linkage s) call action) in
          let? i := (checked (base s) (invocation s) (I.Perform call action)) in
          Some (state (base s) i (resource_authority s) l)
        else None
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
      | D.ProviderCall caller ticket child name provider _ => admit_provider s d caller ticket child name provider
      | D.LocalScope parent ticket child => admit_local_scope s d parent ticket child
      | D.RouteEnd request _ =>
          Some (state d (invocation s) (resource_authority s) (close_route (linkage s) request))
      | D.Ack call =>
          D.guarded (scope_closed (invocation s) call)
            (state d (invocation s) (resource_authority s) (drop_child (linkage s) call))
      | _ => Some (with_base s d)
      end
  end.

Definition ranked_catalog d :=
  match R.fixed_catalog_order (D.declarations d) with Some _ => true | None => false end.

Definition complete s :=
  let? d := (D.next (base s) D.RoutingComplete) in
  D.guarded (negb (D.nonempty (D.calls d)) && (Quiet.complete_base d && ranked_catalog d)) (with_base s d).

Definition next_lifecycle s command :=
  match command with
  | Lifecycle action => lifecycle_next s action
  | Declare c row resources => declare s c row resources
  | Route request caller ticket name mode decision provider =>
      start_route s request caller ticket name mode decision provider
  | Local call action => local_next s call action
  | JointComplete => complete s
  | _ => None
  end.

Definition replay_lifecycle_one s command :=
  match next_lifecycle s command with Some after => (true, after) | None => (false, s) end.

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
  next_lifecycle s (Lifecycle (D.CallEvent request id owner provider token reported)) = Some after ->
  exists e allowed view,
    D.episode_at (base s) owner = Some e /\ authority s owner = Some allowed /\
    I.owner_generation view = owner /\ I.registry_generation view = provider /\
    I.provider_view view = D.merged_view owner e /\ I.permitted_resources view = allowed /\
    Permutation (I.pins view) reported /\
    I.step (resolve request view) (fun _ => base_ready (base s))
      (C.model (invocation s)) (I.Admit id request) (C.model (invocation after)).
Proof.
  intros Cover. cbn [next_lifecycle lifecycle_next].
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

Lemma provider_work_authorization_is_exact s caller ticket child name provider linked :
  authorize_provider_work s caller ticket child name provider = Some linked ->
  exists job view status,
    work_of (linkage s) caller ticket = Some job /\
    route job = None /\ provider_started job = false /\
    service job = name /\ generation job = provider /\
    I.invocations (C.model (invocation s)) caller = Some (view, status) /\
    I.may_enter status /\ nth_error (I.running_work status) ticket = Some true /\
    I.selected_provider view name = Some provider /\
    D.get (child_parents linked) child = Some (caller, ticket) /\
    work_of linked caller ticket = Some (work name provider None true).
Proof.
  unfold authorize_provider_work.
  destruct (ancestor_authority s caller); [|discriminate].
  destruct (work_of (linkage s) caller ticket) as [job|] eqn:Work; [|discriminate].
  cbn [D.then_check].
  destruct (I.invocations (C.model (invocation s)) caller) as [[view status]|] eqn:Outer;
    [|discriminate].
  cbn [D.then_check]. destruct (route job) eqn:Route; [discriminate|].
  intros Accepted. apply D.guarded_accept in Accepted as [Guard ->].
  rewrite !andb_true_iff, negb_true_iff, !Nat.eqb_eq, C.enterb_spec, !C.lookup_matches_spec in Guard.
  destruct Guard as [[[[[Unused Service] Provider] Enter] Running] Captured].
  destruct Enter as [Phase Unrevoked].
  exists job, view, status. repeat split; try assumption; try reflexivity; try tauto.
  - cbn [start_provider_work child_parents]. apply D.get_put_same.
  - unfold work_of, start_provider_work, store_work.
    cbn [provider_work]. rewrite D.get_put_same. cbn [D.then_check].
    now rewrite D.get_put_same, Service, Provider.
Qed.

Theorem joint_provider_call_links_running_caller_work s after caller ticket child name provider reported :
  next_lifecycle s (Lifecycle (D.ProviderCall caller ticket child name provider reported)) = Some after ->
  exists view status,
    I.invocations (C.model (invocation s)) caller = Some (view, status) /\
    I.may_enter status /\ nth_error (I.running_work status) ticket = Some true /\
    I.selected_provider view name = Some provider /\
    D.get (child_parents (linkage after)) child = Some (caller, ticket) /\
    work_of (linkage after) caller ticket = Some (work name provider None true).
Proof.
  cbn [next_lifecycle lifecycle_next].
  destruct (D.next (base s) (D.ProviderCall caller ticket child name provider reported))
    as [d|]; [|discriminate].
  cbn [D.then_check]. unfold admit_provider.
  destruct (authorize_provider_work s caller ticket child name provider) as [l|] eqn:Linked; [|discriminate].
  cbn [D.then_check]. destruct (D.get (D.calls d) child) as [recorded|]; [|discriminate].
  cbn [D.then_check]. destruct (snapshot s recorded) as [view|]; [|discriminate].
  cbn [D.then_check].
  destruct (C.next (resolve child view) (base_readyb (base s)) (invocation s) (I.Admit child child));
    [|discriminate].
  cbn [D.then_check]. intros [= <-].
  apply provider_work_authorization_is_exact in Linked as
    (job & captured & status & _ & _ & _ & _ & _ & Parent & Enter & Running & Selected & Link & Work).
  destruct Enter as [Phase Unrevoked].
  exists captured, status. repeat split; tauto.
Qed.

Theorem joint_provider_call_derives_exact_provider_scope s after caller ticket child name provider reported :
  C.covers (invocation s) ->
  next_lifecycle s (Lifecycle (D.ProviderCall caller ticket child name provider reported)) = Some after ->
  exists e allowed view,
    D.episode_at (base s) provider = Some e /\ authority s provider = Some allowed /\
    I.owner_generation view = provider /\ I.registry_generation view = provider /\
    I.provider_view view = D.merged_view provider e /\ I.permitted_resources view = allowed /\
    Permutation (I.pins view) reported /\
    I.step (resolve child view) (fun _ => base_ready (base s))
      (C.model (invocation s)) (I.Admit child child) (C.model (invocation after)) /\
    I.invocations (C.model (invocation after)) child = Some (view, I.running) /\
    (forall g, In g (I.pins view) ->
      D.active_id (base s) g = true /\
      I.generation_phase (C.model (invocation s)) g = I.Accepting /\
      I.held (C.model (invocation after)) g).
Proof.
  intros Cover. cbn [next_lifecycle lifecycle_next].
  destruct (D.next (base s) (D.ProviderCall caller ticket child name provider reported))
    as [d|] eqn:Base; [|discriminate].
  pose proof (D.provider_call_admits_exact_provider_view _ _ _ _ _ _ _ _ Base)
    as (enclosing & e & _ & _ & Episode & _ & _ & Reported & Active & Recorded & _).
  cbn [D.then_check]. unfold admit_provider.
  destruct (authorize_provider_work s caller ticket child name provider) as [l|]; [|discriminate].
  cbn [D.then_check]. rewrite Recorded. cbn [D.then_check]. unfold snapshot, primary_pins.
  cbn [D.handler_owner D.registry_generation D.captured_view D.pins].
  destruct (authority s provider) as [allowed|] eqn:Resources; [|discriminate].
  cbn [D.then_check].
  set (view := I.capture provider provider (D.merged_view provider e)
    (filter (fun g => negb (D.member g (provider :: provider :: map snd (D.merged_view provider e))))
      (D.call_pins (base s) provider provider e)) allowed).
  fold view.
  destruct (C.next (resolve child view) (base_readyb (base s)) (invocation s) (I.Admit child child))
    as [i|] eqn:Overlay; [|discriminate].
  cbn [D.then_check]. intros [= <-].
  apply checked_transition in Overlay as [Step _]; [|exact Cover].
  pose proof (I.admission_pins_atomically _ _ _ _ _ _ Step) as (admitted & Resolved & Installed & Held).
  unfold resolve in Resolved. rewrite Nat.eqb_refl in Resolved. injection Resolved as <-.
  assert (Pins : Permutation (I.pins view) (D.call_pins (base s) provider provider e)).
  { unfold view. apply derived_snapshot_has_exact_pins. }
  exists e, allowed, view. repeat split; try assumption.
  - transitivity (D.call_pins (base s) provider provider e); [exact Pins|now symmetry].
  - apply Active. exact (Permutation_in g Pins H).
  - now apply Held.
  - now apply Held.
Qed.

Theorem joint_finish_derives_readiness s after g :
  C.covers (invocation s) ->
  next_lifecycle s (Lifecycle (D.Finish g)) = Some after ->
  base_ready (base s) g /\ ~ D.direct_invocation_holder (base s) g /\
  D.episode_at (base after) g = None /\
  (I.generation_phase (C.model (invocation s)) g = I.Unpublished /\ invocation after = invocation s \/
   I.step no_dispatch (fun _ => base_ready (base s))
     (C.model (invocation s)) (I.DisposeGeneration g) (C.model (invocation after))).
Proof.
  intros Cover. cbn [next_lifecycle lifecycle_next].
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
  next_lifecycle s (Lifecycle (D.Publish g)) = Some after ->
  D.next (base s) (D.Publish g) = Some (base after) /\
  I.step no_dispatch (fun _ => base_ready (base s))
    (C.model (invocation s)) (I.PublishGeneration g) (C.model (invocation after)).
Proof.
  intros Cover. cbn [next_lifecycle lifecycle_next].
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
  next_lifecycle s (Lifecycle (D.Close g members)) = Some after ->
  Permutation members (D.closing_tree (base s) (S (length (D.instances (base s)))) g) /\
  I.execution no_dispatch (fun _ => base_ready (base s)) (C.model (invocation s))
    (map I.CloseGeneration (filter (D.active_id (base s)) members)) (C.model (invocation after)).
Proof.
  intros Cover. cbn [next_lifecycle lifecycle_next].
  destruct (D.next (base s) (D.Close g members)) as [d|] eqn:Base; [|discriminate].
  cbn [D.then_check].
  destruct (close_published (base s) members (invocation s)) as [i|] eqn:Closed; [|discriminate].
  cbn [D.then_check]. intros Equal; inversion Equal; subst after.
  apply D.atomic_close_checks_exact_tree in Base as [Tree _].
  apply close_published_sound in Closed as [Trace _]; [|exact Cover]. now split.
Qed.

Theorem scoped_route_requires_exact_provider_work s after request caller ticket name mode decision provider :
  next_lifecycle s (Route request (Some caller) (Some ticket) name mode decision provider) = Some after ->
  exists scope job,
    D.get (D.calls (base s)) caller = Some scope /\
    D.get (D.captured_view scope) name = provider /\
    work_of (linkage s) caller ticket = Some job /\
    route job = None /\ service job = name /\ provider = Some (generation job) /\
    D.get (route_parents (linkage after)) request = Some (caller, ticket) /\
    work_of (linkage after) caller ticket = Some (work name (generation job) (Some request) false).
Proof.
  cbn [next_lifecycle]. unfold start_route, bind_route.
  destruct (D.next (base s) (D.Route request (Some caller) name mode decision provider)) as [d|] eqn:Base;
    [|discriminate].
  apply D.scoped_route_checks_captured_generation in Base as (scope & g & Scope & Bound & _ & -> & ->).
  cbn [D.then_check].
  destruct (work_of (linkage s) caller ticket) as [job|] eqn:Work; [|discriminate].
  cbn [D.then_check]. destruct (route job) eqn:Unlinked; [discriminate|].
  destruct (provider_started job); [discriminate|]. cbn [negb andb].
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
  next_lifecycle s (Lifecycle (D.CallEvent request id owner provider registration pins)) = Some after ->
  D.get (child_parents (linkage after)) id = Some (caller, ticket).
Proof.
  intros Linked. cbn [next_lifecycle lifecycle_next].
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
  next_lifecycle s (Local id action) = Some after ->
  base after = base s /\
  I.step no_dispatch (fun _ => base_ready (base s))
    (C.model (invocation s)) (I.Perform id action) (C.model (invocation after)) /\
  C.covers (invocation after).
Proof.
  intros Cover. cbn [next_lifecycle]. unfold local_next.
  destruct (D.active_batch (D.routing_state (base s))); [discriminate|].
  destruct (D.has (D.calls (base s)) id); [|discriminate].
  destruct (local_authority s id action); [|discriminate].
  destruct (advance_work (linkage s) id action); [|discriminate].
  cbn [D.then_check].
  destruct (checked (base s) (invocation s) (I.Perform id action)) as [i|] eqn:Overlay; [|discriminate].
  cbn [D.then_check]. intros Equal; inversion Equal; subst after.
  unfold checked in Overlay. apply checked_transition in Overlay; [now split|exact Cover].
Qed.

Corollary scope_close_requires_drained_local_work s after id :
  C.covers (invocation s) ->
  next_lifecycle s (Local id I.Acknowledge) = Some after ->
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
  next_lifecycle s (Lifecycle (D.Ack id)) = Some after ->
  exists view status,
    I.invocations (C.model (invocation s)) id = Some (view, status) /\
    I.phase status = I.Acknowledged /\
    D.get (D.calls (base after)) id = None /\
    D.get (child_parents (linkage after)) id = None.
Proof.
  cbn [next_lifecycle lifecycle_next].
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
  next_lifecycle s (Local caller (I.FinishWork ticket)) = Some after ->
  forall child, D.get (child_parents (linkage s)) child <> Some (caller, ticket).
Proof.
  cbn [next_lifecycle]. unfold local_next.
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

Corollary admitted_provider_blocks_parent_work_finish s after caller ticket child name provider reported :
  next_lifecycle s (Lifecycle (D.ProviderCall caller ticket child name provider reported)) = Some after ->
  next_lifecycle after (Local caller (I.FinishWork ticket)) = None.
Proof.
  intros Admitted.
  apply joint_provider_call_links_running_caller_work in Admitted as
    (view & status & _ & _ & _ & _ & Link & _).
  destruct (next_lifecycle after (Local caller (I.FinishWork ticket))) as [finished|] eqn:Finish;
    [|reflexivity].
  exfalso. eapply (provider_work_finish_requires_no_linked_child _ _ _ _ Finish _); exact Link.
Qed.

Theorem routed_work_finish_requires_closed_route s after caller ticket job request :
  work_of (linkage s) caller ticket = Some job -> route job = Some request ->
  next_lifecycle s (Local caller (I.FinishWork ticket)) = Some after ->
  D.get (route_parents (linkage s)) request = None.
Proof.
  cbn [next_lifecycle]. unfold local_next. intros Work Route.
  destruct (D.active_batch (D.routing_state (base s))); [discriminate|].
  destruct (D.has (D.calls (base s)) caller); [|discriminate].
  cbn [advance_work]. unfold drained_work. rewrite Work, Route.
  destruct (D.get (route_parents (linkage s)) request) eqn:Resolved; [|reflexivity].
  unfold D.has. rewrite Resolved, andb_false_r. discriminate.
Qed.

Lemma accepted_local_scope_projects_atomic_fork s after parent ticket child :
  next_lifecycle s (Lifecycle (D.LocalScope parent ticket child)) = Some after ->
  D.next (base s) (D.LocalScope parent ticket child) = Some (base after) /\
  ancestor_authority s parent = true /\
  fork_invocation (invocation s) parent ticket child = Some (invocation after) /\
  D.get (child_parents (linkage after)) child = Some (parent, ticket).
Proof.
  cbn [next_lifecycle lifecycle_next].
  destruct (D.next (base s) (D.LocalScope parent ticket child)) as [d|] eqn:Base; [|discriminate].
  cbn [D.then_check]. unfold admit_local_scope.
  destruct (ancestor_authority s parent) eqn:Ancestors; [|discriminate].
  destruct (D.get (D.calls (base s)) parent) as [outer|]; [|discriminate].
  cbn [D.then_check].
  destruct (I.invocations (C.model (invocation s)) parent) as [[view status]|]; [|discriminate].
  cbn [D.then_check fst]. destruct (inherited_scope_matches outer view); [|discriminate].
  destruct (fork_invocation (invocation s) parent ticket child) as [inv|] eqn:Fork;
    [|discriminate].
  cbn [D.then_check]. intros [= <-]. repeat split; try reflexivity; try assumption.
  cbn [linkage link_local_scope child_parents]. apply D.get_put_same.
Qed.

Corollary admitted_local_scope_blocks_parent_work_finish s after parent ticket child :
  next_lifecycle s (Lifecycle (D.LocalScope parent ticket child)) = Some after ->
  next_lifecycle after (Local parent (I.FinishWork ticket)) = None.
Proof.
  intros Admitted.
  apply accepted_local_scope_projects_atomic_fork in Admitted as (_ & _ & _ & Link).
  destruct (next_lifecycle after (Local parent (I.FinishWork ticket))) as [finished|] eqn:Finish;
    [|reflexivity].
  exfalso. eapply (provider_work_finish_requires_no_linked_child _ _ _ _ Finish _); exact Link.
Qed.

Inductive scope_ancestor (l : Links) : nat -> nat -> Prop :=
| immediate_scope_ancestor child parent ticket :
    D.get (child_parents l) child = Some (parent, ticket) ->
    scope_ancestor l child parent
| inherited_scope_ancestor child parent ticket ancestor :
    D.get (child_parents l) child = Some (parent, ticket) ->
    scope_ancestor l parent ancestor ->
    scope_ancestor l child ancestor.

Theorem ancestor_authority_checks_every_linked_ancestor s child ancestor :
  ancestor_authority s child = true ->
  scope_ancestor (linkage s) child ancestor ->
  exists view status, I.invocations (C.model (invocation s)) ancestor = Some (view, status) /\
    I.revoked status = false.
Proof.
  unfold ancestor_authority.
  generalize (length (child_parents (linkage s))) as fuel.
  intros fuel Allowed Path. revert fuel Allowed.
  induction Path as [child parent ticket Link|child parent ticket ancestor Link Path IH];
    intros [|fuel] Allowed; cbn [ancestors_allow] in Allowed; rewrite Link in Allowed; try discriminate.
  all: destruct (I.invocations (C.model (invocation s)) parent) as [[view status]|] eqn:At;
    [|discriminate].
  all: apply andb_true_iff in Allowed as [Current Earlier].
  - apply negb_true_iff in Current. exists view, status; auto.
  - now apply (IH fuel).
Qed.

Theorem local_capability_requires_unrevoked_ancestors s after call action ancestor :
  opens_authority action = true ->
  scope_ancestor (linkage s) call ancestor ->
  next_lifecycle s (Local call action) = Some after ->
  exists view status, I.invocations (C.model (invocation s)) ancestor = Some (view, status) /\
    I.revoked status = false.
Proof.
  intros Entry Path. cbn [next_lifecycle]. unfold local_next.
  destruct (D.active_batch (D.routing_state (base s))); [discriminate|].
  destruct (D.has (D.calls (base s)) call); [|discriminate].
  unfold local_authority. rewrite Entry.
  destruct (ancestor_authority s call) eqn:Allowed; [|discriminate].
  intros _. eapply ancestor_authority_checks_every_linked_ancestor; eassumption.
Qed.

Theorem joint_complete_has_no_open_route_or_outer_call s after :
  next_lifecycle s JointComplete = Some after ->
  D.active_batch (D.routing_state (base s)) = None /\
  D.pending_routes (D.routing_state (base s)) = [] /\ D.calls (base s) = [] /\ after = s.
Proof.
  cbn [next_lifecycle]. unfold complete.
  destruct (D.next (base s) D.RoutingComplete) as [d|] eqn:Done; [|discriminate].
  apply D.routing_complete_has_no_open_work in Done as (Batch & Routes & ->).
  cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [Terminal ->].
  apply andb_true_iff in Terminal as [Calls _].
  apply negb_true_iff, nonempty_false in Calls.
  repeat split; try assumption. now destruct s.
Qed.

Theorem lifecycle_complete_checks_exact_direct_quiet s after :
  next_lifecycle s JointComplete = Some after -> Quiet.complete_base (base s) = true.
Proof.
  cbn [next_lifecycle]. unfold complete.
  destruct (D.next (base s) D.RoutingComplete) as [d|] eqn:Done; [|discriminate].
  apply D.routing_complete_has_no_open_work in Done as (_ & _ & ->).
  cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [Checked _].
  apply andb_true_iff in Checked as [_ Checked].
  now apply andb_true_iff in Checked as [Quiet _].
Qed.

Theorem lifecycle_complete_has_fixed_catalog_order s after :
  next_lifecycle s JointComplete = Some after ->
  exists order, R.fixed_catalog_order (D.declarations (base s)) = Some order.
Proof.
  cbn [next_lifecycle]. unfold complete.
  destruct (D.next (base s) D.RoutingComplete) as [d|] eqn:Done; [|discriminate].
  apply D.routing_complete_has_no_open_work in Done as (_ & _ & ->).
  cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [Checked _].
  apply andb_true_iff in Checked as [_ Checked].
  apply andb_true_iff in Checked as [_ Ranked]. unfold ranked_catalog in Ranked.
  destruct (R.fixed_catalog_order (D.declarations (base s))) as [order|]; [now exists order|discriminate].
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

Lemma accepted_provider_is_safe s d caller ticket child name provider after :
  lifetime_safe (invocation s) ->
  admit_provider s d caller ticket child name provider = Some after ->
  lifetime_safe (invocation after).
Proof.
  intros Safe. unfold admit_provider.
  destruct (authorize_provider_work s caller ticket child name provider) as [l|]; [|discriminate].
  cbn [D.then_check]. destruct (D.get (D.calls d) child) as [recorded|]; [|discriminate].
  cbn [D.then_check]. destruct (snapshot s recorded) as [view|]; [|discriminate].
  cbn [D.then_check].
  destruct (C.next (resolve child view) (base_readyb (base s)) (invocation s) (I.Admit child child))
    as [i|] eqn:Admitted; [|discriminate].
  cbn [D.then_check]. intros [= <-]. cbn [invocation].
  eauto using accepted_invocation_step_is_safe.
Qed.

Lemma fork_invocation_witness before after parent ticket child :
  fork_invocation before parent ticket child = Some after ->
  exists view status started,
    I.invocations (C.model before) parent = Some (view, status) /\
    I.invocations (C.model before) child = None /\
    I.local_step view status (I.StartTracked ticket) started /\
    after = C.checked (I.at_invocation (I.at_invocation (C.model before) parent view started)
        child view I.running) (child :: C.admitted before).
Proof.
  unfold fork_invocation.
  destruct (I.invocations (C.model before) parent) as [[view status]|]; [|discriminate].
  destruct (I.invocations (C.model before) child) as [[other previous]|]; [discriminate|].
  destruct (C.local_next view status (I.StartTracked ticket)) as [started|] eqn:Tracked;
    [|discriminate].
  cbn [D.then_check]. intros [= <-].
  exists view, status, started. repeat split; try reflexivity.
  now apply C.local_next_sound in Tracked.
Qed.

Lemma start_scope_work_retains_parent view status ticket started :
  I.local_step view status (I.StartTracked ticket) started ->
  I.may_enter status /\ I.live status /\ I.live started /\
  I.resources started = I.resources status /\
  nth_error (I.running_work started) ticket = Some true.
Proof.
  intros Work.
  assert (May : I.may_enter status) by
    (eapply I.new_work_requires_authority; [exact Work|exact Logic.I]).
  destruct May as [Running NotRevoked].
  inversion Work; subst.
  cbn [I.with_work I.running_work I.resources]. repeat split; try assumption.
  - unfold I.live. now rewrite Running.
  - unfold I.live. cbn [I.with_work I.phase]. now rewrite Running.
  - apply I.nth_error_snoc.
Qed.

Lemma fork_lookup_same s i view status :
  I.invocations (I.at_invocation s i view status) i = Some (view, status).
Proof. cbn [I.at_invocation I.invocations]. apply I.update_same. Qed.

Lemma fork_lookup_other s i other view status :
  other <> i -> I.invocations (I.at_invocation s i view status) other = I.invocations s other.
Proof. cbn [I.at_invocation I.invocations]. apply I.update_different. Qed.

Theorem fork_invocation_retains_exact_held_generations before after parent ticket child :
  fork_invocation before parent ticket child = Some after ->
  forall g, I.held (C.model after) g <-> I.held (C.model before) g.
Proof.
  intros Fork.
  apply fork_invocation_witness in Fork as (view & status & started & At & Fresh & Work & ->).
  pose proof (start_scope_work_retains_parent _ _ _ _ Work) as (_ & LiveBefore & LiveAfter & _).
  assert (Apart : parent <> child) by congruence.
  cbn [C.model]. intros g. split.
  - intros (i & captured & local & Entry & Alive & Member).
    destruct (Nat.eq_dec i child) as [->|OtherChild].
    + rewrite fork_lookup_same in Entry. injection Entry as <- <-.
      exists parent, view, status. auto.
    + rewrite fork_lookup_other in Entry by exact OtherChild.
      destruct (Nat.eq_dec i parent) as [->|OtherParent].
      * rewrite fork_lookup_same in Entry. injection Entry as <- <-.
        exists parent, view, status. auto.
      * rewrite fork_lookup_other in Entry by exact OtherParent.
        exists i, captured, local. auto.
  - intros (i & captured & local & Entry & Alive & Member).
    destruct (Nat.eq_dec i child) as [->|OtherChild]; [congruence|].
    destruct (Nat.eq_dec i parent) as [->|OtherParent].
    + rewrite At in Entry. injection Entry as <- <-.
      exists parent, view, started. split; [|auto].
      rewrite fork_lookup_other by exact Apart. apply fork_lookup_same.
    + exists i, captured, local. split; [|auto].
      now rewrite !fork_lookup_other.
Qed.

Theorem accepted_local_scope_retains_exact_snapshot s after parent ticket child :
  next_lifecycle s (Lifecycle (D.LocalScope parent ticket child)) = Some after ->
  exists view status started,
    I.invocations (C.model (invocation s)) parent = Some (view, status) /\
    I.invocations (C.model (invocation after)) child = Some (view, I.running) /\
    I.invocations (C.model (invocation after)) parent = Some (view, started) /\
    I.local_step view status (I.StartTracked ticket) started /\
    I.resources started = I.resources status /\
    nth_error (I.running_work started) ticket = Some true /\
    (forall g, I.held (C.model (invocation after)) g <-> I.held (C.model (invocation s)) g).
Proof.
  intros Accepted. apply accepted_local_scope_projects_atomic_fork in Accepted as (_ & _ & Fork & _).
  pose proof (fork_invocation_retains_exact_held_generations _ _ _ _ _ Fork) as Held.
  apply fork_invocation_witness in Fork as (view & status & started & At & Fresh & Work & Model).
  pose proof (start_scope_work_retains_parent _ _ _ _ Work) as (_ & _ & _ & Resources & Running).
  assert (Apart : parent <> child) by congruence.
  exists view, status, started. repeat split; try assumption.
  - rewrite Model. cbn [C.model]. apply fork_lookup_same.
  - rewrite Model. cbn [C.model].
    rewrite fork_lookup_other by exact Apart. apply fork_lookup_same.
  - now apply Held.
  - now apply Held.
Qed.

Lemma fork_invocation_preserves_lifetime before after parent ticket child :
  lifetime_safe before ->
  fork_invocation before parent ticket child = Some after ->
  lifetime_safe after.
Proof.
  intros [Covered Safe] Fork.
  pose proof (fork_invocation_retains_exact_held_generations _ _ _ _ _ Fork) as Held.
  apply fork_invocation_witness in Fork as (view & status & started & At & Fresh & Work & ->).
  split.
  - intros query captured current Entry. cbn [C.model C.admitted].
    destruct (Nat.eq_dec query child) as [->|Other]; [now left|right].
    cbn [C.model] in Entry. rewrite fork_lookup_other in Entry by exact Other.
    destruct (Nat.eq_dec query parent) as [->|Different].
    + eapply Covered; exact At.
    + rewrite fork_lookup_other in Entry by exact Different. eapply Covered; exact Entry.
  - intros g Holding. change (I.published (I.generation_phase (C.model before) g)).
    apply Safe. now apply Held.
Qed.

Lemma accepted_local_scope_is_safe s d parent ticket child after :
  lifetime_safe (invocation s) ->
  admit_local_scope s d parent ticket child = Some after ->
  lifetime_safe (invocation after).
Proof.
  intros Safe. unfold admit_local_scope.
  destruct (ancestor_authority s parent); [|discriminate].
  destruct (D.get (D.calls (base s)) parent) as [outer|]; [|discriminate].
  cbn [D.then_check].
  destruct (I.invocations (C.model (invocation s)) parent) as [[view status]|]; [|discriminate].
  cbn [D.then_check fst]. destruct (inherited_scope_matches outer view); [|discriminate].
  destruct (fork_invocation (invocation s) parent ticket child) as [inv|] eqn:Fork;
    [|discriminate].
  cbn [D.then_check]. intros [= <-]. cbn [invocation].
  eapply fork_invocation_preserves_lifetime; eassumption.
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
  - now apply accepted_provider_is_safe.
  - now apply accepted_local_scope_is_safe.
  - intros Accepted. apply D.guarded_accept in Accepted as [_ ->]. exact Safe.
  - destruct (finish_published (base s) generation0 (invocation s)) as [i|] eqn:Finished; [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst after.
    cbn [with_invocation invocation]. eauto using accepted_finish_is_safe.
Qed.

Theorem joint_next_preserves_lifetime s command after :
  lifetime_safe (invocation s) -> next_lifecycle s command = Some after -> lifetime_safe (invocation after).
Proof.
  intros Safe. destruct command; cbn [next_lifecycle]; try discriminate.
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
      let '(accepted, after) := replay_lifecycle_one s command in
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
  - cbn [replay] in Accepted. unfold replay_lifecycle_one in Accepted.
    destruct (next_lifecycle s command) as [after|] eqn:Step.
    + destruct (replay after tail) as [replies' final'] eqn:Tail.
      inversion Accepted; subst final.
      eapply IH; [eapply joint_next_preserves_lifetime; eassumption|exact Tail].
    + destruct (replay s tail) as [replies' final'] eqn:Tail.
      inversion Accepted; subst final. eapply IH; eassumption.
Qed.

Theorem joint_replay_from_initial_preserves_lifetime commands replies final :
  replay initial_lifecycle commands = (replies, final) -> lifetime_safe (invocation final).
Proof.
  apply joint_replay_preserves_lifetime. split; [exact C.start_covers|].
  intros g (i & view & status & At & _). discriminate.
Qed.

(** The route batch produces real, pinned invocations before releasing the
    dispatcher lock. The extra state authorizes body entry and records which
    exact work receipt owns the next admitted body's completion. *)
Inductive OrderedPhase := ReservedBody | EnteredBody | DiscardedBody.
Record OrderedReceipt := ordered_receipt {
  ordered_call : nat;
  body_phase : OrderedPhase;
  forwarded_work : option nat
}.
Record OrderedChain := ordered_chain {
  route_sealed : bool;
  ordered_receipts : list OrderedReceipt
}.
Record OrderedBook := ordered_book {
  ordered_chains : D.Map OrderedChain;
  ordered_location : D.Map (nat * nat)
}.
Definition empty_ordered := ordered_book [] [].

Definition update_ordered book request next :=
  ordered_book (D.put (ordered_chains book) request next) (ordered_location book).
Definition ordered_chain_at book request := D.get (ordered_chains book) request.
Definition receipt_at chain index := nth_error (ordered_receipts chain) index.

Definition reserve_ordered book request call : option OrderedBook :=
  match ordered_chain_at book request with
  | None => Some book
  | Some chain =>
      let members := ordered_receipts chain in
      D.guarded (negb (route_sealed chain) && negb (D.has (ordered_location book) call))
        (ordered_book (D.put (ordered_chains book) request
          (ordered_chain false (members ++ [ordered_receipt call ReservedBody None])))
          (D.put (ordered_location book) call (request, length members)))
  end.

Definition seal_ordered book request :=
  match ordered_chain_at book request with
  | None => book
  | Some chain => update_ordered book request (ordered_chain true (ordered_receipts chain))
  end.

Definition order_slot book request index call :=
  let? chain := (ordered_chain_at book request) in
  let? receipt := (receipt_at chain index) in
  D.guarded (route_sealed chain && Nat.eqb (ordered_call receipt) call) (chain, receipt).

Definition replace_receipt book request chain index receipt :=
  update_ordered book request (ordered_chain (route_sealed chain)
    (I.replace_at index receipt (ordered_receipts chain))).

Definition local_status s call := option_map snd (I.invocations (C.model (invocation s)) call).
Definition can_enter_body s call :=
  C.lookup_matches bool_dec (option_map C.enterb (local_status s call)) true && ancestor_authority s call.
Definition has_body_ended s call :=
  match local_status s call with
  | Some status => match I.phase status with I.Running => false | _ => true end
  | None => false
  end.
Definition not_revoked s call :=
  C.lookup_matches bool_dec (option_map I.revoked (local_status s call)) false.
Definition prefix_allows s chain index :=
  forallb (fun entry => not_revoked s (ordered_call entry)) (firstn index (ordered_receipts chain)).

Definition slot_for_call book call :=
  let? place := (D.get (ordered_location book) call) in
  let '(request, index) := place in
  let? slot := (order_slot book request index call) in Some (index, slot).

Definition ordered_body_authority s book call :=
  match D.get (ordered_location book) call with
  | None => true
  | Some _ =>
      match slot_for_call book call with
      | Some (index, (chain, receipt)) =>
          match body_phase receipt with
          | EnteredBody => prefix_allows s chain index
          | _ => false
          end
      | None => false
      end
  end.

Fixpoint ordered_path_allows fuel s book call : bool :=
  ordered_body_authority s book call &&
  match D.get (child_parents (linkage s)) call with
  | None => true
  | Some (parent, _) =>
      match fuel with
      | 0 => false
      | S remaining => ordered_path_allows remaining s book parent
      end
  end.
Definition ordered_parents_allow s book call :=
  match D.get (child_parents (linkage s)) call with
  | None => true
  | Some (parent, _) => ordered_path_allows (length (child_parents (linkage s))) s book parent
  end.
Definition ordered_entry_allowed s book chain index call :=
  can_enter_body s call && ordered_parents_allow s book call && prefix_allows s chain index.

Definition previous_forwarded chain index :=
  match index with
  | 0 => true
  | S previous =>
      match receipt_at chain previous with
      | Some receipt => match body_phase receipt, forwarded_work receipt with
        | EnteredBody, Some _ => true | _, _ => false end
      | None => false
      end
  end.
Definition body_pending receipt :=
  match body_phase receipt with ReservedBody => true | _ => false end.
Definition next_pending chain index :=
  match receipt_at chain (S index) with None => true | Some later => body_pending later end.
Definition previous_stopped s chain index :=
  match index with
  | 0 => false
  | S previous =>
      match receipt_at chain previous with
      | Some receipt => match body_phase receipt, forwarded_work receipt with
        | DiscardedBody, _ => true
        | EnteredBody, None => has_body_ended s (ordered_call receipt)
        | _, _ => false end
      | None => false
      end
  end.

Definition enter_ordered s book request index call :=
  let? slot := (order_slot book request index call) in
  let '(chain, receipt) := slot in
  D.guarded (body_pending receipt && previous_forwarded chain index &&
    ordered_entry_allowed s book chain index call)
    (replace_receipt book request chain index (ordered_receipt call EnteredBody None)).

Definition forward_ordered s book request index call work :=
  let? slot := (order_slot book request index call) in
  let '(chain, receipt) := slot in
  match body_phase receipt, forwarded_work receipt with
  | EnteredBody, None =>
      D.guarded (ordered_entry_allowed s book chain index call && next_pending chain index)
        (replace_receipt book request chain index (ordered_receipt call EnteredBody (Some work)))
  | _, _ => None
  end.

Definition discard_ordered s book request index call :=
  let? slot := (order_slot book request index call) in
  let '(chain, receipt) := slot in
  D.guarded (body_pending receipt && (negb (ordered_entry_allowed s book chain index call) ||
    previous_stopped s chain index))
    (replace_receipt book request chain index (ordered_receipt call DiscardedBody None)).

Definition ordered_drainb s chain index receipt work :=
  match forwarded_work receipt, receipt_at chain (S index) with
  | Some expected, Some child =>
      negb (Nat.eqb expected work) || negb (D.has (D.calls (base s)) (ordered_call child))
  | _, _ => true
  end.
Definition ordered_local_allowed s book call action :=
  let authority := ordered_path_allows (length (child_parents (linkage s))) s book call in
  match D.get (ordered_location book) call with
  | None => if opens_authority action then authority else true
  | Some _ =>
      match slot_for_call book call with
      | None => false
      | Some (index, (chain, receipt)) =>
          match body_phase receipt, action with
          | ReservedBody, I.Signal => true
          | ReservedBody, _ => false
          | DiscardedBody, (I.Signal | I.BodyFinished | I.Acknowledge) => true
          | DiscardedBody, _ => false
          | EnteredBody, I.FinishWork ticket => ordered_drainb s chain index receipt ticket
          | EnteredBody, _ => if opens_authority action then authority else true
          end
      end
  end.

Definition ordered_plan s book command : option OrderedBook :=
  let permits call := ordered_path_allows (length (child_parents (linkage s))) s book call in
  match command with
  | Route request caller _ _ mode decision _ =>
      let allowed := match caller with None => true | Some call => permits call end in
      let updated := match mode, decision with
        | D.Middleware, D.RouteValue => update_ordered book request (ordered_chain false [])
        | _, _ => book end in
      D.guarded allowed updated
  | Lifecycle (D.CallEvent request call _ _ _ _) => reserve_ordered book request call
  | Lifecycle (D.RouteEnd request _) => Some (seal_ordered book request)
  | Lifecycle (D.ProviderCall parent _ _ _ _ _ | D.LocalScope parent _ _) => D.guarded (permits parent) book
  | Local call action => D.guarded (ordered_local_allowed s book call action) book
  | OrderedEnter request index call => enter_ordered s book request index call
  | OrderedNext request index call ticket => forward_ordered s book request index call ticket
  | OrderedDiscard request index call => discard_ordered s book request index call
  | _ => Some book
  end.

(** The startup ledger is driven by the same base events. The only additional
    observations are the driver ticket transitions between those events. *)
Record CombinedState := combined {
  lifecycle : State;
  startup_ledger : P.State;
  reservation_tokens : D.Map (list nat);
  pending_ordered : OrderedBook;
  projection_book : A.Book;
  snapshots : B.Ledger;
  realm_book : R.Book
}.
Definition initial := combined initial_lifecycle P.initial [] empty_ordered A.empty B.empty R.empty.
Definition direct s := base (lifecycle s).

Definition startup_dependencies d e :=
  nodup Nat.eq_dec (map snd (D.view e) ++
    match D.episode_parent d e with Some g => [g] | None => [] end).

Definition startup_tokens e :=
  rev (map fst (filter (fun row => D.startup_kind (snd row)) (D.journal e))).

Definition reserve_commands g (tokens : list nat) :=
  map (fun ticket => P.Perform g (P.Reserve ticket)) (seq 0 (length tokens)).

Definition tracked s g :=
  D.has (reservation_tokens s) g.
Definition project_lifecycle s g action :=
  if tracked s g then [P.Perform g action] else [].

Definition ticket_token s g t :=
  let? tokens := (D.get (reservation_tokens s) g) in nth_error tokens t.

Fixpoint token_index token tokens :=
  match tokens with
  | [] => None
  | first :: rest =>
      if Nat.eqb token first then Some 0 else option_map S (token_index token rest)
  end.

Definition startup_ticket_index s g token :=
  let? tokens := (D.get (reservation_tokens s) g) in token_index token tokens.

Definition ticket_not_awaiting slot :=
  negb (P.matches P.ticket_eq_dec slot (P.ResourceTicket I.Awaiting)).

Definition startup_fault_evidence attempt :=
  existsb (fun slot =>
    match slot with P.ResourceTicket I.Owned | P.ResourceTicket I.Refused => true | _ => false end)
    (P.tickets attempt) && forallb ticket_not_awaiting (P.tickets attempt).

Definition settled_attempt ledger g :=
  match P.lookup ledger g with
  | Some attempt => forallb ticket_not_awaiting (P.tickets attempt)
  | None => true
  end.

Definition prepared_attempt ledger g :=
  match P.lookup ledger g with
  | Some attempt => forallb (fun slot => P.matches P.ticket_eq_dec slot P.Prepared) (P.tickets attempt)
  | None => true
  end.

Definition valid_fault s g :=
  match D.episode_at (direct s) g with
  | Some e =>
      if D.starting e && D.has_startup_jobs e
      then (D.job_failed (D.startup_jobs e) || (D.queue_ready e && negb (D.completed_provisions (direct s) e))) &&
        settled_attempt (startup_ledger s) g
      else match P.lookup (startup_ledger s) g with
           | Some attempt => negb (D.starting e) || startup_fault_evidence attempt
           | None => true
           end
  | None => true
  end.

Definition worker_done s g :=
  let? e := (D.episode_at (direct s) g) in
  let prepared := if D.starting e
    then prepared_attempt (startup_ledger s) g
    else D.draining e && settled_attempt (startup_ledger s) g in
  if D.has_startup_jobs e || D.has (startup_ledger s) g then Some prepared else None.

Definition legacy_job_failure ledger g e :=
  let q := D.startup_jobs e in
  match P.lookup ledger g with
  | Some attempt =>
      let latest := pred (D.lease_cursor q) in
      Nat.eqb (D.job_leases q) 1 &&
      (P.ticket_is attempt latest (P.ResourceTicket I.Owned) ||
       P.ticket_is attempt latest (P.ResourceTicket I.Refused))
  | None => false
  end.

Definition valid_job_end s g job (successful : bool) :=
  if successful then prepared_attempt (startup_ledger s) g
  else settled_attempt (startup_ledger s) g &&
    match D.episode_at (direct s) g with
    | Some e =>
        if D.current_startup (direct s) e then
          match D.current_job e job with
          | Some true => true
          | Some false => legacy_job_failure (startup_ledger s) g e
          | None => false
          end
        else true
    | None => false
    end.

Definition lease_plan s g ticket token : option (D.Map (list nat) * list P.Command) :=
  let? e := (D.episode_at (direct s) g) in
  match D.get (reservation_tokens s) g with
  | None =>
      let deps := startup_dependencies (direct s) e in
      D.guarded (Nat.eqb ticket 0 && forallb (D.active_id (direct s)) deps)
        (D.put (reservation_tokens s) g [token], [P.Begin g deps; P.Perform g (P.Reserve ticket)])
  | Some prior =>
      D.guarded (Nat.eqb ticket (length prior))
        (D.put (reservation_tokens s) g (prior ++ [token]), [P.Perform g (P.ReserveLater ticket)])
  end.

Definition valid_undo s g token :=
  match startup_ticket_index s g token with
  | None => true
  | Some ticket =>
      match P.lookup (startup_ledger s) g with
      | Some attempt => match nth_error (P.tickets attempt) ticket with
                        | Some slot => P.terminalb slot
                        | None => false
                        end
      | None => false
      end
  end.

Definition quiet_plan s (actions : list P.Command) := (reservation_tokens s, actions).
Definition lifecycle_plan s command : option (D.Map (list nat) * list P.Command) :=
  match command with
  | D.Fault g => D.guarded (valid_fault s g) (quiet_plan s [])
  | D.StartingEvent g =>
      let? e := (D.episode_at (direct s) g) in
      if D.has_startup_jobs e then Some (quiet_plan s [])
      else
        let deps := startup_dependencies (direct s) e in
        let tokens := startup_tokens e in
        D.guarded (D.nonempty tokens && D.unique_ids tokens && forallb (D.active_id (direct s)) deps)
          (D.put (reservation_tokens s) g tokens, P.Begin g deps :: reserve_commands g tokens)
  | D.StartupLease g _ ticket token => lease_plan s g ticket token
  | D.StartupJobEnd g job ok => D.guarded (valid_job_end s g job ok) (quiet_plan s [])
  | D.StartupDone g =>
      let? done := (worker_done s g) in D.guarded done (quiet_plan s [])
  | D.Close _ generations =>
      Some (quiet_plan s (flat_map (fun g => project_lifecycle s g P.Close) generations))
  | D.Publish g => Some (quiet_plan s (project_lifecycle s g P.Publish))
  | D.Undo g token => D.guarded (valid_undo s g token) (quiet_plan s [])
  | D.Finish g => Some (quiet_plan s (project_lifecycle s g P.Dispose))
  | _ => Some (quiet_plan s [])
  end.

Definition ticket_action ticket event :=
  match event with
  | TicketStarted => P.Start ticket
  | TicketAcquired => P.Acquired ticket
  | TicketRefused => P.Refused ticket
  | TicketPrepared => P.Prepare ticket
  | TicketClaimed => P.Claim ticket
  | TicketReleased => P.CompleteCleanup ticket false
  | TicketLeaked => P.CompleteCleanup ticket true
  end.

Definition admissible_ticket d e token event :=
  match event with
  | TicketStarted | TicketPrepared =>
      D.starting e && D.startup_pending e && D.current d e && D.fault_free d e
  | TicketAcquired | TicketRefused =>
      D.startup_pending e && (D.starting e || D.draining e)
  | TicketClaimed | TicketReleased | TicketLeaked =>
      D.cleaning e &&
        match D.claimed e with Some actual => Nat.eqb token actual | None => false end
  end.

Definition active_job_for_ticket e event :=
  match event with
  | TicketStarted | TicketPrepared =>
      negb (D.has_startup_jobs e) || D.job_running (D.startup_jobs e)
  | _ => true
  end.

Definition ticket_plan s g ticket event :=
  match D.active_batch (D.routing_state (direct s)) with
  | Some _ => None
  | None =>
      let? e := (D.episode_at (direct s) g) in
      let? token := (ticket_token s g ticket) in
      D.guarded (admissible_ticket (direct s) e token event && active_job_for_ticket e event)
        (quiet_plan s [P.Perform g (ticket_action ticket event)])
  end.

Definition startup_settled attempt :=
  P.phase_is attempt P.Published || P.phase_is attempt P.Disposed.

Definition startup_plan s command :=
  match command with
  | Lifecycle event => lifecycle_plan s event
  | StartupEvent g ticket event => ticket_plan s g ticket event
  | JointComplete =>
      D.guarded (forallb (fun row => startup_settled (snd row)) (startup_ledger s))
        (quiet_plan s [])
  | _ => Some (quiet_plan s [])
  end.

Definition projected_owned_event generation token item key :=
  match key with
  | None => D.Own generation token item
  | Some order_key => D.OwnOrdered generation token item order_key
  end.

Definition plain_command command :=
  match command with
  | DeclareProjected component row resources _ _ | DeclarePublished component row resources _ _ =>
      Declare component row resources
  | ProjectedOwn generation token item key _ _ => Lifecycle (projected_owned_event generation token item key)
  | ProjectedStartCall call service provider ticket _ _ => Local call (I.StartCall service provider ticket)
  | ProjectedRoute request caller ticket service mode result provider _ _ =>
      Route request caller ticket service mode result provider
  | RealmRoot instance component root _ => Lifecycle (D.Root instance component root)
  | RealmRoute _ request service mode result provider _ => Route request None None service mode result provider
  | _ => command
  end.

Definition outside_admission_batch s :=
  match D.active_batch (D.routing_state (direct s)) with
  | None => Some (lifecycle s)
  | Some _ => None
  end.

Definition lifecycle_projection s command :=
  match command with
  | StartupEvent _ _ _ => Some (lifecycle s)
  | OrderedNext _ _ call ticket => local_next (lifecycle s) call (I.StartTracked ticket)
  | OrderedEnter _ _ _ | OrderedDiscard _ _ _ | Projection _ _ _ _ | ProjectedObserve _ _ _ _ _
  | ProjectionStartup _ _ _ _ _ | SnapshotSeal _ _ _ _ | SnapshotRead _ _ _ _ _ _ _
  | RealmDeclare _ _ | LaneDeclare _ _ _ | RealmPlacement _ _ _ | RealmAdmit _ | RealmObserve _ _ _ _ _ =>
      outside_admission_batch s
  | _ => next_lifecycle (lifecycle s) (plain_command command)
  end.

Definition with_captured_caller {X : Type} d call (check : nat -> option X) :=
  let? generation := (A.call_owner d call) in check generation.

Definition direct_owned s generation item :=
  match D.binding item with
  | Some (service, _) => A.direct_allowed (projection_book s) (direct s) generation service
  | None => Some tt
  end.

Definition direct_route s caller ticket service :=
  match caller, ticket with
  | None, None => Some tt
  | Some call, Some work_ticket =>
      let? authorized := (with_captured_caller (direct s) call
        (fun owner => A.direct_allowed (projection_book s) (direct s) owner service)) in
      match A.stored_stamp (projection_book s) call work_ticket with
      | None => Some authorized
      | Some _ => None
      end
  | _, _ => None
  end.

Definition stamped_route s caller ticket service witness :=
  match caller, ticket with
  | None, None => A.projected_host_allowed (projection_book s) witness service
  | Some call, Some work_ticket =>
      let? authorized := (with_captured_caller (direct s) call
        (fun generation => A.projected_allowed (projection_book s) (direct s) generation A.Invoke witness service)) in
      let? prior := (A.stored_stamp (projection_book s) call work_ticket) in
      D.guarded (A.same_stamp prior witness) authorized
  | _, _ => None
  end.

Definition projection_plan s command :=
  let book := projection_book s in
  let d := direct s in
  match command with
  | Projection alias service activation invocation => A.declare_alias book alias service activation invocation
  | ProjectionStartup alias service activation invocation startup =>
      A.declare_alias_full book alias service activation invocation startup
  | DeclareProjected component row _ projections bases
  | DeclarePublished component row _ (Some (projections, bases)) _ =>
      A.declare_grants book component row (A.grant_set projections bases)
  | Lifecycle (D.Own generation _ item | D.OwnOrdered generation _ item _) =>
      let? _ := (direct_owned s generation item) in Some book
  | ProjectedOwn generation _ item _ alias member =>
      let? binding := (D.binding item) in
      let? _ := (A.projected_allowed book d generation A.Activate (A.stamp alias member) (fst binding)) in
      Some book
  | Local call (I.StartCall service _ _) =>
      let? _ := (with_captured_caller d call (fun generation => A.direct_allowed book d generation service)) in
      Some book
  | ProjectedStartCall call service _ ticket alias member =>
      let witness := A.stamp alias member in
      let? _ := (with_captured_caller d call
        (fun generation => A.projected_allowed book d generation A.Invoke witness service)) in
      Some (A.mark_read book call ticket witness)
  | Route _ caller ticket service _ _ _ =>
      let? _ := (direct_route s caller ticket service) in Some book
  | ProjectedRoute _ caller ticket service _ _ _ alias member =>
      let? _ := (stamped_route s caller ticket service (A.stamp alias member)) in Some book
  | RealmRoute _ _ service _ _ _ (Some (alias, member)) =>
      let? _ := (A.projected_host_allowed book (A.stamp alias member) service) in Some book
  | ProjectedObserve service result provider alias member
  | RealmObserve _ service result provider (Some (alias, member)) =>
      let? _ := (A.projected_host_allowed book (A.stamp alias member) service) in
      let? expected := (D.route_binding d None service) in
      D.guarded (if D.binding_result_eq (result, provider) expected then true else false) book
  | RealmObserve _ service result provider None =>
      let? expected := (D.route_binding d None service) in
      D.guarded (if D.binding_result_eq (result, provider) expected then true else false) book
  | Lifecycle (D.Ack call) => Some (A.drop_call book call)
  | _ => Some book
  end.

Definition observation_plan s command :=
  let l := snapshots s in
  let d := direct s in
  match command with
  | Declare _ row _ | DeclareProjected _ row _ _ _ => B.declare l row []
  | DeclarePublished _ row _ _ schema => B.declare l row schema
  | Lifecycle (D.Publish generation) => B.complete l d generation
  | SnapshotSeal generation service member value => B.seal l d generation service member value
  | SnapshotRead generation job provider service member value authority =>
      B.read l (projection_book s) d generation job provider service member value authority
  | _ => Some l
  end.

Definition realm_plan s command :=
  let book := realm_book s in
  let d := direct s in
  let grants := projection_book s in
  match command with
  | RealmDeclare realm imports => R.declare_realm book grants realm imports
  | LaneDeclare lane realm protocol =>
      if R.mentioned_in_declared_legacy_lane book (D.declarations d) (resource_authority (lifecycle s)) lane
      then None else R.declare_lane book lane realm protocol
  | RealmPlacement component realm source =>
      let? _ := (D.guarded (negb (D.has (D.declarations d) component)) tt) in
      R.declare_placement book component realm source
  | RealmAdmit roots => R.admit book d roots
  | Declare component row resources => R.validate_declaration book grants component row resources None
  | DeclareProjected component row resources aliases bases =>
      R.validate_declaration book grants component row resources (Some (aliases, bases))
  | DeclarePublished component row resources authority _ =>
      R.validate_declaration book grants component row resources authority
  | RealmRoot _ component _ realm => R.root_allowed book component realm
  | RealmRoute realm _ service _ _ _ authority | RealmObserve realm service _ _ authority =>
      R.host_allowed book grants realm service authority
  | Lifecycle (D.Root _ component _) => D.guarded (negb (D.has (R.placements book) component)) book
  | ProjectedObserve service _ _ _ _
  | Route _ None _ service _ _ _ | ProjectedRoute _ None _ service _ _ _ _ _ =>
      D.guarded (negb (D.has (R.lanes book) service)) book
  | _ => Some book
  end.

Fixpoint execute_startup ledger actions :=
  match actions with
  | [] => Some ledger
  | action :: rest => let? after := (P.next ledger action) in execute_startup after rest
  end.

Definition next s command :=
  let? d := (lifecycle_projection s command) in
  let? book := (ordered_plan (lifecycle s) (pending_ordered s) (plain_command command)) in
  let? grants := (projection_plan s command) in
  let? observations := (observation_plan s command) in
  let? realms := (realm_plan s command) in
  let? plan := (startup_plan s command) in
  let '(tokens, actions) := plan in
  let? ledger := (execute_startup (startup_ledger s) actions) in
  Some (combined d ledger tokens book grants observations realms).

Definition replay_one s command :=
  match next s command with Some after => (true, after) | None => (false, s) end.

Lemma accepted_ordered_projection s command after :
  next s command = Some after ->
  lifecycle_projection s command = Some (lifecycle after) /\
  ordered_plan (lifecycle s) (pending_ordered s) (plain_command command) = Some (pending_ordered after).
Proof.
  unfold next.
  destruct (lifecycle_projection s command) as [l|]; [|discriminate].
  cbn [D.then_check].
  destruct (ordered_plan (lifecycle s) (pending_ordered s) (plain_command command)) as [book|]; [|discriminate].
  cbn [D.then_check]. destruct (projection_plan s command) as [grants|]; [|discriminate].
  cbn [D.then_check]. destruct (observation_plan s command); [|discriminate].
  cbn [D.then_check]. destruct (realm_plan s command); [|discriminate].
  cbn [D.then_check]. destruct (startup_plan s command) as [[tokens actions]|]; [|discriminate].
  cbn [D.then_check]. destruct (execute_startup (startup_ledger s) actions); [|discriminate].
  cbn [D.then_check]. intros [= <-]. split; reflexivity.
Qed.

Lemma accepted_projection_plan s command after :
  next s command = Some after -> projection_plan s command = Some (projection_book after).
Proof.
  unfold next. destruct (lifecycle_projection s command) as [l|]; [|discriminate].
  cbn [D.then_check].
  destruct (ordered_plan (lifecycle s) (pending_ordered s) (plain_command command)) as [ordered|];
    [|discriminate]. cbn [D.then_check].
  destruct (projection_plan s command) as [book|]; [|discriminate]. cbn [D.then_check].
  destruct (observation_plan s command); [|discriminate].
  cbn [D.then_check]. destruct (realm_plan s command); [|discriminate]. cbn [D.then_check].

  destruct (startup_plan s command) as [[tokens actions]|]; [|discriminate]. cbn [D.then_check].
  destruct (execute_startup (startup_ledger s) actions); [|discriminate].
  cbn [D.then_check]. intros [= <-]. reflexivity.
Qed.

Lemma accepted_observation_plan s command after :
  next s command = Some after -> observation_plan s command = Some (snapshots after).
Proof.
  unfold next. destruct (lifecycle_projection s command) as [l|]; [|discriminate].
  cbn [D.then_check].
  destruct (ordered_plan (lifecycle s) (pending_ordered s) (plain_command command)); [|discriminate].
  cbn [D.then_check]. destruct (projection_plan s command); [|discriminate].
  cbn [D.then_check]. destruct (observation_plan s command); [|discriminate].
  cbn [D.then_check]. destruct (realm_plan s command); [|discriminate].
  cbn [D.then_check]. destruct (startup_plan s command) as [[tokens actions]|]; [|discriminate].
  cbn [D.then_check]. destruct (execute_startup (startup_ledger s) actions); [|discriminate].
  cbn [D.then_check]. intros [= <-]. reflexivity.
Qed.

Lemma accepted_realm_plan s command after :
  next s command = Some after -> realm_plan s command = Some (realm_book after).
Proof.
  unfold next. destruct (lifecycle_projection s command); [|discriminate].
  cbn [D.then_check].
  destruct (ordered_plan (lifecycle s) (pending_ordered s) (plain_command command)); [|discriminate].
  cbn [D.then_check]. destruct (projection_plan s command); [|discriminate].
  cbn [D.then_check]. destruct (observation_plan s command); [|discriminate].
  cbn [D.then_check]. destruct (realm_plan s command); [|discriminate].
  cbn [D.then_check]. destruct (startup_plan s command) as [[tokens actions]|]; [|discriminate].
  cbn [D.then_check]. destruct (execute_startup (startup_ledger s) actions); [|discriminate].
  cbn [D.then_check]. intros [= <-]. reflexivity.
Qed.

Theorem accepted_realm_root_retains_exact_admitted_placement s after instance component root realm :
  next s (RealmRoot instance component root realm) = Some after ->
  exists placement,
    D.get (R.placements (realm_book s)) component = Some placement /\ R.placement_realm placement = realm /\
    In component (R.roots (realm_book s)) /\ D.next (direct s) (D.Root instance component root) = Some (direct after).
Proof.
  intros Accepted. pose proof (accepted_realm_plan _ _ _ Accepted) as Registered.
  apply accepted_ordered_projection in Accepted as [Physical _].
  apply R.checked_root_requires_same_admitted_realm in Registered as (placement & At & Room & Admitted & _).
  cbn [lifecycle_projection plain_command next_lifecycle lifecycle_next] in Physical.
  destruct (D.next (direct s) (D.Root instance component root)) as [written|] eqn:Write;
    change (base (lifecycle s)) with (direct s) in Physical; rewrite Write in Physical;
    cbn [D.then_check] in Physical; try discriminate.
  injection Physical as Same. exists placement. repeat split; try assumption.
  unfold direct. now rewrite <- Same.
Qed.

Theorem accepted_realm_host_route_uses_actual_qualified_lane_and_export
    s after realm request service mode result provider authority :
  next s (RealmRoute realm request service mode result provider authority) = Some after ->
  exists origin protocol,
    D.get (R.lanes (realm_book s)) service = Some (origin, protocol) /\
    R.F.resolve (R.logical (realm_book s) (projection_book s)) (R.catalog (realm_book s)) realm
      (R.handle protocol (option_map fst authority)) = Some (origin, protocol) /\
    D.route_binding (direct s) None service = Some (result, provider).
Proof.
  intros Accepted. pose proof (accepted_realm_plan _ _ _ Accepted) as Registered.
  apply accepted_ordered_projection in Accepted as [Physical _].
  apply R.checked_host_access_uses_exact_authorized_lane in Registered as (origin & protocol & Key & Allowed & _).
  cbn [lifecycle_projection plain_command next_lifecycle] in Physical. unfold start_route in Physical.
  change (base (lifecycle s)) with (direct s) in Physical.
  destruct (D.next (direct s) (D.Route request None service mode result provider)) as [written|] eqn:Routed;
    [|discriminate]. apply D.route_checks_exact_origin in Routed as [Exact _].
  exists origin, protocol. tauto.
Qed.

Theorem checked_realm_extension_is_atomic_and_validates_prospective_predecessors s after proposed :
  next s (RealmAdmit proposed) = Some after -> lifecycle after = lifecycle s /\
  R.catalog (realm_book after) = R.catalog (realm_book s) /\
  R.lanes (realm_book after) = R.lanes (realm_book s) /\
  R.placements (realm_book after) = R.placements (realm_book s) /\
  (forall component, In component (R.roots (realm_book after)) <->
    In component (R.roots (realm_book s)) \/ In component proposed) /\
  exists order, R.FeasibleOrder (D.declarations (direct s))
    (R.catalog_closure (D.declarations (direct s)) (length (D.declarations (direct s)))
      (R.roots (realm_book after))) order.
Proof.
  intros Accepted. pose proof (accepted_realm_plan _ _ _ Accepted) as Registered.
  apply accepted_ordered_projection in Accepted as [Physical _].
  cbn [lifecycle_projection] in Physical. unfold outside_admission_batch in Physical.
  destruct (D.active_batch (D.routing_state (direct s))); [discriminate|].
  injection Physical as <-. split; [reflexivity|].
  exact (R.admitted_catalog_keeps_prior_placement_and_checks_prospective_graph _ _ _ _ Registered).
Qed.

Theorem accepted_snapshot_seal_has_exact_staged_owner_and_unoccupied_member
    s after generation service member value :
  next s (SnapshotSeal generation service member value) = Some after ->
  exists e row,
    D.episode_at (direct s) generation = Some e /\ D.episode_definition (direct s) e = Some row /\
    B.in_sealing_phase (direct s) e = true /\ D.has (D.provisions row) service = true /\
    In service (D.staged e) /\ In member (B.shape_of (B.schemas (snapshots s)) service) /\
    B.sealed_value (snapshots s) generation service member = None /\
    B.sealed_value (snapshots after) generation service member = Some value.
Proof.
  intros Accepted. apply accepted_observation_plan in Accepted.
  exact (B.seal_records_exact_unoccupied_member _ _ _ _ _ _ _ Accepted).
Qed.

Theorem accepted_publish_requires_all_published_member_seals s after generation e row :
  next s (Lifecycle (D.Publish generation)) = Some after ->
  D.episode_at (direct s) generation = Some e -> D.episode_definition (direct s) e = Some row ->
  forall service priority member,
    In (service, priority) (D.provisions row) -> In member (B.shape_of (B.schemas (snapshots s)) service) ->
    exists value, B.sealed_value (snapshots s) generation service member = Some value.
Proof.
  intros Accepted. apply accepted_observation_plan in Accepted.
  exact (B.publish_requires_all_declared_seals _ _ _ _ _ _ Accepted).
Qed.

Theorem accepted_snapshot_read_checks_current_captured_provider_and_sealed_answer
    s after consumer job provider service member value authority :
  next s (SnapshotRead consumer job provider service member value authority) = Some after ->
  snapshots after = snapshots s /\ exists e,
    D.episode_at (direct s) consumer = Some e /\ D.current_startup (direct s) e = true /\
    D.current_job e job = Some true /\ D.get (D.view e) service = Some provider /\
    D.active_id (direct s) provider = true /\ B.sealed_value (snapshots s) provider service member = Some value /\
    B.startup_authority (projection_book s) (direct s) consumer service member authority = Some tt.
Proof.
  intros Accepted. apply accepted_observation_plan in Accepted.
  exact (B.read_checks_current_scope_and_exact_committed_value _ _ _ _ _ _ _ _ _ _ _ Accepted).
Qed.

Theorem accepted_projected_snapshot_read_uses_scoped_startup_grant_and_seal
    s after consumer job provider service member value alias claimed :
  next s (SnapshotRead consumer job provider service member value (Some (alias, claimed))) = Some after ->
  claimed = member /\
  B.sealed_value (snapshots s) provider service member = Some value /\
  exists owner grant p,
    A.generation_component (direct s) consumer = Some owner /\ D.get (A.component_grants (projection_book s)) owner = Some grant /\
    D.get (A.known_aliases (projection_book s)) alias = Some p /\ In alias (A.granted_projections grant) /\
    A.allowed (A.rights p) A.Startup member = true /\ A.base_service p = service.
Proof.
  intros Accepted. apply accepted_snapshot_read_checks_current_captured_provider_and_sealed_answer in Accepted
    as (_ & e & _ & _ & _ & _ & _ & Value & Authority).
  apply B.projected_startup_read_checks_exact_phase_and_member in Authority as [Member Grant]. tauto.
Qed.

Corollary stale_or_forged_snapshot_read_is_refused s after consumer e job provider service member value authority :
  D.episode_at (direct s) consumer = Some e ->
  (D.current_startup (direct s) e = false \/ D.get (D.view e) service <> Some provider \/
    B.sealed_value (snapshots s) provider service member <> Some value) ->
  next s (SnapshotRead consumer job provider service member value authority) <> Some after.
Proof.
  intros Episode Guard Accepted. apply accepted_snapshot_read_checks_current_captured_provider_and_sealed_answer in Accepted
    as (_ & checked & At & Current & _ & Provider & _ & Value & _).
  assert (checked = e) by congruence. subst checked. intuition congruence.
Qed.

Theorem projected_declaration_is_fresh_at_exact_handle s after alias service activation invocation :
  next s (Projection alias service activation invocation) = Some after ->
  D.get (A.known_aliases (projection_book s)) alias = None /\
  D.get (A.known_aliases (projection_book after)) alias =
    Some (A.projection service (A.mask activation invocation)).
Proof.
  intros Accepted. apply accepted_projection_plan in Accepted.
  exact (A.declared_projection_is_frozen_at_exact_id _ _ _ _ _ _ Accepted).
Qed.

Lemma own_projects_to_unannotated_store_mutation d after generation token item key :
  D.next d (projected_owned_event generation token item key) = Some after ->
  exists owned, D.next d (D.Own generation token item) = Some owned /\ D.episodes after = D.episodes owned.
Proof.
  destruct key as [key|]; [|intros Accepted; exists after; auto].
  cbn [projected_owned_event D.next]. destruct (D.active_batch (D.routing_state d)); [discriminate|].
  cbn [D.ordinary_next]. destruct (D.episode_at d generation) as [e|]; [|discriminate].
  cbn [D.then_check]. unfold D.own_ordered_entry.
  destruct (D.kind item); try discriminate.
  destruct (D.own_entry d generation e token item) as [owned|] eqn:Own; [|discriminate].
  cbn [D.then_check]. intros [= <-]. exists owned. split; [reflexivity|reflexivity].
Qed.

Theorem projected_own_checks_exact_activation_right_and_physical_write
    s after generation token item key alias member :
  next s (ProjectedOwn generation token item key alias member) = Some after ->
  exists owner granted p before provider,
    A.generation_component (direct s) generation = Some owner /\
    D.get (A.component_grants (projection_book s)) owner = Some granted /\
    D.get (A.known_aliases (projection_book s)) alias = Some p /\ In alias (A.granted_projections granted) /\
    A.allowed (A.rights p) A.Activate member = true /\
    D.binding item = Some (A.base_service p, provider) /\
    D.episode_at (direct s) generation = Some before /\ D.owns_exact_binding before generation item /\
    ~ In token (D.used_tokens (direct s)) /\
    D.episode_at (direct after) generation = Some (D.push_owned before token item).
Proof.
  intros Accepted. pose proof (accepted_projection_plan _ _ _ Accepted) as Plan.
  apply accepted_ordered_projection in Accepted as [Base _].
  cbn [projection_plan] in Plan.
  destruct (D.binding item) as [[service provider]|] eqn:Bound; [|discriminate].
  cbn [D.then_check fst] in Plan.
  destruct (A.projected_allowed _ _ _ _ _ _) as [[]|] eqn:Authority in Plan; [|discriminate].
  apply A.checked_projected_use_has_exact_owner_member_and_base in Authority
    as (owner & granted & p & Owner & Grant & Handle & InGrant & Member & Canonical).
  cbn [lifecycle_projection plain_command next_lifecycle lifecycle_next] in Base.
  assert (Mutation : exists d, D.next (direct s) (projected_owned_event generation token item key) = Some d /\
    direct after = d).
  { unfold direct in *. destruct key as [key|];
      cbn [projected_owned_event lifecycle_next] in *;
      match type of Base with
      | context [D.next ?before ?event] => destruct (D.next before event) as [d|] eqn:Physical
      end;
      cbn [D.then_check] in Base; try discriminate; injection Base as <-; eauto. }
  destruct Mutation as (physical & Mutated & After).
  apply own_projects_to_unannotated_store_mutation in Mutated as (owned & Wrote & Episodes).
  apply D.own_records_exact_binding_and_fresh_token in Wrote as (before & Episode & Fresh & Valid & New).
  exists owner, granted, p, before, provider. cbn [A.projection_id A.member_id] in *.
  rewrite Canonical, After. unfold D.episode_at in *. rewrite Episodes. tauto.
Qed.

Theorem projected_start_call_records_exact_owner_and_member_work
    s after call service provider ticket alias member :
  C.covers (invocation (lifecycle s)) ->
  next s (ProjectedStartCall call service provider ticket alias member) = Some after ->
  exists generation owner granted p,
    A.call_owner (direct s) call = Some generation /\
    A.generation_component (direct s) generation = Some owner /\
    D.get (A.component_grants (projection_book s)) owner = Some granted /\
    D.get (A.known_aliases (projection_book s)) alias = Some p /\ In alias (A.granted_projections granted) /\
    A.allowed (A.rights p) A.Invoke member = true /\ A.base_service p = service /\
    A.stored_stamp (projection_book after) call ticket = Some (A.stamp alias member) /\
    I.step no_dispatch (fun _ => base_ready (direct s)) (C.model (invocation (lifecycle s)))
      (I.Perform call (I.StartCall service provider ticket)) (C.model (invocation (lifecycle after))).
Proof.
  intros Cover Accepted. pose proof (accepted_projection_plan _ _ _ Accepted) as Plan.
  apply accepted_ordered_projection in Accepted as [Base _].
  cbn [projection_plan] in Plan. unfold with_captured_caller in Plan.
  destruct (A.call_owner (direct s) call) as [generation|] eqn:Generation; [|discriminate].
  cbn [D.then_check] in Plan.
  destruct (A.projected_allowed _ _ _ _ _ _) as [[]|] eqn:Authority in Plan; [|discriminate].
  apply A.checked_projected_use_has_exact_owner_member_and_base in Authority
    as (owner & granted & p & Owner & Grant & Handle & InGrant & Member & Canonical).
  cbn [lifecycle_projection plain_command] in Base.
  apply (accepted_local_checks_lifetime _ _ _ _ Cover) in Base as (_ & Step & _).
  injection Plan as <-. exists generation, owner, granted, p.
  assert (Stored : A.stored_stamp (A.mark_read (projection_book s) call ticket (A.stamp alias member))
    call ticket = Some (A.stamp alias member)).
  { unfold A.stored_stamp, A.mark_read. cbn [A.scoped_reads]. rewrite D.get_put_same.
    cbn [D.then_check]. apply D.get_put_same. }
  cbn [A.projection_id A.member_id] in *. tauto.
Qed.

Theorem projected_route_reuses_exact_authorized_work_and_captured_generation
    s after request call ticket name mode result provider alias member :
  next s (ProjectedRoute request (Some call) (Some ticket) name mode result provider alias member) = Some after ->
  exists scope job,
    D.get (D.calls (direct s)) call = Some scope /\
    D.get (D.captured_view scope) name = provider /\
    A.projected_allowed (projection_book s) (direct s) (D.handler_owner scope) A.Invoke
      (A.stamp alias member) name = Some tt /\
    A.stored_stamp (projection_book s) call ticket = Some (A.stamp alias member) /\
    work_of (linkage (lifecycle s)) call ticket = Some job /\
    name = service job /\ provider = Some (generation job).
Proof.
  intros Accepted. pose proof (accepted_projection_plan _ _ _ Accepted) as Plan.
  apply accepted_ordered_projection in Accepted as [Base _].
  cbn [lifecycle_projection plain_command] in Base.
  apply scoped_route_requires_exact_provider_work in Base
    as (scope & job & Scope & Binding & Work & _ & Service & Provider & _).
  cbn [projection_plan] in Plan. unfold stamped_route, with_captured_caller, A.call_owner in Plan.
  change (D.get (D.calls (direct s)) call = Some scope) in Scope. rewrite Scope in Plan.
  cbn [option_map D.then_check] in Plan.
  destruct (A.projected_allowed _ _ _ _ _ _) as [[]|] eqn:Authority in Plan; [|discriminate].
  cbn [D.then_check] in Plan. destruct (A.stored_stamp _ _ _) as [prior|] eqn:Stamp in Plan;
    [|discriminate]. cbn [D.then_check] in Plan.
  destruct (A.same_stamp prior (A.stamp alias member)) eqn:Same in Plan; [|discriminate].
  apply A.exact_stamp_keeps_projection_and_member in Same as ->.
  exists scope, job. repeat split; try assumption. symmetry; assumption.
Qed.

Theorem projected_host_observation_checks_member_and_real_export s after service result provider alias member :
  next s (ProjectedObserve service result provider alias member) = Some after ->
  A.projected_host_allowed (projection_book s) (A.stamp alias member) service = Some tt /\
  D.route_binding (direct s) None service = Some (result, provider).
Proof.
  intros Accepted. apply accepted_projection_plan in Accepted.
  cbn [projection_plan] in Accepted.
  destruct (A.projected_host_allowed _ _ _) as [[]|] eqn:Allowed in Accepted; [|discriminate].
  cbn [D.then_check] in Accepted. destruct (D.route_binding _ _ _) as [export|] eqn:Export in Accepted;
    [|discriminate]. cbn [D.then_check] in Accepted. apply D.guarded_accept in Accepted as [Guard _].
  destruct (D.binding_result_eq (result, provider) export) as [<-|Other]; [auto|discriminate].
Qed.

Theorem projected_only_base_refuses_unmarked_access s generation owner granted row service :
  A.generation_component (direct s) generation = Some owner ->
  D.get (D.declarations (direct s)) owner = Some row ->
  D.get (A.component_grants (projection_book s)) owner = Some granted ->
  ~ In service (A.granted_bases granted ++ map fst (D.provisions row)) ->
  A.direct_allowed (projection_book s) (direct s) generation service = None.
Proof.
  intros Owner Declared Grant Forbidden. unfold A.direct_allowed. rewrite Owner.
  cbn [D.then_check]. rewrite Declared, Grant. cbn [D.then_check].
  apply D.member_false_spec in Forbidden. now rewrite Forbidden.
Qed.

Lemma checked_ordered_slot book request index call chain receipt :
  order_slot book request index call = Some (chain, receipt) ->
  ordered_chain_at book request = Some chain /\ receipt_at chain index = Some receipt /\
  route_sealed chain = true /\ ordered_call receipt = call.
Proof.
  unfold order_slot.
  destruct (ordered_chain_at book request) as [known|] eqn:Chain; [|discriminate].
  cbn [D.then_check]. destruct (receipt_at known index) as [entry|] eqn:Entry; [|discriminate].
  cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [Guard [= <- <-]].
  apply andb_true_iff in Guard as [Sealed Call]. apply Nat.eqb_eq in Call. auto.
Qed.

Lemma replaced_ordered_slot book request index call chain previous updated :
  receipt_at chain index = Some previous -> route_sealed chain = true -> ordered_call updated = call ->
  order_slot (replace_receipt book request chain index updated) request index call =
  Some (ordered_chain (route_sealed chain) (I.replace_at index updated (ordered_receipts chain)), updated).
Proof.
  intros At Sealed Call. unfold order_slot, replace_receipt, update_ordered, ordered_chain_at.
  cbn [ordered_chains]. rewrite D.get_put_same. cbn [D.then_check route_sealed].
  unfold receipt_at in *. cbn [ordered_receipts].
  rewrite (I.replace_at_same _ _ _ _ At). cbn [D.then_check].
  now rewrite Sealed, Call, Nat.eqb_refl.
Qed.

Theorem ordered_admission_reserves_actual_call_at_next_slot s after request call owner provider token pins chain :
  ordered_chain_at (pending_ordered s) request = Some chain ->
  next s (Lifecycle (D.CallEvent request call owner provider token pins)) = Some after ->
  let index := length (ordered_receipts chain) in
  ordered_chain_at (pending_ordered after) request =
    Some (ordered_chain false (ordered_receipts chain ++ [ordered_receipt call ReservedBody None])) /\
  D.get (ordered_location (pending_ordered after)) call = Some (request, index).
Proof.
  intros Chain Accepted. apply accepted_ordered_projection in Accepted as [_ Book].
  cbn [plain_command ordered_plan] in Book. unfold reserve_ordered in Book. rewrite Chain in Book.
  apply D.guarded_accept in Book as [_ ->]. unfold ordered_chain_at.
  cbn [ordered_chains ordered_location]. now rewrite !D.get_put_same.
Qed.

Lemma forwarded_previous_slot chain index :
  previous_forwarded chain index = true ->
  index = 0 \/ exists previous receipt ticket, index = S previous /\
      receipt_at chain previous = Some receipt /\ body_phase receipt = EnteredBody /\
      forwarded_work receipt = Some ticket.
Proof.
  destruct index as [|previous]; [auto|]. cbn [previous_forwarded].
  destruct (receipt_at chain previous) as [entry|] eqn:At; [|discriminate].
  destruct entry as [call phase [ticket|]]; destruct phase; try discriminate.
  right. exists previous, (ordered_receipt call EnteredBody (Some ticket)), ticket. auto.
Qed.

Theorem ordered_entry_needs_exact_reservation_and_live_authority s after request index call :
  next s (OrderedEnter request index call) = Some after ->
  exists chain receipt view status,
    ordered_chain_at (pending_ordered s) request = Some chain /\
    receipt_at chain index = Some receipt /\ ordered_call receipt = call /\
    body_phase receipt = ReservedBody /\
    (index = 0 \/ exists previous prior ticket, index = S previous /\
      receipt_at chain previous = Some prior /\ body_phase prior = EnteredBody /\
      forwarded_work prior = Some ticket) /\
    I.invocations (C.model (invocation (lifecycle s))) call = Some (view, status) /\ I.may_enter status /\
    ancestor_authority (lifecycle s) call = true /\
    ordered_parents_allow (lifecycle s) (pending_ordered s) call = true /\
    prefix_allows (lifecycle s) chain index = true.
Proof.
  intros Accepted. apply accepted_ordered_projection in Accepted as [_ Book].
  cbn [plain_command ordered_plan] in Book. unfold enter_ordered in Book.
  destruct (order_slot (pending_ordered s) request index call) as [[chain receipt]|] eqn:Slot in Book;
    [|discriminate]. cbn [D.then_check] in Book.
  apply D.guarded_accept in Book as [Guard _].
  apply checked_ordered_slot in Slot as (Chain & At & _ & Call).
  unfold ordered_entry_allowed, can_enter_body, local_status in Guard.
  repeat rewrite andb_true_iff in Guard.
  destruct Guard as [[Pending Previous] [[[Local Ancestors] Parent] Prefix]].
  apply forwarded_previous_slot in Previous.
  apply C.lookup_matches_spec in Local.
  destruct (I.invocations (C.model (invocation (lifecycle s))) call) as [[view status]|] eqn:Status;
    [|discriminate]. cbn [option_map snd] in Local. injection Local as Enter.
  apply C.enterb_spec in Enter. unfold body_pending in Pending.
  destruct (body_phase receipt) eqn:Phase; [|discriminate|discriminate].
  exists chain, receipt, view, status. tauto.
Qed.

Theorem ordered_next_starts_fresh_work_and_is_one_shot s after request index call ticket :
  C.covers (invocation (lifecycle s)) ->
  next s (OrderedNext request index call ticket) = Some after ->
  I.step no_dispatch (fun _ => base_ready (direct s))
    (C.model (invocation (lifecycle s))) (I.Perform call (I.StartTracked ticket))
    (C.model (invocation (lifecycle after))) /\
  forall state other, forward_ordered state (pending_ordered after) request index call other = None.
Proof.
  intros Cover Accepted. apply accepted_ordered_projection in Accepted as [Base Book].
  cbn [lifecycle_projection plain_command] in Base. change (next_lifecycle (lifecycle s) (Local call (I.StartTracked ticket)) =
    Some (lifecycle after)) in Base.
  apply (accepted_local_checks_lifetime _ _ _ _ Cover) in Base as (_ & Step & _). split; [exact Step|].
  cbn [plain_command ordered_plan] in Book. unfold forward_ordered in Book.
  destruct (order_slot (pending_ordered s) request index call) as [[chain receipt]|] eqn:Slot in Book;
    [|discriminate]. cbn [D.then_check] in Book.
  destruct (body_phase receipt), (forwarded_work receipt) in Book; try discriminate.
  apply D.guarded_accept in Book as [_ ->].
  apply checked_ordered_slot in Slot as (_ & Index & Sealed & _).
  intros state other. unfold forward_ordered.
  rewrite (replaced_ordered_slot (pending_ordered s) request index call chain receipt
    (ordered_receipt call EnteredBody (Some ticket)) Index Sealed eq_refl).
  reflexivity.
Qed.

Theorem discarded_ordered_slot_cannot_enter s after request index call :
  next s (OrderedDiscard request index call) = Some after ->
  forall state, enter_ordered state (pending_ordered after) request index call = None.
Proof.
  intros Accepted. apply accepted_ordered_projection in Accepted as [_ Book].
  cbn [plain_command ordered_plan] in Book. unfold discard_ordered in Book.
  destruct (order_slot (pending_ordered s) request index call) as [[chain receipt]|] eqn:Slot in Book;
    [|discriminate]. cbn [D.then_check] in Book.
  apply D.guarded_accept in Book as [_ ->].
  apply checked_ordered_slot in Slot as (_ & Index & Sealed & _).
  intros state. unfold enter_ordered.
  rewrite (replaced_ordered_slot (pending_ordered s) request index call chain receipt
    (ordered_receipt call DiscardedBody None) Index Sealed eq_refl).
  reflexivity.
Qed.

Theorem ordered_work_finish_requires_exact_child_outer_ack s after call ticket index chain receipt child :
  slot_for_call (pending_ordered s) call = Some (index, (chain, receipt)) ->
  forwarded_work receipt = Some ticket -> receipt_at chain (S index) = Some child ->
  next s (Local call (I.FinishWork ticket)) = Some after ->
  D.get (D.calls (direct s)) (ordered_call child) = None.
Proof.
  intros Slot Ticket Child Accepted. apply accepted_ordered_projection in Accepted as [_ Book].
  cbn [plain_command ordered_plan] in Book. apply D.guarded_accept in Book as [Guard _].
  unfold ordered_local_allowed in Guard.
  assert (Located : exists place, D.get (ordered_location (pending_ordered s)) call = Some place).
  { unfold slot_for_call in Slot. destruct (D.get _ _) as [found|] eqn:At; [eauto|discriminate]. }
  destruct Located as [place At]. rewrite At, Slot in Guard.
  destruct (body_phase receipt); try discriminate. unfold ordered_drainb in Guard.
  rewrite Ticket, Child, Nat.eqb_refl in Guard. cbn [negb orb] in Guard.
  apply negb_true_iff in Guard. unfold D.has in Guard.
  destruct (D.get _ _); [discriminate|reflexivity].
Qed.

Inductive StartupExecution : P.State -> list P.Command -> P.State -> Prop :=
| startup_exec_done ledger : StartupExecution ledger [] ledger
| startup_exec_next ledger middle after action tail :
    P.step ledger action middle ->
    StartupExecution middle tail after ->
    StartupExecution ledger (action :: tail) after.

Lemma execute_startup_sound ledger commands after :
  execute_startup ledger commands = Some after ->
  StartupExecution ledger commands after.
Proof.
  revert ledger; induction commands as [|action rest IH]; intros ledger; cbn [execute_startup].
  - intros Equal; inversion Equal; constructor.
  - destruct (P.next ledger action) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check]. intros Rest. eapply startup_exec_next with (middle := middle).
    + exact (P.next_sound _ _ _ Step).
    + exact (IH middle Rest).
Qed.

Theorem accepted_startup_projection s command after :
  next s command = Some after ->
  lifecycle_projection s command = Some (lifecycle after) /\
  exists actions, startup_plan s command = Some (reservation_tokens after, actions) /\
    StartupExecution (startup_ledger s) actions (startup_ledger after).
Proof.
  unfold next.
  destruct (lifecycle_projection s command) as [d|] eqn:Base; [|discriminate].
  cbn [D.then_check].
  destruct (ordered_plan (lifecycle s) (pending_ordered s) (plain_command command)) as [book|]; [|discriminate].
  cbn [D.then_check]. destruct (projection_plan s command) as [grants|]; [|discriminate].
  cbn [D.then_check].
  destruct (observation_plan s command); [|discriminate].
  cbn [D.then_check]. destruct (realm_plan s command); [|discriminate].
  cbn [D.then_check].
  destruct (startup_plan s command) as [[tokens actions]|] eqn:Planned; [|discriminate].
  cbn [D.then_check].
  destruct (execute_startup (startup_ledger s) actions) as [ledger|] eqn:Run; [|discriminate].
  cbn [D.then_check]. intros Equal; inversion Equal; subst after.
  split; [reflexivity|]. exists actions; split; [reflexivity | now apply execute_startup_sound].
Qed.

Theorem starting_projects_exact_dependencies_and_own_order s after g :
  (forall e, D.episode_at (direct s) g = Some e -> D.has_startup_jobs e = false) ->
  next s (Lifecycle (D.StartingEvent g)) = Some after ->
  exists e, D.episode_at (direct s) g = Some e /\
    D.get (reservation_tokens after) g = Some (startup_tokens e) /\
    NoDup (startup_tokens e) /\
    (forall dep, In dep (startup_dependencies (direct s) e) -> D.active_id (direct s) dep = true) /\
    StartupExecution (startup_ledger s)
      (P.Begin g (startup_dependencies (direct s) e) :: reserve_commands g (startup_tokens e))
      (startup_ledger after).
Proof.
  intros Legacy Accepted. apply accepted_startup_projection in Accepted as (_ & actions & Plan & Steps).
  cbn [startup_plan lifecycle_plan] in Plan.
  destruct (D.episode_at (direct s) g) as [e|] eqn:Episode; [|discriminate].
  cbn [D.then_check] in Plan. rewrite (Legacy e eq_refl) in Plan.
  apply D.guarded_accept in Plan as [Guard Equal]. injection Equal as Tokens Actions; subst actions.
  rewrite !andb_true_iff, D.unique_ids_spec, forallb_forall in Guard.
  destruct Guard as [[_ Unique] Available]. exists e.
  repeat split; try assumption. rewrite Tokens. apply D.get_put_same.
Qed.

Lemma single_startup_projection ledger action after :
  StartupExecution ledger [action] after -> P.step ledger action after.
Proof.
  inversion 1 as [|? middle ? ? ? Step Rest]; subst.
  inversion Rest; now subst.
Qed.

Theorem accepted_ticket_checks_base_and_ledger s after g ticket event :
  next s (StartupEvent g ticket event) = Some after ->
  exists e token, D.episode_at (direct s) g = Some e /\ ticket_token s g ticket = Some token /\
    admissible_ticket (direct s) e token event = true /\ lifecycle after = lifecycle s /\
    reservation_tokens after = reservation_tokens s /\
    P.step (startup_ledger s) (P.Perform g (ticket_action ticket event)) (startup_ledger after).
Proof.
  intros Accepted. apply accepted_startup_projection in Accepted as (Base & actions & Plan & Steps).
  cbn [lifecycle_projection plain_command] in Base. injection Base as Base.
  cbn [startup_plan] in Plan. unfold ticket_plan in Plan.
  destruct (D.active_batch (D.routing_state (direct s))); [discriminate|].
  destruct (D.episode_at (direct s) g) as [e|] eqn:At; [|discriminate].
  cbn [D.then_check] in Plan.
  destruct (ticket_token s g ticket) as [token|] eqn:Token; [|discriminate].
  cbn [D.then_check] in Plan. apply D.guarded_accept in Plan as [Guard Equal].
  apply andb_true_iff in Guard as [Guard _].
  injection Equal as Tokens Actions; subst actions. apply single_startup_projection in Steps.
  exists e, token; repeat split; auto.
Qed.

Lemma startup_current_reflects_view d e :
  D.starting e && D.startup_pending e && D.current d e && D.fault_free d e = true ->
  exists x, D.instance_of d e = Some x /\ D.phase e = D.Starting /\
    D.startup_pending e = true /\ D.compute_view d x = Some (D.view e) /\ D.failed_view x = None.
Proof.
  rewrite !andb_true_iff. intros [[[Starting Pending] Current] Healthy].
  unfold D.starting in Starting. destruct (D.phase e) eqn:Phase; try discriminate.
  unfold D.current in Current.
  destruct (D.instance_of d e) as [x|] eqn:Instance; [|discriminate].
  unfold D.same_target in Current.
  rewrite !andb_true_iff in Current. destruct Current as [[_ Same] _].
  destruct (D.compute_view d x) as [expected|] eqn:View; [|discriminate].
  apply D.eq_view_spec in Same. subst expected.
  unfold D.fault_free in Healthy. rewrite Instance in Healthy. unfold D.no_fault in Healthy.
  destruct (D.failed_view x) eqn:Fault; [discriminate|].
  exists x; repeat split; try assumption; reflexivity.
Qed.

Corollary ticket_start_or_prepare_requires_exact_current_view s after g ticket event :
  event = TicketStarted \/ event = TicketPrepared ->
  next s (StartupEvent g ticket event) = Some after ->
  exists e x, D.episode_at (direct s) g = Some e /\ D.instance_of (direct s) e = Some x /\
    D.phase e = D.Starting /\ D.startup_pending e = true /\
    D.compute_view (direct s) x = Some (D.view e) /\ D.failed_view x = None.
Proof.
  intros [-> | ->] Accepted;
    apply accepted_ticket_checks_base_and_ledger in Accepted as (e & token & At & _ & Guard & _);
    cbn [admissible_ticket] in Guard;
    apply startup_current_reflects_view in Guard as (x & Instance & Phase & Pending & Current & Healthy);
    exists e, x; tauto.
Qed.

Lemma startup_cleanup_reflects_claim e token :
  (D.cleaning e &&
    match D.claimed e with Some actual => Nat.eqb token actual | None => false end) = true ->
  D.phase e = D.Cleaning /\ D.claimed e = Some token.
Proof.
  rewrite andb_true_iff. intros [Cleaning Claimed].
  unfold D.cleaning in Cleaning. destruct (D.phase e) eqn:Phase; try discriminate.
  destruct (D.claimed e) as [actual|]; [|discriminate].
  apply Nat.eqb_eq in Claimed as ->; auto.
Qed.

Corollary ticket_cleanup_uses_exact_claimed_undo_token s after g ticket event :
  (event = TicketClaimed \/ event = TicketReleased \/ event = TicketLeaked) ->
  next s (StartupEvent g ticket event) = Some after ->
  exists e token, D.episode_at (direct s) g = Some e /\ D.phase e = D.Cleaning /\
    ticket_token s g ticket = Some token /\ D.claimed e = Some token.
Proof.
  intros [-> | [-> | ->]] Accepted;
    apply accepted_ticket_checks_base_and_ledger in Accepted as (e & token & At & Token & Guard & _);
    cbn [admissible_ticket] in Guard;
    apply startup_cleanup_reflects_claim in Guard as (Phase & Claim);
    exists e, token; tauto.
Qed.

Lemma startup_fault_evidence_spec attempt :
  startup_fault_evidence attempt = true <->
  (In (P.ResourceTicket I.Owned) (P.tickets attempt) \/
   In (P.ResourceTicket I.Refused) (P.tickets attempt)) /\
  ~ In (P.ResourceTicket I.Awaiting) (P.tickets attempt).
Proof.
  unfold startup_fault_evidence. rewrite andb_true_iff, existsb_exists, forallb_forall.
  assert (Transition : forall slot,
    (match slot with P.ResourceTicket I.Owned | P.ResourceTicket I.Refused => true | _ => false end) = true <->
    slot = P.ResourceTicket I.Owned \/ slot = P.ResourceTicket I.Refused).
  { destruct slot as [|[]|]; intuition discriminate. }
  assert (Settled : forall slot, ticket_not_awaiting slot = true <-> slot <> P.ResourceTicket I.Awaiting).
  { intros slot; unfold ticket_not_awaiting, P.matches.
    destruct (P.ticket_eq_dec slot (P.ResourceTicket I.Awaiting)); intuition discriminate. }
  split.
  - intros [(slot & InTickets & Failure) All].
    apply Transition in Failure. split; [destruct Failure as [->| ->]; auto|].
    intros Pending. specialize (All _ Pending). apply Settled in All. contradiction.
  - intros [[Owned | Refused] NoPending]; split.
    + exists (P.ResourceTicket I.Owned); split; [assumption|reflexivity].
    + intros slot InTickets. apply Settled. intros ->; contradiction.
    + exists (P.ResourceTicket I.Refused); split; [assumption|reflexivity].
    + intros slot InTickets. apply Settled. intros ->; contradiction.
Qed.

Theorem current_legacy_job_failure_requires_exact_causal_lease s after g job e :
  D.episode_at (direct s) g = Some e ->
  D.current_startup (direct s) e = true ->
  D.current_job e job = Some false ->
  next s (Lifecycle (D.StartupJobEnd g job false)) = Some after ->
  exists attempt,
    P.lookup (startup_ledger s) g = Some attempt /\
    D.job_leases (D.startup_jobs e) = 1 /\
    let latest := pred (D.lease_cursor (D.startup_jobs e)) in
    nth_error (P.tickets attempt) latest = Some (P.ResourceTicket I.Owned) \/
    nth_error (P.tickets attempt) latest = Some (P.ResourceTicket I.Refused).
Proof.
  intros Episode Current Legacy Accepted.
  apply accepted_startup_projection in Accepted as (_ & actions & Plan & _).
  cbn [startup_plan lifecycle_plan] in Plan.
  apply D.guarded_accept in Plan as [Guard _]. unfold valid_job_end in Guard.
  rewrite Episode, Current, Legacy in Guard.
  apply andb_true_iff in Guard as [_ Cause]. unfold legacy_job_failure in Cause.
  destruct (P.lookup (startup_ledger s) g) as [attempt|] eqn:Ledger; [|discriminate].
  rewrite andb_true_iff, Nat.eqb_eq, orb_true_iff, !P.ticket_is_spec in Cause.
  exists attempt. split; [reflexivity|exact Cause].
Qed.

Theorem tracked_startup_fault_requires_causal_ticket s after g episode attempt :
  D.episode_at (direct s) g = Some episode -> D.phase episode = D.Starting ->
  D.has_startup_jobs episode = false ->
  P.lookup (startup_ledger s) g = Some attempt ->
  next s (Lifecycle (D.Fault g)) = Some after ->
  (In (P.ResourceTicket I.Owned) (P.tickets attempt) \/
   In (P.ResourceTicket I.Refused) (P.tickets attempt)) /\
  ~ In (P.ResourceTicket I.Awaiting) (P.tickets attempt).
Proof.
  intros At Phase Legacy Ledger Accepted. apply accepted_startup_projection in Accepted as (_ & actions & Plan & _).
  cbn [startup_plan lifecycle_plan] in Plan.
  apply D.guarded_accept in Plan as [Guard _]. unfold valid_fault in Guard.
  rewrite At, Legacy, andb_false_r, Ledger in Guard. unfold D.starting in Guard. rewrite Phase in Guard.
  now apply startup_fault_evidence_spec in Guard.
Qed.

Theorem startup_done_before_close_requires_complete_preparation s after g e attempt :
  D.episode_at (direct s) g = Some e -> D.phase e = D.Starting ->
  P.lookup (startup_ledger s) g = Some attempt ->
  next s (Lifecycle (D.StartupDone g)) = Some after ->
  P.prepared (P.tickets attempt).
Proof.
  intros At Phase Ledger Accepted. apply accepted_startup_projection in Accepted as (_ & actions & Plan & _).
  cbn [startup_plan lifecycle_plan] in Plan. unfold worker_done in Plan.
  rewrite At in Plan. cbn [D.then_check] in Plan.
  unfold D.has, D.get, P.lookup, D.starting, prepared_attempt in Plan, Ledger.
  rewrite Ledger, orb_true_r, Phase in Plan. cbn [D.then_check] in Plan.
  apply D.guarded_accept in Plan as [Done _]. unfold P.lookup in Done.
  rewrite Ledger in Done. now apply P.preparedb_spec.
Qed.

Lemma token_index_sound token tokens ticket :
  token_index token tokens = Some ticket -> nth_error tokens ticket = Some token.
Proof.
  revert ticket; induction tokens as [|first rest IH]; intros ticket; cbn [token_index]; [discriminate|].
  destruct (Nat.eqb token first) eqn:Key.
  - intros Equal; inversion Equal; subst ticket. apply Nat.eqb_eq in Key as ->; reflexivity.
  - destruct (token_index token rest) as [previous|] eqn:At; [|discriminate].
    cbn [option_map]. intros Equal; inversion Equal; subst ticket. cbn [nth_error].
    now apply IH.
Qed.

Theorem startup_undo_requires_exact_terminal_ticket s after g token ticket :
  startup_ticket_index s g token = Some ticket ->
  next s (Lifecycle (D.Undo g token)) = Some after ->
  ticket_token s g ticket = Some token /\
  exists attempt slot, P.lookup (startup_ledger s) g = Some attempt /\
    nth_error (P.tickets attempt) ticket = Some slot /\ P.terminal slot.
Proof.
  intros Index Accepted. apply accepted_startup_projection in Accepted as (_ & actions & Plan & _).
  cbn [startup_plan lifecycle_plan] in Plan.
  apply D.guarded_accept in Plan as [Undo _]. unfold valid_undo in Undo. rewrite Index in Undo.
  split.
  - unfold startup_ticket_index in Index. unfold ticket_token.
    destruct (D.get (reservation_tokens s) g) as [tokens|]; [|discriminate].
    cbn [D.then_check] in *. now apply token_index_sound.
  - destruct (P.lookup (startup_ledger s) g) as [attempt|] eqn:Ledger; [|discriminate].
    destruct (nth_error (P.tickets attempt) ticket) as [slot|] eqn:Slot; [|discriminate].
    exists attempt, slot. repeat split; try assumption. now apply P.terminalb_spec.
Qed.

Theorem startup_finish_projects_terminal_disposal s after g :
  tracked s g = true ->
  next s (Lifecycle (D.Finish g)) = Some after ->
  D.episode_at (direct after) g = None /\
  exists before disposed,
    P.lookup (startup_ledger s) g = Some before /\
    P.lookup (startup_ledger after) g = Some disposed /\
    P.local_step before P.Dispose disposed /\
    P.phase disposed = P.Disposed /\ Forall P.terminal (P.tickets disposed).
Proof.
  intros Tracked Accepted. apply accepted_startup_projection in Accepted as (Base & actions & Plan & Steps).
  cbn [lifecycle_projection plain_command next_lifecycle lifecycle_next] in Base.
  destruct (D.next (base (lifecycle s)) (D.Finish g)) as [d|] eqn:Finished; [|discriminate].
  cbn [D.then_check] in Base.
  destruct (finish_published (base (lifecycle s)) g (invocation (lifecycle s))); [|discriminate].
  cbn [D.then_check] in Base. injection Base as Target.
  apply direct_finish_proves_invocation_readiness in Finished as (_ & _ & Gone).
  split; [unfold direct; rewrite <- Target; exact Gone|].
  cbn [startup_plan lifecycle_plan] in Plan. unfold project_lifecycle in Plan. rewrite Tracked in Plan.
  inversion Plan; subst actions.
  apply single_startup_projection in Steps.
  inversion Steps as [|? ? ? before disposed Before Disposed _ _]; subst.
  pose proof (P.disposal_requires_terminal_tickets _ _ Disposed) as (_ & Terminal & Phase).
  exists before, disposed. repeat split; try assumption.
  change (D.get (D.put (startup_ledger s) g disposed) g = Some disposed).
  apply D.get_put_same.
Qed.

Theorem combined_complete_has_no_unsettled_startup s after :
  next s JointComplete = Some after ->
  D.active_batch (D.routing_state (direct s)) = None /\
  D.pending_routes (D.routing_state (direct s)) = [] /\ D.calls (direct s) = [] /\
  (forall g attempt, P.lookup (startup_ledger s) g = Some attempt ->
    P.phase attempt = P.Published \/ P.phase attempt = P.Disposed).
Proof.
  intros Accepted. apply accepted_startup_projection in Accepted as (Base & actions & Plan & _).
  cbn [lifecycle_projection plain_command] in Base.
  apply joint_complete_has_no_open_route_or_outer_call in Base as (Batch & Routes & Calls & _).
  cbn [startup_plan] in Plan. apply D.guarded_accept in Plan as [Settled _].
  repeat split; try assumption.
  intros g attempt At. change (D.get (startup_ledger s) g = Some attempt) in At.
  apply D.get_recorded in At. rewrite forallb_forall in Settled.
  specialize (Settled (g, attempt) At). cbn [snd] in Settled.
  unfold startup_settled in Settled. now rewrite orb_true_iff, !P.phase_is_spec in Settled.
Qed.

Theorem combined_complete_checks_exact_direct_quiet s after :
  next s JointComplete = Some after -> Quiet.complete_base (direct s) = true.
Proof.
  intros Accepted. apply accepted_startup_projection in Accepted as (Base & _).
  cbn [lifecycle_projection plain_command] in Base.
  now apply lifecycle_complete_checks_exact_direct_quiet in Base.
Qed.

Theorem combined_complete_has_fixed_catalog_order s after :
  next s JointComplete = Some after ->
  exists order, R.fixed_catalog_order (D.declarations (direct s)) = Some order.
Proof.
  intros Accepted. apply accepted_startup_projection in Accepted as (Base & _).
  cbn [lifecycle_projection plain_command] in Base.
  now apply lifecycle_complete_has_fixed_catalog_order in Base.
Qed.

Lemma startup_get_same ledger g attempt : P.lookup (P.store ledger g attempt) g = Some attempt.
Proof. exact (D.get_put_same ledger g attempt). Qed.

Lemma startup_get_other ledger g attempt query :
  query <> g -> P.lookup (P.store ledger g attempt) query = P.lookup ledger query.
Proof. exact (B.get_put_other ledger g attempt query). Qed.

Lemma owned_attempt_step ledger after g action :
  P.step ledger (P.Perform g action) after ->
  exists a b, P.lookup ledger g = Some a /\ P.lookup after g = Some b /\ P.local_step a action b.
Proof.
  inversion 1 as [|? ? ? a b At Transition _ _]; subst.
  exists a, b. repeat split; try assumption. apply startup_get_same.
Qed.

Lemma startup_trace_app start middle final first second :
  StartupExecution start first middle ->
  StartupExecution middle second final ->
  StartupExecution start (first ++ second) final.
Proof. induction 1; cbn [app]; [trivial|]. intros Rest; econstructor; eauto. Qed.

Definition startup_actions_at g commands :=
  flat_map (fun command =>
    match command with
    | P.Begin _ _ => []
    | P.Perform h action => if Nat.eqb g h then [action] else []
    end) commands.

Theorem startup_execution_projects_existing_attempt g ledger commands after before :
  StartupExecution ledger commands after ->
  P.lookup ledger g = Some before ->
  exists final, P.lookup after g = Some final /\ P.local_execution before (startup_actions_at g commands) final.
Proof.
  intros Steps. revert before.
  induction Steps as [s|s middle final command rest Step _ IH]; intros before At.
  - exists before; split; [exact At|constructor].
  - destruct Step as [s h deps Fresh NotSelf Available | s h action prior updated Prior Local Current Removal].
    + assert (Different : g <> h) by (intros ->; congruence).
      cbn [startup_actions_at flat_map app]. apply IH.
      now rewrite startup_get_other.
    + cbn [startup_actions_at flat_map].
      destruct (Nat.eq_dec g h) as [->|Different].
      * rewrite Nat.eqb_refl. cbn [app].
        assert (Equal : before = prior) by congruence; subst prior.
        destruct (IH _ (startup_get_same _ _ _)) as (at_end & Found & Rest).
        exists at_end; split; [exact Found|]. econstructor; eassumption.
      * rewrite (proj2 (Nat.eqb_neq _ _) Different). cbn [app]. apply IH.
        now rewrite startup_get_other.
Qed.

Lemma startup_plan_recording s command tokens actions :
  startup_plan s command = Some (tokens, actions) ->
  tokens = reservation_tokens s \/
  (exists g fresh deps rest, tokens = D.put (reservation_tokens s) g fresh /\
    actions = P.Begin g deps :: rest) \/
  (exists g prior token, D.get (reservation_tokens s) g = Some prior /\
    tokens = D.put (reservation_tokens s) g (prior ++ [token])).
Proof.
  destruct command as [event | | | | | g ticket action | | | | | | | | | | | | | | | | | | | | ]; cbn [startup_plan];
    try solve [intros Eq; inversion Eq; now left].
  - destruct event; cbn [lifecycle_plan]; try solve [intros Eq; inversion Eq; now left].
    all: try solve [intros Accepted; apply D.guarded_accept in Accepted as [_ Eq]; inversion Eq; now left].
    + destruct (D.episode_at (direct s) generation0) as [e|]; [|discriminate].
      cbn [D.then_check]. destruct (D.has_startup_jobs e); [intros [= <- <-]; now left|].
      intros Accepted. apply D.guarded_accept in Accepted as [_ Eq].
      injection Eq as -> ->. right; left. eauto 10.
    + unfold lease_plan.
      destruct (D.episode_at (direct s) generation0) as [e|]; [|discriminate].
      cbn [D.then_check].
      destruct (D.get (reservation_tokens s) generation0) as [prior|] eqn:Prior;
        intros Accepted; apply D.guarded_accept in Accepted as [_ Eq]; injection Eq as -> ->.
      * right; right. eauto 8.
      * right; left. eauto 10.
    + destruct (worker_done s generation0); [|discriminate].
      cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [_ Eq].
      inversion Eq; now left.
  - intros Accepted; apply D.guarded_accept in Accepted as [_ Eq]. inversion Eq; now left.
  - unfold ticket_plan.
    destruct (D.active_batch (D.routing_state (direct s))); [discriminate|].
    destruct (D.episode_at (direct s) g); [|discriminate].
    cbn [D.then_check]. destruct (ticket_token s g ticket); [|discriminate].
    cbn [D.then_check]. intros Accepted; apply D.guarded_accept in Accepted as [_ Eq].
    inversion Eq; now left.
Qed.

Lemma checked_attempt_preserves_ticket_token s command after g prior ticket token :
  P.lookup (startup_ledger s) g = Some prior ->
  next s command = Some after ->
  ticket_token s g ticket = Some token ->
  ticket_token after g ticket = Some token.
Proof.
  intros At Accepted Indexed. apply accepted_startup_projection in Accepted as (_ & actions & Plan & Steps).
  apply startup_plan_recording in Plan as [Same | [(changed & fresh & deps & rest & Same & ->)|
    (changed & tokens & lease & Before & Same)]]; unfold ticket_token in *; rewrite Same.
  - exact Indexed.
  - assert (Different : g <> changed).
    { intros ->. inversion Steps as [|? middle ? ? ? Begin _]; subst.
      inversion Begin; subst; congruence. }
    now rewrite B.get_put_other.
  - destruct (Nat.eq_dec g changed) as [->|Different]; [|now rewrite B.get_put_other].
    rewrite D.get_put_same. rewrite Before in Indexed. cbn [D.then_check] in *.
    rewrite nth_error_app1; [exact Indexed|apply nth_error_Some; congruence].
Qed.

Inductive AcceptedTrace : CombinedState -> list Command -> CombinedState -> Prop :=
| trace_empty s : AcceptedTrace s [] s
| trace_step s command rest middle after :
    next s command = Some middle ->
    AcceptedTrace middle rest after ->
    AcceptedTrace s (command :: rest) after.

Lemma accepted_action_preserves_every_existing_seal s after command owner service member value :
  next s command = Some after -> B.sealed_value (snapshots s) owner service member = Some value ->
  B.sealed_value (snapshots after) owner service member = Some value.
Proof.
  intros Accepted Previous. apply accepted_observation_plan in Accepted.
  destruct command.
  all: try (lazymatch type of Accepted with
    | observation_plan _ (Lifecycle ?command) = _ => destruct command
    end).
  all: cbn [observation_plan] in Accepted.
  all: try solve [injection Accepted as <-; exact Previous].
  all: lazymatch type of Accepted with
    | B.declare _ _ _ = _ =>
        apply B.declaring_preserves_seal_cells in Accepted;
        unfold B.sealed_value, B.fields_at in *; now rewrite Accepted
    | B.complete _ _ _ = _ => apply B.completes_without_mutating_seals in Accepted as ->; exact Previous
    | B.seal _ _ _ _ _ _ = _ => eapply B.sealing_preserves_every_existing_value; eassumption
    | B.read _ _ _ _ _ _ _ _ _ _ = _ =>
        apply B.read_checks_current_scope_and_exact_committed_value in Accepted as [-> _]; exact Previous
    end.
Qed.

Theorem accepted_trace_preserves_each_sealed_generation_value s commands final owner service member value :
  AcceptedTrace s commands final -> B.sealed_value (snapshots s) owner service member = Some value ->
  B.sealed_value (snapshots final) owner service member = Some value.
Proof.
  induction 1; [auto|]. intros Before. apply IHAcceptedTrace.
  eapply accepted_action_preserves_every_existing_seal; eassumption.
Qed.

Lemma accepted_trace_projects_startup_ledger s commands after :
  AcceptedTrace s commands after ->
  exists actions, StartupExecution (startup_ledger s) actions (startup_ledger after).
Proof.
  induction 1 as [|before event rest middle after Accepted Trace [tail Projects]].
  - exists []; constructor.
  - apply accepted_startup_projection in Accepted as (_ & head & _ & Steps).
    exists (head ++ tail). eapply startup_trace_app; eassumption.
Qed.

Lemma accepted_trace_keeps_attempt_token s commands after g before ticket token :
  AcceptedTrace s commands after ->
  P.lookup (startup_ledger s) g = Some before ->
  ticket_token s g ticket = Some token ->
  ticket_token after g ticket = Some token.
Proof.
  intros Trace. revert before.
  induction Trace as [|s command rest middle after Step Trace IH]; intros before At Indexed;
    [exact Indexed|].
  pose proof (checked_attempt_preserves_ticket_token _ _ _ _ _ _ _ At Step Indexed) as Same.
  apply accepted_startup_projection in Step as (_ & actions & _ & Steps).
  destruct (startup_execution_projects_existing_attempt _ _ _ _ _ Steps At) as (known & Known & _).
  exact (IH _ Known Same).
Qed.

Theorem acquired_startup_ticket_has_exact_token_outcome
    s acquired commands before_finish after g ticket token :
  next s (StartupEvent g ticket TicketAcquired) = Some acquired ->
  AcceptedTrace acquired commands before_finish ->
  next before_finish (Lifecycle (D.Finish g)) = Some after ->
  ticket_token s g ticket = Some token ->
  ticket_token after g ticket = Some token /\
  exists disposed, P.lookup (startup_ledger after) g = Some disposed /\
    (nth_error (P.tickets disposed) ticket = Some (P.ResourceTicket I.Released) \/
     nth_error (P.tickets disposed) ticket = Some (P.ResourceTicket I.Leaked)).
Proof.
  intros Acquire Trace Finish Token.
  apply accepted_ticket_checks_base_and_ledger in Acquire as (_ & _ & _ & _ & _ & _ & Same & Step).
  cbn [ticket_action] in Step. apply owned_attempt_step in Step as (prior & owned & At & Owned & Acquired).
  assert (AcquiredToken : ticket_token acquired g ticket = Some token).
  { unfold ticket_token in *. now rewrite Same. }
  pose proof (accepted_trace_keeps_attempt_token _ _ _ _ _ _ _ Trace Owned AcquiredToken) as Indexed.
  assert (Tracked : tracked before_finish g = true).
  { unfold ticket_token in Indexed. unfold tracked, D.has.
    destruct (D.get (reservation_tokens before_finish) g); [reflexivity | discriminate]. }
  pose proof (startup_finish_projects_terminal_disposal _ _ _ Tracked Finish)
    as (_ & ready & disposed & Ready & Disposed & Dispose & _).
  apply accepted_trace_projects_startup_ledger in Trace as [deltas Projects].
  destruct (startup_execution_projects_existing_attempt _ _ _ _ _ Projects Owned)
    as (finished & Complete & Sequence).
  assert (Exact : finished = ready) by congruence. subst finished.
  split.
  - exact (checked_attempt_preserves_ticket_token _ _ _ _ _ _ _ Ready Finish Indexed).
  - exists disposed; split; [exact Disposed|].
    eapply P.acquired_ticket_has_disposal_outcome; eassumption.
Qed.

End JointReplay.

Require ChronologicalBucketCut.
Module ChronologicalReplay.
Module X := ChronologicalBucketCut.ChronologicalBucket.
Module J := JointReplay.
Module D := J.D.
Module A := J.A.

Definition physical_label command :=
  match J.plain_command command with
  | J.Lifecycle event => Some event
  | _ => None
  end.

Definition physical_complete command :=
  match command with J.JointComplete => true | _ => false end.

Definition physical_own generation token (coordinate : X.Source) authority :=
  let entry := D.owned D.Data (Some (X.lane coordinate, X.provider coordinate)) None None in
  match authority with
  | None => J.Lifecycle (D.Own generation token entry)
  | Some (alias, member) => J.ProjectedOwn generation token entry None alias member
  end.

Definition physical_provide generation output := J.Lifecycle (D.Provide generation output false).

Definition can_watch state generation service authority :=
  let permit :=
    match authority with
    | None => A.direct_allowed (J.projection_book state) (J.direct state) generation service
    | Some (alias, member) =>
        A.projected_allowed (J.projection_book state) (J.direct state)
          generation A.Invoke (A.stamp alias member) service
    end in
  match permit with Some _ => true | None => false end.

Definition adapter : @X.Adapter J.CombinedState J.Command :=
  X.adapter J.initial J.direct J.next physical_label physical_complete physical_own physical_provide can_watch.

Theorem chronological_complete_checks_both_quiet_layers s after :
  X.next adapter s (X.Lifecycle J.JointComplete) = Some after ->
  X.frame s = X.Idle /\ Quiet.complete_base (J.direct (X.base s)) = true /\
  X.M.complete (X.managed s) = true.
Proof.
  intros Accepted. apply X.accepted_full_physical_completion in Accepted as (Idle & Managed & Physical);
    [|reflexivity|reflexivity].
  split; [exact Idle|]. split; [|exact Managed].
  apply J.combined_complete_checks_exact_direct_quiet in Physical. exact Physical.
Qed.

Theorem chronological_complete_has_fixed_catalog_order s after :
  X.next adapter s (X.Lifecycle J.JointComplete) = Some after ->
  exists order, J.R.fixed_catalog_order (D.declarations (J.direct (X.base s))) = Some order.
Proof.
  intros Accepted. apply X.accepted_full_physical_completion in Accepted as (_ & _ & Physical);
    [|reflexivity|reflexivity].
  now apply J.combined_complete_has_fixed_catalog_order in Physical.
Qed.

Lemma physical_close_keeps_direct_step s command root children after :
  physical_label command = Some (D.Close root children) ->
  J.next s command = Some after ->
  D.next (J.direct s) (D.Close root children) = Some (J.direct after).
Proof.
  intros Label Accepted.
  assert (IsClose : command = J.Lifecycle (D.Close root children)).
  { unfold physical_label in Label.
    destruct command; cbn [J.plain_command] in Label; try discriminate.
    - now inversion Label.
    - unfold J.projected_owned_event in Label. destruct order_key; discriminate. }
  subst command. apply J.accepted_ordered_projection in Accepted as [Step _].
  change (D.then_check (D.next (J.direct s) (D.Close root children)) (fun direct =>
    D.then_check (J.close_published (J.direct s) children (J.invocation (J.lifecycle s)))
      (fun scopes => Some (J.with_invocation (J.lifecycle s) direct scopes))) =
    Some (J.lifecycle after)) in Step.
  destruct (D.next (J.direct s) (D.Close root children)) as [direct|]; cbn [D.then_check] in Step;
    [|discriminate].
  destruct (J.close_published (J.direct s) children (J.invocation (J.lifecycle s))) as [scopes|];
    cbn [D.then_check] in Step; [|discriminate].
  injection Step as Lifecycle. unfold J.direct. now rewrite <- Lifecycle.
Qed.

Lemma joined_close_word_projects_direct before commands marks after :
  X.run adapter before (map X.Lifecycle commands) = Some after ->
  X.close_marks adapter commands = Some marks ->
  X.Sweep.direct_replay (J.direct (X.base before)) marks = Some (J.direct (X.base after)).
Proof.
  revert before marks. induction commands as [|command rest IH]; intros before marks Trace Labels.
  - cbn [map X.run X.close_marks] in *. inversion Trace; inversion Labels; reflexivity.
  - cbn [map X.run X.close_marks] in Trace, Labels.
    destruct (X.next adapter before (X.Lifecycle command)) as [middle|] eqn:Transition; [|discriminate].
    change (match physical_label command with
      | Some (D.Close g members) => option_map (cons (g, members)) (X.close_marks adapter rest)
      | _ => None
      end = Some marks) in Labels.
    destruct (physical_label command) as [event|] eqn:Label; [destruct event|]; try discriminate.
    destruct (X.close_marks adapter rest) as [marks'|] eqn:Tail; [|discriminate].
    cbn [option_map] in Labels. inversion Labels; subst marks.
    cbn [X.Sweep.direct_replay D.then_check] in Trace |- *.
    pose proof (X.accepted_close_keeps_physical_step adapter _ _ _ _ _ Label Transition) as Step.
    pose proof (physical_close_keeps_direct_step _ _ _ _ _ Label Step) as Direct.
    rewrite Direct. now apply IH.
Qed.

Theorem completed_joined_sweep_reaches_model_fixed_point s started commands before reported :
  X.next adapter s X.StartSweep = Some started ->
  X.run adapter started (map X.Lifecycle commands) = Some before ->
  X.frame before = X.Pending (X.Closed reported) ->
  J.direct (X.base before) = X.Sweep.settled (J.direct (X.base s)) /\
  X.Sweep.no_stale (J.direct (X.base before)) /\
  exists marks, X.close_marks adapter commands = Some marks /\
    Forall2 X.Sweep.same_close (X.Sweep.plan (J.direct (X.base s))) marks.
Proof.
  intros Start Trace Frame.
  pose proof (X.accepted_sweep_consumes_exact_recomputed_roots _ _ _ _ _ _ Start Trace Frame)
    as (marks & Labels & Roots & _).
  pose proof (joined_close_word_projects_direct _ _ _ _ Trace Labels) as Run.
  rewrite (X.sweep_origin_preserves_base _ _ _ Start) in Run.
  apply (X.Sweep.accepted_root_itinerary_reaches_exact_fixed_point _ _ _ Roots) in Run as [Final Exact].
  split; [exact Final|]. split.
  - rewrite Final. apply X.Sweep.settled_has_no_stale_instances.
  - exists marks. now split.
Qed.

Definition initial := X.initial adapter.
Definition replay_one := X.replay_one adapter.
End ChronologicalReplay.

(** A serving publication owns one actual managed-draft call for the full
    lifetime of an ordinary checked local scope. The two admissions and the
    two acknowledgments are atomic in this receipt language. *)
Module PublicationReplay.
Module Chron := ChronologicalReplay.
Module X := Chron.X.
Module J := Chron.J.
Module D := J.D.
Module I := J.I.
Module C := J.C.
Module A := J.A.
Module M := X.M.

Local Notation "'let?' x ':=' value 'in' body" :=
  (D.then_check value (fun x => body))
  (at level 10, x name, value at level 100, body at level 200).

Definition Timeline := @X.State J.CombinedState.
Record Schema := schema { output_lane : nat; output_provider : nat; output_members : list nat }.
Record Lease := lease {
  watch_id : nat;
  draft_id : nat;
  lease_id : nat;
  parent_call : nat;
  parent_work : nat;
  lease_lane : nat;
  lease_provider : nat;
  lease_projection : option nat
}.
Record State := state {
  timeline : Timeline;
  schemas : D.Map Schema;
  scopes : D.Map Lease;
  immediately_derived : option (nat * (nat * nat))
}.
Definition initial := state Chron.initial [] [] None.
Definition joint s := X.base (timeline s).
Definition direct s := J.direct (joint s).

Inductive Command :=
| Ordinary (command : @X.Command J.Command)
| DeclarePublication (watch lane provider : nat) (members : list nat)
| OpenPublication (watch draft lease parent work scope lane provider : nat) (projection : option nat)
| StartPublicationMember (scope work watch draft lease lane provider member : nat)
| ClosePublication (scope watch draft lease : nat).

Definition present {T : Type} (value : option T) :=
  match value with Some _ => true | None => false end.
Definition nat_at found wanted := C.lookup_matches Nat.eq_dec found wanted.

Definition managed_draft (t : Timeline) l :=
  let? watch := (D.get (X.managed t) (watch_id l)) in
  D.get (M.drafts watch) (draft_id l).

Definition draft_hold t l :=
  match managed_draft t l with
  | Some draft => D.member (lease_id l) (M.calls draft)
  | None => false
  end.

Definition exact_link joint scope l :=
  match D.get (J.child_parents (J.linkage (J.lifecycle joint))) scope with
  | Some (parent, work) => Nat.eqb parent (parent_call l) && Nat.eqb work (parent_work l)
  | None => false
  end.

Definition scope_hold t scope l :=
  let joint := X.base t in
  let s := J.direct joint in
  let invocation := C.model (J.invocation (J.lifecycle joint)) in
  match D.get (D.calls s) scope,
        I.invocations invocation scope, I.invocations invocation (parent_call l) with
  | Some call, Some (view, local), Some (_, parent) =>
      J.inherited_scope_matches call view && C.liveb local &&
      nat_at (D.get (D.captured_view call) (lease_lane l)) (lease_provider l) &&
      D.member (lease_provider l) (D.pins call) &&
      C.lookup_matches bool_dec (nth_error (I.running_work parent) (parent_work l)) true &&
      exact_link joint scope l
  | _, _, _ => false
  end.

Definition live_lease t scope l := draft_hold t l && scope_hold t scope l.
Definition live_scopes s := forallb (fun '(scope, l) => live_lease (timeline s) scope l) (scopes s).

Definition leased_scope s scope := D.has (scopes s) scope.
Definition ordinary_local_allowed s scope event :=
  if leased_scope s scope then
    match event with I.Signal | I.BodyFinished | I.FinishWork _ => true | _ => false end
  else true.
Definition ordinary_caller_allowed s caller :=
  match caller with Some scope => negb (leased_scope s scope) | None => true end.

Definition ordinary_allowed s command :=
  match command with
  | X.Lifecycle c =>
      match c with
      | J.Local scope event => ordinary_local_allowed s scope event
      | J.Lifecycle (D.Ack scope | D.LocalScope scope _ _ | D.ProviderCall scope _ _ _ _ _) =>
          negb (leased_scope s scope)
      | J.Route _ caller _ _ _ _ _ | J.ProjectedRoute _ caller _ _ _ _ _ _ _ =>
          ordinary_caller_allowed s caller
      | J.ProjectedStartCall scope _ _ _ _ _
      | J.OrderedEnter _ _ scope | J.OrderedNext _ _ scope _ | J.OrderedDiscard _ _ scope =>
          negb (leased_scope s scope)
      | J.JointComplete => negb (D.nonempty (scopes s))
      | _ => true
      end
  | X.Reactive (M.DraftEventAt watch _ (M.Ack id)) =>
      negb (existsb (fun '(_, l) => Nat.eqb watch (watch_id l) && Nat.eqb id (lease_id l)) (scopes s))
  | _ => true
  end.

Definition attached_derive (command : @X.Command J.Command) :=
  match command with
  | X.DeriveProvide provider lane watch _ => Some (watch, (lane, provider))
  | _ => None
  end.

Definition declared_schema_is s watch lane provider :=
  match D.get (schemas s) watch with
  | Some declared => Nat.eqb (output_lane declared) lane && Nat.eqb (output_provider declared) provider
  | None => false
  end.
Definition actual_watch_is s watch lane provider :=
  match D.get (X.intents (timeline s)) watch with
  | Some intent => Nat.eqb (X.output intent) lane && Nat.eqb (X.owner intent) provider
  | None => false
  end.

Definition grant_for s call lane projection member :=
  let joint := joint s in let direct := J.direct joint in
  let? generation := (A.call_owner direct call) in
  match projection with
  | None => A.direct_allowed (J.projection_book joint) direct generation lane
  | Some alias =>
      A.projected_allowed (J.projection_book joint) direct generation A.Invoke (A.stamp alias member) lane
  end.

Definition opened_from s parent watch lane provider projection :=
  let? call := (D.get (D.calls (direct s)) parent) in
  let? schema := (D.get (schemas s) watch) in
  D.guarded (negb (leased_scope s parent) &&
    nat_at (D.get (D.captured_view call) lane) provider &&
    declared_schema_is s watch lane provider && actual_watch_is s watch lane provider &&
    existsb (fun member => present (grant_for s parent lane projection member)) (output_members schema)) tt.

Definition receipt_matches l watch draft id :=
  Nat.eqb watch (watch_id l) && Nat.eqb draft (draft_id l) && Nat.eqb id (lease_id l).
Definition member_command scope work l member :=
  match lease_projection l with
  | None => J.Local scope (I.StartCall (lease_lane l) (lease_provider l) work)
  | Some alias => J.ProjectedStartCall scope (lease_lane l) (lease_provider l) work alias member
  end.

Definition physical t command := X.next Chron.adapter t (X.Lifecycle command).
Definition draft_event t watch draft event :=
  X.next Chron.adapter t (X.Reactive (M.DraftEventAt watch draft event)).

Definition candidate s command :=
  let t := timeline s in
  match command with
  | Ordinary event =>
      if ordinary_allowed s event then
        let? after := (X.next Chron.adapter t event) in
        Some (state after (schemas s) (scopes s) (attached_derive event))
      else None
  | DeclarePublication watch lane provider members =>
      match immediately_derived s with
      | Some (previous, (service, generation)) =>
          D.guarded (Nat.eqb previous watch && Nat.eqb service lane && Nat.eqb generation provider &&
            actual_watch_is s watch lane provider && negb (D.has (schemas s) watch) && D.unique_ids members)
            (state t (D.put (schemas s) watch (schema lane provider members)) (scopes s) None)
      | None => None
      end
  | OpenPublication watch draft id parent work scope lane provider projection =>
      let? _ := (opened_from s parent watch lane provider projection) in
      let? pinned := (draft_event t watch draft (M.Call id)) in
      let? forked := (physical pinned (J.Lifecycle (D.LocalScope parent work scope))) in
      Some (state forked (schemas s)
        (D.put (scopes s) scope (lease watch draft id parent work lane provider projection)) None)
  | StartPublicationMember scope work watch draft id lane provider member =>
      let? l := (D.get (scopes s) scope) in
      let? schema := (D.get (schemas s) watch) in
      if receipt_matches l watch draft id && Nat.eqb lane (lease_lane l) &&
        Nat.eqb provider (lease_provider l) && live_lease t scope l &&
        D.member member (output_members schema) then
        let? after := (physical t (member_command scope work l member)) in
        Some (state after (schemas s) (scopes s) None)
      else None
  | ClosePublication scope watch draft id =>
      let? l := (D.get (scopes s) scope) in
      if receipt_matches l watch draft id && live_lease t scope l then
        let? drained := (physical t (J.Local scope I.Acknowledge)) in
        let? acknowledged := (physical drained (J.Lifecycle (D.Ack scope))) in
        let? released := (draft_event acknowledged watch draft (M.Ack id)) in
        Some (state released (schemas s) (D.drop (scopes s) scope) None)
      else None
  end.

Definition next s command :=
  let? after := (candidate s command) in D.guarded (live_scopes after) after.
Definition replay_one s command :=
  match next s command with Some after => (true, after) | None => (false, s) end.

Lemma next_is_validated_candidate s command after :
  next s command = Some after -> candidate s command = Some after /\ live_scopes after = true.
Proof.
  unfold next. destruct (candidate s command) as [checked|] eqn:Candidate; [|discriminate].
  cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [Valid <-]. auto.
Qed.

Lemma tracked_scope_satisfies_pin_checks s scope l :
  live_scopes s = true -> D.get (scopes s) scope = Some l -> live_lease (timeline s) scope l = true.
Proof.
  intros Live Found. apply D.get_recorded in Found.
  unfold live_scopes in Live. rewrite forallb_forall in Live. exact (Live (scope, l) Found).
Qed.

Theorem accepted_tracked_lease_has_exact_managed_and_physical_pins s command after scope l :
  next s command = Some after -> D.get (scopes after) scope = Some l ->
  exists draft call,
    managed_draft (timeline after) l = Some draft /\
    In (lease_id l) (M.calls draft) /\
    D.get (D.calls (direct after)) scope = Some call /\
    D.get (D.captured_view call) (lease_lane l) = Some (lease_provider l) /\
    In (lease_provider l) (D.pins call) /\
    D.get (J.child_parents (J.linkage (J.lifecycle (joint after)))) scope =
      Some (parent_call l, parent_work l).
Proof.
  intros Accepted At.
  apply next_is_validated_candidate in Accepted as [_ Valid].
  pose proof (tracked_scope_satisfies_pin_checks _ _ _ Valid At) as Held.
  unfold live_lease in Held. apply andb_true_iff in Held as [Draft Scope].
  unfold draft_hold in Draft. destruct (managed_draft (timeline after) l) as [draft|] eqn:Found;
    [|discriminate]. apply D.member_spec in Draft.
  unfold scope_hold in Scope. change
    (match D.get (D.calls (direct after)) scope,
      I.invocations (C.model (J.invocation (J.lifecycle (joint after)))) scope,
      I.invocations (C.model (J.invocation (J.lifecycle (joint after)))) (parent_call l) with
     | Some call, Some (view, local), Some (_, parent) =>
        J.inherited_scope_matches call view && C.liveb local &&
        nat_at (D.get (D.captured_view call) (lease_lane l)) (lease_provider l) &&
        D.member (lease_provider l) (D.pins call) &&
        C.lookup_matches bool_dec (nth_error (I.running_work parent) (parent_work l)) true &&
        exact_link (joint after) scope l
     | _, _, _ => false end = true) in Scope.
  destruct (D.get (D.calls (direct after)) scope) as [call|] eqn:Call; [|discriminate].
  destruct (I.invocations _ scope) as [[view local]|]; [|discriminate].
  destruct (I.invocations _ (parent_call l)) as [[captured parent]|]; [|discriminate].
  rewrite !andb_true_iff in Scope. destruct Scope as [[[[[_ _] Binding] Pins] _] Link].
  unfold nat_at in Binding. apply C.lookup_matches_spec in Binding. apply D.member_spec in Pins.
  unfold exact_link in Link.
  destruct (D.get (J.child_parents _) scope) as [[actor ticket]|] eqn:Owner; [|discriminate].
  apply andb_true_iff in Link as [Parent Ticket]. apply Nat.eqb_eq in Parent as ->.
  apply Nat.eqb_eq in Ticket as ->. now exists draft, call.
Qed.

Theorem accepted_declaration_attaches_once_to_actual_output s watch lane provider members after :
  next s (DeclarePublication watch lane provider members) = Some after ->
  immediately_derived s = Some (watch, (lane, provider)) /\
  actual_watch_is s watch lane provider = true /\
  D.get (schemas s) watch = None /\ NoDup members /\
  D.get (schemas after) watch = Some (schema lane provider members).
Proof.
  intro Accepted. apply next_is_validated_candidate in Accepted as [Candidate _].
  cbn [candidate] in Candidate. destruct (immediately_derived s) as [[previous [service generation]]|] eqn:Prior;
    [|discriminate].
  apply D.guarded_accept in Candidate as [Guard ->].
  rewrite !andb_true_iff in Guard. destruct Guard as [[[[[Watch Lane] Owner] Actual] Fresh] Unique].
  apply Nat.eqb_eq in Watch as ->. apply Nat.eqb_eq in Lane as ->. apply Nat.eqb_eq in Owner as ->.
  apply negb_true_iff in Fresh. unfold D.has in Fresh. destruct (D.get (schemas s) watch) as [old|]; [discriminate|].
  apply D.unique_ids_spec in Unique. repeat split; try assumption; try reflexivity.
  cbn [schemas]. apply D.get_put_same.
Qed.

Theorem accepted_open_joins_exact_draft_call_and_scope_fork
    s watch draft id parent work scope lane provider projection after :
  next s (OpenPublication watch draft id parent work scope lane provider projection) = Some after ->
  opened_from s parent watch lane provider projection = Some tt /\
  exists pinned,
    draft_event (timeline s) watch draft (M.Call id) = Some pinned /\
    physical pinned (J.Lifecycle (D.LocalScope parent work scope)) = Some (timeline after) /\
    D.get (scopes after) scope = Some (lease watch draft id parent work lane provider projection).
Proof.
  intro Accepted. apply next_is_validated_candidate in Accepted as [Candidate _].
  cbn [candidate] in Candidate.
  destruct (opened_from s parent watch lane provider projection) as [[]|]; [|discriminate].
  cbn [D.then_check] in Candidate.
  destruct (draft_event (timeline s) watch draft (M.Call id)) as [pinned|] eqn:Pin; [|discriminate].
  cbn [D.then_check] in Candidate.
  destruct (physical pinned (J.Lifecycle (D.LocalScope parent work scope))) as [forked|] eqn:Fork;
    [|discriminate]. cbn [D.then_check] in Candidate. injection Candidate as <-.
  split; [reflexivity|]. exists pinned. repeat split; try reflexivity; try assumption. cbn [scopes]. apply D.get_put_same.
Qed.

Lemma opened_from_checks_exact_parent_watch_and_authority s parent watch lane provider projection :
  opened_from s parent watch lane provider projection = Some tt ->
  exists call schema member,
    D.get (D.calls (direct s)) parent = Some call /\
    D.get (D.captured_view call) lane = Some provider /\ D.get (schemas s) watch = Some schema /\
    output_lane schema = lane /\ output_provider schema = provider /\
    actual_watch_is s watch lane provider = true /\
    In member (output_members schema) /\ grant_for s parent lane projection member = Some tt.
Proof.
  unfold opened_from.
  destruct (D.get _ parent) as [call|] eqn:Call; [|discriminate].
  cbn [D.then_check]. destruct (D.get _ watch) as [schema|] eqn:Schema; [|discriminate].
  cbn [D.then_check]. intros Allowed. apply D.guarded_accept in Allowed as [Guard _].
  rewrite !andb_true_iff in Guard. destruct Guard as [[[[_ Capture] Declaration] Output] Authority].
  unfold nat_at in Capture. apply C.lookup_matches_spec in Capture.
  unfold declared_schema_is in Declaration. rewrite Schema in Declaration.
  apply andb_true_iff in Declaration as [Lane Provider].
  apply Nat.eqb_eq in Lane, Provider.
  apply existsb_exists in Authority as (member & Member & Grant).
  destruct (grant_for _ _ _ _ _) as [[]|] eqn:Permit; [|discriminate].
  now exists call, schema, member.
Qed.

Lemma exact_receipt_equal l watch draft id :
  receipt_matches l watch draft id = true ->
  watch = watch_id l /\ draft = draft_id l /\ id = lease_id l.
Proof. unfold receipt_matches. rewrite !andb_true_iff, !Nat.eqb_eq. tauto. Qed.

Theorem accepted_member_uses_only_exact_pinned_publication
    s scope work watch draft id lane provider member after :
  next s (StartPublicationMember scope work watch draft id lane provider member) = Some after ->
  exists l schema,
    D.get (scopes s) scope = Some l /\
    watch = watch_id l /\ draft = draft_id l /\ id = lease_id l /\
    lane = lease_lane l /\ provider = lease_provider l /\
    D.get (schemas s) watch = Some schema /\ In member (output_members schema) /\
    live_lease (timeline s) scope l = true /\
    physical (timeline s) (member_command scope work l member) = Some (timeline after) /\
    scopes after = scopes s.
Proof.
  intro Accepted. apply next_is_validated_candidate in Accepted as [Candidate _].
  cbn [candidate] in Candidate. destruct (D.get (scopes s) scope) as [l|] eqn:Found; [|discriminate].
  cbn [D.then_check] in Candidate. destruct (D.get (schemas s) watch) as [schema|] eqn:Declaration;
    [|discriminate]. cbn [D.then_check] in Candidate.
  destruct (receipt_matches l watch draft id && (lane =? lease_lane l) &&
    (provider =? lease_provider l) && live_lease (timeline s) scope l &&
    D.member member (output_members schema)) eqn:Guard; [|discriminate].
  destruct (physical (timeline s) (member_command scope work l member)) as [taken|] eqn:Start;
    [|discriminate]. cbn [D.then_check] in Candidate. injection Candidate as <-.
  rewrite !andb_true_iff in Guard. destruct Guard as [[[[Receipt Lane] Provider] Held] Member].
  apply exact_receipt_equal in Receipt as (Watch & Draft & Lease).
  apply Nat.eqb_eq in Lane, Provider. apply D.member_spec in Member.
  exists l, schema. tauto.
Qed.

Theorem accepted_close_joins_local_drain_outer_ack_and_exact_draft_ack s scope watch draft id after :
  next s (ClosePublication scope watch draft id) = Some after ->
  exists l drained acknowledged,
    D.get (scopes s) scope = Some l /\
    watch = watch_id l /\ draft = draft_id l /\ id = lease_id l /\
    physical (timeline s) (J.Local scope I.Acknowledge) = Some drained /\
    physical drained (J.Lifecycle (D.Ack scope)) = Some acknowledged /\
    draft_event acknowledged watch draft (M.Ack id) = Some (timeline after) /\
    D.get (scopes after) scope = None.
Proof.
  intro Accepted. apply next_is_validated_candidate in Accepted as [Candidate _].
  cbn [candidate] in Candidate. destruct (D.get (scopes s) scope) as [l|] eqn:Found; [|discriminate].
  cbn [D.then_check] in Candidate.
  destruct (receipt_matches l watch draft id && live_lease (timeline s) scope l) eqn:Guard; [|discriminate].
  destruct (physical _ (J.Local scope I.Acknowledge)) as [drained|] eqn:Drain; [|discriminate].
  cbn [D.then_check] in Candidate.
  destruct (physical drained (J.Lifecycle (D.Ack scope))) as [acknowledged|] eqn:Ack; [|discriminate].
  cbn [D.then_check] in Candidate.
  destruct (draft_event acknowledged watch draft (M.Ack id)) as [released|] eqn:Release; [|discriminate].
  cbn [D.then_check] in Candidate. injection Candidate as <-.
  apply andb_true_iff in Guard as [Receipt _]. apply exact_receipt_equal in Receipt as (Watch & Draft & Lease).
  exists l, drained, acknowledged. repeat split; try assumption; try reflexivity.
  cbn [scopes]. apply D.get_drop_same.
Qed.

Lemma nonclosing_local_physical_step_projects t command after :
  Chron.physical_label command = None -> physical t command = Some after ->
  J.next (X.base t) command = Some (X.base after).
Proof.
  intros Label. unfold physical, X.next.
  cbn [X.physical_label X.physical_step Chron.adapter].
  destruct (X.frame t); try rewrite Label; try discriminate.
  - destruct (X.physical_guard Chron.adapter t command None); [|discriminate].
    destruct (J.next (X.base t) command); [|discriminate].
    cbn [D.then_check]. intros [= <-]. reflexivity.
  - destruct remaining, retire as [[watch draft]|]; discriminate.
Qed.

Lemma concrete_local_transition s scope event after :
  J.local_next s scope event = Some after ->
  exists view status updated,
    I.invocations (C.model (J.invocation s)) scope = Some (view, status) /\
    I.local_step view status event updated.
Proof.
  unfold J.local_next. destruct (D.active_batch (D.routing_state (J.base s))); [discriminate|].
  destruct (D.has (D.calls (J.base s)) scope); [|discriminate].
  destruct (J.local_authority s scope event); [|discriminate].
  destruct (J.advance_work (J.linkage s) scope event); [|discriminate].
  cbn [D.then_check]. unfold J.checked. cbn [C.next].
  destruct (I.invocations (C.model (J.invocation s)) scope) as [[view status]|] eqn:Before;
    [|discriminate]. destruct (C.liveb status); [|discriminate].
  destruct (C.local_next view status event) as [updated|] eqn:Local; [|discriminate].
  intros _. exists view, status, updated. split; [reflexivity|now apply C.local_next_sound].
Qed.

Corollary accepted_close_needs_actual_body_and_work_drain s scope watch draft id after :
  next s (ClosePublication scope watch draft id) = Some after ->
  exists view status,
    I.invocations (C.model (J.invocation (J.lifecycle (joint s)))) scope = Some (view, status) /\
    I.phase status = I.Finishing /\ I.drained status.
Proof.
  intros Accepted.
  apply accepted_close_joins_local_drain_outer_ack_and_exact_draft_ack in Accepted
    as (l & drained & acknowledged & _ & _ & _ & _ & Local & _).
  apply nonclosing_local_physical_step_projects in Local; [|reflexivity].
  apply J.accepted_ordered_projection in Local as [Projected _].
  change (J.local_next (J.lifecycle (joint s)) scope I.Acknowledge = Some (J.lifecycle (X.base drained))) in Projected.
  apply concrete_local_transition in Projected as (view & status & updated & At & Local).
  apply I.acknowledgment_requires_drain in Local as (Body & Work & _).
  now exists view, status.
Qed.

Theorem raw_scope_ack_cannot_release_publication s scope l after :
  D.get (scopes s) scope = Some l ->
  next s (Ordinary (X.Lifecycle (J.Lifecycle (D.Ack scope)))) <> Some after.
Proof.
  intros Found Accepted. apply next_is_validated_candidate in Accepted as [Candidate _].
  assert (Blocked : ordinary_allowed s (X.Lifecycle (J.Lifecycle (D.Ack scope))) = false).
  { unfold ordinary_allowed, leased_scope, D.has. now rewrite Found. }
  cbn [candidate] in Candidate. now rewrite Blocked in Candidate.
Qed.

Theorem held_publication_blocks_exact_managed_claim_and_finish s scope l ordinal :
  live_scopes s = true -> D.get (scopes s) scope = Some l ->
  M.next (X.managed (timeline s)) (M.DraftEventAt (watch_id l) (draft_id l) (M.Lease ordinal M.Claim)) = None /\
  M.next (X.managed (timeline s)) (M.DraftEventAt (watch_id l) (draft_id l) M.Finish) = None.
Proof.
  intros Valid Found.
  pose proof (tracked_scope_satisfies_pin_checks _ _ _ Valid Found) as Held.
  unfold live_lease in Held. apply andb_true_iff in Held as [Pinned _].
  unfold draft_hold, managed_draft in Pinned.
  destruct (D.get (X.managed (timeline s)) (watch_id l)) as [watch|] eqn:Watch;
    [|discriminate]. cbn [D.then_check] in Pinned.
  destruct (D.get (M.drafts watch) (draft_id l)) as [draft|] eqn:Draft;
    [|discriminate]. apply D.member_spec in Pinned.
  pose proof (M.admitted_call_blocks_claim_and_finish watch (draft_id l) draft (lease_id l) ordinal Pinned)
    as [NoClaim NoFinish].
  cbn [M.next]. unfold M.modify. rewrite Watch. cbn [D.then_check].
  rewrite Draft. cbn [D.then_check]. now rewrite NoClaim, NoFinish.
Qed.

Theorem accepted_member_starts_actual_scoped_work_on_captured_provider
    s scope work watch draft id lane provider member after :
  next s (StartPublicationMember scope work watch draft id lane provider member) = Some after ->
  exists l view status updated,
    D.get (scopes s) scope = Some l /\
    I.invocations (C.model (J.invocation (J.lifecycle (joint s)))) scope = Some (view, status) /\
    I.may_enter status /\ I.selected_provider view lane = Some provider /\
    I.local_step view status (I.StartCall lane provider work) updated.
Proof.
  intro Accepted. apply accepted_member_uses_only_exact_pinned_publication in Accepted
    as (l & declaration & Found & _ & _ & _ & Lane & Provider & _ & _ & _ & Work & _).
  assert (Label : Chron.physical_label (member_command scope work l member) = None)
    by (unfold member_command; now destruct (lease_projection l)).
  apply (nonclosing_local_physical_step_projects _ _ _ Label) in Work.
  apply J.accepted_ordered_projection in Work as [Local _].
  assert (Exact : J.lifecycle_projection (joint s) (member_command scope work l member) =
    J.local_next (J.lifecycle (joint s)) scope (I.StartCall (lease_lane l) (lease_provider l) work)).
  { unfold member_command. now destruct (lease_projection l). }
  fold (joint s) in Local. rewrite Exact in Local.
  apply concrete_local_transition in Local as (view & status & updated & At & Step).
  pose proof (I.new_work_requires_authority _ _ _ _ Step Logic.I) as Running.
  pose proof (I.call_uses_captured_generation _ _ _ _ _ _ Step) as [Binding _].
  exists l, view, status, updated. rewrite Lane, Provider. tauto.
Qed.

Corollary accepted_close_cannot_immediately_ack_a_second_time s scope watch draft id after :
  next s (ClosePublication scope watch draft id) = Some after ->
  next after (ClosePublication scope watch draft id) = None.
Proof.
  intro Closed. apply accepted_close_joins_local_drain_outer_ack_and_exact_draft_ack in Closed
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Removed).
  unfold next. cbn [candidate]. now rewrite Removed.
Qed.

End PublicationReplay.
Print Assumptions PublicationReplay.accepted_tracked_lease_has_exact_managed_and_physical_pins.
Print Assumptions PublicationReplay.accepted_declaration_attaches_once_to_actual_output.
Print Assumptions PublicationReplay.accepted_open_joins_exact_draft_call_and_scope_fork.
Print Assumptions PublicationReplay.opened_from_checks_exact_parent_watch_and_authority.
Print Assumptions PublicationReplay.accepted_member_uses_only_exact_pinned_publication.
Print Assumptions PublicationReplay.accepted_close_joins_local_drain_outer_ack_and_exact_draft_ack.
Print Assumptions PublicationReplay.accepted_close_needs_actual_body_and_work_drain.
Print Assumptions PublicationReplay.raw_scope_ack_cannot_release_publication.
Print Assumptions PublicationReplay.held_publication_blocks_exact_managed_claim_and_finish.
Print Assumptions PublicationReplay.accepted_member_starts_actual_scoped_work_on_captured_provider.
Print Assumptions PublicationReplay.accepted_close_cannot_immediately_ack_a_second_time.
Print Assumptions JointReplay.combined_complete_checks_exact_direct_quiet.
Print Assumptions ChronologicalReplay.chronological_complete_checks_both_quiet_layers.
Print Assumptions ChronologicalReplay.completed_joined_sweep_reaches_model_fixed_point.
Print Assumptions ChronologicalReplay.chronological_complete_has_fixed_catalog_order.
Require Import DirectScopedBegin.
Require DirectScopedPremises DirectScopedEndpoint DirectScopedAgreement CatalogRunTransport CatalogOptionalEndpoint.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "joint_reference.ml" JointReplay.initial JointReplay.replay_one JointReplay.R.make_import
  JointReplay.R.fixed_catalog_order
  DirectScopedBegin.initial DirectScopedBegin.replay_one DirectScopedBegin.observe
  DirectScopedBegin.binding_pid DirectScopedBegin.observed_binding DirectScopedBegin.observe_failure
  DirectScopedBegin.observe_optional_view
  DirectScopedPremises.DirectScopedPremises.manifest_total_provision
  DirectScopedPremises.DirectScopedPremises.manifest_ranked
  DirectScopedPremises.DirectScopedPremises.manifest_globals_inherited
  DirectScopedEndpoint.ScopedEndpoint.endpoint_certified DirectScopedEndpoint.ScopedEndpoint.endpoint_roots
  DirectScopedAgreement.DirectAgreement.endpoint_agreement_check
  CatalogRunTransport.CatalogTransport.manifest_extension
  CatalogOptionalEndpoint.CatalogOptional.endpoint_view_status
  CatalogOptionalEndpoint.CatalogOptional.optional_endpoint_check
  CatalogOptionalEndpoint.CatalogOptional.optional_endpoint_agreement_check
  ChronologicalReplay.initial ChronologicalReplay.replay_one
  PublicationReplay.initial PublicationReplay.timeline PublicationReplay.replay_one.
