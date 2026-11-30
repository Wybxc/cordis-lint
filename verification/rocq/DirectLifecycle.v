(** Checks direct lifecycle observations. Declaration identity, canonical
    callback positions, host faults, and startup completion are supplied by
    the trace. The checker derives bindings, winners, and admission batches. *)
From Stdlib Require Import List Bool PeanoNat Permutation Lia.
Require Import ScopedSelection MiddlewareOrder.
Import ListNotations.

Module DirectReplay.
Module O := OrderedMiddleware.

Definition Map (A : Type) := list (nat * A).
Definition get {A} (table : Map A) id :=
  option_map snd (find (fun row => Nat.eqb id (fst row)) table).
Definition drop {A} (table : Map A) id :=
  filter (fun row => negb (Nat.eqb id (fst row))) table.
Definition put {A} (table : Map A) id value := (id, value) :: drop table id.
Definition has {A} (table : Map A) id :=
  match get table id with Some _ => true | None => false end.
Definition member id ids := existsb (Nat.eqb id) ids.
Definition unique_ids ids := Nat.eqb (length ids) (length (nodup Nat.eq_dec ids)).
Definition nonempty {A} (values : list A) :=
  match values with [] => false | _ :: _ => true end.
Definition equal_set a b := unique_ids a && unique_ids b && forallb (fun id => member id b) a
  && forallb (fun id => member id a) b.

Definition then_check {A B} (value : option A) (continue : A -> option B) :=
  match value with Some a => continue a | None => None end.
Definition guarded {A} (test : bool) (result : A) := if test then Some result else None.
Notation "'let?' x ':=' a 'in' b" :=
  (then_check a (fun x => b)) (at level 10, x name, a at level 100, b at level 200).
Notation "'guard' p 'return' q" :=
  (guarded p q) (at level 10, p at level 99, q at level 200).

Record Dependency := dependency { service : nat; local : bool; optional : bool }.
Record Declaration := declaration {
  max_effects : nat;
  requirements : list Dependency;
  provisions : Map (option nat);
  children : list nat
}.
Definition declaration_well_formed d :=
  unique_ids (map service (requirements d)) && unique_ids (map fst (provisions d)) && unique_ids (children d).

Definition View := Map nat.
Definition view_pair_eq (a b : nat * nat) : {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition view_eq_dec := list_eq_dec view_pair_eq.
Definition eq_view (actual expected : View) := if view_eq_dec actual expected then true else false.

Inductive Phase := Activating | Starting | Active | Draining | Cleaning.
Inductive EffectFrame := Fresh | ProvidedForStartup | Spent.
Inductive OwnedKind := Registry | Data | Synchronous | Startup.
Inductive RequestKind := Restart | Dispose.
Record Owned := owned {
  kind : OwnedKind;
  binding : option (nat * nat);
  position : option nat;
  priority : option nat
}.

Inductive InstancePlacement :=
| AtRoot (slot : nat)
| AtSpawn (parent slot : nat).

Record Instance := instance {
  component : nat;
  placement : InstancePlacement;
  is_wanted : bool;
  current_generation : option nat;
  failed_view : option View
}.
Definition root_scope x :=
  match placement x with AtRoot slot => Some slot | _ => None end.
Definition parent_generation x :=
  match placement x with AtSpawn parent _ => Some parent | _ => None end.
Record StartupQueue := startup_queue {
  scheduled_jobs : list bool;
  job_cursor : nat;
  job_running : bool;
  job_leases : nat;
  lease_cursor : nat;
  job_failed : bool
}.
Definition empty_startup_queue := startup_queue [] 0 false 0 0 false.

Record Episode := episode {
  owner_instance : nat;
  view : View;
  phase : Phase;
  remaining : nat;
  effect_frames : list EffectFrame;
  effect_failed : bool;
  staged : list nat;
  spawn_slot : nat;
  journal : Map Owned;
  claimed : option nat;
  retire : bool;
  startup_pending : bool;
  startup_jobs : StartupQueue
}.
Record Call := call {
  handler_owner : nat;
  registry_generation : nat;
  registration_token : nat;
  captured_view : View;
  pins : list nat
}.

Inductive RouteMode := Selection | Broadcast | Middleware.
Inductive RouteResult := RouteValue | RouteAbsent | RouteConflict.
Record RouteRequest := route_request {
  route_service : nat;
  route_generation : nat;
  route_mode : RouteMode
}.
Record Registered := registered {
  registered_owner : nat;
  registered_token : nat
}.
Record Admission := admission {
  admitted_registration : Registered;
  admitted_pins : list nat
}.
Record Batch := batch {
  batch_request : nat;
  batch_generation : nat;
  remaining_admissions : list Admission
}.
Record Routing := routing {
  pending_routes : Map RouteRequest;
  used_requests : list nat;
  active_batch : option Batch;
  order_keys : Map (list nat)
}.
Definition initial_routing := routing [] [] None [].
Definition update_routes previous pending used batch :=
  routing pending used batch (order_keys previous).

Record State := state {
  declarations : Map Declaration;
  instances : Map Instance;
  episodes : Map Episode;
  calls : Map Call;
  used_instances : list nat;
  used_generations : list nat;
  used_tokens : list nat;
  used_calls : list nat;
  routing_state : Routing
}.
Definition initial := state [] [] [] [] [] [] [] [] initial_routing.

Definition with_instances s all := state (declarations s) all (episodes s) (calls s)
  (used_instances s) (used_generations s) (used_tokens s) (used_calls s) (routing_state s).
Definition with_episodes s all := state (declarations s) (instances s) all (calls s)
  (used_instances s) (used_generations s) (used_tokens s) (used_calls s) (routing_state s).
Definition with_calls s all := state (declarations s) (instances s) (episodes s) all
  (used_instances s) (used_generations s) (used_tokens s) (used_calls s) (routing_state s).
Definition with_routing s routes := state (declarations s) (instances s) (episodes s) (calls s)
  (used_instances s) (used_generations s) (used_tokens s) (used_calls s) routes.
Definition set_instance s i x := with_instances s (put (instances s) i x).
Definition set_episode s g e := with_episodes s (put (episodes s) g e).

Definition add_instance s i x :=
  state (declarations s) (put (instances s) i x) (episodes s) (calls s)
    (i :: used_instances s) (used_generations s) (used_tokens s) (used_calls s) (routing_state s).
Definition add_episode s i g x e :=
  state (declarations s) (put (instances s) i x) (put (episodes s) g e) (calls s)
    (used_instances s) (g :: used_generations s) (used_tokens s) (used_calls s) (routing_state s).
Definition add_token s g e t :=
  state (declarations s) (instances s) (put (episodes s) g e) (calls s)
    (used_instances s) (used_generations s) (t :: used_tokens s) (used_calls s) (routing_state s).
Definition add_call s i invocation :=
  state (declarations s) (instances s) (episodes s) (put (calls s) i invocation)
    (used_instances s) (used_generations s) (used_tokens s) (i :: used_calls s) (routing_state s).

Definition new_instance c place := instance c place true None None.
Definition instance_update x wanted generation failure :=
  instance (component x) (placement x) wanted generation failure.
Definition mark_unwanted x := instance_update x false (current_generation x) (failed_view x).

Definition new_episode i v budget := episode i v Activating budget [] false [] 0 [] None false false empty_startup_queue.
Definition set_phase e p pending := episode (owner_instance e) (view e) p (remaining e)
  (effect_frames e) (effect_failed e) (staged e) (spawn_slot e) (journal e) (claimed e) (retire e) pending (startup_jobs e).
Definition request_retire e := episode (owner_instance e) (view e) (phase e) (remaining e)
  (effect_frames e) (effect_failed e) (staged e) (spawn_slot e) (journal e) (claimed e) true (startup_pending e) (startup_jobs e).
Definition debit e := episode (owner_instance e) (view e) (phase e) (pred (remaining e))
  (Fresh :: effect_frames e) (effect_failed e) (staged e) (spawn_slot e)
  (journal e) (claimed e) (retire e) (startup_pending e) (startup_jobs e).
Definition finish_frame e rest successful := episode (owner_instance e) (view e) (phase e) (remaining e)
  rest (effect_failed e || negb successful) (staged e) (spawn_slot e)
  (journal e) (claimed e) (retire e) (startup_pending e) (startup_jobs e).

(** A commit only changes the current frame. An inner call cannot spend its
    caller's authorization, even if it throws after beginning an effect. *)
Definition replace_frame e frame := frame :: tl (effect_frames e).
Definition provide e s (async : bool) := episode (owner_instance e) (view e) (phase e) (remaining e)
  (replace_frame e (if async then ProvidedForStartup else Spent)) (effect_failed e)
  (s :: staged e) (spawn_slot e) (journal e) (claimed e) (retire e) (startup_pending e) (startup_jobs e).
Definition allocate_child e := episode (owner_instance e) (view e) (phase e) (remaining e)
  (replace_frame e Spent) (effect_failed e) (staged e) (S (spawn_slot e))
  (journal e) (claimed e) (retire e) (startup_pending e) (startup_jobs e).
Definition push_owned e t item := episode (owner_instance e) (view e) (phase e) (remaining e)
  (replace_frame e Spent) (effect_failed e) (staged e) (spawn_slot e)
  ((t, item) :: journal e) (claimed e) (retire e) (startup_pending e) (startup_jobs e).
Definition set_journal e items in_flight := episode (owner_instance e) (view e) (phase e)
  (remaining e) (effect_frames e) (effect_failed e) (staged e) (spawn_slot e)
  items in_flight (retire e) (startup_pending e) (startup_jobs e).

Definition activating e := match phase e with Activating => true | _ => false end.
Definition starting e := match phase e with Starting => true | _ => false end.
Definition active e := match phase e with Active => true | _ => false end.
Definition open_phase e := match phase e with Draining | Cleaning => false | _ => true end.
Definition draining e := match phase e with Draining => true | _ => false end.
Definition cleaning e := match phase e with Cleaning => true | _ => false end.
Definition debited e := match effect_frames e with Fresh :: _ => true | _ => false end.
Definition frames_empty e := match effect_frames e with [] => true | _ => false end.
Definition spent frame := match frame with Spent => true | _ => false end.
Definition startup_kind item := match kind item with Startup => true | _ => false end.
Definition startup_owned e := existsb (fun row => startup_kind (snd row)) (journal e).
Definition can_own e item :=
  match effect_frames e with
  | Fresh :: _ => true
  | ProvidedForStartup :: _ => startup_kind item
  | _ => false
  end.
Definition no_claim e := match claimed e with None => true | Some _ => false end.

Definition definition_of s x := get (declarations s) (component x).
Definition episode_definition s e :=
  let? x := (get (instances s) (owner_instance e)) in definition_of s x.
Definition episode_at s g := get (episodes s) g.
Definition active_id s g :=
  match episode_at s g with Some e => active e | None => false end.
Definition active_option s bound :=
  match bound with Some g => if active_id s g then Some g else None | None => None end.

Definition candidate s name (row : nat * Episode) :=
  let '(g, e) := row in
  if active e && member name (staged e) then
    let? d := (episode_definition s e) in
    let? prio := (get (provisions d) name) in
    option_map (fun rank => (g, rank)) prio
  else None.
Definition candidates s name := flat_map (fun row =>
  match candidate s name row with Some contribution => [contribution] | None => [] end) (episodes s).
Definition select_export s name := ScopedSelection.unique (ScopedSelection.top (candidates s name)).

Definition instance_of s e := get (instances s) (owner_instance e).
Definition episode_parent s e :=
  let? x := (instance_of s e) in parent_generation x.

Inductive ScopeSegment := RootSlot (slot : nat) | SpawnSlot (slot : nat).

(** Match the upstream scope order: a spawn segment precedes its parent's path. *)
Fixpoint scope_path s fuel place : option (list ScopeSegment) :=
  match fuel with
  | 0 => None
  | S rest =>
      match place with
      | AtRoot slot => Some [RootSlot slot]
      | AtSpawn g slot =>
          let? e := (episode_at s g) in
          let? x := (instance_of s e) in
          option_map (cons (SpawnSlot slot)) (scope_path s rest (placement x))
      end
  end.

Definition scoped_location s x := scope_path s (S (length (instances s))) (placement x).
Definition generation_location s g :=
  let? e := (episode_at s g) in
  let? x := (instance_of s e) in scoped_location s x.

Definition private_here s e name :=
  member name (staged e) &&
  match episode_definition s e with
  | Some d => match get (provisions d) name with Some None => true | _ => false end
  | None => false
  end.

Fixpoint nearest_private s remaining_steps parent name :=
  match remaining_steps, parent with
  | S past, Some g =>
      let? e := (episode_at s g) in
      if private_here s e name then Some g else
      nearest_private s past (episode_parent s e) name
  | _, _ => None
  end.

Definition find_requirement s parent d :=
  active_option s
    (if local d then nearest_private s (length (instances s)) parent (service d)
     else match parent with
          | None => select_export s (service d)
          | Some g => let? e := (episode_at s g) in get (view e) (service d)
          end).

Fixpoint resolve_requirements s parent deps : option View :=
  match deps with
  | [] => Some []
  | d :: rest =>
      match find_requirement s parent d with
      | Some provider => option_map (cons (service d, provider)) (resolve_requirements s parent rest)
      | None => if optional d then resolve_requirements s parent rest else None
      end
  end.

Definition compute_view s x :=
  let? row := (definition_of s x) in
  let parent := parent_generation x in
  if match parent with Some g => active_id s g | None => true end then
    resolve_requirements s parent (requirements row)
  else None.

Definition inherited_export_current s lane inherited :=
  active_id s inherited &&
  match select_export s lane with
  | Some selected => Nat.eqb inherited selected
  | None => false
  end.

Definition ordinary_inherited_allowed s captured dep :=
  if local dep then true
  else match get captured (service dep) with
  | Some inherited => inherited_export_current s (service dep) inherited
  | None => optional dep
  end.

(** A child uses its generation parent's public capture. An absent optional
    entry is admissible. A captured entry must still be active and be the
    unique current export, even when the child declared it optional. *)
Definition inherited_globals_fresh s x d :=
  match parent_generation x with
  | None => true
  | Some parent =>
      match episode_at s parent with
      | None => false
      | Some e => forallb (ordinary_inherited_allowed s (view e)) (requirements d)
      end
  end.

Definition same_target s x e :=
  is_wanted x &&
  match compute_view s x with Some expected => eq_view (view e) expected | None => false end.
Definition current s e :=
  match instance_of s e with
  | Some x => same_target s x e && negb (retire e)
  | None => false
  end.
Definition no_fault x := match failed_view x with Some _ => false | None => true end.
Definition new_attempt x target :=
  is_wanted x &&
  match current_generation x, failed_view x with
  | None, None => true
  | None, Some failed => negb (eq_view failed target)
  | Some _, _ => false
  end.
Definition fault_free s e :=
  match instance_of s e with Some x => no_fault x | None => false end.
Definition may_effect s e := activating e && fault_free s e.
Definition completed_provisions s e :=
  match episode_definition s e with
  | Some d => forallb (fun row => member (fst row) (staged e)) (provisions d)
  | None => false
  end.
Definition valid_finish_stage s e :=
  current s e && fault_free s e && completed_provisions s e &&
  (frames_empty e && negb (effect_failed e)).

Definition owns_root s slot :=
  existsb (fun row =>
    match root_scope (snd row) with Some root => Nat.eqb slot root | None => false end)
    (instances s).

Definition child_instances s generation :=
  filter (fun row =>
    match parent_generation (snd row) with Some parent => Nat.eqb generation parent | None => false end)
    (instances s).
Definition child_episodes s generation :=
  flat_map (fun row =>
    match current_generation (snd row) with Some g => [g] | None => [] end)
    (child_instances s generation).

Fixpoint closing_tree s fuel g :=
  match fuel with
  | 0 => []
  | S smaller =>
      match episode_at s g with
      | Some e =>
          if open_phase e then
            g :: flat_map (fun child => closing_tree s smaller child) (child_episodes s g)
          else []
      | None => []
      end
  end.

Definition reason_to_close s e :=
  retire e || negb (fault_free s e) || negb (current s e).

Definition close_batch s generations :=
  let updated_episodes := map (fun '(g, e) =>
    (g, if member g generations then set_phase e Draining (startup_pending e) else e)) (episodes s) in
  let updated_instances := map (fun '(i, x) =>
    (i, match parent_generation x with
        | Some g => if member g generations then mark_unwanted x else x
        | None => x
        end)) (instances s) in
  with_instances (with_episodes s updated_episodes) updated_instances.

Definition bound_write e actor target :=
  let '(name, provider) := target in
  (Nat.eqb provider actor && member name (staged e)) ||
  match get (view e) name with Some g => Nat.eqb provider g | None => false end.
Definition valid_owned e actor item :=
  match kind item, binding item with
  | Registry, Some target | Data, Some target => bound_write e actor target
  | Synchronous, None | Startup, None => true
  | _, _ => false
  end.

Definition registration_metadata item :=
  match kind item, position item, priority item with
  | Registry, Some _, Some _ => true
  | (Data | Synchronous | Startup), None, None => true
  | _, _, _ => false
  end.

Definition bound_registration e token provider :=
  match get (journal e) token with
  | Some item => match kind item, binding item with
                 | Registry, Some (_, g) => Nat.eqb provider g
                 | _, _ => false
                 end
  | None => false
  end.

Fixpoint lineage s fuel g :=
  match fuel with
  | 0 => []
  | S smaller =>
      g :: match episode_at s g with
           | Some e => match episode_parent s e with
                       | Some parent => lineage s smaller parent
                       | None => []
                       end
           | None => []
           end
  end.

Definition merged_view owner e : View :=
  map (fun service => (service, owner)) (staged e) ++
    filter (fun row => negb (member (fst row) (staged e))) (view e).

Definition call_pins s owner provider e :=
  nodup Nat.eq_dec
    (flat_map (fun g => lineage s (S (length (instances s))) g)
      (owner :: provider :: map snd (merged_view owner e))).

Definition dependent_held s g :=
  existsb (fun row => member g (map snd (view (snd row)))) (episodes s).
Definition invocation_held s g :=
  existsb (fun row => member g (pins (snd row))) (calls s).
Definition clean_ready s g e :=
  draining e && negb (startup_pending e) && no_claim e &&
  negb (dependent_held s g) && negb (invocation_held s g) &&
  negb (nonempty (child_instances s g)).
Definition journal_empty e := negb (nonempty (journal e)) && no_claim e.
Definition both_empty e := journal_empty e && negb (startup_pending e).

Inductive Command :=
| Declare (component : nat) (row : Declaration)
| Root (instance component root : nat)
| Request (instance : nat) (request : RequestKind)
| Begin (instance generation : nat) (captured : View)
| Effect (generation : nat)
| EffectEnd (generation : nat) (successful : bool)
| Provide (generation service : nat) (async : bool)
| Spawn (generation instance component slot : nat)
| Own (generation token : nat) (item : Owned)
| OwnOrdered (generation token : nat) (item : Owned) (order_key : list nat)
| Fault (generation : nat)
| StartingEvent (generation : nat)
| StartupJob (generation job : nat) (scoped : bool)
| StartupJobStart (generation job : nat)
| StartupLease (generation job ticket token : nat)
| StartupProvide (generation job service : nat)
| StartupJobEnd (generation job : nat) (successful : bool)
| StartupDone (generation : nat)
| Publish (generation : nat)
| Close (generation : nat) (newly_closed : list nat)
| Route (request : nat) (caller : option nat) (service : nat) (mode : RouteMode)
    (result : RouteResult) (generation : option nat)
| Select (request position : nat) (result : RouteResult) (registrations : list nat)
| CallEvent (request invocation owner registry registration : nat) (captured : list nat)
| ProviderCall (caller work child service generation : nat) (reported_pins : list nat)
| LocalScope (parent work child : nat)
| RouteEnd (request : nat) (successful : bool)
| RoutingComplete
| Ack (invocation : nat)
| Clean (generation : nat)
| Claim (generation token : nat)
| Undo (generation token : nat)
| Finish (generation : nat)
| Remove (instance : nat).

Definition declare s c d :=
  guard (negb (has (declarations s) c) && declaration_well_formed d) return
  state (put (declarations s) c d) (instances s) (episodes s) (calls s)
    (used_instances s) (used_generations s) (used_tokens s) (used_calls s) (routing_state s).

Definition install s i c slot :=
  guard (has (declarations s) c && negb (member i (used_instances s)) && negb (owns_root s slot))
    return add_instance s i (new_instance c (AtRoot slot)).

Definition request s i which :=
  let? x := (get (instances s) i) in
  let? root := (root_scope x) in
  if is_wanted x then
    match which with
    | Dispose => Some (set_instance s i (mark_unwanted x))
    | Restart =>
        let cleared := set_instance s i (instance_update x true (current_generation x) None) in
        match current_generation x with
        | None => Some cleared
        | Some g =>
            let? e := (episode_at s g) in
            Some (if open_phase e then set_episode cleared g (request_retire e) else cleared)
        end
    end
  else None.

Definition begin_generation s i g captured :=
  let? x := (get (instances s) i) in
  let? d := (definition_of s x) in
  let? expected := (compute_view s x) in
  guard (negb (member g (used_generations s)) && new_attempt x expected && eq_view captured expected &&
    inherited_globals_fresh s x d)
    return add_episode s i g (instance_update x true (Some g) None) (new_episode i expected (max_effects d)).

Definition charge_effect s g e :=
  guard (may_effect s e && (0 <? remaining e) && negb (effect_failed e))
    return set_episode s g (debit e).

Definition end_effect s g e successful :=
  match effect_frames e with
  | [] => None
  | frame :: rest =>
      guard (may_effect s e && (negb successful || spent frame))
        return set_episode s g (finish_frame e rest successful)
  end.

Definition stage_provision s g e name async :=
  let? d := (episode_definition s e) in
  guard (may_effect s e && debited e && has (provisions d) name && negb (member name (staged e)))
    return set_episode s g (provide e name async).

Definition spawn_child s g e i c slot :=
  let? d := (episode_definition s e) in
  guard (may_effect s e && debited e && member c (children d) && has (declarations s) c &&
    negb (member i (used_instances s)) && Nat.eqb slot (spawn_slot e)) return
    add_instance (set_episode s g (allocate_child e)) i (new_instance c (AtSpawn g slot)).

Definition own_entry s g e token item :=
  guard (may_effect s e && can_own e item && negb (member token (used_tokens s)) && valid_owned e g item && registration_metadata item)
    return add_token s g (push_owned e token item) token.

Definition note_fault s e :=
  let? x := (instance_of s e) in
  guard ((activating e || (starting e && startup_pending e && current s e)) && no_fault x && frames_empty e)
    return set_instance s (owner_instance e)
      (instance_update x (is_wanted x) (current_generation x) (Some (view e))).

Definition update_startup e queue budget frames provided entries :=
  episode (owner_instance e) (view e) (phase e) budget frames (effect_failed e)
    provided (spawn_slot e) entries (claimed e) (retire e) (startup_pending e) queue.

Definition set_startup_queue e queue :=
  update_startup e queue (remaining e) (effect_frames e) (staged e) (journal e).

Definition has_startup_jobs e := nonempty (scheduled_jobs (startup_jobs e)).

Definition queue_ready e :=
  let q := startup_jobs e in
  negb (job_running q) && negb (job_failed q) && Nat.eqb (job_cursor q) (length (scheduled_jobs q)).

Definition current_startup s e :=
  starting e && startup_pending e && current s e && fault_free s e.

Definition current_job e reported :=
  let q := startup_jobs e in
  if job_running q && Nat.eqb reported (job_cursor q)
  then nth_error (scheduled_jobs q) reported
  else None.

Definition can_schedule_startup e scoped :=
  match effect_frames e with
  | Fresh :: _ => true
  | ProvidedForStartup :: _ => negb scoped
  | _ => false
  end.

Definition schedule_startup s g e id scoped :=
  let q := startup_jobs e in
  guard (may_effect s e && can_schedule_startup e scoped &&
    negb (startup_owned e) && Nat.eqb id (length (scheduled_jobs q)))
    return set_episode s g (update_startup e
      (startup_queue (scheduled_jobs q ++ [scoped]) 0 false 0 0 false)
      (remaining e) (replace_frame e Spent) (staged e) (journal e)).

Definition start_startup_job s g e id :=
  let q := startup_jobs e in
  let? mode := (nth_error (scheduled_jobs q) id) in
  guard (current_startup s e && negb (job_running q) && negb (job_failed q) &&
    Nat.eqb id (job_cursor q))
    return set_episode s g (set_startup_queue e
      (startup_queue (scheduled_jobs q) id true 0 (lease_cursor q) false)).

Definition reserve_startup_lease s g e job ticket token :=
  let q := startup_jobs e in
  let? scoped := (current_job e job) in
  guard (current_startup s e && Nat.eqb ticket (lease_cursor q) && negb (member token (used_tokens s)) &&
    (if scoped then 0 <? remaining e else Nat.eqb (job_leases q) 0))
    return add_token s g (update_startup e
      (startup_queue (scheduled_jobs q) job true (S (job_leases q)) (S (lease_cursor q)) false)
      (if scoped then pred (remaining e) else remaining e) (effect_frames e)
      (staged e) ((token, owned Startup None None None) :: journal e)) token.

Definition provide_from_startup s g e job name :=
  let? scoped := (current_job e job) in
  let? d := (episode_definition s e) in
  guard (current_startup s e && scoped && (0 <? remaining e) &&
    has (provisions d) name && negb (member name (staged e)))
    return set_episode s g (update_startup e (startup_jobs e) (pred (remaining e))
      (effect_frames e) (name :: staged e) (journal e)).

Definition end_startup_job s g e job successful :=
  let q := startup_jobs e in
  let? scoped := (current_job e job) in
  guard (startup_pending e && (starting e || draining e) &&
    (negb successful || (current_startup s e && (scoped || Nat.eqb (job_leases q) 1))))
    return set_episode s g (set_startup_queue e
      (startup_queue (scheduled_jobs q) (S job) false 0 (lease_cursor q) (negb successful))).

Definition mark_starting s g e :=
  guard (activating e &&
    if has_startup_jobs e
    then current s e && fault_free s e && frames_empty e && negb (effect_failed e) && negb (startup_owned e)
    else valid_finish_stage s e && startup_owned e)
    return set_episode s g (set_phase e Starting true).

Definition can_finish_startup s e :=
  if has_startup_jobs e
  then negb (job_running (startup_jobs e)) &&
    (draining e || (starting e && queue_ready e && completed_provisions s e))
  else negb (cleaning e).

Definition mark_startup_done s g e :=
  guard (startup_pending e && can_finish_startup s e)
    return set_episode s g (set_phase e (phase e) false).

Definition publish_phase e :=
  if has_startup_jobs e then starting e && queue_ready e
  else starting e || (activating e && negb (startup_owned e)).

Definition publish_generation s g e :=
  guard (publish_phase e && valid_finish_stage s e && negb (startup_pending e))
    return set_episode s g (set_phase e Active (startup_pending e)).

Definition close_generation s g e reported :=
  let expected := closing_tree s (S (length (instances s))) g in
  guard (open_phase e && reason_to_close s e && equal_set reported expected)
    return close_batch s expected.

Definition admit_call s i owner provider token reported :=
  let? e := (episode_at s owner) in
  let expected := call_pins s owner provider e in
  guard (negb (member i (used_calls s)) && bound_registration e token provider &&
    forallb (active_id s) expected && equal_set reported expected)
    return add_call s i (call owner provider token (merged_view owner e) expected).

(** Route lookup and registry selection are separated by the host's key
    projector. Several open routes can coexist during projector reentry. *)
(** Scoped operational calls have no registry entry. The joined invocation
    checker owns the caller work-ticket authority. Here the new call holds
    the selected provider's own view and every active generation it pins. *)
Definition admit_provider_call s caller child service generation reported :=
  let? enclosing := (get (calls s) caller) in
  let? selected := (get (captured_view enclosing) service) in
  let? e := (episode_at s generation) in
  let expected := call_pins s generation generation e in
  guard (negb (member child (used_calls s)) && Nat.eqb selected generation &&
    member service (staged e) && forallb (active_id s) expected && equal_set reported expected)
    return add_call s child (call generation generation 0 (merged_view generation e) expected).

(** A local child duplicates the existing holder's capture. The joint
    checker creates its fresh parent work receipt and checks cancellation. *)
Definition admit_local_scope s parent child :=
  let? enclosing := (get (calls s) parent) in
  guard (negb (member child (used_calls s))) return add_call s child
    (call (handler_owner enclosing) (registry_generation enclosing) 0
      (captured_view enclosing) (pins enclosing)).

Definition export_route s name : RouteResult * option nat :=
  match ScopedSelection.top (candidates s name) with
  | [] => (RouteAbsent, None)
  | [(g, _)] => (RouteValue, Some g)
  | _ => (RouteConflict, None)
  end.

Definition route_binding s caller name :=
  match caller with
  | None => Some (export_route s name)
  | Some invocation =>
      let? scope := (get (calls s) invocation) in
      let? g := (get (captured_view scope) name) in
      guard (has (episodes s) g) return (RouteValue, Some g)
  end.

Definition route_result_eq (left right : RouteResult) : {left = right} + {left <> right}.
Proof. decide equality. Defined.

Definition binding_result_eq (left right : RouteResult * option nat) :
  {left = right} + {left <> right}.
Proof. decide equality; [decide equality; apply Nat.eq_dec | apply route_result_eq]. Defined.

Definition start_route s request caller name mode decision g :=
  let? expected := (route_binding s caller name) in
  let routes := routing_state s in
  let pending := match expected with
    | (RouteValue, Some provider) =>
        put (pending_routes routes) request (route_request name provider mode)
    | _ => pending_routes routes
    end in
  guard (negb (member request (used_requests routes)) &&
    (if binding_result_eq (decision, g) expected then true else false))
    return with_routing s (update_routes routes pending (request :: used_requests routes) None).

Definition matching_registration req slot item : option nat :=
  match kind item, binding item, position item, priority item with
  | Registry, Some (name, g), Some key, Some rank =>
      guard (Nat.eqb name (route_service req) && Nat.eqb g (route_generation req) &&
        Nat.eqb key slot) return rank
  | _, _, _, _ => None
  end.

Definition registration_candidates s req slot owner e : Map (Admission * nat) :=
  let needed := call_pins s owner (route_generation req) e in
  if forallb (active_id s) needed then
    flat_map (fun '(token, item) =>
      match matching_registration req slot item with
      | Some rank => [(token, (admission (registered owner token) needed, rank))]
      | None => []
      end) (journal e)
  else [].

Definition eligible_registrations s req slot :=
  let entries := flat_map (fun '(owner, e) => registration_candidates s req slot owner e)
    (episodes s) in
  (* Used tokens are stored newest first. The registry iterates in insertion
     order, which is distinct from ordering by any given token number. *)
  flat_map (fun token => match get entries token with
    | Some entry => [entry] | None => [] end) (rev (used_tokens s)).

Definition choose_registrations (mode : RouteMode) (entries : list (Admission * nat)) :
    RouteResult * list Admission :=
  match mode with
  | Selection =>
      match ScopedSelection.top entries with
      | [] => (RouteAbsent, [])
      | [(winner, _)] => (RouteValue, [winner])
      | _ => (RouteConflict, [])
      end
  | Broadcast =>
      match entries with
      | [] => (RouteAbsent, [])
      | _ => (RouteValue, map fst entries)
      end
  | Middleware => (RouteConflict, [])
  end.

(** The coordinate is attached to the exact live registry token. Every
    candidate has already passed binding, position and complete pin eligibility. *)
Fixpoint attach_order_keys keys (entries : list (Admission * nat)) : option (list (Admission * O.Coordinate)) :=
  match entries with
  | [] => Some []
  | (entry, rank) :: rest =>
      let? key := (get keys (registered_token (admitted_registration entry))) in
      let? ordered := (attach_order_keys keys rest) in
      Some ((entry, (rank, key)) :: ordered)
  end.

Definition choose_middleware keys entries :=
  match attach_order_keys keys entries with
  | None => (RouteConflict, [])
  | Some [] => (RouteAbsent, [])
  | Some bag =>
      if O.distinct (map snd bag) then (RouteValue, map fst (O.sort snd bag))
      else (RouteConflict, [])
  end.

Definition choose_routed_registrations s req slot :=
  let entries := eligible_registrations s req slot in
  match route_mode req with
  | Middleware => choose_middleware (order_keys (routing_state s)) entries
  | mode => choose_registrations mode entries
  end.

Definition admission_tokens entries :=
  map (fun entry => registered_token (admitted_registration entry)) entries.

Definition select_registrations s request slot decision reported :=
  let routes := routing_state s in
  let? req := (get (pending_routes routes) request) in
  let '(result, chosen) := choose_routed_registrations s req slot in
  guard ((if route_result_eq decision result then true else false) &&
    (if list_eq_dec Nat.eq_dec reported (admission_tokens chosen) then true else false))
    return with_routing s (update_routes routes (pending_routes routes) (used_requests routes)
      (Some (batch request (route_generation req) chosen))).

Definition admit_routed_call s request i owner provider token reported :=
  let routes := routing_state s in
  let? current := (active_batch routes) in
  match remaining_admissions current with
  | expected :: rest =>
      let entry := admitted_registration expected in
      if Nat.eqb request (batch_request current) && Nat.eqb owner (registered_owner entry) &&
         Nat.eqb provider (batch_generation current) && Nat.eqb token (registered_token entry) &&
         equal_set reported (admitted_pins expected) then
        let? admitted := (admit_call s i owner provider token reported) in
        Some (with_routing admitted (update_routes routes (pending_routes routes) (used_requests routes)
          (Some (batch request provider rest))))
      else None
  | [] => None
  end.

Definition finish_route s request successful :=
  let routes := routing_state s in
  let next_routes := update_routes routes (drop (pending_routes routes) request) (used_requests routes) None in
  let allowed := match active_batch routes, successful with
    | Some current, true =>
        Nat.eqb request (batch_request current) && negb (nonempty (remaining_admissions current))
    | None, false => has (pending_routes routes) request
    | _, _ => false
    end in
  guard allowed return with_routing s next_routes.

Definition routing_complete s :=
  match active_batch (routing_state s), pending_routes (routing_state s) with
  | None, [] => Some s
  | _, _ => None
  end.

Definition cleanup s g e := guard (clean_ready s g e) return set_episode s g (set_phase e Cleaning false).

Definition claim_entry s g e token :=
  match journal e with
  | (head, _) :: rest =>
      guard (cleaning e && no_claim e && Nat.eqb token head)
        return set_episode s g (set_journal e rest (Some token))
  | [] => None
  end.

Definition complete_undo s g e token :=
  let? head := (claimed e) in
  guard (cleaning e && Nat.eqb token head) return set_episode s g (set_journal e (journal e) None).

Definition finish s g e :=
  let? x := (instance_of s e) in
  guard (cleaning e && both_empty e && negb (dependent_held s g) &&
    negb (invocation_held s g) && negb (nonempty (child_instances s g))) return
  set_instance (with_episodes s (drop (episodes s) g)) (owner_instance e)
    (instance_update x (is_wanted x) None (failed_view x)).

Definition remove s i :=
  let? x := (get (instances s) i) in
  guard (negb (is_wanted x) && match current_generation x with None => true | Some _ => false end)
    return with_instances s (drop (instances s) i).

Definition own_ordered_entry s g e token item key :=
  match kind item with
  | Registry =>
      let? after := (own_entry s g e token item) in
      let routes := routing_state after in
      Some (with_routing after (routing (pending_routes routes) (used_requests routes)
        (active_batch routes) (put (order_keys routes) token key)))
  | _ => None
  end.

Definition ordinary_next s command :=
  match command with
  | Declare c d => declare s c d
  | Root i c root => install s i c root
  | Request i which => request s i which
  | Begin i g captured => begin_generation s i g captured
  | Effect g => let? e := (episode_at s g) in charge_effect s g e
  | EffectEnd g successful => let? e := (episode_at s g) in end_effect s g e successful
  | Provide g name async => let? e := (episode_at s g) in stage_provision s g e name async
  | Spawn g i c slot => let? e := (episode_at s g) in spawn_child s g e i c slot
  | Own g token item => let? e := (episode_at s g) in own_entry s g e token item
  | OwnOrdered g token item key => let? e := (episode_at s g) in own_ordered_entry s g e token item key
  | Fault g => let? e := (episode_at s g) in note_fault s e
  | StartingEvent g => let? e := (episode_at s g) in mark_starting s g e
  | StartupJob g id scoped => let? e := (episode_at s g) in schedule_startup s g e id scoped
  | StartupJobStart g id => let? e := (episode_at s g) in start_startup_job s g e id
  | StartupLease g id ticket token => let? e := (episode_at s g) in reserve_startup_lease s g e id ticket token
  | StartupProvide g id name => let? e := (episode_at s g) in provide_from_startup s g e id name
  | StartupJobEnd g id ok => let? e := (episode_at s g) in end_startup_job s g e id ok
  | StartupDone g => let? e := (episode_at s g) in mark_startup_done s g e
  | Publish g => let? e := (episode_at s g) in publish_generation s g e
  | Close g reported => let? e := (episode_at s g) in close_generation s g e reported
  | Route request caller name mode result g => start_route s request caller name mode result g
  | Select request slot result reported => select_registrations s request slot result reported
  | RoutingComplete => routing_complete s
  | ProviderCall caller _ child name g reported => admit_provider_call s caller child name g reported
  | LocalScope parent _ child => admit_local_scope s parent child
  | CallEvent _ _ _ _ _ _ | RouteEnd _ _ => None
  | Ack i => guard (has (calls s) i) return with_calls s (drop (calls s) i)
  | Clean g => let? e := (episode_at s g) in cleanup s g e
  | Claim g token => let? e := (episode_at s g) in claim_entry s g e token
  | Undo g token => let? e := (episode_at s g) in complete_undo s g e token
  | Finish g => let? e := (episode_at s g) in finish s g e
  | Remove i => remove s i
  end.

Definition next s command :=
  match command with
  | CallEvent request i owner provider token reported =>
      admit_routed_call s request i owner provider token reported
  | RouteEnd request successful => finish_route s request successful
  | _ =>
      match active_batch (routing_state s) with
      | None => ordinary_next s command
      | Some _ => None
      end
  end.

Definition replay_one s command :=
  match next s command with
  | Some after => (true, after)
  | None => (false, s)
  end.

Lemma guarded_accept {A} test (result after : A) :
  guarded test result = Some after -> test = true /\ after = result.
Proof. unfold guarded. destruct test; intuition congruence. Qed.

Lemma get_put_same {A} (rows : Map A) i value : get (put rows i value) i = Some value.
Proof. unfold get, put. cbn [find fst]. now rewrite Nat.eqb_refl. Qed.

Lemma member_spec id ids : member id ids = true <-> In id ids.
Proof.
  unfold member; rewrite existsb_exists. split.
  - intros (n & InList & Equal). now apply Nat.eqb_eq in Equal as ->.
  - intros InList. exists id; rewrite Nat.eqb_refl; auto.
Qed.

Lemma member_false_spec id ids : member id ids = false <-> ~ In id ids.
Proof.
  destruct (member id ids) eqn:Test.
  - apply member_spec in Test. intuition discriminate.
  - split; [|reflexivity]. intros _ InList. apply member_spec in InList; congruence.
Qed.

Lemma eq_view_spec v expected : eq_view v expected = true <-> v = expected.
Proof. unfold eq_view. destruct (view_eq_dec v expected); intuition discriminate. Qed.

Lemma nodup_length_bound (xs : list nat) : length (nodup Nat.eq_dec xs) <= length xs.
Proof.
  induction xs as [|x rest IH]; cbn [nodup]; [lia|].
  destruct (in_dec Nat.eq_dec x rest); cbn; lia.
Qed.

Lemma unique_ids_spec xs : unique_ids xs = true <-> NoDup xs.
Proof.
  unfold unique_ids. rewrite Nat.eqb_eq.
  induction xs as [|x rest IH]; cbn [nodup length]; [split; constructor|].
  destruct (in_dec Nat.eq_dec x rest) as [Duplicate|New].
  - split; [pose proof (nodup_length_bound rest); lia|].
    intros NoDupList. inversion NoDupList; contradiction.
  - split.
    + intros Same; injection Same as Same. constructor; [exact New|now apply IH].
    + intros NoDupList; inversion NoDupList; cbn [length]; f_equal; now apply (proj2 IH).
Qed.

Lemma equal_set_spec left right :
  equal_set left right = true <-> NoDup left /\ NoDup right /\ Permutation left right.
Proof.
  unfold equal_set. rewrite !andb_true_iff, !unique_ids_spec, !forallb_forall.
  split.
  - intros [[[Left Right] LR] RL]. repeat split; try assumption.
    apply NoDup_Permutation; try assumption.
    intros x; split; intros InList.
    + now apply (proj1 (member_spec _ _)), LR.
    + now apply (proj1 (member_spec _ _)), RL.
  - intros (Left & Right & Order). repeat split; try assumption.
    + intros x InLeft; apply member_spec; exact (Permutation_in x Order InLeft).
    + intros x InRight; apply member_spec; exact (Permutation_in x (Permutation_sym Order) InRight).
Qed.

Theorem selected_export_is_upstream_top_policy s service :
  select_export s service = ScopedSelection.unique (snd (ScopedSelection.one_pass (candidates s service))).
Proof. unfold select_export; rewrite ScopedSelection.one_pass_agrees_with_fold_filter. reflexivity. Qed.

Lemma accepted_begin s after instance_id g captured :
  next s (Begin instance_id g captured) = Some after ->
  exists x d, get (instances s) instance_id = Some x /\ definition_of s x = Some d /\
    compute_view s x = Some captured /\ ~ In g (used_generations s) /\
    inherited_globals_fresh s x d = true /\
    get (episodes after) g = Some (new_episode instance_id captured (max_effects d)).
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. unfold begin_generation.
  destruct (get (instances s) instance_id) as [x|] eqn:At; cbn [then_check]; [|discriminate].
  destruct (definition_of s x) as [row|] eqn:Declared; cbn [then_check]; [|discriminate].
  destruct (compute_view s x) as [expected|] eqn:Resolved; cbn [then_check]; [|discriminate].
  intros Checked. apply guarded_accept in Checked as [Guard ->].
  rewrite !andb_true_iff, negb_true_iff, member_false_spec, eq_view_spec in Guard.
  destruct Guard as [[[Fresh _] ->] Inherited].
  exists x, row. repeat split; try assumption.
  cbn [add_episode episodes]. apply get_put_same.
Qed.

Theorem begin_uses_recomputed_view s after instance_id g captured :
  next s (Begin instance_id g captured) = Some after ->
  exists x d, get (instances s) instance_id = Some x /\ definition_of s x = Some d /\
    compute_view s x = Some captured /\ ~ In g (used_generations s) /\
    get (episodes after) g = Some (new_episode instance_id captured (max_effects d)).
Proof.
  intros Accepted. apply accepted_begin in Accepted as (x & d & At & Declared & View & Fresh & _ & New).
  now exists x, d.
Qed.

Lemma inherited_export_current_spec s lane provider :
  inherited_export_current s lane provider = true <->
  active_id s provider = true /\ select_export s lane = Some provider.
Proof.
  unfold inherited_export_current. rewrite andb_true_iff.
  destruct (select_export s lane) as [winner|]; [rewrite Nat.eqb_eq|]; intuition congruence.
Qed.

Lemma inherited_globals_fresh_export s x d parent dep :
  inherited_globals_fresh s x d = true ->
  parent_generation x = Some parent ->
  In dep (requirements d) -> local dep = false ->
  exists e, episode_at s parent = Some e /\
    match get (view e) (service dep) with
    | Some provider => active_id s provider = true /\ select_export s (service dep) = Some provider
    | None => optional dep = true
    end.
Proof.
  unfold inherited_globals_fresh. intros Fresh Parent Member Local. rewrite Parent in Fresh.
  destruct (episode_at s parent) as [e|] eqn:At; [|discriminate].
  rewrite forallb_forall in Fresh. specialize (Fresh dep Member).
  unfold ordinary_inherited_allowed in Fresh. rewrite Local in Fresh.
  exists e. split; [reflexivity|].
  destruct (get (view e) (service dep)); [now apply inherited_export_current_spec|exact Fresh].
Qed.

Lemma inherited_globals_fresh_required s x d parent dep :
  inherited_globals_fresh s x d = true ->
  parent_generation x = Some parent -> In dep (requirements d) ->
  local dep = false -> optional dep = false ->
  exists e g, episode_at s parent = Some e /\ get (view e) (service dep) = Some g /\
    select_export s (service dep) = Some g.
Proof.
  intros Fresh Parent Member Local Required.
  destruct (inherited_globals_fresh_export s x d parent dep Fresh Parent Member Local) as (e & At & Capture).
  destruct (get (view e) (service dep)) as [provider|] eqn:Inherited; [|congruence].
  exists e, provider. tauto.
Qed.

Theorem begin_inherits_current_required_globals s after i g captured :
  next s (Begin i g captured) = Some after ->
  exists x d, get (instances s) i = Some x /\ definition_of s x = Some d /\
    forall parent dep, parent_generation x = Some parent ->
      In dep (requirements d) -> local dep = false -> optional dep = false ->
      exists e provider, episode_at s parent = Some e /\ get (view e) (service dep) = Some provider /\
        select_export s (service dep) = Some provider.
Proof.
  intros Accepted. apply accepted_begin in Accepted as (x & d & At & Declared & _ & _ & Fresh & _).
  exists x, d. repeat split; try assumption.
  intros. eapply inherited_globals_fresh_required; eassumption.
Qed.

Theorem begin_refuses_stale_inherited_export s i g captured x d parent e dep provider :
  get (instances s) i = Some x -> definition_of s x = Some d ->
  parent_generation x = Some parent -> episode_at s parent = Some e ->
  In dep (requirements d) -> local dep = false -> get (view e) (service dep) = Some provider ->
  (active_id s provider = false \/ select_export s (service dep) <> Some provider) ->
  next s (Begin i g captured) = None.
Proof.
  intros At Declared Parent Episode Member Local Inherited Stale.
  destruct (next s (Begin i g captured)) as [after|] eqn:Accepted; [|reflexivity].
  apply accepted_begin in Accepted as (x' & d' & SameInstance & SameDeclaration & _ & _ & Fresh & _).
  rewrite At in SameInstance. injection SameInstance as <-.
  rewrite Declared in SameDeclaration. injection SameDeclaration as <-.
  destruct (inherited_globals_fresh_export s x d parent dep Fresh Parent Member Local) as (e' & SameEpisode & Current).
  rewrite Episode in SameEpisode. injection SameEpisode as <-.
  rewrite Inherited in Current. destruct Current as [Active Winner].
  destruct Stale as [Inactive|Losing]; congruence.
Qed.

Local Definition optional_inheritance_probe (parent_view : View) (old_phase : Phase)
    (other_priority : option nat) : State :=
  state [(1, declaration 0 [] [] [4]); (2, declaration 0 [] [(9, Some 1)] []);
         (3, declaration 0 [] [(9, other_priority)] []); (4, declaration 0 [dependency 9 false true] [] [])]
    [(1, instance 1 (AtRoot 1) true (Some 1) None); (2, instance 2 (AtRoot 2) true (Some 2) None);
     (3, instance 3 (AtRoot 3) true (Some 3) None); (4, new_instance 4 (AtSpawn 1 0))]
    [(1, set_phase (new_episode 1 parent_view 0) Active false);
     (2, set_phase (provide (new_episode 2 [] 0) 9 false) old_phase false);
     (3, set_phase (provide (new_episode 3 [] 0) 9 false) Active false)]
    [] [1; 2; 3; 4] [1; 2; 3] [] [] initial_routing.

Example optional_child_begin_distinguishes_absence_from_stale_capture :
  let begin_accepted before captured :=
    match next before (Begin 4 4 captured) with Some _ => true | None => false end in
  begin_accepted (optional_inheritance_probe [] Active (Some 2)) [] = true /\
  begin_accepted (optional_inheritance_probe [(9, 2)] Active None) [(9, 2)] = true /\
  begin_accepted (optional_inheritance_probe [(9, 2)] Draining (Some 2)) [] = false /\
  begin_accepted (optional_inheritance_probe [(9, 2)] Draining (Some 2)) [(9, 3)] = false /\
  begin_accepted (optional_inheritance_probe [(9, 2)] Active (Some 2)) [(9, 2)] = false /\
  begin_accepted (optional_inheritance_probe [(9, 2)] Active (Some 1)) [(9, 2)] = false.
Proof. repeat split; reflexivity. Qed.

Theorem root_retains_scope_slot s after i c slot :
  next s (Root i c slot) = Some after ->
  get (instances after) i = Some (new_instance c (AtRoot slot)).
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. unfold install.
  intros Accepted. apply guarded_accept in Accepted as [_ ->].
  cbn [add_instance instances]. apply get_put_same.
Qed.

Theorem spawn_retains_scope_slot s after parent i c slot :
  next s (Spawn parent i c slot) = Some after ->
  get (instances after) i = Some (new_instance c (AtSpawn parent slot)).
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. destruct (episode_at s parent) as [e|]; cbn [then_check]; [|discriminate].
  unfold spawn_child.
  destruct (episode_definition s e); cbn [then_check]; [|discriminate].
  intros Accepted. apply guarded_accept in Accepted as [_ ->].
  cbn [add_instance instances]. apply get_put_same.
Qed.

Theorem publish_requires_complete_current_view s g after :
  next s (Publish g) = Some after ->
  exists e x d, episode_at s g = Some e /\ instance_of s e = Some x /\ definition_of s x = Some d /\
    compute_view s x = Some (view e) /\ is_wanted x = true /\ startup_pending e = false /\
    (forall key priority, In (key, priority) (provisions d) -> In key (staged e)).
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. destruct (episode_at s g) as [e|] eqn:At; cbn [then_check]; [|discriminate].
  unfold publish_generation. intros Published. apply guarded_accept in Published as [Guard _].
  rewrite !andb_true_iff, negb_true_iff in Guard. destruct Guard as [[_ Valid] Done].
  unfold valid_finish_stage in Valid.
  rewrite !andb_true_iff in Valid. destruct Valid as [[[Current _] Provided] _].
  unfold current in Current.
  destruct (instance_of s e) as [x|] eqn:Found; [|discriminate].
  unfold same_target in Current.
  rewrite !andb_true_iff in Current. destruct Current as [[Wanted Resolved] _].
  destruct (compute_view s x) as [expected|] eqn:ResolvedView; [|discriminate].
  apply eq_view_spec in Resolved; subst expected.
  unfold completed_provisions, episode_definition in Provided.
  unfold instance_of in Found. rewrite Found in Provided. cbn [then_check] in Provided.
  destruct (definition_of s x) as [d|] eqn:Declared; [|discriminate].
  exists e, x, d. repeat split; try assumption.
  rewrite forallb_forall in Provided. intros key priority HasKey.
  apply member_spec. exact (Provided (key, priority) HasKey).
Qed.

Theorem queued_startup_done_requires_complete_provisions s after g e :
  episode_at s g = Some e ->
  starting e = true -> has_startup_jobs e = true ->
  next s (StartupDone g) = Some after ->
  queue_ready e = true /\ completed_provisions s e = true.
Proof.
  intros At Starting Queued. cbn [next].
  destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. rewrite At. cbn [then_check].
  unfold mark_startup_done, can_finish_startup. rewrite Queued, Starting.
  assert (NotDraining : draining e = false).
  { unfold starting, draining in *. now destruct (phase e). }
  rewrite NotDraining. cbn [orb andb].
  intros Accepted. apply guarded_accept in Accepted as [Guard _].
  now rewrite !andb_true_iff in Guard; tauto.
Qed.

Theorem startup_provide_stages_declared_service_while_invisible s after g job name :
  next s (StartupProvide g job name) = Some after ->
  exists e definition staged_episode,
    episode_at s g = Some e /\ episode_definition s e = Some definition /\
    current_startup s e = true /\ current_job e job = Some true /\
    has (provisions definition) name = true /\ ~ In name (staged e) /\
    0 < remaining e /\ episode_at after g = Some staged_episode /\
    phase staged_episode = Starting /\ staged staged_episode = name :: staged e /\
    journal staged_episode = journal e.
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. destruct (episode_at s g) as [e|] eqn:At; [|discriminate].
  cbn [then_check]. unfold provide_from_startup.
  destruct (current_job e job) as [[|]|] eqn:Job; [| |discriminate];
    cbn [then_check]; destruct (episode_definition s e) as [definition|] eqn:Def;
    [|discriminate| |discriminate].
  - cbn [then_check]. intros Accepted. apply guarded_accept in Accepted as [Guard ->].
    rewrite !andb_true_iff, negb_true_iff, member_false_spec, Nat.ltb_lt in Guard.
    destruct Guard as [[[[Current _] Budget] Declared] Fresh].
    assert (Starting : phase e = Starting).
    { unfold current_startup in Current. rewrite !andb_true_iff in Current.
      unfold starting in Current. now destruct (phase e). }
    exists e, definition, (update_startup e (startup_jobs e) (pred (remaining e))
      (effect_frames e) (name :: staged e) (journal e)).
    repeat split; try assumption; try reflexivity.
    unfold episode_at, set_episode. cbn [with_episodes episodes]. apply get_put_same.
  - cbn [then_check]. intros Accepted. apply guarded_accept in Accepted as [Guard _].
    rewrite !andb_true_iff in Guard. intuition discriminate.
Qed.

Theorem atomic_close_checks_exact_tree s after g reported :
  next s (Close g reported) = Some after ->
  Permutation reported (closing_tree s (S (length (instances s))) g) /\
  after = close_batch s (closing_tree s (S (length (instances s))) g).
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. destruct (episode_at s g) as [e|]; cbn [then_check]; [|discriminate].
  unfold close_generation. intros Closed.
  apply guarded_accept in Closed as [Guard ->].
  rewrite !andb_true_iff in Guard. destruct Guard as [_ Domain].
  apply equal_set_spec in Domain. tauto.
Qed.

Lemma admitted_call_has_exact_live_pins s after id owner provider token captured :
  admit_call s id owner provider token captured = Some after ->
  exists e, episode_at s owner = Some e /\ bound_registration e token provider = true /\
    Permutation captured (call_pins s owner provider e) /\
    (forall g, In g captured -> active_id s g = true) /\
    get (calls after) id = Some (call owner provider token (merged_view owner e) (call_pins s owner provider e)).
Proof.
  unfold admit_call.
  destruct (episode_at s owner) as [e|] eqn:At; cbn [then_check]; [|discriminate].
  intros Accepted. apply guarded_accept in Accepted as [Guard ->].
  rewrite !andb_true_iff in Guard. destruct Guard as [[[_ Registration] Active] Exact].
  apply equal_set_spec in Exact as (_ & _ & Pins).
  rewrite forallb_forall in Active.
  exists e. repeat split; try assumption.
  - intros g Pinned. apply Active. exact (Permutation_in g Pins Pinned).
  - cbn [add_call calls]. apply get_put_same.
Qed.

Theorem provider_call_admits_exact_provider_view s after caller work child service generation reported :
  next s (ProviderCall caller work child service generation reported) = Some after ->
  exists enclosing e,
    get (calls s) caller = Some enclosing /\
    get (captured_view enclosing) service = Some generation /\
    episode_at s generation = Some e /\
    In service (staged e) /\
    ~ In child (used_calls s) /\
    Permutation reported (call_pins s generation generation e) /\
    (forall g, In g (call_pins s generation generation e) -> active_id s g = true) /\
    get (calls after) child = Some (call generation generation 0 (merged_view generation e)
      (call_pins s generation generation e)) /\
    episodes after = episodes s /\ instances after = instances s.
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. unfold admit_provider_call.
  destruct (get (calls s) caller) as [enclosing|] eqn:Caller; [|discriminate].
  cbn [then_check]. destruct (get (captured_view enclosing) service) as [selected|] eqn:Selected;
    [|discriminate].
  cbn [then_check]. destruct (episode_at s generation) as [e|] eqn:Episode; [|discriminate].
  cbn [then_check]. intros Accepted.
  apply guarded_accept in Accepted as [Guard ->]. rewrite !andb_true_iff in Guard.
  destruct Guard as [[[[Fresh Exact] Provided] Pins] Reported].
  apply negb_true_iff, member_false_spec in Fresh. apply Nat.eqb_eq in Exact; subst selected.
  apply member_spec in Provided. apply equal_set_spec in Reported as (_ & _ & Match).
  exists enclosing, e. repeat split; try reflexivity; try assumption.
  - now apply forallb_forall.
  - cbn [add_call calls]. apply get_put_same.
Qed.

Theorem local_scope_duplicates_exact_base_holder s after parent ticket child :
  next s (LocalScope parent ticket child) = Some after ->
  exists enclosing,
    get (calls s) parent = Some enclosing /\
    ~ In child (used_calls s) /\
    get (calls after) child = Some (call (handler_owner enclosing)
      (registry_generation enclosing) 0 (captured_view enclosing) (pins enclosing)) /\
    episodes after = episodes s /\ instances after = instances s.
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. unfold admit_local_scope.
  destruct (get (calls s) parent) as [enclosing|] eqn:Parent; [|discriminate].
  cbn [then_check]. intros Accepted.
  apply guarded_accept in Accepted as [Unused ->].
  apply negb_true_iff, member_false_spec in Unused.
  exists enclosing. repeat split; try assumption; try reflexivity.
  cbn [add_call calls]. apply get_put_same.
Qed.

Theorem route_checks_exact_origin s after request caller name mode decision provider :
  next s (Route request caller name mode decision provider) = Some after ->
  route_binding s caller name = Some (decision, provider) /\
  ~ In request (used_requests (routing_state s)).
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. unfold start_route.
  destruct (route_binding s caller name) as [[result g]|] eqn:Bound; [|discriminate].
  cbn [then_check]. intros Accepted. apply guarded_accept in Accepted as [Guard _].
  rewrite andb_true_iff, negb_true_iff, member_false_spec in Guard.
  destruct Guard as [Fresh Same].
  destruct (binding_result_eq (decision, provider) (result, g)) as [->|]; [auto|discriminate].
Qed.

Corollary host_route_checks_top_export s after request name mode decision provider :
  next s (Route request None name mode decision provider) = Some after ->
  (decision, provider) = match snd (ScopedSelection.one_pass (candidates s name)) with
    | [] => (RouteAbsent, None)
    | [(g, _)] => (RouteValue, Some g)
    | _ => (RouteConflict, None)
    end.
Proof.
  intros Accepted. apply route_checks_exact_origin in Accepted as [Bound _].
  cbn [route_binding] in Bound. injection Bound as <-.
  unfold export_route. rewrite ScopedSelection.one_pass_agrees_with_fold_filter. reflexivity.
Qed.

Corollary scoped_route_checks_captured_generation s after request id name mode decision provider :
  next s (Route request (Some id) name mode decision provider) = Some after ->
  exists invocation g, get (calls s) id = Some invocation /\
    get (captured_view invocation) name = Some g /\
    has (episodes s) g = true /\ decision = RouteValue /\ provider = Some g.
Proof.
  intros Accepted. apply route_checks_exact_origin in Accepted as [Bound _].
  cbn [route_binding] in Bound.
  destruct (get (calls s) id) as [invocation|] eqn:Scope; [|discriminate].
  cbn [then_check] in Bound.
  destruct (get (captured_view invocation) name) as [g|] eqn:Provider; [|discriminate].
  cbn [then_check] in Bound. apply guarded_accept in Bound as [Live Equal].
  inversion Equal; subst. exists invocation, g. repeat split; auto.
Qed.

Theorem selected_admission_batch_is_exact s after request slot decision reported :
  next s (Select request slot decision reported) = Some after ->
  exists req chosen, get (pending_routes (routing_state s)) request = Some req /\
    choose_routed_registrations s req slot = (decision, chosen) /\
    reported = admission_tokens chosen /\
    active_batch (routing_state after) = Some (batch request (route_generation req) chosen).
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. unfold select_registrations.
  destruct (get (pending_routes (routing_state s)) request) as [req|] eqn:Route; [|discriminate].
  cbn [then_check].
  destruct (choose_routed_registrations s req slot)
    as [result chosen] eqn:Chosen.
  intros Accepted. apply guarded_accept in Accepted as [Guard ->].
  apply andb_true_iff in Guard as [Kind Tokens].
  destruct (route_result_eq decision result) as [->|]; [|discriminate].
  destruct (list_eq_dec Nat.eq_dec reported (admission_tokens chosen)) as [->|]; [|discriminate].
  exists req, chosen; auto.
Qed.

Lemma attach_order_keys_input keys entries bag :
  attach_order_keys keys entries = Some bag ->
  map (fun row => (fst row, fst (snd row))) bag = entries /\
  Forall (fun row => get keys (registered_token (admitted_registration (fst row))) = Some (snd (snd row))) bag.
Proof.
  revert bag. induction entries as [|[entry rank] rest IH]; intros bag; cbn [attach_order_keys].
  - intros [= <-]. split; [reflexivity|constructor].
  - destruct (get keys (registered_token (admitted_registration entry))) as [key|] eqn:Key;
      cbn [then_check]; [|discriminate].
    destruct (attach_order_keys keys rest) as [tail|] eqn:Tail; cbn [then_check]; [|discriminate].
    intros [= <-]. destruct (IH tail eq_refl) as [Entries Coordinates].
    cbn [map fst snd]. split; [now rewrite Entries|]. now constructor.
Qed.

Theorem accepted_middleware_has_exact_ordered_snapshot s after request slot reported req :
  get (pending_routes (routing_state s)) request = Some req -> route_mode req = Middleware ->
  next s (Select request slot RouteValue reported) = Some after ->
  exists (bag : list (Admission * O.Coordinate)) chosen,
    attach_order_keys (order_keys (routing_state s)) (eligible_registrations s req slot) = Some bag /\
    NoDup (map snd bag) /\
    chosen = map fst (O.sort snd bag) /\
    Permutation chosen (map fst (eligible_registrations s req slot)) /\
    reported = admission_tokens chosen /\
    active_batch (routing_state after) = Some (batch request (route_generation req) chosen) /\
    map O.quote (map snd (O.sort snd bag)) =
      ContribOrder.chain unit unit O.Coordinate O.unit_eq_dec (fun a b => O.comes_first (snd a) (snd b))
        (map O.quote (map snd bag)) tt.
Proof.
  intros At Mode Accepted.
  apply selected_admission_batch_is_exact in Accepted as (resolved & chosen & Route & Chosen & Tokens & Locked).
  assert (resolved = req) by congruence; subst resolved.
  unfold choose_routed_registrations, choose_middleware in Chosen. rewrite Mode in Chosen.
  destruct (attach_order_keys (order_keys (routing_state s)) (eligible_registrations s req slot))
    as [[|first tail]|] eqn:Attached; try discriminate.
  destruct (O.distinct (map snd (first :: tail))) eqn:Unique; [|discriminate].
  injection Chosen as <-. apply O.distinct_spec in Unique.
  exists (first :: tail), (map fst (O.sort snd (first :: tail))).
  assert (Inventory : Permutation (map fst (O.sort snd (first :: tail)))
    (map fst (eligible_registrations s req slot))).
  { apply attach_order_keys_input in Attached as [Input _].
    rewrite <- Input, map_map. apply Permutation_map, O.ordered_receipts_preserve_bag. }
  repeat split; try assumption; try reflexivity. apply O.ordered_coordinates_are_upstream_chain.
Qed.

Theorem duplicate_middleware_coordinate_rejects_a_value_batch s after request slot reported req bag :
  get (pending_routes (routing_state s)) request = Some req -> route_mode req = Middleware ->
  attach_order_keys (order_keys (routing_state s)) (eligible_registrations s req slot) = Some bag ->
  ~ NoDup (map snd bag) ->
  next s (Select request slot RouteValue reported) <> Some after.
Proof.
  intros At Mode Attached Duplicate Accepted.
  apply (accepted_middleware_has_exact_ordered_snapshot _ _ _ _ _ _ At Mode) in Accepted.
  destruct Accepted as (expected & ? & Expected & Unique & _).
  assert (expected = bag) by congruence; now subst expected.
Qed.

Lemma get_recorded {A} (table : Map A) id value :
  get table id = Some value -> In (id, value) table.
Proof.
  unfold get. destruct (find (fun row => Nat.eqb id (fst row)) table) as [[key v]|] eqn:Found;
    [|discriminate].
  intros Equal; inversion Equal; subst v.
  apply find_some in Found as [Recorded Key].
  cbn [fst] in Key; apply Nat.eqb_eq in Key as ->. exact Recorded.
Qed.

Theorem eligible_registration_matches_live_pins_and_position s req slot entry rank :
  In (entry, rank) (eligible_registrations s req slot) ->
  exists e item,
    In (registered_owner (admitted_registration entry), e) (episodes s) /\
    In (registered_token (admitted_registration entry), item) (journal e) /\
    kind item = Registry /\ binding item = Some (route_service req, route_generation req) /\
    position item = Some slot /\ priority item = Some rank /\
    admitted_pins entry = call_pins s (registered_owner (admitted_registration entry)) (route_generation req) e /\
    (forall g, In g (admitted_pins entry) -> active_id s g = true).
Proof.
  unfold eligible_registrations. intros Eligible.
  apply in_flat_map in Eligible as (token & _ & Found).
  destruct (get _ token) as [[listed listed_rank]|] eqn:Recorded; [|contradiction].
  destruct Found as [Equal|[]]; inversion Equal; subst listed listed_rank.
  apply get_recorded in Recorded. apply in_flat_map in Recorded as ([owner e] & Episode & Listed).
  unfold registration_candidates in Listed.
  destruct (forallb (active_id s) (call_pins s owner (route_generation req) e)) eqn:Live;
    [|contradiction].
  apply in_flat_map in Listed as ([stored [which target key prio]] & Item & Match).
  unfold matching_registration in Match.
  destruct which, target as [[name g]|], key as [pos|], prio as [priority_value|]; try contradiction.
  cbn [kind binding position priority] in Match.
  destruct (Nat.eqb name (route_service req) && Nat.eqb g (route_generation req) &&
    Nat.eqb pos slot) eqn:Same; [|contradiction].
  destruct Match as [Exact|[]]. inversion Exact; subst token entry rank.
  rewrite !andb_true_iff, !Nat.eqb_eq in Same. destruct Same as [[-> ->] ->].
  exists e, (owned Registry (Some (route_service req, route_generation req)) (Some slot) (Some priority_value)).
  repeat split; try assumption. now apply forallb_forall.
Qed.

Theorem unique_callback_has_maximal_eligible_priority entries winner :
  choose_registrations Selection entries = (RouteValue, [winner]) ->
  exists rank, In (winner, rank) entries /\
    (forall candidate candidate_rank, In (candidate, candidate_rank) entries ->
      candidate_rank <= rank /\ (candidate_rank = rank -> candidate = winner)).
Proof.
  cbn [choose_registrations].
  destruct (ScopedSelection.top entries) as [|[entry rank] [|other rest]] eqn:Top;
    try discriminate.
  intros Equal; inversion Equal; subst entry.
  assert (InTop : In (winner, rank) (ScopedSelection.top entries)) by (rewrite Top; now left).
  unfold ScopedSelection.top, ScopedSelection.top_at in InTop.
  apply filter_In in InTop as [InEntries Rank].
  cbn [snd] in Rank. apply Nat.eqb_eq in Rank.
  exists rank; split; [exact InEntries|].
  intros candidate candidate_rank Entry. split.
  - rewrite Rank. exact (ScopedSelection.peak_member (candidate, candidate_rank) entries Entry).
  - intros SameRank.
    assert (InWinner : In (candidate, candidate_rank) (ScopedSelection.top entries)).
    { unfold ScopedSelection.top, ScopedSelection.top_at. apply filter_In.
      split; [exact Entry | cbn [snd]; now rewrite SameRank, Rank, Nat.eqb_refl]. }
    rewrite Top in InWinner. destruct InWinner as [EqualPair|[]]. now inversion EqualPair.
Qed.

Theorem broadcast_has_every_eligible_registration_in_order entries chosen :
  choose_registrations Broadcast entries = (RouteValue, chosen) ->
  chosen = map fst entries.
Proof. now destruct entries as [|entry rest]; intros Equal; inversion Equal. Qed.

Theorem locked_batch_rejects_unrelated_actions s b command after :
  active_batch (routing_state s) = Some b ->
  next s command = Some after ->
  (exists request id owner provider token reported,
    command = CallEvent request id owner provider token reported) \/
  (exists request successful, command = RouteEnd request successful).
Proof. destruct command; cbn [next]; intros Locked Accepted; try rewrite Locked in Accepted;
  try discriminate; eauto 8. Qed.

Theorem routed_admission_consumes_exact_head s after request id owner provider token reported b :
  active_batch (routing_state s) = Some b ->
  next s (CallEvent request id owner provider token reported) = Some after ->
  exists entry rest e,
    remaining_admissions b = entry :: rest /\ request = batch_request b /\
    owner = registered_owner (admitted_registration entry) /\ provider = batch_generation b /\
    token = registered_token (admitted_registration entry) /\
    Permutation reported (admitted_pins entry) /\
    active_batch (routing_state after) = Some (batch request provider rest) /\
    episode_at s owner = Some e /\ bound_registration e token provider = true /\
    Permutation reported (call_pins s owner provider e) /\
    (forall g, In g reported -> active_id s g = true) /\
    get (calls after) id = Some (call owner provider token (merged_view owner e) (call_pins s owner provider e)).
Proof.
  intros Batch. cbn [next]; unfold admit_routed_call; rewrite Batch; cbn [then_check].
  destruct (remaining_admissions b) as [|entry rest] eqn:Remaining; [discriminate|].
  destruct (Nat.eqb request (batch_request b) &&
    Nat.eqb owner (registered_owner (admitted_registration entry)) &&
    Nat.eqb provider (batch_generation b) &&
    Nat.eqb token (registered_token (admitted_registration entry)) &&
    equal_set reported (admitted_pins entry)) eqn:Guard; [|discriminate].
  destruct (admit_call s id owner provider token reported) as [admitted|] eqn:Admitted; [|discriminate].
  cbn [then_check]. intros Equal; inversion Equal; subst after.
  apply admitted_call_has_exact_live_pins in Admitted as (e & At & Registration & Pins & Active & Recorded).
  rewrite !andb_true_iff, !Nat.eqb_eq, equal_set_spec in Guard.
  destruct Guard as [[[[Request Owner] Provider] Token] (_ & _ & PlannedPins)].
  exists entry, rest, e; repeat split; assumption || reflexivity.
Qed.

Theorem successful_route_end_requires_exhaustion s after request :
  next s (RouteEnd request true) = Some after ->
  exists b, active_batch (routing_state s) = Some b /\
    batch_request b = request /\ remaining_admissions b = [].
Proof.
  cbn [next]. unfold finish_route.
  destruct (active_batch (routing_state s)) as [b|]; [|discriminate].
  intros Accepted. apply guarded_accept in Accepted as [Guard _].
  rewrite andb_true_iff, Nat.eqb_eq, negb_true_iff in Guard.
  destruct Guard as [Request Empty]. unfold nonempty in Empty.
  destruct (remaining_admissions b) eqn:Remaining; [|discriminate].
  exists b. repeat split; try assumption. symmetry; exact Request.
Qed.

Theorem failed_route_end_precedes_selection s after request :
  next s (RouteEnd request false) = Some after ->
  active_batch (routing_state s) = None /\ has (pending_routes (routing_state s)) request = true.
Proof.
  cbn [next]. unfold finish_route.
  destruct (active_batch (routing_state s)); [discriminate|].
  intros Accepted. apply guarded_accept in Accepted as [Guard _]. auto.
Qed.

Theorem routing_complete_has_no_open_work s after :
  next s RoutingComplete = Some after ->
  active_batch (routing_state s) = None /\ pending_routes (routing_state s) = [] /\ after = s.
Proof.
  cbn [next ordinary_next]. destruct (active_batch (routing_state s)) eqn:NoBatch; [discriminate|].
  unfold routing_complete. rewrite NoBatch.
  destruct (pending_routes (routing_state s)); intros Equal; inversion Equal; auto.
Qed.

Fixpoint run_checked s commands :=
  match commands with
  | [] => Some s
  | command :: rest => let? after := (next s command) in run_checked after rest
  end.

Inductive AdmissionPrefix (request provider : nat) : list Admission -> list Command -> Prop :=
| prefix_empty : AdmissionPrefix request provider [] []
| prefix_call entry remaining id reported events :
    Permutation reported (admitted_pins entry) ->
    AdmissionPrefix request provider remaining events ->
    AdmissionPrefix request provider (entry :: remaining)
      (CallEvent request id (registered_owner (admitted_registration entry)) provider
        (registered_token (admitted_registration entry)) reported :: events).

Theorem completed_batch_has_exact_call_prefix request provider queue s commands after :
  active_batch (routing_state s) = Some (batch request provider queue) ->
  run_checked s commands = Some after ->
  active_batch (routing_state after) = None ->
  exists events suffix, commands = events ++ RouteEnd request true :: suffix /\
    AdmissionPrefix request provider queue events.
Proof.
  revert s commands after.
  induction queue as [|entry waiting IH]; intros s [|command suffix] after Locked Run Complete.
  all: try solve [cbn [run_checked] in Run; inversion Run; subst after; congruence].
  all: cbn [run_checked] in Run;
    destruct (next s command) as [mid|] eqn:Accepted; [cbn [then_check] in Run|discriminate];
    destruct (locked_batch_rejects_unrelated_actions _ _ _ _ Locked Accepted)
      as [(r & id & owner & g & token & reported & ->)|(r & successful & ->)].
  - apply (routed_admission_consumes_exact_head _ _ _ _ _ _ _ _ _ Locked) in Accepted.
    destruct Accepted as (head & tail & e & Remaining & _).
    discriminate.
  - destruct successful.
    + apply successful_route_end_requires_exhaustion in Accepted as (current & Batch & Tag & _).
      rewrite Locked in Batch; inversion Batch; subst current.
      cbn [batch_request] in Tag; subst r. exists [], suffix; split; [reflexivity | constructor].
    + apply failed_route_end_precedes_selection in Accepted as [Unselected _]; congruence.
  - pose proof (routed_admission_consumes_exact_head _ _ _ _ _ _ _ _ _ Locked Accepted) as Checked.
    destruct Checked as (head & tail & e & Remaining & Request & Owner & Generation & Token & Pins & Next & _).
    cbn [remaining_admissions batch_request batch_generation] in *.
    inversion Remaining; subst head tail. subst r owner g token.
    destruct (IH _ _ _ Next Run Complete) as (events & rest & -> & Prefix).
    exists (CallEvent request id (registered_owner (admitted_registration entry)) provider
      (registered_token (admitted_registration entry)) reported :: events), rest.
    split; [reflexivity | now constructor].
  - destruct successful.
    + apply successful_route_end_requires_exhaustion in Accepted as (current & Batch & _ & Empty).
      rewrite Locked in Batch; inversion Batch; subst current. discriminate.
    + apply failed_route_end_precedes_selection in Accepted as [Unselected _]; congruence.
Qed.

Corollary finalized_selection_has_exact_call_prefix s selected after final request slot decision reported commands :
  next s (Select request slot decision reported) = Some selected ->
  run_checked selected commands = Some after ->
  next after RoutingComplete = Some final ->
  exists req chosen events suffix,
    get (pending_routes (routing_state s)) request = Some req /\
    choose_routed_registrations s req slot = (decision, chosen) /\
    reported = admission_tokens chosen /\
    commands = events ++ RouteEnd request true :: suffix /\
    AdmissionPrefix request (route_generation req) chosen events.
Proof.
  intros Selection Run Final.
  apply selected_admission_batch_is_exact in Selection as (req & chosen & Pending & Choice & Tokens & Locked).
  apply routing_complete_has_no_open_work in Final as (Complete & _).
  destruct (completed_batch_has_exact_call_prefix _ _ _ _ _ _ Locked Run Complete) as (events & suffix & Plan & Prefix).
  exists req, chosen, events, suffix; auto.
Qed.

Definition direct_dependent s g :=
  exists id e, In (id, e) (episodes s) /\ In g (map snd (view e)).
Definition direct_invocation_holder s g :=
  exists id invocation, In (id, invocation) (calls s) /\ In g (pins invocation).

Lemma dependent_spec s g : dependent_held s g = true <-> direct_dependent s g.
Proof.
  unfold direct_dependent, dependent_held; rewrite existsb_exists.
  split.
  - intros ([id e] & Row & Found). apply member_spec in Found. eauto.
  - intros (id & e & Row & HasGeneration). exists (id, e).
    split; [assumption|now apply member_spec].
Qed.

Lemma invocation_spec s g : invocation_held s g = true <-> direct_invocation_holder s g.
Proof.
  unfold direct_invocation_holder, invocation_held; rewrite existsb_exists.
  split.
  - intros ([id invocation] & Row & Found). apply member_spec in Found. eauto.
  - intros (id & invocation & Row & HasGeneration). exists (id, invocation).
    split; [assumption|now apply member_spec].
Qed.

Theorem clean_requires_quiescent_holders s after g :
  next s (Clean g) = Some after ->
  exists e, episode_at s g = Some e /\ phase e = Draining /\ startup_pending e = false /\
    ~ direct_dependent s g /\ ~ direct_invocation_holder s g /\ child_instances s g = [].
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. destruct (episode_at s g) as [e|] eqn:At; cbn [then_check]; [|discriminate].
  unfold cleanup, clean_ready. intros Accepted. apply guarded_accept in Accepted as [Guard _].
  rewrite !andb_true_iff, !negb_true_iff in Guard.
  destruct Guard as [[[[[DrainingPhase Pending] _] Dependents] Invocations] Children].
  exists e. repeat split; try assumption.
  - unfold draining in DrainingPhase. destruct (phase e); congruence.
  - intros Held; apply dependent_spec in Held; congruence.
  - intros Held; apply invocation_spec in Held; congruence.
  - unfold nonempty in Children; now destruct (child_instances s g).
Qed.

Theorem cleanup_claims_exact_journal_head s after g token :
  next s (Claim g token) = Some after ->
  exists before item rest, episode_at s g = Some before /\ phase before = Cleaning /\
    claimed before = None /\ journal before = (token, item) :: rest /\
    episode_at after g = Some (set_journal before rest (Some token)).
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. destruct (episode_at s g) as [e|] eqn:At; cbn [then_check]; [|discriminate].
  unfold claim_entry. destruct (journal e) as [|[head item] rest] eqn:Head; [discriminate|].
  intros Accepted. apply guarded_accept in Accepted as [Guard ->].
  rewrite !andb_true_iff, Nat.eqb_eq in Guard. destruct Guard as [[CleaningPhase Free] ->].
  exists e, item, rest. repeat split; try assumption.
  - unfold cleaning in CleaningPhase. destruct (phase e); congruence.
  - unfold no_claim in Free. now destruct (claimed e).
  - unfold episode_at, set_episode; cbn [with_episodes episodes]. apply get_put_same.
Qed.

Theorem undo_completes_exact_claim s after g token :
  next s (Undo g token) = Some after ->
  exists e, episode_at s g = Some e /\ phase e = Cleaning /\ claimed e = Some token /\
    episode_at after g = Some (set_journal e (journal e) None).
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. destruct (episode_at s g) as [e|] eqn:At; cbn [then_check]; [|discriminate].
  unfold complete_undo. destruct (claimed e) as [head|] eqn:Claimed; cbn [then_check]; [|discriminate].
  intros Accepted. apply guarded_accept in Accepted as [Guard ->].
  rewrite andb_true_iff, Nat.eqb_eq in Guard. destruct Guard as [CleaningPhase ->].
  exists e. repeat split; try assumption.
  - unfold cleaning in CleaningPhase. destruct (phase e); congruence.
  - unfold episode_at, set_episode; cbn [with_episodes episodes]. apply get_put_same.
Qed.

Definition owns_exact_binding e actor item : Prop :=
  match kind item, binding item with
  | Registry, Some (name, provider) | Data, Some (name, provider) =>
      (provider = actor /\ In name (staged e)) \/ get (view e) name = Some provider
  | Synchronous, None | Startup, None => True
  | _, _ => False
  end.

Lemma exact_binding_spec e actor item :
  valid_owned e actor item = true <-> owns_exact_binding e actor item.
Proof.
  destruct item as [which [[name provider]|] slot rank]; destruct which;
    cbn [valid_owned owns_exact_binding kind binding]; try solve [intuition discriminate].
  all: unfold bound_write; rewrite orb_true_iff, andb_true_iff, Nat.eqb_eq, member_spec.
  all: destruct (get (view e) name); try rewrite Nat.eqb_eq; intuition congruence.
Qed.

Theorem own_records_exact_binding_and_fresh_token s after g token item :
  next s (Own g token item) = Some after ->
  exists before, episode_at s g = Some before /\ ~ In token (used_tokens s) /\
    owns_exact_binding before g item /\
    episode_at after g = Some (push_owned before token item).
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. destruct (episode_at s g) as [e|] eqn:At; cbn [then_check]; [|discriminate].
  unfold own_entry. intros Accepted.
  apply guarded_accept in Accepted as [Guard ->].
  rewrite !andb_true_iff, negb_true_iff, member_false_spec, exact_binding_spec in Guard.
  destruct Guard as [[[[_ _] Fresh] Bound] _].
  exists e. repeat split; try assumption.
  unfold episode_at; cbn [add_token episodes]. apply get_put_same.
Qed.

Lemma get_drop_same {A} (rows : Map A) g : get (drop rows g) g = None.
Proof.
  unfold get, drop. induction rows as [|[n value] tail IH]; cbn [filter fst]; [reflexivity|].
  destruct (Nat.eqb g n) eqn:Key; cbn [negb find fst]; [exact IH|].
  now rewrite Key.
Qed.

Theorem finish_removes_only_unheld_empty_generation s after g :
  next s (Finish g) = Some after ->
  exists e, episode_at s g = Some e /\ phase e = Cleaning /\
    journal e = [] /\ claimed e = None /\ startup_pending e = false /\
    ~ direct_dependent s g /\ ~ direct_invocation_holder s g /\
    child_instances s g = [] /\ episode_at after g = None.
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. destruct (episode_at s g) as [e|] eqn:At; cbn [then_check]; [|discriminate].
  unfold finish. destruct (instance_of s e) as [x|]; cbn [then_check]; [|discriminate].
  intros Accepted. apply guarded_accept in Accepted as [Guard ->].
  unfold both_empty, journal_empty in Guard.
  rewrite !andb_true_iff, !negb_true_iff in Guard.
  destruct Guard as [[[[Clean [[Items Claim] Pending]] Dependent] Invocation] Children].
  exists e. repeat split; try assumption.
  - unfold cleaning in Clean. destruct (phase e); congruence.
  - unfold nonempty in Items. now destruct (journal e).
  - unfold no_claim in Claim. now destruct (claimed e).
  - intros Held. apply dependent_spec in Held. congruence.
  - intros Held. apply invocation_spec in Held. congruence.
  - unfold nonempty in Children. now destruct (child_instances s g).
  - unfold episode_at, set_instance. cbn [with_instances with_episodes episodes]. apply get_drop_same.
Qed.

Theorem effect_pushes_fresh_frame s after g :
  next s (Effect g) = Some after ->
  exists before current, episode_at s g = Some before /\ episode_at after g = Some current /\
    0 < remaining before /\ effect_failed before = false /\
    remaining current = pred (remaining before) /\
    effect_frames current = Fresh :: effect_frames before.
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. destruct (episode_at s g) as [before|] eqn:At; cbn [then_check]; [|discriminate].
  unfold charge_effect. intros Accepted.
  apply guarded_accept in Accepted as [Guard ->].
  rewrite !andb_true_iff, Nat.ltb_lt, negb_true_iff in Guard.
  destruct Guard as [[_ Budget] Healthy].
  exists before, (debit before). repeat split; try assumption.
  unfold episode_at, set_episode. cbn [with_episodes episodes]. apply get_put_same.
Qed.

Theorem effect_end_restores_parent_frame s after g successful :
  next s (EffectEnd g successful) = Some after ->
  exists before current frame rest,
    episode_at s g = Some before /\ episode_at after g = Some current /\
    effect_frames before = frame :: rest /\ effect_frames current = rest /\
    (successful = true -> frame = Spent) /\
    (successful = false -> effect_failed current = true).
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. destruct (episode_at s g) as [before|] eqn:At; cbn [then_check]; [|discriminate].
  unfold end_effect. destruct (effect_frames before) as [|frame rest] eqn:Stack; [discriminate|].
  intros Accepted. apply guarded_accept in Accepted as [Guard ->].
  rewrite andb_true_iff in Guard. destruct Guard as [_ Finished].
  exists before, (finish_frame before rest successful), frame, rest.
  repeat split; try assumption.
  - unfold episode_at, set_episode. cbn [with_episodes episodes]. apply get_put_same.
  - intros ->. cbn [negb orb] in Finished.
    unfold spent in Finished. destruct frame; congruence.
  - intros ->. cbn [finish_frame effect_failed negb]. apply orb_true_r.
Qed.

Corollary owned_commit_changes_only_innermost_frame s after g token item :
  next s (Own g token item) = Some after ->
  exists before current, episode_at s g = Some before /\ episode_at after g = Some current /\
    effect_frames current = Spent :: tl (effect_frames before).
Proof.
  intros Accepted. apply own_records_exact_binding_and_fresh_token in Accepted as (before & At & _ & _ & After).
  exists before, (push_owned before token item). auto.
Qed.

Theorem publication_requires_successful_unwind s after g :
  next s (Publish g) = Some after ->
  exists before, episode_at s g = Some before /\ effect_frames before = [] /\ effect_failed before = false.
Proof.
  cbn [next]. destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. destruct (episode_at s g) as [before|] eqn:At; cbn [then_check]; [|discriminate].
  unfold publish_generation, valid_finish_stage. intros Accepted.
  apply guarded_accept in Accepted as [Guard _].
  rewrite !andb_true_iff, !negb_true_iff in Guard.
  destruct Guard as [[_ [_ [Empty Healthy]]] _].
  exists before. split; [reflexivity|]. split; [|assumption].
  unfold frames_empty in Empty. now destruct (effect_frames before).
Qed.

Theorem startup_fault_requires_pending_current_worker s after g e :
  episode_at s g = Some e -> phase e = Starting ->
  next s (Fault g) = Some after ->
  startup_pending e = true /\ current s e = true.
Proof.
  intros Before Phase. cbn [next].
  destruct (active_batch (routing_state s)); [discriminate|].
  cbn [ordinary_next]. rewrite Before. cbn [then_check].
  unfold note_fault. destruct (instance_of s e); [|discriminate].
  cbn [then_check]. intros Accepted. apply guarded_accept in Accepted as [Guard _].
  unfold activating, starting in Guard. rewrite Phase in Guard. cbn [orb andb] in Guard.
  rewrite !andb_true_iff in Guard. tauto.
Qed.

End DirectReplay.

Print Assumptions DirectReplay.inherited_globals_fresh_export.
Print Assumptions DirectReplay.begin_refuses_stale_inherited_export.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "direct_reference.ml" DirectReplay.initial DirectReplay.replay_one.
