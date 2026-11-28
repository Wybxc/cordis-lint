(** A constructive Scoped shadow for the structural lifecycle fragment.
    Fixed body rows describe the observed Provide/Spawn order. Each Begin
    checks the required capture with Scoped and the full capture with
    Optional at its selected physical keys. Teardown independently
    checks departures, withdraws recorded provisions and defers spawn undo
    until the child is absent. Failed activations retain the entire
    physical capture for ViewFail, including optional dependencies. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
From Cordis Require Import Service Calculus Preservation Ext.Optional.
From CordisKeys Require Import Scoped ScopedSafety.
From CordisErr Require Import ViewFail.
Require ScopedFailureLabels ScopedOptionalLabels ScopedOptionalFailureLabels.
Require Import Extract ScopedSelection DirectLifecycle.
Import ListNotations.

Module DirectScopedBegin.
Module D := DirectReplay.
Module F := ScopedFailureLabels.ScopedFailure.
Module O := ScopedOptionalLabels.ScopedOptional.
Module OF := ScopedOptionalFailureLabels.OptionalFailure.

Local Notation "'let?' x ':=' value 'in' body" :=
  (D.then_check value (fun x => body))
  (at level 10, x name, value at level 100, body at level 200).

Inductive BodyEffect := Stage (name : nat) | Child (component : nat).
Record Row := row { declaration : D.Declaration; body : list BodyEffect; fails : bool }.
Inductive Alias := ChildBase (component : nat) | RootAlias (component root : nat).
Definition source alias := match alias with ChildBase c | RootAlias c _ => c end.
Definition root_slot alias := match alias with ChildBase _ => 0 | RootAlias _ root => root end.

Local Abbreviation Sigma := contrib_service.
Local Abbreviation Key := (Scoped.Key (N := nat)).
Local Abbreviation Instance := (Scoped.XC (N := nat) (C := Alias)).
Local Abbreviation Shadow := (@Calculus.State Key Sigma Instance).
Local Abbreviation Fiber := (@Calculus.Fiber Key Sigma Instance).
Local Abbreviation Manifest := (D.Map Row).

Fixpoint compile (effects : list BodyEffect) (fails : bool) : @Calculus.Prog nat Sigma Alias :=
  match effects with
  | [] => if fails then PFail else PDone
  | Stage name :: rest => PProvide (Σ := Sigma) name (initial_entries []) (compile rest fails)
  | Child component :: rest => PSpawn (ChildBase component) (compile rest fails)
  end.

Definition default_row := row (D.declaration 0 [] [] []) [] false.
Definition row_at rows component :=
  match D.get rows component with Some found => found | None => default_row end.
Definition required_deps d := filter (fun dep => negb (D.optional dep)) (D.requirements d).
Definition optional_deps d := filter D.optional (D.requirements d).
Definition needs_optional d := D.nonempty (optional_deps d).
Definition to_dep d := if D.local d then Scoped.Local (D.service d) else Scoped.Global (D.service d).
Definition private_keys (d : D.Declaration) :=
  flat_map (fun '(name, priority) => match priority with Some _ => [] | None => [name] end) (D.provisions d).
Definition public_keys (d : D.Declaration) :=
  flat_map (fun '(name, priority) => match priority with Some _ => [name] | None => [] end) (D.provisions d).
Definition rank d name :=
  match D.get (D.provisions d) name with Some (Some value) => value | _ => 0 end.
Definition table rows alias : @Scoped.XComponent nat Sigma Alias :=
  let r := row_at rows (source alias) in
  let d := declaration r in
  @Scoped.mkX nat Sigma Alias (map to_dep (required_deps d)) (private_keys d) (public_keys d)
    (rank d) (compile (body r) (fails r)) [] (root_slot alias).

Record Link := link {
  fiber_id : nat;
  scope_path : Scoped.Scope
}.
Record State := state {
  manifest : Manifest;
  direct : D.State;
  shadow : Shadow;
  instances : D.Map Link;
  bindings : D.Map (D.Map nat);
  failed_views : D.Map (@Calculus.View Key);
  full_views : D.Map (@Calculus.View Key)
}.

Definition initial rows :=
  state rows D.initial (@Calculus.init Key Sigma Instance) [] [] [] [].
Definition scoped_step s :=
  Scoped.kstep Nat.eq_dec Sigma (table (manifest s)) (shadow s).
Definition with_failed_views s d k failures :=
  state (manifest s) d k (instances s) (bindings s) failures (full_views s).
Definition with_full_view s d k n view :=
  state (manifest s) d k (instances s) (bindings s) (failed_views s) (D.put (full_views s) n view).
Definition finished_views s d k n failures :=
  state (manifest s) d k (instances s) (bindings s) failures (D.drop (full_views s) n).
Definition with_shadow s d k := with_failed_views s d k (failed_views s).
Definition saved_view s n := D.get (failed_views s) n.
Definition without_failure s d k n := with_failed_views s d k (D.drop (failed_views s) n).
Definition with_direct s d := with_shadow s d (shadow s).

Definition instance_link s i := D.get (instances s) i.
Definition generation_link s g :=
  let? e := (D.episode_at (direct s) g) in instance_link s (D.owner_instance e).
Definition binding_pid s g name :=
  let? pids := (D.get (bindings s) g) in D.get pids name.
Definition bind_pid s d k g name pid :=
  let old := match D.get (bindings s) g with Some pids => pids | None => [] end in
  state (manifest s) d k (instances s) (D.put (bindings s) g (D.put old name pid)) (failed_views s) (full_views s).
Definition bind_instance s d k i entry :=
  state (manifest s) d k (D.put (instances s) i entry) (bindings s) (failed_views s) (full_views s).

Definition observe s i :=
  let? entry := (instance_link s i) in
  let? f := (Calculus.fibers Sigma (shadow s) (fiber_id entry)) in
  Some ((fiber_id entry, Scoped.scope (Calculus.comp Sigma f)), Calculus.view_of Sigma (Calculus.life Sigma f)).

Definition observe_optional_view s i : option (@Calculus.View Key) :=
  let? entry := (instance_link s i) in D.get (full_views s) (fiber_id entry).

Definition failed_capture s n required :=
  match D.get (full_views s) n with Some full => full | None => required end.

Definition observe_failure s i : option (@Calculus.View Key) :=
  let? entry := (instance_link s i) in
  let? f := (Calculus.fibers Sigma (shadow s) (fiber_id entry)) in
  match Calculus.life Sigma f with
  | Calculus.Unloading _ _ captured (Some EUser) => Some (failed_capture s (fiber_id entry) captured)
  | Calculus.Inactive _ (Some EUser) => saved_view s (fiber_id entry)
  | _ => None
  end.

Definition dep_eq (a b : D.Dependency) : {a = b} + {a <> b}.
Proof. decide equality; [apply bool_dec | apply bool_dec | apply Nat.eq_dec]. Defined.

Definition priority_eq (a b : option nat) : {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition provision_eq (a b : nat * option nat) : {a = b} + {a <> b}.
Proof. decide equality; [apply priority_eq | apply Nat.eq_dec]. Defined.

Definition declaration_eq (a b : D.Declaration) : {a = b} + {a <> b}.
Proof. decide equality; try apply list_eq_dec; first [apply provision_eq | apply dep_eq | apply Nat.eq_dec]. Defined.

Definition declarations_match s c reported :=
  match D.get (manifest s) c with
  | Some r => if declaration_eq (declaration r) reported then
      if list_eq_dec dep_eq (D.requirements reported) (required_deps reported ++ optional_deps reported)
      then true else false
    else false
  | None => false
  end.

Fixpoint collect {A E} (f : A -> option E) (values : list A) : option (list E) :=
  match values with
  | [] => Some []
  | head :: tail =>
      let? h := (f head) in let? rest := (collect f tail) in Some (h :: rest)
  end.

Definition physical_entry s '(name, g) :=
  let? provider := (generation_link s g) in
  let? pid := (binding_pid s g name) in
  Some ((scope_path provider, name), pid).
Definition physical_view s captured := collect (physical_entry s) captured.

Definition as_scope s g :=
  match generation_link s g with Some entry => scope_path entry | None => [] end.
Definition relabel_candidate (project : nat -> Scoped.Scope) (entry : nat * nat) :=
  (project (fst entry), snd entry).
Definition relabeled s name := map (relabel_candidate (as_scope s)) (D.candidates (direct s) name).
Definition candidate_eq (a b : Scoped.Scope * nat) : {a = b} + {a <> b}.
Proof. decide equality; [apply Nat.eq_dec | apply Scoped.scope_eq_dec]. Defined.

Fixpoint take_candidate entry rows :=
  match rows with
  | [] => None
  | first :: rest =>
      if candidate_eq entry first then Some rest
      else option_map (cons first) (take_candidate entry rest)
  end.

Fixpoint same_candidates direct_rows reference_rows :=
  match direct_rows with
  | [] => negb (D.nonempty reference_rows)
  | entry :: rest =>
      match take_candidate entry reference_rows with
      | Some unmatched => same_candidates rest unmatched
      | None => false
      end
  end.

Definition agrees_on_export s name :=
  same_candidates (relabeled s name)
    (Scoped.candidates Nat.eq_dec Sigma (table (manifest s)) (shadow s) name).

Definition physical_view_eq left right :=
  if Calculus.view_eq_dec (Scoped.key_eq_dec Nat.eq_dec) left right then true else false.

Definition optional_export_agrees s x dep :=
  if D.local dep then true else
  match D.parent_generation x with
  | Some _ => true
  | None => agrees_on_export s (D.service dep)
  end.

Definition optional_key s x (f : Fiber) dep : option Key :=
  let name := D.service dep in
  if D.local dep then
    Some (Scoped.dkey Nat.eq_dec (Calculus.comp Sigma f) (Scoped.Local name))
  else
    match D.parent_generation x with
    | Some g =>
        let? parent := (generation_link s g) in
        let? view := (D.get (full_views s) (fiber_id parent)) in
        Some (match find (fun entry => Nat.eqb name (snd (fst entry))) view with
              | Some entry => fst entry
              | None => ([], name)
              end)
    | None =>
        let owner := Scoped.select Nat.eq_dec Sigma (table (manifest s)) (shadow s) name in
        Some ((match owner with Some scope => scope | None => [] end), name)
    end.

Definition optional_claim s x f dep : option (Key * option nat) :=
  let name := D.service dep in
  if optional_export_agrees s x dep then
    let? key := (optional_key s x f dep) in
    match D.find_requirement (direct s) (D.parent_generation x) dep with
    | Some g =>
        let? entry := (physical_entry s (name, g)) in
        if Scoped.key_eq_dec Nat.eq_dec key (fst entry) then Some (key, Some (snd entry)) else None
    | None => Some (key, None)
    end
  else None.

Definition optional_claims s x f d := collect (optional_claim s x f) (optional_deps d).

Definition required_capture d (captured : list (nat * nat)) := firstn (length (required_deps d)) captured.

Definition selected_in_direct s name :=
  let? g := (D.select_export (direct s) name) in Some (name, as_scope s g).
Definition choose_direct s alias := collect (selected_in_direct s)
  (Scoped.globals Sigma (table (manifest s)) alias).
Definition same_env a b :=
  if list_eq_dec (Scoped.ns_eq_dec Nat.eq_dec) a b then true else false.
Definition same_keys a b :=
  if list_eq_dec (Scoped.key_eq_dec Nat.eq_dec) a b then true else false.

Definition selected_component (x : Instance) selection :=
  Scoped.mkXC (Scoped.base x) (Scoped.scope x) (Scoped.env x) selection (Scoped.tick x).
Definition begin_component (f : Fiber) selection :=
  match Calculus.parent Sigma f with
  | None => selected_component (Calculus.comp Sigma f) selection
  | Some _ => Calculus.comp Sigma f
  end.
Definition has_captured_selection (f : Fiber) selection :=
  match Calculus.parent Sigma f with
  | None => true
  | Some _ => same_env (Scoped.sel (Calculus.comp Sigma f)) selection
  end.

Definition can_load (f : Fiber) :=
  match Calculus.life Sigma f with Calculus.Inactive _ None => negb (Calculus.disposed Sigma f) | _ => false end.
Definition exact_binding s '(key, pid) :=
  match Calculus.visible Sigma (shadow s) key with Some got => Nat.eqb pid got | None => false end.

Definition check_begin s captured (f : Fiber) :=
  let alias := Scoped.base (Calculus.comp Sigma f) in
  let? selection := (choose_direct s alias) in
  let? view := (physical_view s captured) in
  let x := begin_component f selection in
  D.guarded (can_load f &&
    forallb (agrees_on_export s) (Scoped.globals Sigma (table (manifest s)) alias) &&
    has_captured_selection f selection &&
    same_keys (map fst view) (Calculus.deps Sigma (Scoped.prog' Nat.eq_dec Sigma (table (manifest s)) x)) &&
    forallb (exact_binding s) view) view.

Definition root_step s d instance component slot :=
  let next := Calculus.next Sigma (shadow s) in
  let? k := (scoped_step s (OInsert (RootAlias component slot))) in
  Some (bind_instance s d k instance (link next [Scoped.Rt slot])).

Definition scoped_segment segment :=
  match segment with D.RootSlot n => Scoped.Rt n | D.SpawnSlot n => Scoped.Sp n end.

Definition own_scope_matches s i entry (f : Fiber) :=
  match D.get (D.instances (direct s)) i with
  | Some x =>
      match D.scoped_location (direct s) x with
      | Some location =>
          Scoped.scope_eqb (map scoped_segment location) (scope_path entry) &&
          Scoped.scope_eqb (scope_path entry) (Scoped.scope (Calculus.comp Sigma f))
      | None => false
      end
  | None => false
  end.

Definition finish_begin s d i n captured required (definition : D.Declaration) (f : Fiber) :=
  let? k := (scoped_step s (LBegin n)) in
  let? full := (physical_view s captured) in
  let? observed := (
    if needs_optional definition then
      let? x := (D.get (D.instances (direct s)) i) in
      let? claims := (optional_claims s x f definition) in
      O.observe_optional_begin Sigma Nat.eq_dec (shadow s) n required claims
    else Some required) in
  D.guarded (physical_view_eq observed full) (with_full_view s d k n full).

Definition begin_step s d instance captured :=
  let? entry := (instance_link s instance) in
  let n := fiber_id entry in
  let? f := (Calculus.fibers Sigma (shadow s) n) in
  let? x := (D.get (D.instances (direct s)) instance) in
  let? definition := (D.definition_of (direct s) x) in
  if own_scope_matches s instance entry f then
    let? required := (check_begin s (required_capture definition captured) f) in
    finish_begin s d instance n captured required definition f
  else None.

Definition refresh_full_failure s x f n definition captured :=
  let? required := (physical_view s (required_capture definition captured)) in
  let? full := (physical_view s captured) in
  let? optionals := (optional_claims s x f definition) in
  if physical_view_eq (required ++ O.resolved_optionals optionals) full then
    OF.scoped_full_failure_clear Sigma Nat.eq_dec (table (manifest s))
      (shadow s) (saved_view s) n required optionals
  else None.

Definition clear_failed_view s x f n definition captured :=
  if needs_optional definition then refresh_full_failure s x f n definition captured
  else F.refresh_failure_clear Nat.eq_dec Sigma (table (manifest s)) (shadow s) (saved_view s) n f.

Definition prepare_begin s i captured :=
  let? entry := (instance_link s i) in
  let n := fiber_id entry in
  let? f := (Calculus.fibers Sigma (shadow s) n) in
  match Calculus.life Sigma f with
  | Calculus.Inactive _ (Some EUser) =>
      let? x := (D.get (D.instances (direct s)) i) in
      let? definition := (D.definition_of (direct s) x) in
      let? k := (clear_failed_view s x f n definition captured) in
      Some (without_failure s (direct s) k n)
  | _ => Some s
  end.

Definition begin_with_failure_step s d i captured :=
  let? ready := (prepare_begin s i captured) in begin_step ready d i captured.

Definition stage_step s d generation name :=
  let? entry := (generation_link s generation) in
  let n := fiber_id entry in
  let key := (scope_path entry, name) in
  let? f := (Calculus.fibers Sigma (shadow s) n) in
  match Calculus.life Sigma f with
  | Calculus.Loading _ (Calculus.PProvide expected _ _) _ _ =>
      if Scoped.key_eq_dec Nat.eq_dec key expected then
        let? k := (scoped_step s (LStep n)) in
        let? binding := (Calculus.binds Sigma k key) in
        D.guarded (Nat.eqb (Calculus.owner Sigma binding) n &&
          Nat.eqb (Calculus.pid Sigma binding) (Calculus.next Sigma (shadow s)))
          (bind_pid s d k generation name (Calculus.pid Sigma binding))
      else None
  | _ => None
  end.

Definition spawn_step s d generation instance component slot :=
  let? parent := (generation_link s generation) in
  let n := fiber_id parent in
  let next := Calculus.next Sigma (shadow s) in
  let? f := (Calculus.fibers Sigma (shadow s) n) in
  match Calculus.life Sigma f with
  | Calculus.Loading _ (Calculus.PSpawn x _) _ _ =>
      match Scoped.base x with
      | ChildBase expected =>
          let own := Scoped.Sp slot :: scope_path parent in
          if Nat.eqb expected component && Scoped.scope_eqb own (Scoped.scope x) then
            let? k := (scoped_step s (LStep n)) in
            if match Calculus.fibers Sigma k next with Some _ => true | None => false end then
              Some (bind_instance s d k instance (link next own))
            else None
          else None
      | RootAlias _ _ => None
      end
  | _ => None
  end.

Definition publish_step s d generation :=
  let? entry := (generation_link s generation) in
  let n := fiber_id entry in
  let? f := (Calculus.fibers Sigma (shadow s) n) in
  match Calculus.life Sigma f with
  | Calculus.Loading _ Calculus.PDone _ _ => let? k := (scoped_step s (LStep n)) in Some (with_shadow s d k)
  | _ => None
  end.

Definition scoped_at s k :=
  Scoped.kstep Nat.eq_dec Sigma (table (manifest s)) k.

Definition observed_binding s instance name :=
  let? entry := (instance_link s instance) in
  let key := (scope_path entry, name) in
  let? b := (Calculus.binds Sigma (shadow s) key) in
  Some ((Calculus.owner Sigma b, Calculus.pid Sigma b),
    match Calculus.visible Sigma (shadow s) key with Some _ => true | None => false end).

Definition queue_failed_restart s d i :=
  let? direct_instance := (D.get (D.instances (direct s)) i) in
  let? generation := (D.current_generation direct_instance) in
  let? e := (D.episode_at (direct s) generation) in
  D.guarded (D.draining e || D.cleaning e) (with_direct s d).

Definition request_step s d instance which :=
  match which with
  | D.Restart =>
      let? entry := (instance_link s instance) in
      let n := fiber_id entry in
      let? f := (Calculus.fibers Sigma (shadow s) n) in
      match Calculus.life Sigma f with
      | Calculus.Inactive _ (Some EUser) =>
          let? k := (scoped_step s (OReset n)) in Some (without_failure s d k n)
      | Calculus.Unloading _ _ _ (Some EUser) => queue_failed_restart s d instance
      | _ => Some (with_direct s d)
      end
  | D.Dispose =>
      let? entry := (instance_link s instance) in
      let? k := (scoped_step s (ODispose (fiber_id entry))) in
      Some (with_shadow s d k)
  end.

Definition close_label (e : D.Episode) (f : Fiber) n : option (@Calculus.Label Alias) :=
  if D.retire e && negb (Calculus.disposed Sigma f) then Some (ORestart n)
  else match Calculus.life Sigma f with
       | Calculus.Loading _ _ _ _ => Some (LDivert n)
       | Calculus.Active _ _ _ => Some (LLeave n)
       | _ => None
       end.

Definition optional_fault_current s e n f definition required :=
  if needs_optional definition then
    match D.instance_of (direct s) e, D.get (full_views s) n with
    | Some x, Some full =>
        match optional_claims s x f definition with
        | Some claims => OF.observe_optional_pfail Sigma Nat.eq_dec (shadow s) n required claims full
        | None => false
        end
    | _, _ => false
    end
  else true.

Definition fault_step s d g :=
  let? e := (D.episode_at (direct s) g) in
  let? definition := (D.episode_definition (direct s) e) in
  let? entry := (instance_link s (D.owner_instance e)) in
  let n := fiber_id entry in
  let? f := (Calculus.fibers Sigma (shadow s) n) in
  match Calculus.life Sigma f with
  | Calculus.Loading _ Calculus.PFail _ captured =>
      if Calculus.target_is (Scoped.key_eq_dec Nat.eq_dec) Sigma
        (Scoped.prog' Nat.eq_dec Sigma (table (manifest s))) (shadow s) n captured &&
        optional_fault_current s e n f definition captured then
        let? k := (scoped_step s (LStep n)) in Some (with_shadow s d k)
      else None
  | _ => None
  end.

Definition failed_close_current s e n captured :=
  match D.instance_of (direct s) e with
  | Some x =>
      match D.failed_view x with
      | Some saved =>
          D.eq_view saved (D.view e) &&
          match physical_view s saved with
          | Some view =>
              physical_view_eq view (failed_capture s n captured)
          | None => false
          end
      | None => false
      end
  | None => false
  end.

Definition optional_terminal_departure (k : Shadow) n (f : Fiber) required optionals old :=
  match Calculus.life Sigma f with
  | Calculus.Loading _ Calculus.PFail _ _ =>
      OF.observe_optional_obsolete_pfail Sigma Nat.eq_dec k n required optionals old
  | _ => true
  end.

Definition optional_close_current s (k : Shadow) e n (f : Fiber) :=
  match D.instance_of (direct s) e, D.episode_definition (direct s) e with
  | Some x, Some definition =>
      if needs_optional definition then
        match optional_claims s x f definition, D.get (full_views s) n with
        | Some optionals, Some old =>
            let required := Calculus.view_of Sigma (Calculus.life Sigma f) in
            O.optional_allows_close Sigma Nat.eq_dec k n required optionals old
              (map fst (skipn (length (required_deps definition)) old)) &&
            optional_terminal_departure k n f required optionals old
        | _, _ => false
        end
      else false
  | _, _ => false
  end.

Definition close_episode_step s (k : Shadow) e n (f : Fiber) :=
  match Calculus.life Sigma f with
  | Calculus.Unloading _ _ captured (Some EUser) =>
      D.guarded (failed_close_current s e n captured) k
  | _ =>
      let? label := (close_label e f n) in
      match scoped_at s k label with
      | Some closed => Some closed
      | None => if optional_close_current s k e n f then scoped_at s k (ORestart n) else None
      end
  end.

(** ODispose is available on any fiber in Scoped.krun. Only the child
    instances made unwanted by the checked close batch receive synthetic
    disposals; an explicit root request uses request_step. *)
Definition newly_unwanted s d :=
  filter (fun '(i, before) => D.is_wanted before &&
    match D.get (D.instances d) i with
    | Some after => negb (D.is_wanted after)
    | None => false
    end) (D.instances (direct s)).

Definition synthetic_disposals s d : option (list (@Calculus.Label Alias)) :=
  collect (fun '(i, _) =>
    let? entry := (instance_link s i) in Some (ODispose (fiber_id entry))) (newly_unwanted s d).

Fixpoint close_episodes s (k : Shadow) generations :=
  match generations with
  | [] => Some k
  | g :: rest =>
      let? e := (D.episode_at (direct s) g) in
      let? entry := (instance_link s (D.owner_instance e)) in
      let? f := (Calculus.fibers Sigma k (fiber_id entry)) in
      let? k' := (close_episode_step s k e (fiber_id entry) f) in
      close_episodes s k' rest
  end.

Definition close_step s d g :=
  let? disposals := (synthetic_disposals s d) in
  let? marked := (Scoped.krun Nat.eq_dec Sigma (table (manifest s)) (shadow s) disposals) in
  let? k := (close_episodes s marked (D.closing_tree (direct s) (S (length (D.instances (direct s)))) g)) in
  Some (with_shadow s d k).

Definition undo_provision s g entry (k : Shadow) name :=
  let n := fiber_id entry in
  let key := (scope_path entry, name) in
  let? recorded_pid := (binding_pid s g name) in
  let? b := (Calculus.binds Sigma k key) in
  let? f := (Calculus.fibers Sigma k n) in
  match Calculus.life Sigma f with
  | Calculus.Unloading _ (Calculus.UProv _ head pid :: _) _ _ =>
      if Scoped.key_eq_dec Nat.eq_dec head key then
        if Nat.eqb recorded_pid pid && Nat.eqb (Calculus.pid Sigma b) pid &&
           Nat.eqb (Calculus.owner Sigma b) n then
          let? next := (scoped_at s k (LUndo n)) in
          match Calculus.binds Sigma next key with Some _ => None | None => Some next end
        else None
      else None
  | _ => None
  end.

Definition undo_child s entry (k : Shadow) child :=
  match Calculus.fibers Sigma k child with
  | None => scoped_at s k (LUndo (fiber_id entry))
  | Some _ => None
  end.

Definition undo_head s g entry (k : Shadow) provisions :=
  let? f := (Calculus.fibers Sigma k (fiber_id entry)) in
  match Calculus.acc_of Sigma (Calculus.life Sigma f) with
  | Calculus.UProv _ _ _ :: _ =>
      match provisions with
      | [] => None
      | name :: rest =>
          let? k' := (undo_provision s g entry k name) in Some (k', rest)
      end
  | Calculus.USpawn _ child :: _ =>
      let? k' := (undo_child s entry k child) in Some (k', provisions)
  | _ => None
  end.

Fixpoint undo_episode s g entry (k : Shadow) provisions fuel :=
  match fuel with
  | 0 => match provisions with [] => Some k | _ => None end
  | S rest =>
      let? head := (undo_head s g entry k provisions) in
      undo_episode s g entry (fst head) (snd head) rest
  end.

Definition finish_unloaded s d (withdrawn : Shadow) n :=
  let? annotated := (ViewFail.vstep (Scoped.key_eq_dec Nat.eq_dec) Sigma
    (Scoped.prog' Nat.eq_dec Sigma (table (manifest s)))
    (ViewFail.mkV Sigma withdrawn (saved_view s)) (ViewFail.VCore (LUnloaded n))) in
  let k := ViewFail.vcore Sigma annotated in
  let? f := (Calculus.fibers Sigma k n) in
  match Calculus.life Sigma f with
  | Calculus.Inactive _ (Some EUser) =>
      let? required := (ViewFail.fview Sigma annotated n) in
      let? captured := (OF.observe_optional_failed_unloaded Sigma Nat.eq_dec withdrawn
        (saved_view s) n (failed_capture s n required)) in
      Some (finished_views s d k n (D.put (failed_views s) n captured))
  | Calculus.Inactive _ None => Some (finished_views s d k n (D.drop (failed_views s) n))
  | _ => None
  end.

(** An explicit restart can clear the direct failure mark while the journals
    are still draining. The reference can reset that error only after
    LUnloaded. Preserve the normal saved physical view until that step. *)
Definition finish_queued_restart s i n :=
  let? direct_instance := (D.get (D.instances (direct s)) i) in
  match saved_view s n with
  | Some _ =>
      if D.no_fault direct_instance then
        let? k := (scoped_step s (OReset n)) in
        Some (without_failure s (direct s) k n)
      else Some s
  | None => Some s
  end.

Definition finish_step s d g :=
  let? e := (D.episode_at (direct s) g) in
  let? entry := (instance_link s (D.owner_instance e)) in
  let? f := (Calculus.fibers Sigma (shadow s) (fiber_id entry)) in
  let fuel := length (Calculus.acc_of Sigma (Calculus.life Sigma f)) in
  let? withdrawn := (undo_episode s g entry (shadow s) (D.staged e) fuel) in
  let? detached := (finish_unloaded s d withdrawn (fiber_id entry)) in
  finish_queued_restart detached (D.owner_instance e) (fiber_id entry).

Definition remove_step s d instance :=
  let? entry := (instance_link s instance) in
  let? k := (scoped_step s (LRemove (fiber_id entry))) in
  Some (state (manifest s) d k (D.drop (instances s) instance) (bindings s)
    (D.drop (failed_views s) (fiber_id entry)) (D.drop (full_views s) (fiber_id entry))).

Definition next s command :=
  let? d := (D.next (direct s) command) in
  match command with
  | D.Declare c reported => D.guarded (declarations_match s c reported) (with_direct s d)
  | D.Root instance component slot => root_step s d instance component slot
  | D.Begin instance _ captured => begin_with_failure_step s d instance captured
  | D.Provide g name _ | D.StartupProvide g _ name => stage_step s d g name
  | D.Spawn g instance component slot => spawn_step s d g instance component slot
  | D.Publish g => publish_step s d g
  | D.Request i which => request_step s d i which
  | D.Close g _ => close_step s d g
  | D.Finish g => finish_step s d g
  | D.Remove i => remove_step s d i
  | D.Effect _ | D.EffectEnd _ _ | D.Own _ _ _ | D.OwnOrdered _ _ _ _ | D.StartingEvent _ | D.StartupDone _ |
    D.StartupJob _ _ _ | D.StartupJobStart _ _ | D.StartupLease _ _ _ _ | D.StartupJobEnd _ _ _ |
    D.Route _ _ _ _ _ _ | D.Select _ _ _ _ | D.CallEvent _ _ _ _ _ _ | D.ProviderCall _ _ _ _ _ _ |
    D.LocalScope _ _ _ | D.RouteEnd _ _ |
    D.Ack _ | D.Clean _ | D.Claim _ _ | D.Undo _ _ | D.RoutingComplete => Some (with_direct s d)
  | D.Fault g => fault_step s d g
  end.

Definition replay_one s command :=
  match next s command with Some after => (true, after) | None => (false, s) end.

Lemma take_candidate_sound entry rows rest :
  take_candidate entry rows = Some rest -> Permutation rows (entry :: rest).
Proof.
  revert rest; induction rows as [|first tail IH]; intros rest; cbn [take_candidate]; [discriminate|].
  destruct (candidate_eq entry first) as [<-|].
  - intros Equal; inversion Equal; reflexivity.
  - destruct (take_candidate entry tail) as [unmatched|] eqn:Taken; [|discriminate].
    cbn [option_map]. intros Equal; inversion Equal; subst rest.
    transitivity (first :: entry :: unmatched).
    + apply perm_skip. now apply IH.
    + apply perm_swap.
Qed.

Lemma same_candidates_sound runtime reference :
  same_candidates runtime reference = true -> Permutation runtime reference.
Proof.
  revert reference; induction runtime as [|entry rest IH]; intros reference; cbn [same_candidates].
  - destruct reference; [reflexivity|discriminate].
  - destruct (take_candidate entry reference) as [unmatched|] eqn:Taken; [|discriminate].
    intros Match. transitivity (entry :: unmatched).
    + apply perm_skip. now apply IH.
    + apply Permutation_sym. now apply take_candidate_sound.
Qed.

Lemma relabel_peak project entries :
  ScopedSelection.peak (map (relabel_candidate project) entries) = ScopedSelection.peak entries.
Proof.
  induction entries as [|[g r] tail IH]; [reflexivity|].
  change (Nat.max r (ScopedSelection.peak (map (relabel_candidate project) tail)) =
          Nat.max r (ScopedSelection.peak tail)).
  now rewrite IH.
Qed.

Lemma relabel_top project entries :
  ScopedSelection.top (map (relabel_candidate project) entries) =
  map (relabel_candidate project) (ScopedSelection.top entries).
Proof.
  unfold ScopedSelection.top, ScopedSelection.top_at. rewrite relabel_peak.
  generalize (ScopedSelection.peak entries) as peak.
  induction entries as [|[g r] tail IH]; intros peak; cbn [map filter relabel_candidate snd]; [reflexivity|].
  destruct (Nat.eqb r peak); cbn [map]; now rewrite IH.
Qed.

Lemma relabel_winner project entries :
  ScopedSelection.unique (map (relabel_candidate project) entries) =
  option_map project (ScopedSelection.unique entries).
Proof. destruct entries as [|[g r] [|[other priority] rest]]; reflexivity. Qed.

Theorem checked_candidates_derive_upstream_selection s name :
  agrees_on_export s name = true ->
  Scoped.select Nat.eq_dec Sigma (table (manifest s)) (shadow s) name =
    option_map (as_scope s) (D.select_export (direct s) name).
Proof.
  unfold agrees_on_export. intros Match; apply same_candidates_sound in Match.
  apply ScopedSelection.select_tie_permutation in Match as [Winner _].
  change (ScopedSelection.unique (ScopedSelection.top (Scoped.candidates Nat.eq_dec Sigma
    (table (manifest s)) (shadow s) name)) =
    option_map (as_scope s) (D.select_export (direct s) name)).
  rewrite <- Winner. unfold relabeled, D.select_export.
  change (ScopedSelection.unique (ScopedSelection.top (map (relabel_candidate (as_scope s))
    (D.candidates (direct s) name))) = option_map (as_scope s)
    (ScopedSelection.unique (ScopedSelection.top (D.candidates (direct s) name)))).
  now rewrite relabel_top, relabel_winner.
Qed.

Lemma checked_choice_over_names s names chosen :
  forallb (agrees_on_export s) names = true ->
  collect (selected_in_direct s) names = Some chosen ->
  forallb (Scoped.selected Nat.eq_dec Sigma (table (manifest s)) (shadow s)) names = true /\
  chosen = map (fun name => (name, match Scoped.select Nat.eq_dec Sigma (table (manifest s))
    (shadow s) name with Some path => path | None => [] end)) names.
Proof.
  revert chosen. induction names as [|name rest IH]; intros chosen; cbn [forallb collect map].
  - intros _ Equal; inversion Equal; auto.
  - rewrite andb_true_iff. intros [Agrees More].
    unfold selected_in_direct at 1.
    destruct (D.select_export (direct s) name) as [g|] eqn:Chosen; [|discriminate].
    cbn [D.then_check]. destruct (collect (selected_in_direct s) rest) as [tail|] eqn:Rest; [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst chosen.
    destruct (IH _ More eq_refl) as [All Tail].
    pose proof (checked_candidates_derive_upstream_selection _ _ Agrees) as Selection.
    rewrite Chosen in Selection. cbn [option_map] in Selection.
    unfold Scoped.selected at 1. rewrite Selection, All, Tail. auto.
Qed.

Lemma keys_check_exact a b : same_keys a b = true -> a = b.
Proof. unfold same_keys; destruct (list_eq_dec (Scoped.key_eq_dec Nat.eq_dec) a b); congruence. Qed.

Lemma selection_check_exact a b : same_env a b = true -> a = b.
Proof. unfold same_env; destruct (list_eq_dec (Scoped.ns_eq_dec Nat.eq_dec) a b); congruence. Qed.

Lemma binding_checks_build_resolve s view :
  forallb (exact_binding s) view = true ->
  Calculus.resolve Sigma (shadow s) (map fst view) = Some view.
Proof.
  induction view as [|[key pid] tail IH]; cbn [forallb map Calculus.resolve fst]; [reflexivity|].
  rewrite andb_true_iff. intros [Value Rest]. unfold exact_binding in Value.
  destruct (Calculus.visible Sigma (shadow s) key) as [actual|] eqn:At; [|discriminate].
  apply Nat.eqb_eq in Value as ->. now rewrite IH.
Qed.

Lemma recomp_preserves_visibility rows (k : Shadow) n f :
  Calculus.fibers Sigma k n = Some f ->
  forall key,
    Calculus.visible Sigma (Scoped.recomp Nat.eq_dec Sigma (table rows) k n f) key =
    Calculus.visible Sigma k key.
Proof.
  intros Present key. unfold Calculus.visible, Scoped.recomp, Calculus.set_fiber, Calculus.with_fibers.
  cbn [Calculus.binds Calculus.fibers].
  destruct (Calculus.binds Sigma k key) as [binding|]; [|reflexivity].
  unfold Calculus.fupd.
  destruct (Nat.eqb (Calculus.owner Sigma binding) n) eqn:Owner; [|reflexivity].
  apply Nat.eqb_eq in Owner. rewrite Owner, Present. reflexivity.
Qed.

Lemma recomp_preserves_resolve rows (k : Shadow) n f keys :
  Calculus.fibers Sigma k n = Some f ->
  Calculus.resolve Sigma (Scoped.recomp Nat.eq_dec Sigma (table rows) k n f) keys =
    Calculus.resolve Sigma k keys.
Proof.
  intros Present. induction keys as [|key rest IH]; cbn [Calculus.resolve]; [reflexivity|].
  now rewrite (recomp_preserves_visibility _ _ _ _ Present), IH.
Qed.

Lemma fiber_lookup_after_set (k : Shadow) n (f : Fiber) :
  Calculus.fibers Sigma (Calculus.set_fiber Sigma k n f) n = Some f.
Proof. unfold Calculus.set_fiber, Calculus.with_fibers; cbn [Calculus.fibers]. unfold Calculus.fupd. now rewrite Nat.eqb_refl. Qed.

Lemma core_begin_loads_resolved rows (k : Shadow) n (f : Fiber) view :
  Calculus.fibers Sigma k n = Some f ->
  Calculus.life Sigma f = Calculus.Inactive Sigma None ->
  Calculus.disposed Sigma f = false ->
  Calculus.resolve Sigma k
    (Calculus.deps Sigma (Scoped.prog' Nat.eq_dec Sigma (table rows) (Calculus.comp Sigma f))) = Some view ->
  exists after new,
    Calculus.step (Scoped.key_eq_dec Nat.eq_dec) Sigma (Scoped.prog' Nat.eq_dec Sigma (table rows)) k
      (LBegin n) = Some after /\
    Calculus.fibers Sigma after n = Some new /\
    Calculus.view_of Sigma (Calculus.life Sigma new) = view /\
    Scoped.scope (Calculus.comp Sigma new) = Scoped.scope (Calculus.comp Sigma f).
Proof.
  intros Found Inactive Wanted Resolved.
  assert (Target : Calculus.target Sigma (Scoped.prog' Nat.eq_dec Sigma (table rows)) k n = Some view)
    by (unfold Calculus.target; now rewrite Found, Wanted).
  cbn [Calculus.step]. rewrite Found, Inactive, Target.
  eexists. exists (Calculus.mkFiber Sigma (Calculus.comp Sigma f) (Calculus.parent Sigma f)
    (Calculus.disposed Sigma f) (Calculus.Loading Sigma
      (Calculus.body Sigma (Scoped.prog' Nat.eq_dec Sigma (table rows) (Calculus.comp Sigma f))) [] view)).
  split; [reflexivity|]. split; [unfold Calculus.set_life; apply fiber_lookup_after_set|].
  now split.
Qed.

Theorem physical_begin_check_proves_scoped_execution s n f captured view :
  Calculus.fibers Sigma (shadow s) n = Some f ->
  check_begin s captured f = Some view ->
  physical_view s captured = Some view /\
  exists after new,
    scoped_step s (LBegin n) = Some after /\
    Calculus.fibers Sigma after n = Some new /\
    Calculus.view_of Sigma (Calculus.life Sigma new) = view /\
    Scoped.scope (Calculus.comp Sigma new) = Scoped.scope (Calculus.comp Sigma f).
Proof.
  intros Found. unfold check_begin.
  set (alias := Scoped.base (Calculus.comp Sigma f)).
  destruct (choose_direct s alias) as [selected|] eqn:Choice; [|discriminate].
  cbn [D.then_check]. destruct (physical_view s captured) as [projected|] eqn:Projection; [|discriminate].
  cbn [D.then_check]. intros Accepted; apply D.guarded_accept in Accepted as [Guard ->].
  rewrite !andb_true_iff in Guard.
  destruct Guard as [[[[Ready Bags] Fresh] Keys] Visible].
  apply keys_check_exact in Keys.
  apply binding_checks_build_resolve in Visible.
  unfold choose_direct in Choice.
  pose proof (checked_choice_over_names _ _ _ Bags Choice) as [All Selection].
  change (Scoped.all_selected Nat.eq_dec Sigma (table (manifest s)) (shadow s) alias = true) in All.
  change (selected = Scoped.choose Nat.eq_dec Sigma (table (manifest s)) (shadow s) alias) in Selection.
  unfold can_load in Ready. destruct (Calculus.life Sigma f) as [[err|]| | |] eqn:Inactive; try discriminate.
  apply negb_true_iff in Ready. split; [reflexivity|].
  unfold scoped_step. cbn [Scoped.kstep]. rewrite Found, Inactive.
  destruct (Calculus.parent Sigma f) as [parent|] eqn:Parent.
  - unfold has_captured_selection in Fresh. rewrite Parent in Fresh. apply selection_check_exact in Fresh.
    rewrite Selection in Fresh.
    assert (ChildFresh : Scoped.fresh Nat.eq_dec Sigma (table (manifest s)) (shadow s) f = true).
    { unfold Scoped.fresh. fold alias. rewrite All, Fresh.
      let chosen := constr:(Scoped.choose Nat.eq_dec Sigma (table (manifest s)) (shadow s) alias) in
      destruct (list_eq_dec (Scoped.ns_eq_dec Nat.eq_dec) chosen chosen) as [Equal|Impossible]; [reflexivity|contradiction]. }
    rewrite ChildFresh. unfold begin_component in Keys. rewrite Parent in Keys.
    apply (core_begin_loads_resolved _ _ _ _ _ Found Inactive Ready).
    rewrite <- Keys. exact Visible.
  - fold alias. rewrite All.
    set (k := Scoped.recomp Nat.eq_dec Sigma (table (manifest s)) (shadow s) n f).
    set (f' := Calculus.mkFiber Sigma (selected_component (Calculus.comp Sigma f) selected)
      None false (Calculus.Inactive Sigma None) : Fiber).
    assert (At : Calculus.fibers Sigma k n = Some f').
    { unfold k, f', Scoped.recomp. rewrite Selection, Parent, Ready, Inactive. apply fiber_lookup_after_set. }
    assert (Resolved : Calculus.resolve Sigma k
      (Calculus.deps Sigma (Scoped.prog' Nat.eq_dec Sigma (table (manifest s)) (Calculus.comp Sigma f'))) = Some projected).
    { unfold f'. cbn [Calculus.comp]. unfold begin_component in Keys. rewrite Parent in Keys.
      rewrite <- Keys. unfold k. now rewrite (recomp_preserves_resolve _ _ _ _ _ Found). }
    exact (core_begin_loads_resolved _ _ _ _ _ At eq_refl eq_refl Resolved).
Qed.

Lemma scope_eqb_exact a b : Scoped.scope_eqb a b = true -> a = b.
Proof. unfold Scoped.scope_eqb. destruct (Scoped.scope_eq_dec a b); congruence. Qed.

Lemma scope_check_proves_paths s i entry f :
  own_scope_matches s i entry f = true ->
  exists x location, D.get (D.instances (direct s)) i = Some x /\
    D.scoped_location (direct s) x = Some location /\
    map scoped_segment location = scope_path entry /\
    scope_path entry = Scoped.scope (Calculus.comp Sigma f).
Proof.
  unfold own_scope_matches.
  destruct (D.get (D.instances (direct s)) i) as [x|] eqn:At; [|discriminate].
  destruct (D.scoped_location (direct s) x) as [location|] eqn:Placed; [|discriminate].
  rewrite andb_true_iff. intros [Path Fiber].
  apply scope_eqb_exact in Path. apply scope_eqb_exact in Fiber.
  exists x, location; auto.
Qed.

Lemma clear_failed_view_projects s x f n definition captured k :
  clear_failed_view s x f n definition captured = Some k ->
  scoped_step s (OReset n) = Some k.
Proof.
  unfold clear_failed_view. destruct (needs_optional definition).
  - unfold refresh_full_failure.
    destruct (physical_view s (required_capture definition captured)) as [required|]; [|discriminate].
    cbn [D.then_check]. destruct (physical_view s captured) as [full|]; [|discriminate].
    cbn [D.then_check]. destruct (optional_claims s x f definition) as [claims|]; [|discriminate].
    cbn [D.then_check]. destruct (physical_view_eq (required ++ O.resolved_optionals claims) full); [|discriminate].
    intros Cleared. now apply OF.scoped_full_failure_clear_projects in Cleared as [Step _].
  - intros Cleared. now apply F.refresh_failure_clear_projects in Cleared.
Qed.

Lemma prepare_begin_preserves_projection s i captured ready :
  prepare_begin s i captured = Some ready ->
  manifest ready = manifest s /\
  direct ready = direct s /\
  instances ready = instances s /\
  bindings ready = bindings s /\
  (ready = s \/ exists entry,
    instance_link s i = Some entry /\
    scoped_step s (OReset (fiber_id entry)) = Some (shadow ready)).
Proof.
  unfold prepare_begin.
  destruct (instance_link s i) as [entry|] eqn:Linked; [|discriminate].
  cbn [D.then_check].
  destruct (Calculus.fibers Sigma (shadow s) (fiber_id entry)) as [f|] eqn:Fiber; [|discriminate].
  cbn [D.then_check].
  destruct (Calculus.life Sigma f) as [[error|]| | |] eqn:Life;
    try solve [intros Equal; inversion Equal; subst ready; repeat split; try reflexivity; now left].
  destruct error; try solve [intros Equal; inversion Equal; subst ready; repeat split; try reflexivity; now left].
  destruct (D.get (D.instances (direct s)) i) as [owner|]; [|discriminate].
  cbn [D.then_check]. destruct (D.definition_of (direct s) owner) as [definition|]; [|discriminate].
  cbn [D.then_check]. destruct (clear_failed_view s owner f (fiber_id entry) definition captured)
    as [k|] eqn:Reset; [|discriminate].
  cbn [D.then_check]. intros Equal; inversion Equal; subst ready.
  cbn [without_failure with_failed_views manifest direct instances bindings shadow].
  repeat split; try reflexivity. right. exists entry. split; [reflexivity|].
  now apply clear_failed_view_projects in Reset.
Qed.

Lemma same_capture_maps_preserve_view s t captured :
  direct s = direct t -> instances s = instances t -> bindings s = bindings t ->
  physical_view s captured = physical_view t captured.
Proof.
  destruct s, t; cbn; intros; subst. reflexivity.
Qed.

Lemma finish_begin_projects s d i n captured required definition f after :
  finish_begin s d i n captured required definition f = Some after ->
  manifest after = manifest s /\
  direct after = d /\
  instances after = instances s /\
  scoped_step s (LBegin n) = Some (shadow after) /\
  exists full, physical_view s captured = Some full /\
    D.get (full_views after) n = Some full /\
    (needs_optional definition = true ->
      exists x claims, D.get (D.instances (direct s)) i = Some x /\
        optional_claims s x f definition = Some claims /\
        O.observe_optional_begin Sigma Nat.eq_dec (shadow s) n required claims = Some full).
Proof.
  unfold finish_begin.
  destruct (scoped_step s (LBegin n)) as [k|] eqn:Step; [|discriminate].
  cbn [D.then_check].
  destruct (physical_view s captured) as [full|] eqn:Captured; [|discriminate].
  cbn [D.then_check].
  destruct (needs_optional definition) eqn:Optional.
  - destruct (D.get (D.instances (direct s)) i) as [x|] eqn:Owner; [|discriminate].
    cbn [D.then_check].
    destruct (optional_claims s x f definition) as [claims|] eqn:Claims; [|discriminate].
    cbn [D.then_check].
    destruct (O.observe_optional_begin Sigma Nat.eq_dec (shadow s) n required claims)
      as [observed|] eqn:Observed; [|discriminate].
    cbn [D.then_check].
    intros Accepted. apply D.guarded_accept in Accepted as [Equal ->].
    unfold physical_view_eq in Equal. destruct (Calculus.view_eq_dec (Scoped.key_eq_dec Nat.eq_dec) observed full); [subst observed|discriminate].
    repeat split; try reflexivity. exists full; repeat split; try reflexivity.
    + apply D.get_put_same.
    + intros _. exists x, claims. auto.
  - intros Accepted. apply D.guarded_accept in Accepted as [_ ->].
    repeat split; try reflexivity. exists full; repeat split; try reflexivity.
    + apply D.get_put_same.
    + discriminate.
Qed.

Theorem accepted_begin_commits_exact_scoped_view s after i g captured :
  next s (D.Begin i g captured) = Some after ->
  exists x d entry placement required full ready,
    D.get (D.instances (direct s)) i = Some x /\
    D.definition_of (direct s) x = Some d /\
    D.compute_view (direct s) x = Some captured /\
    D.scoped_location (direct s) x = Some placement /\
    D.get (D.episodes (direct after)) g = Some (D.new_episode i captured (D.max_effects d)) /\
    instance_link s i = Some entry /\
    physical_view s (required_capture d captured) = Some required /\
    physical_view s captured = Some full /\
    prepare_begin s i captured = Some ready /\
    scoped_step ready (LBegin (fiber_id entry)) = Some (shadow after) /\
    observe after i = Some ((fiber_id entry, map scoped_segment placement), required) /\
    observe_optional_view after i = Some full /\
    (needs_optional d = true ->
      exists f claims, Calculus.fibers Sigma (shadow ready) (fiber_id entry) = Some f /\
        optional_claims ready x f d = Some claims /\
        O.observe_optional_begin Sigma Nat.eq_dec (shadow ready) (fiber_id entry) required claims = Some full).
Proof.
  unfold next.
  destruct (D.next (direct s) (D.Begin i g captured)) as [base_after|] eqn:Direct; [|discriminate].
  cbn [D.then_check]. unfold begin_with_failure_step.
  destruct (prepare_begin s i captured) as [ready|] eqn:Ready; [|discriminate].
  cbn [D.then_check].
  pose proof (prepare_begin_preserves_projection _ _ _ _ Ready) as (_ & SameDirect & SameInstances & SameBindings & _).
  unfold begin_step.
  destruct (instance_link ready i) as [entry|] eqn:Linked; [|discriminate].
  cbn [D.then_check].
  destruct (Calculus.fibers Sigma (shadow ready) (fiber_id entry)) as [f|] eqn:Fiber; [|discriminate].
  cbn [D.then_check].
  destruct (D.get (D.instances (direct ready)) i) as [owner|] eqn:Located; [|discriminate].
  cbn [D.then_check].
  destruct (D.definition_of (direct ready) owner) as [definition|] eqn:Defined; [|discriminate].
  cbn [D.then_check].
  destruct (own_scope_matches ready i entry f) eqn:Scope; [|discriminate].
  destruct (check_begin ready (required_capture definition captured) f) as [required|] eqn:Checked; [|discriminate].
  cbn [D.then_check]. intros Finished.
  apply finish_begin_projects in Finished as
    (_ & ActualDirect & BeforeInstances & Stepped & full & Full & RecordedFull & Optional).
  pose proof (physical_begin_check_proves_scoped_execution _ _ _ _ _ Fiber Checked)
    as (Projected & k & f' & RawStep & Result & Committed & SameScope).
  rewrite Stepped in RawStep. injection RawStep as <-.
  apply D.begin_uses_recomputed_view in Direct as (x & d & At & Decl & Capture & _ & Episode).
  apply scope_check_proves_paths in Scope as (placed & path & LocatedPath & Placement & Recorded & Scope).
  rewrite SameDirect in Located, Defined, LocatedPath, Placement.
  assert (owner = x) by congruence. subst owner.
  assert (placed = x) by congruence. subst placed.
  assert (definition = d) by congruence. subst definition.
  rewrite (same_capture_maps_preserve_view _ _ (required_capture d captured) SameDirect SameInstances SameBindings) in Projected.
  rewrite (same_capture_maps_preserve_view _ _ captured SameDirect SameInstances SameBindings) in Full.
  assert (LinkedAfter : instance_link after i = Some entry).
  { unfold instance_link in *. now rewrite BeforeInstances. }
  exists x, d, entry, path, required, full, ready. repeat split; try assumption.
  - now rewrite ActualDirect.
  - unfold instance_link in *. now rewrite <- SameInstances.
  - unfold observe. rewrite LinkedAfter. cbn [D.then_check]. rewrite Result.
    cbn [D.then_check]. now rewrite Committed, SameScope, <- Scope, <- Recorded.
  - unfold observe_optional_view. now rewrite LinkedAfter.
  - intros Present. apply Optional in Present as (selected & claims & Selected & Claims & Observed).
    rewrite SameDirect in Selected. assert (selected = x) by congruence. subst selected.
    exists f, claims. auto.
Qed.

Definition non_reaction (label : @Calculus.Label Alias) := forall n i, label <> OReact n i.

Lemma reference_progress s (label : Calculus.Label) target :
  non_reaction label ->
  scoped_step s label = Some target ->
  exists labels, Forall non_reaction labels /\
    Scoped.krun Nat.eq_dec Sigma (table (manifest s)) (shadow s) labels = Some target.
Proof.
  unfold scoped_step. intros Passive Step. exists [label]. split; [auto|].
  cbn [Scoped.krun]. now rewrite Step.
Qed.

Theorem undo_provision_withdraws_exact_recorded_pid s g entry (k after : Shadow) name :
  undo_provision s g entry k name = Some after ->
  exists f b pid rest view error,
    let n := fiber_id entry in
    let key := (scope_path entry, name) in
    Calculus.fibers Sigma k n = Some f /\
    Calculus.life Sigma f = Calculus.Unloading Sigma (Calculus.UProv Sigma key pid :: rest) view error /\
    binding_pid s g name = Some pid /\
    Calculus.binds Sigma k key = Some b /\ Calculus.pid Sigma b = pid /\ Calculus.owner Sigma b = n /\
    Calculus.held Sigma k n (Calculus.UProv Sigma key pid :: rest) = false /\
    scoped_at s k (LUndo n) = Some after /\ Calculus.binds Sigma after key = None.
Proof.
  unfold undo_provision.
  set (n := fiber_id entry). set (key := (scope_path entry, name)).
  destruct (binding_pid s g name) as [recorded|] eqn:Recorded; [|discriminate].
  cbn [D.then_check]. destruct (Calculus.binds Sigma k key) as [b|] eqn:Bound; [|discriminate].
  cbn [D.then_check]. destruct (Calculus.fibers Sigma k n) as [f|] eqn:Fiber; [|discriminate].
  cbn [D.then_check]. destruct (Calculus.life Sigma f) as [| | |acc view error] eqn:Life; try discriminate.
  destruct acc as [|head rest]; [discriminate|].
  destruct head as [|head pid|]; try discriminate.
  destruct (Scoped.key_eq_dec Nat.eq_dec head key) as [->|]; [|discriminate].
  destruct (Nat.eqb recorded pid && Nat.eqb (Calculus.pid Sigma b) pid && Nat.eqb (Calculus.owner Sigma b) n)
    eqn:Exact; [|discriminate].
  destruct (scoped_at s k (LUndo n)) as [withdrawn|] eqn:Step; [|discriminate].
  cbn [D.then_check]. destruct (Calculus.binds Sigma withdrawn key) eqn:Removed; [discriminate|].
  intros Equal; inversion Equal; subst after.
  assert (Unheld : Calculus.held Sigma k n (Calculus.UProv Sigma key pid :: rest) = false).
  { unfold scoped_at in Step. cbn [Scoped.kstep Scoped.klab Calculus.step] in Step.
    rewrite Fiber, Life in Step.
    match type of Step with
    | (if ?test then _ else _) = _ => destruct test eqn:Held in Step; [discriminate|exact Held]
    end. }
  rewrite !andb_true_iff, !Nat.eqb_eq in Exact. destruct Exact as [[RecordedPid PhysicalPid] Owner]. subst recorded.
  exists f, b, pid, rest, view, error. repeat split; assumption || reflexivity.
Qed.

Lemma visible_preserved_by_binding_and_owner (before after : Shadow) key :
  Calculus.binds Sigma after key = Calculus.binds Sigma before key ->
  (forall owner,
    option_map (fun f => Calculus.is_active Sigma (Calculus.life Sigma f)) (Calculus.fibers Sigma after owner) =
    option_map (fun f => Calculus.is_active Sigma (Calculus.life Sigma f)) (Calculus.fibers Sigma before owner)) ->
  Calculus.visible Sigma after key = Calculus.visible Sigma before key.
Proof.
  intros Bindings Owners. unfold Calculus.visible. rewrite Bindings.
  destruct (Calculus.binds Sigma before key) as [b|]; [|reflexivity].
  specialize (Owners (Calculus.owner Sigma b)).
  destruct (Calculus.fibers Sigma after (Calculus.owner Sigma b)) as [left|],
    (Calculus.fibers Sigma before (Calculus.owner Sigma b)) as [right|]; cbn [option_map] in Owners;
    try discriminate; [now inversion Owners; rewrite H0 | reflexivity].
Qed.

Theorem provision_undo_preserves_unrelated_scope s g entry (k after : Shadow) name :
  undo_provision s g entry k name = Some after ->
  forall other, other <> (scope_path entry, name) ->
    Calculus.binds Sigma after other = Calculus.binds Sigma k other /\
    Calculus.visible Sigma after other = Calculus.visible Sigma k other.
Proof.
  intros Undo other Different.
  apply undo_provision_withdraws_exact_recorded_pid in Undo as
    (f & b & pid & rest & view & error & Found & Life & _ & Physical & Id & _ & _ & Step & Gone).
  cbn zeta in *. unfold scoped_at in Step.
  cbn [Scoped.kstep Scoped.klab Calculus.step] in Step.
  rewrite Found, Life in Step.
  match type of Step with
  | (if ?test then _ else _) = _ => destruct test in Step; [discriminate|]
  end.
  cbn [Calculus.undo_step] in Step.
  match type of Step with
  | (if ?test then _ else _) = _ => destruct test in Step; [discriminate|]
  end.
  rewrite Physical, Id, Nat.eqb_refl in Step. injection Step as <-.
  assert (SameBinding :
    Calculus.binds Sigma
      (Calculus.set_life Sigma
        (Calculus.with_binds Sigma k
          (Calculus.bupd (Scoped.key_eq_dec Nat.eq_dec) Sigma (Calculus.binds Sigma k)
            (scope_path entry, name) None))
        (fiber_id entry) f (Calculus.Unloading Sigma rest view error)) other =
    Calculus.binds Sigma k other).
  { unfold Calculus.set_life, Calculus.set_fiber, Calculus.with_fibers, Calculus.with_binds.
    cbn [Calculus.binds]. unfold Calculus.bupd, Calculus.keqb.
    destruct (Scoped.key_eq_dec Nat.eq_dec other (scope_path entry, name)); congruence. }
  split; [exact SameBinding|].
  apply visible_preserved_by_binding_and_owner; [exact SameBinding|].
  intro owner. unfold Calculus.set_life, Calculus.set_fiber, Calculus.with_fibers, Calculus.with_binds.
  cbn [Calculus.fibers]. unfold Calculus.fupd.
  destruct (Nat.eqb owner (fiber_id entry)) eqn:Owner; [|reflexivity].
  apply Nat.eqb_eq in Owner. rewrite Owner, Found. cbn [option_map Calculus.life]. rewrite Life. reflexivity.
Qed.

Theorem spawn_undo_requires_child_absent s entry (k after : Shadow) child :
  undo_child s entry k child = Some after ->
  Calculus.fibers Sigma k child = None /\ scoped_at s k (LUndo (fiber_id entry)) = Some after.
Proof.
  unfold undo_child. destruct (Calculus.fibers Sigma k child); [discriminate|auto].
Qed.

Lemma undo_head_replays_actual_step s g entry (k after : Shadow) provisions remaining :
  undo_head s g entry k provisions = Some (after, remaining) ->
  scoped_at s k (LUndo (fiber_id entry)) = Some after.
Proof.
  unfold undo_head.
  destruct (Calculus.fibers Sigma k (fiber_id entry)) as [f|]; [|discriminate].
  cbn [D.then_check].
  destruct (Calculus.acc_of Sigma (Calculus.life Sigma f)) as [|head rest]; [discriminate|].
  destruct head as [|key pid|child]; [discriminate| |].
  - destruct provisions as [|name rest_names]; [discriminate|].
    destruct (undo_provision s g entry k name) as [middle|] eqn:Undo; [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst middle.
    apply undo_provision_withdraws_exact_recorded_pid in Undo as
      (actor & binding & token & stack & captured & fault & _ & _ & _ & _ & _ & _ & _ & Step & _).
    exact Step.
  - destruct (undo_child s entry k child) as [middle|] eqn:Undo; [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst middle.
    now apply spawn_undo_requires_child_absent in Undo as [_ Undo].
Qed.

Lemma accepted_episode_undos_project s g entry (k final : Shadow) provisions fuel :
  undo_episode s g entry k provisions fuel = Some final ->
  Scoped.krun Nat.eq_dec Sigma (table (manifest s)) k
    (repeat (LUndo (fiber_id entry)) fuel) = Some final.
Proof.
  revert k provisions; induction fuel as [|fuel IH]; intros k provisions; cbn [undo_episode repeat Scoped.krun].
  - destruct provisions; [trivial|discriminate].
  - destruct (undo_head s g entry k provisions) as [[middle still]|] eqn:Undo; [|discriminate].
    apply undo_head_replays_actual_step in Undo. unfold scoped_at in Undo.
    rewrite Undo. cbn [D.then_check fst snd]. apply IH.
Qed.

Definition closing_reference_label n (label : @Calculus.Label Alias) :=
  label = ORestart n \/ label = LDivert n \/ label = LLeave n.

Lemma close_label_is_closing e f n label :
  close_label e f n = Some label -> closing_reference_label n label.
Proof.
  unfold close_label, closing_reference_label.
  destruct (D.retire e && negb (Calculus.disposed Sigma f)).
  - intros Chosen. inversion Chosen; auto.
  - destruct (Calculus.life Sigma f); intros Chosen; inversion Chosen; auto.
Qed.

Lemma actual_close_rewrites_only_life s (k after : Shadow) n f label :
  Calculus.fibers Sigma k n = Some f ->
  closing_reference_label n label ->
  scoped_at s k label = Some after ->
  exists acc captured,
    after = Calculus.set_life Sigma k n f (Calculus.Unloading Sigma acc captured None) /\
    Calculus.view_of Sigma (Calculus.life Sigma f) = captured.
Proof.
  intros At [ -> | [ -> | -> ]] Step; unfold scoped_at in Step.
  1: {
    cbn [Scoped.kstep Scoped.klab Calculus.step] in Step. rewrite At in Step.
    destruct (Calculus.disposed Sigma f); [discriminate|].
    destruct (Calculus.life Sigma f) as [|program acc captured|acc captured|] eqn:Life; try discriminate;
      inversion Step; subst after; exists acc, captured; auto.
  }
  all: cbn [Scoped.kstep] in Step; rewrite At in Step.
  all: destruct (Calculus.life Sigma f) as [|program acc captured|acc captured|] eqn:Life;
    try discriminate.
  all: try match type of Step with
       | (if ?fresh then _ else _) = _ => destruct fresh in Step
       end.
  all: cbn [Calculus.step] in Step; try rewrite At in Step; try rewrite Life in Step.
  all: try match type of Step with
       | (if ?current then _ else _) = _ => destruct current in Step; [discriminate|]
       end.
  all: inversion Step; subst after; eauto.
Qed.

Theorem actual_close_keeps_physical_pids_and_hides_owner s (k after : Shadow) n f label :
  Calculus.fibers Sigma k n = Some f ->
  closing_reference_label n label ->
  scoped_at s k label = Some after ->
  (forall key, Calculus.binds Sigma after key = Calculus.binds Sigma k key) /\
  (forall key binding, Calculus.binds Sigma k key = Some binding ->
    Calculus.owner Sigma binding = n -> Calculus.visible Sigma after key = None) /\
  (forall key, Calculus.visible Sigma k key = None -> Calculus.visible Sigma after key = None).
Proof.
  intros At Chosen Step.
  apply (actual_close_rewrites_only_life _ _ _ _ _ _ At Chosen) in Step as (acc & captured & -> & _).
  split; [reflexivity|]. split.
  - intros key binding Bind Own. unfold Calculus.visible.
    cbn [Calculus.set_life Calculus.set_fiber Calculus.with_fibers Calculus.binds].
    rewrite Bind, Own.
    change (match Calculus.fibers Sigma (Calculus.set_fiber Sigma k n
      (Calculus.mkFiber Sigma (Calculus.comp Sigma f) (Calculus.parent Sigma f) (Calculus.disposed Sigma f)
        (Calculus.Unloading Sigma acc captured None))) n with
        | Some f' => if Calculus.is_active Sigma (Calculus.life Sigma f') then Some (Calculus.pid Sigma binding) else None
        | None => None
        end = None).
    now rewrite fiber_lookup_after_set.
  - intros key Invisible. unfold Calculus.visible in *.
    cbn [Calculus.set_life Calculus.set_fiber Calculus.with_fibers Calculus.binds Calculus.fibers].
    destruct (Calculus.binds Sigma k key) as [binding|]; [|reflexivity].
    unfold Calculus.fupd. destruct (Nat.eqb (Calculus.owner Sigma binding) n); [reflexivity|exact Invisible].
Qed.

Lemma close_episode_step_cases s (k after : Shadow) e n f :
  close_episode_step s k e n f = Some after ->
  (after = k /\
    exists acc captured,
    Calculus.life Sigma f = Calculus.Unloading Sigma acc captured (Some EUser) /\
       failed_close_current s e n captured = true) \/
  (exists label, closing_reference_label n label /\
    scoped_at s k label = Some after).
Proof.
  assert (Normal :
    (let? label := (close_label e f n) in
      match scoped_at s k label with
      | Some closed => Some closed
      | None => if optional_close_current s k e n f then scoped_at s k (ORestart n) else None
      end) = Some after ->
    exists label, closing_reference_label n label /\ scoped_at s k label = Some after).
  {
    destruct (close_label e f n) as [label|] eqn:Label; [|discriminate].
    cbn [D.then_check].
    destruct (scoped_at s k label) as [closed|] eqn:Step.
    - intros Equal; inversion Equal; subst after.
      exists label. split; [exact (close_label_is_closing _ _ _ _ Label)|exact Step].
    - destruct (optional_close_current s k e n f); [|discriminate].
      intros Restart. exists (ORestart n). split; [now left|exact Restart].
  }
  unfold close_episode_step.
  destruct (Calculus.life Sigma f) as [| | |acc captured [err|]] eqn:Life; try destruct err;
    try solve [intros Accepted; right; now apply Normal].
  intros Accepted. apply D.guarded_accept in Accepted as [Current ->].
  left. split; [reflexivity|]. exists acc, captured; auto.
Qed.

(** An optional departure checks the old and newly resolved physical views
    with a real Optional step before accepting the raw restart projection. *)
Theorem accepted_optional_departure_replays_actual_labels s (k after : Shadow) e n f label :
  (match Calculus.life Sigma f with
   | Calculus.Active _ _ _ | Calculus.Loading _ _ _ _ => true
   | _ => false
   end) = true ->
  close_label e f n = Some label ->
  scoped_at s k label = None ->
  close_episode_step s k e n f = Some after ->
  scoped_at s k (ORestart n) = Some after /\
  exists definition x optionals old prepared departure optional_after actor stack,
    D.instance_of (direct s) e = Some x /\
    D.episode_definition (direct s) e = Some definition /\
    optional_claims s x f definition = Some optionals /\
    D.get (full_views s) n = Some old /\
    let required := Calculus.view_of Sigma (Calculus.life Sigma f) in
    old <> required ++ O.resolved_optionals optionals /\
    O.close_actor Sigma k n old (map fst (skipn (length (required_deps definition)) old)) =
      Some (prepared, departure) /\
    Optional.xstep (Scoped.key_eq_dec Nat.eq_dec) Sigma (O.snapshot_table Sigma required optionals)
      prepared departure = Some optional_after /\
    Calculus.fibers Sigma optional_after n = Some actor /\
    Calculus.life Sigma actor = Calculus.Unloading Sigma stack old None.
Proof.
  intros Open Chosen Disabled.
  unfold close_episode_step.
  assert (Armed : (if optional_close_current s k e n f then scoped_at s k (ORestart n) else None) =
    (match Calculus.life Sigma f with
      | Calculus.Unloading _ _ captured (Some EUser) => D.guarded (failed_close_current s e n captured) k
      | _ =>
          let? label := (close_label e f n) in
          match scoped_at s k label with
          | Some closed => Some closed
          | None => if optional_close_current s k e n f then scoped_at s k (ORestart n) else None
          end
      end)).
  { destruct (Calculus.life Sigma f); try discriminate; rewrite Chosen; cbn [D.then_check]; now rewrite Disabled. }
  rewrite <- Armed; clear Armed Open Chosen Disabled.
  destruct (optional_close_current s k e n f) eqn:Optional; [|discriminate].
  intros Restart. split; [exact Restart|].
  unfold optional_close_current in Optional.
  destruct (D.instance_of (direct s) e) as [x|] eqn:Owner; [|discriminate].
  destruct (D.episode_definition (direct s) e) as [definition|] eqn:Defined; [|discriminate].
  destruct (needs_optional definition); [|discriminate].
  destruct (optional_claims s x f definition) as [optionals|] eqn:Claims; [|discriminate].
  destruct (D.get (full_views s) n) as [old|] eqn:Captured; [|discriminate].
  apply andb_true_iff in Optional as [Departure _].
  apply O.checked_optional_close_uses_actual_label in Departure as
    (Changed & prepared & departure & optional_after & actor & stack & Checked & Actual & At & Unloading).
  exists definition, x, optionals, old, prepared, departure, optional_after, actor, stack.
  repeat split; assumption || reflexivity.
Qed.

Theorem accepted_optional_pfail_departure_checks_obsolete_full_view s (k after : Shadow)
    e n f label stack required :
  Calculus.life Sigma f = Calculus.Loading Sigma Calculus.PFail stack required ->
  close_label e f n = Some label ->
  scoped_at s k label = None ->
  close_episode_step s k e n f = Some after ->
  scoped_at s k (ORestart n) = Some after /\
  exists x definition optionals full,
    D.instance_of (direct s) e = Some x /\
    D.episode_definition (direct s) e = Some definition /\
    optional_claims s x f definition = Some optionals /\
    D.get (full_views s) n = Some full /\
    OF.observe_optional_obsolete_pfail Sigma Nat.eq_dec k n required optionals full = true.
Proof.
  intros Loading Label NoRaw. unfold close_episode_step.
  rewrite Loading, Label. cbn [D.then_check]. rewrite NoRaw.
  destruct (optional_close_current s k e n f) eqn:Accepted; [|discriminate].
  intros Restart. split; [exact Restart|].
  unfold optional_close_current in Accepted.
  destruct (D.instance_of (direct s) e) as [x|] eqn:Owner; [|discriminate].
  destruct (D.episode_definition (direct s) e) as [definition|] eqn:Defined; [|discriminate].
  destruct (needs_optional definition); [|discriminate].
  destruct (optional_claims s x f definition) as [optionals|] eqn:Claims; [|discriminate].
  destruct (D.get (full_views s) n) as [full|] eqn:Captured; [|discriminate].
  apply andb_true_iff in Accepted as [_ Departure].
  unfold optional_terminal_departure in Departure. rewrite Loading in Departure.
  cbn [Calculus.view_of] in Departure.
  now exists x, definition, optionals, full.
Qed.

Lemma closed_episodes_project s (k after : Shadow) generations :
  close_episodes s k generations = Some after ->
  exists labels, Forall non_reaction labels /\
       Scoped.krun Nat.eq_dec Sigma (table (manifest s)) k labels = Some after.
Proof.
  revert k; induction generations as [|g rest IH]; intros k; cbn [close_episodes].
  - intros Equal. exists []; repeat split; auto.
  - destruct (D.episode_at (direct s) g) as [e|]; [|discriminate].
    cbn [D.then_check]. destruct (instance_link s (D.owner_instance e)) as [entry|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.fibers Sigma k (fiber_id entry)) as [f|]; [|discriminate].
    cbn [D.then_check].
    destruct (close_episode_step s k e (fiber_id entry) f) as [middle|] eqn:Close; [|discriminate].
    cbn [D.then_check]. intros Closed. destruct (IH _ Closed) as (labels & Passive & Steps).
    apply close_episode_step_cases in Close as [[-> _]|(label & Label & Close)].
    + exists labels; auto.
    + exists (label :: labels). split.
      * constructor; [|exact Passive].
        destruct Label as [ -> | [ -> | -> ]]; unfold non_reaction; discriminate.
      * cbn [Scoped.krun]. unfold scoped_at in Close. now rewrite Close.
Qed.

Lemma close_episode_step_preserves_bindings s (k after : Shadow) e n f :
  Calculus.fibers Sigma k n = Some f ->
  close_episode_step s k e n f = Some after ->
  (forall key, Calculus.binds Sigma after key = Calculus.binds Sigma k key) /\
     (forall key binding, Calculus.binds Sigma k key = Some binding ->
    Calculus.owner Sigma binding = n -> Calculus.visible Sigma after key = None) /\
     (forall key, Calculus.visible Sigma k key = None -> Calculus.visible Sigma after key = None).
Proof.
  intros At Close.
  apply close_episode_step_cases in Close as [[-> (acc & captured & Life & _)]|(label & Label & Step)].
  - split; [reflexivity|]. split; [|auto].
    intros key binding Bind Own. unfold Calculus.visible. now rewrite Bind, Own, At, Life.
  - exact (actual_close_keeps_physical_pids_and_hides_owner _ _ _ _ _ _ At Label Step).
Qed.

Lemma synthetic_disposal_labels_are_marks s d labels :
  synthetic_disposals s d = Some labels ->
  Forall (fun label => exists n, label = ODispose n) labels.
Proof.
  unfold synthetic_disposals. revert labels. generalize (newly_unwanted s d); intros owners.
  induction owners as [|[id old] tail IH]; intros labels; cbn [collect].
  - intros Equal; inversion Equal; constructor.
  - destruct (instance_link s id) as [entry|]; [|discriminate].
    cbn [D.then_check].
    destruct (collect _ tail) as [rest|] eqn:Remaining; [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst labels.
    constructor; [eauto|now apply IH].
Qed.

Lemma disposal_marks_preserve_publication s (k after : Shadow) labels :
  Forall (fun label : @Calculus.Label Alias => exists n, label = ODispose n) labels ->
  Scoped.krun Nat.eq_dec Sigma (table (manifest s)) k labels = Some after ->
  forall key, Calculus.binds Sigma after key = Calculus.binds Sigma k key /\
    Calculus.visible Sigma after key = Calculus.visible Sigma k key.
Proof.
  intros Marks. revert k.
  induction Marks as [|label rest [n ->] Marks IH]; intros k; cbn [Scoped.krun].
  - intros Equal; inversion Equal; now subst k.
  - cbn [Scoped.kstep Scoped.klab Calculus.step].
    destruct (Calculus.fibers Sigma k n) as [f|] eqn:At; [|discriminate].
    intros Run key. destruct (IH _ Run key) as [Bind Visible]. split; [exact Bind|].
    rewrite Visible. apply visible_preserved_by_binding_and_owner; [reflexivity|].
    intro actor. unfold Calculus.set_fiber, Calculus.with_fibers.
    cbn [Calculus.fibers]. unfold Calculus.fupd.
    destruct (Nat.eqb actor n) eqn:Owner; [|reflexivity].
    apply Nat.eqb_eq in Owner. now rewrite Owner, At.
Qed.

Lemma close_episodes_preserve_bindings_and_hide_members s (k after : Shadow) closed :
  close_episodes s k closed = Some after ->
  (forall key, Calculus.binds Sigma after key = Calculus.binds Sigma k key) /\
  (forall key, Calculus.visible Sigma k key = None -> Calculus.visible Sigma after key = None) /\
  (forall g e entry key b,
    In g closed -> D.episode_at (direct s) g = Some e ->
    instance_link s (D.owner_instance e) = Some entry ->
    Calculus.binds Sigma k key = Some b -> Calculus.owner Sigma b = fiber_id entry ->
    Calculus.visible Sigma after key = None).
Proof.
  revert k. induction closed as [|g rest IH]; intros k; cbn [close_episodes].
  - intros Equal; inversion Equal; subst k. split; [intro; reflexivity|]. split; [auto|]. intros g e entry key b Absent; contradiction.
  - destruct (D.episode_at (direct s) g) as [e|] eqn:Episode; [|discriminate].
    cbn [D.then_check].
    destruct (instance_link s (D.owner_instance e)) as [entry|] eqn:Linked; [|discriminate].
    cbn [D.then_check].
    destruct (Calculus.fibers Sigma k (fiber_id entry)) as [f|] eqn:At; [|discriminate].
    cbn [D.then_check].
    destruct (close_episode_step s k e (fiber_id entry) f) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check]. intros Rest. destruct (IH _ Rest) as (Bind & Monotone & Hide).
    destruct (close_episode_step_preserves_bindings _ _ _ _ _ _ At Step)
      as (Kept & Invis & NoNew).
    split; [intro; now rewrite Bind|]. split; [auto|].
    intros g' e' entry' key b [<- | Later] Episode' Linked' Binding Owner.
    + assert (SameEpisode : e = e') by congruence. subst e'.
      assert (SameLink : entry = entry') by congruence. subst entry'.
      apply Monotone. eapply Invis; eassumption.
    + eapply Hide; try eassumption. now rewrite Kept.
Qed.

Theorem accepted_close_batch_preserves_physical_and_hides_exact_members s after g members :
  next s (D.Close g members) = Some after ->
  (forall key, Calculus.binds Sigma (shadow after) key = Calculus.binds Sigma (shadow s) key) /\
  (forall who e entry key b,
    In who members -> D.episode_at (direct s) who = Some e ->
    instance_link s (D.owner_instance e) = Some entry ->
    Calculus.binds Sigma (shadow s) key = Some b -> Calculus.owner Sigma b = fiber_id entry ->
    Calculus.visible Sigma (shadow after) key = None).
Proof.
  unfold next.
  destruct (D.next (direct s) (D.Close g members)) as [d|] eqn:Base; [|discriminate].
  cbn [D.then_check]. unfold close_step.
  destruct (synthetic_disposals s d) as [disposals|] eqn:Planned; [|discriminate].
  cbn [D.then_check].
  destruct (Scoped.krun Nat.eq_dec Sigma (table (manifest s)) (shadow s) disposals)
    as [marked|] eqn:Marked; [|discriminate].
  cbn [D.then_check].
  destruct (close_episodes s marked (D.closing_tree (direct s) (S (length (D.instances (direct s)))) g))
    as [k|] eqn:Closed; [|discriminate].
  cbn [D.then_check]. intros Equal; inversion Equal; subst after.
  apply D.atomic_close_checks_exact_tree in Base as [Tree _].
  apply synthetic_disposal_labels_are_marks in Planned.
  pose proof (disposal_marks_preserve_publication _ _ _ _ Planned Marked) as MarkPreserves.
  apply close_episodes_preserve_bindings_and_hide_members in Closed as (Kept & _ & Hidden).
  cbn [with_shadow shadow]. split.
  - intros key. rewrite Kept. apply MarkPreserves.
  - intros who e entry key b Member Episode Linked Binding Owner.
    eapply Hidden; try eassumption.
    + exact (Permutation_in who Tree Member).
    + rewrite (proj1 (MarkPreserves key)). exact Binding.
Qed.

Lemma scoped_run_append rows (start middle final : Shadow) prefix suffix :
  Scoped.krun Nat.eq_dec Sigma (table rows) start prefix = Some middle ->
  Scoped.krun Nat.eq_dec Sigma (table rows) middle suffix = Some final ->
  Scoped.krun Nat.eq_dec Sigma (table rows) start (prefix ++ suffix) = Some final.
Proof.
  revert start; induction prefix as [|label tail IH]; intros start; cbn [Scoped.krun app].
  - intros Equal; inversion Equal; now subst start.
  - destruct (Scoped.kstep Nat.eq_dec Sigma (table rows) start label); [apply IH|discriminate].
Qed.

Lemma prepare_begin_projects_scoped_run s i captured ready :
  prepare_begin s i captured = Some ready ->
  manifest ready = manifest s /\
  exists labels, Forall non_reaction labels /\
    Scoped.krun Nat.eq_dec Sigma (table (manifest s)) (shadow s) labels = Some (shadow ready).
Proof.
  intros Ready. apply prepare_begin_preserves_projection in Ready as (Rows & _ & _ & _ & Step).
  split; [exact Rows|].
  destruct Step as [-> | (entry & _ & Cleared)].
  - now exists [].
  - eapply reference_progress; [|exact Cleared]. unfold non_reaction; discriminate.
Qed.

Lemma finish_unloaded_projects_scoped s d withdrawn n after :
  finish_unloaded s d withdrawn n = Some after ->
  manifest after = manifest s /\ scoped_at s withdrawn (LUnloaded n) = Some (shadow after).
Proof.
  unfold finish_unloaded.
  destruct (ViewFail.vstep (Scoped.key_eq_dec Nat.eq_dec) Sigma
    (Scoped.prog' Nat.eq_dec Sigma (table (manifest s)))
    (ViewFail.mkV Sigma withdrawn (saved_view s)) (ViewFail.VCore (LUnloaded n)))
    as [annotated|] eqn:Unloaded; [|discriminate].
  cbn [D.then_check].
  destruct (Calculus.fibers Sigma (ViewFail.vcore Sigma annotated) n) as [f|]; [|discriminate].
  cbn [D.then_check].
  apply F.viewfail_unloaded_projects in Unloaded.
  destruct (Calculus.life Sigma f) as [[error|]| | |]; try discriminate.
  - destruct error; try discriminate.
    destruct (ViewFail.fview Sigma annotated n) as [captured|]; [|discriminate].
    cbn [D.then_check]. destruct (OF.observe_optional_failed_unloaded Sigma Nat.eq_dec withdrawn
      (saved_view s) n (failed_capture s n captured)); [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst after; auto.
  - intros Equal; inversion Equal; subst after; auto.
Qed.

Lemma queued_failed_restart_stutters s d i after :
  queue_failed_restart s d i = Some after -> after = with_direct s d.
Proof.
  unfold queue_failed_restart.
  destruct (D.get (D.instances (direct s)) i) as [x|]; [|discriminate].
  cbn [D.then_check]. destruct (D.current_generation x) as [g|]; [|discriminate].
  cbn [D.then_check]. destruct (D.episode_at (direct s) g) as [e|]; [|discriminate].
  cbn [D.then_check]. intros Accepted. now apply D.guarded_accept in Accepted as [_ ->].
Qed.

Lemma finish_queued_restart_projects_scoped s i n after :
  finish_queued_restart s i n = Some after ->
  manifest after = manifest s /\
  exists labels, Forall non_reaction labels /\
    Scoped.krun Nat.eq_dec Sigma (table (manifest s)) (shadow s) labels = Some (shadow after).
Proof.
  unfold finish_queued_restart.
  destruct (D.get (D.instances (direct s)) i) as [x|]; [|discriminate].
  cbn [D.then_check]. destruct (saved_view s n) as [captured|];
    [|intros Equal; inversion Equal; subst; split; [reflexivity|now exists []]].
  destruct (D.no_fault x);
    [|intros Equal; inversion Equal; subst; split; [reflexivity|now exists []]].
  destruct (scoped_step s (OReset n)) as [k|] eqn:Reset; [|discriminate].
  cbn [D.then_check]. intros Equal; inversion Equal; subst.
  split; [reflexivity|]. eapply reference_progress; [|exact Reset].
  unfold non_reaction. discriminate.
Qed.

Theorem queued_restart_resets_after_cleanup s i n after x captured :
  D.get (D.instances (direct s)) i = Some x ->
  saved_view s n = Some captured ->
  D.no_fault x = true ->
  finish_queued_restart s i n = Some after ->
  scoped_step s (OReset n) = Some (shadow after) /\ saved_view after n = None.
Proof.
  intros Owner Captured Cleared.
  unfold finish_queued_restart. rewrite Owner. cbn [D.then_check].
  rewrite Captured, Cleared.
  destruct (scoped_step s (OReset n)) as [k|] eqn:Reset; [|discriminate].
  cbn [D.then_check]. intros Accepted; inversion Accepted; subst after.
  split; [reflexivity|].
  unfold saved_view. cbn [without_failure with_failed_views failed_views].
  apply D.get_drop_same.
Qed.

Lemma stage_step_projects_scoped s d generation service after :
  stage_step s d generation service = Some after ->
  manifest after = manifest s /\
  exists labels, Forall non_reaction labels /\
    Scoped.krun Nat.eq_dec Sigma (table (manifest s)) (shadow s) labels = Some (shadow after).
Proof.
  unfold stage_step. destruct (generation_link s generation) as [entry|]; [|discriminate].
  cbn [D.then_check]. destruct (Calculus.fibers Sigma (shadow s) (fiber_id entry)) as [f|]; [|discriminate].
  cbn [D.then_check]. destruct (Calculus.life Sigma f) as [|program acc view| |]; try discriminate.
  destruct program; try discriminate.
  destruct (Scoped.key_eq_dec Nat.eq_dec (scope_path entry, service) k); [|discriminate].
  destruct (scoped_step s (LStep (fiber_id entry))) as [after_step|] eqn:Step; [|discriminate].
  cbn [D.then_check]. destruct (Calculus.binds Sigma after_step (scope_path entry, service)); [|discriminate].
  cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [_ ->].
  split; [reflexivity|]. eapply reference_progress; [|exact Step]; unfold non_reaction; discriminate.
Qed.

Lemma scoped_prefix_step s command after :
  next s command = Some after ->
  manifest after = manifest s /\
  exists labels, Forall non_reaction labels /\
    Scoped.krun Nat.eq_dec Sigma (table (manifest s)) (shadow s) labels = Some (shadow after).
Proof.
  destruct command; unfold next; cbn beta iota zeta;
    match goal with
    | |- context [D.next _ ?event] => destruct (D.next (direct s) event) as [d|]; [cbn [D.then_check]|discriminate]
    end;
    try discriminate.
  all: try solve [apply stage_step_projects_scoped].
  all: try solve [intros Equal; inversion Equal; subst after; split; [reflexivity | now exists []]].
  - intros Accepted. apply D.guarded_accept in Accepted as [_ ->]. split; [reflexivity | now exists []].
  - unfold root_step.
    destruct (scoped_step s (OInsert (RootAlias component root))) as [k|] eqn:Step; [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst after.
    split; [reflexivity|]. eapply reference_progress; [|exact Step]; unfold non_reaction; discriminate.
  - unfold request_step. destruct request.
    + destruct (instance_link s instance) as [entry|]; [|discriminate].
      cbn [D.then_check]. destruct (Calculus.fibers Sigma (shadow s) (fiber_id entry)) as [f|]; [|discriminate].
      cbn [D.then_check]. destruct (Calculus.life Sigma f) as [[error|]| | |acc view [error|]].
      all: try destruct error; try discriminate.
      all: try solve [intros Equal; inversion Equal; subst after; split; [reflexivity | now exists []]].
      * destruct (scoped_step s (OReset (fiber_id entry))) as [k|] eqn:Reset; [|discriminate].
        cbn [D.then_check]. intros Equal; inversion Equal; subst after. split; [reflexivity|].
        eapply reference_progress; [|exact Reset]. unfold non_reaction; discriminate.
      * intros Accepted. apply queued_failed_restart_stutters in Accepted. subst after.
        split; [reflexivity|now exists []].
    + destruct (instance_link s instance) as [entry|]; [|discriminate].
      cbn [D.then_check]. destruct (scoped_step s (ODispose (fiber_id entry))) as [k|] eqn:Step; [|discriminate].
      cbn [D.then_check]. intros Equal; inversion Equal; subst after.
      split; [reflexivity|]. eapply reference_progress; [|exact Step]; unfold non_reaction; discriminate.
  - unfold begin_with_failure_step.
    destruct (prepare_begin s instance captured) as [ready|] eqn:Prepared; [|discriminate].
    cbn [D.then_check].
    apply prepare_begin_projects_scoped_run in Prepared as (Rows & head & Safe & Reset).
    unfold begin_step. destruct (instance_link ready instance) as [entry|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.fibers Sigma (shadow ready) (fiber_id entry)) as [f|]; [|discriminate].
    cbn [D.then_check].
    destruct (D.get (D.instances (direct ready)) instance) as [x|]; [|discriminate].
    cbn [D.then_check]. destruct (D.definition_of (direct ready) x) as [definition|]; [|discriminate].
    cbn [D.then_check]. destruct (own_scope_matches ready instance entry f); [|discriminate].
    destruct (check_begin ready (required_capture definition captured) f) as [required|]; [|discriminate].
    cbn [D.then_check]. intros Finished.
    apply finish_begin_projects in Finished as (AfterRows & _ & _ & Step & _).
    split; [congruence|]. exists (head ++ [LBegin (fiber_id entry)]). split.
    + apply Forall_app. split; [exact Safe|]. repeat constructor. unfold non_reaction; discriminate.
    + eapply scoped_run_append; [exact Reset|].
      unfold scoped_step in Step. rewrite Rows in Step. cbn [Scoped.krun]. now rewrite Step.
  - unfold spawn_step. destruct (generation_link s generation) as [entry|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.fibers Sigma (shadow s) (fiber_id entry)) as [f|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.life Sigma f) as [|program acc view| |]; try discriminate.
    destruct program; try discriminate.
    destruct (Scoped.base c) as [expected|]; [|discriminate].
    destruct (Nat.eqb expected component && Scoped.scope_eqb (Scoped.Sp slot :: scope_path entry) (Scoped.scope c));
      [|discriminate].
    destruct (scoped_step s (LStep (fiber_id entry))) as [after_step|] eqn:Step; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.fibers Sigma after_step (Calculus.next Sigma (shadow s)));
      [|discriminate].
    intros Equal; inversion Equal; subst after.
    split; [reflexivity|]. eapply reference_progress; [|exact Step]; unfold non_reaction; discriminate.
  - unfold fault_step. destruct (D.episode_at (direct s) generation) as [e|]; [|discriminate].
    cbn [D.then_check]. destruct (D.episode_definition (direct s) e) as [definition|]; [|discriminate].
    destruct (instance_link s (D.owner_instance e)) as [entry|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.fibers Sigma (shadow s) (fiber_id entry)) as [f|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.life Sigma f) as [|program acc view| |]; try discriminate.
    destruct program; try discriminate.
    destruct (Calculus.target_is (Scoped.key_eq_dec Nat.eq_dec) Sigma
      (Scoped.prog' Nat.eq_dec Sigma (table (manifest s))) (shadow s) (fiber_id entry) view &&
      optional_fault_current s e (fiber_id entry) f definition view); [|discriminate].
    destruct (scoped_step s (LStep (fiber_id entry))) as [k|] eqn:Step; [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst after.
    split; [reflexivity|]. eapply reference_progress; [|exact Step]; unfold non_reaction; discriminate.
  - unfold publish_step. destruct (generation_link s generation) as [entry|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.fibers Sigma (shadow s) (fiber_id entry)) as [f|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.life Sigma f) as [|program acc view| |]; try discriminate.
    destruct program; try discriminate.
    destruct (scoped_step s (LStep (fiber_id entry))) as [after_step|] eqn:Step; [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst after.
    split; [reflexivity|]. eapply reference_progress; [|exact Step]; unfold non_reaction; discriminate.
  - unfold close_step.
    destruct (synthetic_disposals s d) as [disposals|] eqn:Planned; [|discriminate].
    cbn [D.then_check].
    destruct (Scoped.krun Nat.eq_dec Sigma (table (manifest s)) (shadow s) disposals) as [marked|] eqn:Marked;
      [|discriminate].
    cbn [D.then_check].
    destruct (close_episodes s marked (D.closing_tree (direct s) (S (length (D.instances (direct s)))) generation))
      as [k|] eqn:Closed; [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst after.
    apply closed_episodes_project in Closed as (labels & Passive & Close).
    split; [reflexivity|]. exists (disposals ++ labels). split.
    + apply Forall_app. split; [|exact Passive].
      apply synthetic_disposal_labels_are_marks in Planned.
      eapply Forall_impl; [|exact Planned]. intros label [n ->]. unfold non_reaction; discriminate.
    + eapply scoped_run_append; eassumption.
  - unfold finish_step. destruct (D.episode_at (direct s) generation) as [e|]; [|discriminate].
    cbn [D.then_check]. destruct (instance_link s (D.owner_instance e)) as [entry|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.fibers Sigma (shadow s) (fiber_id entry)) as [f|]; [|discriminate].
    cbn [D.then_check].
    set (fuel := length (Calculus.acc_of Sigma (Calculus.life Sigma f))).
    destruct (undo_episode s generation entry (shadow s) (D.staged e) fuel) as [withdrawn|] eqn:Removed;
      [|discriminate].
    cbn [D.then_check].
    destruct (finish_unloaded s d withdrawn (fiber_id entry)) as [detached|] eqn:Finished; [|discriminate].
    cbn [D.then_check]. intros Restarted.
    apply finish_unloaded_projects_scoped in Finished as [Rows Unloaded].
    apply finish_queued_restart_projects_scoped in Restarted as (RowsAfter & tail & Passive & Restart).
    rewrite Rows in RowsAfter, Restart. split; [exact RowsAfter|].
    exists (repeat (LUndo (fiber_id entry)) fuel ++ LUnloaded (fiber_id entry) :: tail).
    split.
    + apply Forall_app. split.
      * apply Forall_forall. intros label At. apply repeat_spec in At as ->. unfold non_reaction; discriminate.
      * constructor; [unfold non_reaction; discriminate|exact Passive].
    + eapply scoped_run_append; [exact (accepted_episode_undos_project _ _ _ _ _ _ _ Removed)|].
      unfold scoped_at in Unloaded. cbn [Scoped.krun]. now rewrite Unloaded.
  - unfold remove_step. destruct (instance_link s instance) as [entry|]; [|discriminate].
    cbn [D.then_check]. destruct (scoped_step s (LRemove (fiber_id entry))) as [k|] eqn:Step; [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst after.
    split; [reflexivity|]. eapply reference_progress; [|exact Step]; unfold non_reaction; discriminate.
Qed.

Fixpoint run_checked s commands :=
  match commands with
  | [] => Some s
  | command :: rest => let? after := (next s command) in run_checked after rest
  end.

Theorem checked_prefix_projects_actual_scoped_run s commands after :
  run_checked s commands = Some after ->
  manifest after = manifest s /\
  exists labels, Forall non_reaction labels /\
    Scoped.krun Nat.eq_dec Sigma (table (manifest s)) (shadow s) labels = Some (shadow after).
Proof.
  revert s; induction commands as [|command rest IH]; intros s; cbn [run_checked].
  - intros Equal; inversion Equal; subst after. split; [reflexivity|now exists []].
  - destruct (next s command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check]. intros Tail.
    apply scoped_prefix_step in Step as [Manifest (head & PassiveHead & ReferenceHead)].
    apply IH in Tail as [Same (suffix & PassiveTail & ReferenceTail)].
    rewrite Manifest in Same, ReferenceTail. split; [assumption|].
    exists (head ++ suffix). split.
    + now apply Forall_app.
    + eapply scoped_run_append; eassumption.
Qed.

Corollary checked_prefix_reaches_upstream_scoped rows commands after :
  run_checked (initial rows) commands = Some after ->
  Scoped.KReachable Nat.eq_dec Sigma (table rows) (shadow after).
Proof.
  intros Run. apply checked_prefix_projects_actual_scoped_run in Run as [_ (labels & _ & Run)]. now exists labels.
Qed.

Corollary accepted_scoped_prefix_is_well_formed_and_hygienic rows commands after :
  run_checked (initial rows) commands = Some after ->
  Preservation.WF (Scoped.key_eq_dec Nat.eq_dec) Sigma
    (Scoped.prog' Nat.eq_dec Sigma (table rows)) (shadow after) /\
  ScopedSafety.SI Nat.eq_dec Sigma (table rows) (shadow after).
Proof.
  intros Checked. apply checked_prefix_reaches_upstream_scoped in Checked.
  split; [now apply Scoped.kwf_reachable | now apply ScopedSafety.si_reachable].
Qed.

Theorem accepted_fault_is_current_pfail s after g :
  next s (D.Fault g) = Some after ->
  exists e entry f accumulator captured definition,
    D.episode_at (direct s) g = Some e /\
    D.episode_definition (direct s) e = Some definition /\
    instance_link s (D.owner_instance e) = Some entry /\
    Calculus.fibers Sigma (shadow s) (fiber_id entry) = Some f /\
    Calculus.life Sigma f = Calculus.Loading Sigma Calculus.PFail accumulator captured /\
    optional_fault_current s e (fiber_id entry) f definition captured = true /\
    scoped_step s (LStep (fiber_id entry)) = Some (shadow after) /\
    Superseded.sstep (Scoped.key_eq_dec Nat.eq_dec) Sigma
      (Scoped.prog' Nat.eq_dec Sigma (table (manifest s))) (shadow s)
      (LStep (fiber_id entry)) = Some (shadow after) /\
    observe_failure after (D.owner_instance e) = Some (failed_capture s (fiber_id entry) captured).
Proof.
  unfold next.
  destruct (D.next (direct s) (D.Fault g)) as [d|]; [|discriminate].
  cbn [D.then_check]. unfold fault_step, generation_link.
  destruct (D.episode_at (direct s) g) as [e|] eqn:Episode; [|discriminate].
  cbn [D.then_check].
  destruct (D.episode_definition (direct s) e) as [definition|] eqn:Defined; [|discriminate].
  cbn [D.then_check]. destruct (instance_link s (D.owner_instance e)) as [entry|] eqn:Linked; [|discriminate].
  cbn [D.then_check].
  destruct (Calculus.fibers Sigma (shadow s) (fiber_id entry)) as [f|] eqn:At; [|discriminate].
  cbn [D.then_check].
  destruct (Calculus.life Sigma f) as [|program acc captured| |] eqn:Life; try discriminate.
  destruct program; try discriminate.
  destruct (Calculus.target_is (Scoped.key_eq_dec Nat.eq_dec) Sigma
    (Scoped.prog' Nat.eq_dec Sigma (table (manifest s))) (shadow s) (fiber_id entry) captured &&
    optional_fault_current s e (fiber_id entry) f definition captured)
    eqn:Admitted; [|discriminate].
  apply andb_true_iff in Admitted as [Current Optional].
  destruct (scoped_step s (LStep (fiber_id entry))) as [k|] eqn:Step; [|discriminate].
  cbn [D.then_check]. intros Equal; inversion Equal; subst after.
  pose proof (F.accepted_scoped_pfail_compatible_with_superseded Nat.eq_dec Sigma (table (manifest s))
    _ _ _ _ _ _ At Life Current Step) as [Superseded Shape].
  exists e, entry, f, acc, captured, definition. repeat split; try assumption.
  unfold observe_failure, instance_link in *.
  cbn [with_shadow with_failed_views instances shadow]. rewrite Linked. cbn [D.then_check].
  rewrite Shape. unfold Calculus.set_life. rewrite fiber_lookup_after_set. reflexivity.
Qed.

Theorem failed_unload_saves_exact_physical_capture s d withdrawn n after f captured :
  Calculus.fibers Sigma withdrawn n = Some f ->
  Calculus.life Sigma f = Calculus.Unloading Sigma [] captured (Some EUser) ->
  finish_unloaded s d withdrawn n = Some after ->
  scoped_at s withdrawn (LUnloaded n) = Some (shadow after) /\
  OF.observe_optional_failed_unloaded Sigma Nat.eq_dec withdrawn (saved_view s) n
    (failed_capture s n captured) = Some (failed_capture s n captured) /\
  saved_view after n = Some (failed_capture s n captured).
Proof.
  intros At Life.
  pose proof (F.scoped_unloaded_records_same_viewfail_capture Nat.eq_dec Sigma (table (manifest s))
    withdrawn (saved_view s) n f captured (Some EUser) At Life) as [Case [Unloaded Saved]].
  unfold finish_unloaded. rewrite Unloaded. cbn [D.then_check ViewFail.vcore].
  unfold Calculus.set_life in *. rewrite fiber_lookup_after_set. cbn [D.then_check Calculus.life].
  rewrite Saved. cbn [D.then_check].
  destruct (OF.observe_optional_failed_unloaded Sigma Nat.eq_dec withdrawn (saved_view s) n
    (failed_capture s n captured)) as [full|] eqn:Observed; [|discriminate].
  cbn [D.then_check]. intros Equal; inversion Equal; subst after.
  split; [exact Case|].
  pose proof (OF.observed_optional_unload_saves_full_view Sigma Nat.eq_dec _ _ _ _ _ Observed)
    as [Exact _]. subst full. split; [reflexivity|].
  unfold saved_view. cbn [finished_views failed_views]. apply D.get_put_same.
Qed.

Theorem required_retry_checks_refreshed_failed_view s ready i entry f proposed owner definition :
  instance_link s i = Some entry ->
  Calculus.fibers Sigma (shadow s) (fiber_id entry) = Some f ->
  Calculus.life Sigma f = Calculus.Inactive Sigma (Some EUser) ->
  D.get (D.instances (direct s)) i = Some owner ->
  D.definition_of (direct s) owner = Some definition ->
  needs_optional definition = false ->
  prepare_begin s i proposed = Some ready ->
  scoped_step s (OReset (fiber_id entry)) = Some (shadow ready) /\
  exists previous,
    saved_view s (fiber_id entry) = Some previous /\
    Calculus.target_is (Scoped.key_eq_dec Nat.eq_dec) Sigma
      (Scoped.prog' Nat.eq_dec Sigma (table (manifest s)))
      (F.failure_check_state Nat.eq_dec Sigma (table (manifest s)) (shadow s) (fiber_id entry) f)
      (fiber_id entry) previous = false.
Proof.
  intros Linked At Life Owner Defined Required. unfold prepare_begin.
  rewrite Linked. cbn [D.then_check]. rewrite At. cbn [D.then_check]. rewrite Life.
  rewrite Owner. cbn [D.then_check]. rewrite Defined. cbn [D.then_check].
  unfold clear_failed_view. rewrite Required.
  destruct (F.refresh_failure_clear Nat.eq_dec Sigma (table (manifest s)) (shadow s)
    (saved_view s) (fiber_id entry) f) as [k|] eqn:Attempt; [|discriminate].
  cbn [D.then_check]. intros Accepted; inversion Accepted; subst ready.
  split.
  - now apply F.refresh_failure_clear_projects in Attempt.
  - apply F.refresh_failure_clear_checks_view in Attempt as (actor & prior & error & _ & _ & Saved & Different).
    now exists prior.
Qed.

Theorem optional_retry_checks_refreshed_full_view s ready i entry f proposed owner definition :
  instance_link s i = Some entry ->
  Calculus.fibers Sigma (shadow s) (fiber_id entry) = Some f ->
  Calculus.life Sigma f = Calculus.Inactive Sigma (Some EUser) ->
  D.get (D.instances (direct s)) i = Some owner ->
  D.definition_of (direct s) owner = Some definition ->
  needs_optional definition = true ->
  prepare_begin s i proposed = Some ready ->
  scoped_step s (OReset (fiber_id entry)) = Some (shadow ready) /\
  exists required optionals projected,
    physical_view s (required_capture definition proposed) = Some required /\
    optional_claims s owner f definition = Some optionals /\
    physical_view s proposed = Some (required ++ O.resolved_optionals optionals) /\
    OF.clear_on_full_snapshot Sigma Nat.eq_dec (shadow s) (saved_view s)
      (fiber_id entry) required optionals = Some projected.
Proof.
  intros Linked At Life Owner Defined Optional. unfold prepare_begin.
  rewrite Linked. cbn [D.then_check]. rewrite At. cbn [D.then_check]. rewrite Life.
  rewrite Owner. cbn [D.then_check]. rewrite Defined. cbn [D.then_check].
  unfold clear_failed_view, refresh_full_failure. rewrite Optional.
  destruct (physical_view s (required_capture definition proposed)) as [required|]; [|discriminate].
  cbn [D.then_check]. destruct (physical_view s proposed) as [full|]; [|discriminate].
  cbn [D.then_check]. destruct (optional_claims s owner f definition) as [optionals|]; [|discriminate].
  cbn [D.then_check]. unfold physical_view_eq.
  destruct (Calculus.view_eq_dec (Scoped.key_eq_dec Nat.eq_dec)
    (required ++ O.resolved_optionals optionals) full) as [<-|]; [|discriminate].
  destruct (OF.scoped_full_failure_clear Sigma Nat.eq_dec (table (manifest s)) (shadow s)
    (saved_view s) (fiber_id entry) required optionals) as [k|] eqn:Attempt; [|discriminate].
  cbn [D.then_check]. intros Accepted; inversion Accepted; subst ready.
  apply OF.scoped_full_failure_clear_projects in Attempt as [Reset [projected Clear]].
  split; [exact Reset|]. now exists required, optionals, projected.
Qed.

Corollary optional_retry_requires_changed_saved_capture s ready i entry f proposed owner definition prior :
  instance_link s i = Some entry ->
  Calculus.fibers Sigma (shadow s) (fiber_id entry) = Some f ->
  Calculus.life Sigma f = Calculus.Inactive Sigma (Some EUser) ->
  Calculus.disposed Sigma f = false ->
  D.get (D.instances (direct s)) i = Some owner ->
  D.definition_of (direct s) owner = Some definition ->
  needs_optional definition = true ->
  saved_view s (fiber_id entry) = Some prior ->
  prepare_begin s i proposed = Some ready ->
  exists full, physical_view s proposed = Some full /\ prior <> full.
Proof.
  intros Link At Failed Wanted Owner Defined Optional Saved Ready.
  pose proof (optional_retry_checks_refreshed_full_view _ _ _ _ _ _ _ _
    Link At Failed Owner Defined Optional Ready) as (_ & required & optionals & projected & _ & _ & Full & Cleared).
  assert (Valid : O.snapshot_valid Sigma (shadow s) required optionals = true).
  { unfold OF.clear_on_full_snapshot in Cleared.
    destruct (O.snapshot_valid Sigma (shadow s) required optionals); [reflexivity|discriminate]. }
  exists (required ++ O.resolved_optionals optionals). split; [exact Full|].
  apply (proj1 (OF.checked_full_view_retry_iff Sigma Nat.eq_dec _ _ _ _ _ _ _ _
    At Failed Wanted Saved Valid)). now exists projected.
Qed.

End DirectScopedBegin.
