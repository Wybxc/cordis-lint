(** A constructive Scoped shadow for the required-view lifecycle fragment.
    Its fixed body rows describe the observed Provide/Spawn order. Teardown
    withdraws those exact provisions and defers spawn undo until its child
    is absent. Terminal failures use the pinned ViewFail metadata and
    reset guard. Direct validation is independent from reference transitions. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
From Cordis Require Import Service Calculus Preservation.
From CordisKeys Require Import Scoped ScopedSafety.
From CordisErr Require Import ViewFail.
Require ScopedFailureLabels.
Require Import Extract ScopedSelection DirectLifecycle.
Import ListNotations.

Module DirectScopedBegin.
Module D := DirectReplay.
Module F := ScopedFailureLabels.ScopedFailure.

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
  @Scoped.mkX nat Sigma Alias (map to_dep (D.requirements d)) (private_keys d) (public_keys d)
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
  failed_views : D.Map (@Calculus.View Key)
}.

Definition initial rows :=
  state rows D.initial (@Calculus.init Key Sigma Instance) [] [] [].
Definition scoped_step s :=
  Scoped.kstep Nat.eq_dec Sigma (table (manifest s)) (shadow s).
Definition with_failed_views s d k failures := state (manifest s) d k (instances s) (bindings s) failures.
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
  state (manifest s) d k (instances s) (D.put (bindings s) g (D.put old name pid)) (failed_views s).
Definition bind_instance s d k i entry :=
  state (manifest s) d k (D.put (instances s) i entry) (bindings s) (failed_views s).

Definition observe s i :=
  let? entry := (instance_link s i) in
  let? f := (Calculus.fibers Sigma (shadow s) (fiber_id entry)) in
  Some ((fiber_id entry, Scoped.scope (Calculus.comp Sigma f)), Calculus.view_of Sigma (Calculus.life Sigma f)).

Definition observe_failure s i : option (@Calculus.View Key) :=
  let? entry := (instance_link s i) in
  let? f := (Calculus.fibers Sigma (shadow s) (fiber_id entry)) in
  match Calculus.life Sigma f with
  | Calculus.Unloading _ _ captured (Some EUser) => Some captured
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
      forallb (fun d => negb (D.optional d)) (D.requirements reported)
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

Definition begin_step s d instance captured :=
  let? entry := (instance_link s instance) in
  let n := fiber_id entry in
  let? f := (Calculus.fibers Sigma (shadow s) n) in
  if own_scope_matches s instance entry f then
    let? view := (check_begin s captured f) in
    let? k := (scoped_step s (LBegin n)) in
    Some (with_shadow s d k)
  else None.

Definition prepare_begin s i :=
  let? entry := (instance_link s i) in
  let n := fiber_id entry in
  let? f := (Calculus.fibers Sigma (shadow s) n) in
  match Calculus.life Sigma f with
  | Calculus.Inactive _ (Some EUser) =>
      let? k := (F.refresh_failure_clear Nat.eq_dec Sigma (table (manifest s)) (shadow s) (saved_view s) n f) in
      Some (without_failure s (direct s) k n)
  | _ => Some s
  end.

Definition begin_with_failure_step s d i captured :=
  let? ready := (prepare_begin s i) in begin_step ready d i captured.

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

Definition request_step s d instance which :=
  match which with
  | D.Restart =>
      let? entry := (instance_link s instance) in
      let n := fiber_id entry in
      let? f := (Calculus.fibers Sigma (shadow s) n) in
      match Calculus.life Sigma f with
      | Calculus.Inactive _ (Some EUser) =>
          let? k := (scoped_step s (OReset n)) in Some (without_failure s d k n)
      | Calculus.Unloading _ _ _ (Some EUser) => None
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

Definition fault_step s d g :=
  let? entry := (generation_link s g) in
  let n := fiber_id entry in
  let? f := (Calculus.fibers Sigma (shadow s) n) in
  match Calculus.life Sigma f with
  | Calculus.Loading _ Calculus.PFail _ captured =>
      if Calculus.target_is (Scoped.key_eq_dec Nat.eq_dec) Sigma
        (Scoped.prog' Nat.eq_dec Sigma (table (manifest s))) (shadow s) n captured then
        let? k := (scoped_step s (LStep n)) in Some (with_shadow s d k)
      else None
  | _ => None
  end.

Definition failed_close_current s e captured :=
  match D.instance_of (direct s) e with
  | Some x =>
      match D.failed_view x with
      | Some saved =>
          D.eq_view saved (D.view e) &&
          match physical_view s saved with
          | Some view =>
              if Calculus.view_eq_dec (Scoped.key_eq_dec Nat.eq_dec) view captured then true else false
          | None => false
          end
      | None => false
      end
  | None => false
  end.

Definition close_episode_step s (k : Shadow) e n (f : Fiber) :=
  match Calculus.life Sigma f with
  | Calculus.Unloading _ _ captured (Some EUser) =>
      D.guarded (failed_close_current s e captured) k
  | _ =>
      let? label := (close_label e f n) in scoped_at s k label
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
      let? captured := (ViewFail.fview Sigma annotated n) in
      Some (with_failed_views s d k (D.put (failed_views s) n captured))
  | Calculus.Inactive _ None => Some (without_failure s d k n)
  | _ => None
  end.

Definition finish_step s d g :=
  let? e := (D.episode_at (direct s) g) in
  let? entry := (instance_link s (D.owner_instance e)) in
  let? f := (Calculus.fibers Sigma (shadow s) (fiber_id entry)) in
  let fuel := length (Calculus.acc_of Sigma (Calculus.life Sigma f)) in
  let? withdrawn := (undo_episode s g entry (shadow s) (D.staged e) fuel) in
  finish_unloaded s d withdrawn (fiber_id entry).

Definition remove_step s d instance :=
  let? entry := (instance_link s instance) in
  let? k := (scoped_step s (LRemove (fiber_id entry))) in
  Some (state (manifest s) d k (D.drop (instances s) instance) (bindings s)
    (D.drop (failed_views s) (fiber_id entry))).

Definition next s command :=
  let? d := (D.next (direct s) command) in
  match command with
  | D.Declare c reported => D.guarded (declarations_match s c reported) (with_direct s d)
  | D.Root instance component slot => root_step s d instance component slot
  | D.Begin instance _ captured => begin_with_failure_step s d instance captured
  | D.Provide g name _ => stage_step s d g name
  | D.Spawn g instance component slot => spawn_step s d g instance component slot
  | D.Publish g => publish_step s d g
  | D.Request i which => request_step s d i which
  | D.Close g _ => close_step s d g
  | D.Finish g => finish_step s d g
  | D.Remove i => remove_step s d i
  | D.Effect _ | D.EffectEnd _ _ | D.Own _ _ _ | D.StartingEvent _ | D.StartupDone _ |
    D.Route _ _ _ _ _ _ | D.Select _ _ _ _ | D.CallEvent _ _ _ _ _ _ | D.RouteEnd _ _ |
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

Lemma prepare_begin_preserves_projection s i ready :
  prepare_begin s i = Some ready ->
  manifest ready = manifest s /\
    direct ready = direct s /\
     instances ready = instances s /\
    bindings ready = bindings s /\
     (ready = s \/
    exists entry f,
    instance_link s i = Some entry /\
       Calculus.fibers Sigma (shadow s) (fiber_id entry) = Some f /\
       Calculus.life Sigma f = Calculus.Inactive Sigma (Some EUser) /\
       F.refresh_failure_clear Nat.eq_dec Sigma (table (manifest s)) (shadow s)
      (saved_view s) (fiber_id entry) f = Some (shadow ready)).
Proof.
  unfold prepare_begin.
  destruct (instance_link s i) as [entry|] eqn:Linked; [|discriminate].
  cbn [D.then_check].
  destruct (Calculus.fibers Sigma (shadow s) (fiber_id entry)) as [f|] eqn:Fiber; [|discriminate].
  cbn [D.then_check].
  destruct (Calculus.life Sigma f) as [[error|]| | |] eqn:Life;
    try solve [intros Equal; inversion Equal; subst ready; repeat split; try reflexivity; now left].
  destruct error; try solve [intros Equal; inversion Equal; subst ready; repeat split; try reflexivity; now left].
  destruct (F.refresh_failure_clear Nat.eq_dec Sigma (table (manifest s)) (shadow s)
    (saved_view s) (fiber_id entry) f) as [k|] eqn:Reset; [|discriminate].
  cbn [D.then_check]. intros Equal; inversion Equal; subst ready.
  cbn [without_failure with_failed_views manifest direct instances bindings shadow].
  repeat split; try reflexivity. right. exists entry, f. repeat split; try assumption; reflexivity.
Qed.

Lemma same_capture_maps_preserve_view s t captured :
  direct s = direct t -> instances s = instances t -> bindings s = bindings t ->
  physical_view s captured = physical_view t captured.
Proof.
  destruct s, t; cbn; intros; subst. reflexivity.
Qed.

Theorem accepted_begin_commits_exact_scoped_view s after i g captured :
  next s (D.Begin i g captured) = Some after ->
  exists x d entry placement view ready,
    D.get (D.instances (direct s)) i = Some x /\
       D.definition_of (direct s) x = Some d /\
       D.compute_view (direct s) x = Some captured /\
       D.scoped_location (direct s) x = Some placement /\
       D.get (D.episodes (direct after)) g = Some (D.new_episode i captured (D.max_effects d)) /\
       instance_link s i = Some entry /\
       physical_view s captured = Some view /\
       prepare_begin s i = Some ready /\
       scoped_step ready (LBegin (fiber_id entry)) = Some (shadow after) /\
       observe after i = Some ((fiber_id entry, map scoped_segment placement), view).
Proof.
  unfold next.
  destruct (D.next (direct s) (D.Begin i g captured)) as [base_after|] eqn:Direct; [|discriminate].
  cbn [D.then_check]. unfold begin_with_failure_step.
  destruct (prepare_begin s i) as [ready|] eqn:Ready; [|discriminate].
  cbn [D.then_check].
  pose proof (prepare_begin_preserves_projection _ _ _ Ready) as (_ & SameDirect & SameInstances & SameBindings & _).
  unfold begin_step.
  destruct (instance_link ready i) as [entry|] eqn:Linked; [|discriminate].
  cbn [D.then_check].
  destruct (Calculus.fibers Sigma (shadow ready) (fiber_id entry)) as [f|] eqn:Fiber; [|discriminate].
  cbn [D.then_check].
  destruct (own_scope_matches ready i entry f) eqn:Scope; [|discriminate].
  destruct (check_begin ready captured f) as [view|] eqn:Checked; [|discriminate].
  cbn [D.then_check].
  pose proof (physical_begin_check_proves_scoped_execution _ _ _ _ _ Fiber Checked)
    as (Projected & k & f' & Stepped & Result & Committed & SameScope).
  rewrite Stepped. cbn [D.then_check]. intros Equal; inversion Equal; subst after.
  apply D.begin_uses_recomputed_view in Direct as (x & d & At & Decl & Capture & _ & Episode).
  apply scope_check_proves_paths in Scope as (owner & path & Located & Placement & Recorded & Scope).
  rewrite SameDirect in Located, Placement.
  assert (Same : owner = x) by congruence. subst owner.
  rewrite (same_capture_maps_preserve_view _ _ _ SameDirect SameInstances SameBindings) in Projected.
  exists x, d, entry, path, view, ready. repeat split; try assumption.
  - unfold instance_link in *. now rewrite <- SameInstances.
  - unfold observe.
    change ((let? entry' := (instance_link ready i) in
      let? installed := (Calculus.fibers Sigma k (fiber_id entry')) in
      Some ((fiber_id entry', Scoped.scope (Calculus.comp Sigma installed)),
        Calculus.view_of Sigma (Calculus.life Sigma installed))) =
      Some ((fiber_id entry, map scoped_segment path), view)).
    rewrite Linked. cbn [D.then_check]. rewrite Result.
    cbn [D.then_check]. now rewrite Committed, SameScope, <- Scope, <- Recorded.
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

Lemma actual_close_rewrites_only_life s (k after : Shadow) e n f label :
  Calculus.fibers Sigma k n = Some f ->
  close_label e f n = Some label ->
  scoped_at s k label = Some after ->
  exists acc captured,
    after = Calculus.set_life Sigma k n f (Calculus.Unloading Sigma acc captured None) /\
    Calculus.view_of Sigma (Calculus.life Sigma f) = captured.
Proof.
  intros At Chosen Step. unfold close_label in Chosen.
  destruct (D.retire e && negb (Calculus.disposed Sigma f)) eqn:Forced.
  - apply andb_true_iff in Forced as [_ Wanted]. apply negb_true_iff in Wanted.
    injection Chosen as <-. unfold scoped_at in Step.
    cbn [Scoped.kstep Scoped.klab Calculus.step] in Step. rewrite At, Wanted in Step.
    destruct (Calculus.life Sigma f) as [|program acc captured|acc captured|] eqn:Life; try discriminate;
      inversion Step; subst after; exists acc, captured; auto.
  - destruct (Calculus.life Sigma f) as [|program acc captured|acc captured|] eqn:Life; try discriminate;
      injection Chosen as <-; unfold scoped_at in Step; cbn [Scoped.kstep] in Step; rewrite At in Step.
    all: match type of Step with
         | (if ?fresh then _ else _) = _ => destruct fresh in Step
         end.
    all: cbn [Calculus.step] in Step; try rewrite At in Step; try rewrite Life in Step.
    all: try match type of Step with
         | (if ?current then _ else _) = _ => destruct current in Step; [discriminate|]
         end.
    all: inversion Step; subst after; exists acc, captured; auto.
Qed.

Theorem actual_close_keeps_physical_pids_and_hides_owner s (k after : Shadow) e n f label :
  Calculus.fibers Sigma k n = Some f ->
  close_label e f n = Some label ->
  scoped_at s k label = Some after ->
  (forall key, Calculus.binds Sigma after key = Calculus.binds Sigma k key) /\
  (forall key binding, Calculus.binds Sigma k key = Some binding ->
    Calculus.owner Sigma binding = n -> Calculus.visible Sigma after key = None) /\
  (forall key, Calculus.visible Sigma k key = None -> Calculus.visible Sigma after key = None).
Proof.
  intros At Chosen Step.
  apply (actual_close_rewrites_only_life _ _ _ _ _ _ _ At Chosen) in Step as (acc & captured & -> & _).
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
       failed_close_current s e captured = true) \/
  (exists label, close_label e f n = Some label /\
    scoped_at s k label = Some after).
Proof.
  unfold close_episode_step.
  destruct (Calculus.life Sigma f) as [| | |acc captured [err|]] eqn:Life.
  all: try solve [
    destruct (close_label e f n) as [label|] eqn:Label; [|discriminate];
    cbn [D.then_check]; intros Step; right; eauto].
  destruct err.
  all: try solve [
    destruct (close_label e f n) as [label|] eqn:Label; [|discriminate];
    cbn [D.then_check]; intros Step; right; eauto].
  intros Accepted. apply D.guarded_accept in Accepted as [Current ->].
  left. split; [reflexivity|]. exists acc, captured; auto.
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
      * constructor; [|exact Passive]. unfold close_label in Label.
        destruct (D.retire e && negb (Calculus.disposed Sigma f));
          [injection Label as <-|destruct (Calculus.life Sigma f); try discriminate; injection Label as <-];
          unfold non_reaction; discriminate.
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
  - exact (actual_close_keeps_physical_pids_and_hides_owner _ _ _ _ _ _ _ At Label Step).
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

Lemma prepare_begin_projects_scoped_run s i ready :
  prepare_begin s i = Some ready ->
  manifest ready = manifest s /\
  exists labels, Forall non_reaction labels /\
    Scoped.krun Nat.eq_dec Sigma (table (manifest s)) (shadow s) labels = Some (shadow ready).
Proof.
  intros Ready. apply prepare_begin_preserves_projection in Ready as (Rows & _ & _ & _ & Step).
  split; [exact Rows|].
  destruct Step as [-> | (entry & f & _ & _ & _ & Cleared)].
  - now exists [].
  - apply F.refresh_failure_clear_projects in Cleared.
    eapply reference_progress; [|exact Cleared]. unfold non_reaction; discriminate.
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
    cbn [D.then_check]. intros Equal; inversion Equal; subst after; auto.
  - intros Equal; inversion Equal; subst after; auto.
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
      destruct (scoped_step s (OReset (fiber_id entry))) as [k|] eqn:Reset; [|discriminate].
      cbn [D.then_check]. intros Equal; inversion Equal; subst after. split; [reflexivity|].
      eapply reference_progress; [|exact Reset]. unfold non_reaction; discriminate.
    + destruct (instance_link s instance) as [entry|]; [|discriminate].
      cbn [D.then_check]. destruct (scoped_step s (ODispose (fiber_id entry))) as [k|] eqn:Step; [|discriminate].
      cbn [D.then_check]. intros Equal; inversion Equal; subst after.
      split; [reflexivity|]. eapply reference_progress; [|exact Step]; unfold non_reaction; discriminate.
  - unfold begin_with_failure_step.
    destruct (prepare_begin s instance) as [ready|] eqn:Prepared; [|discriminate].
    cbn [D.then_check].
    apply prepare_begin_projects_scoped_run in Prepared as (Rows & head & Safe & Reset).
    unfold begin_step. destruct (instance_link ready instance) as [entry|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.fibers Sigma (shadow ready) (fiber_id entry)) as [f|]; [|discriminate].
    cbn [D.then_check]. destruct (own_scope_matches ready instance entry f); [|discriminate].
    destruct (check_begin ready captured f); [|discriminate]. cbn [D.then_check].
    destruct (scoped_step ready (LBegin (fiber_id entry))) as [k|] eqn:Step; [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst after.
    split; [exact Rows|]. exists (head ++ [LBegin (fiber_id entry)]). split.
    + apply Forall_app. split; [exact Safe|]. repeat constructor. unfold non_reaction; discriminate.
    + eapply scoped_run_append; [exact Reset|].
      unfold scoped_step in Step. rewrite Rows in Step. cbn [Scoped.krun]. now rewrite Step.
  - unfold stage_step. destruct (generation_link s generation) as [entry|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.fibers Sigma (shadow s) (fiber_id entry)) as [f|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.life Sigma f) as [|program acc view| |]; try discriminate.
    destruct program; try discriminate.
    destruct (Scoped.key_eq_dec Nat.eq_dec (scope_path entry, service) k); [|discriminate].
    destruct (scoped_step s (LStep (fiber_id entry))) as [after_step|] eqn:Step; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.binds Sigma after_step (scope_path entry, service)); [|discriminate].
    cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [_ ->].
    split; [reflexivity|]. eapply reference_progress; [|exact Step]; unfold non_reaction; discriminate.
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
  - unfold fault_step. destruct (generation_link s generation) as [entry|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.fibers Sigma (shadow s) (fiber_id entry)) as [f|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.life Sigma f) as [|program acc view| |]; try discriminate.
    destruct program; try discriminate.
    destruct (Calculus.target_is (Scoped.key_eq_dec Nat.eq_dec) Sigma
      (Scoped.prog' Nat.eq_dec Sigma (table (manifest s))) (shadow s) (fiber_id entry) view); [|discriminate].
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
    intros Finished. apply finish_unloaded_projects_scoped in Finished as [Rows Unloaded].
    split; [exact Rows|].
    exists (repeat (LUndo (fiber_id entry)) fuel ++ [LUnloaded (fiber_id entry)]).
    split.
    + apply Forall_app. split.
      * apply Forall_forall. intros label At. apply repeat_spec in At as ->. unfold non_reaction; discriminate.
      * repeat constructor. unfold non_reaction; discriminate.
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
  exists e entry f accumulator captured,
    D.episode_at (direct s) g = Some e /\
    instance_link s (D.owner_instance e) = Some entry /\
    Calculus.fibers Sigma (shadow s) (fiber_id entry) = Some f /\
    Calculus.life Sigma f = Calculus.Loading Sigma Calculus.PFail accumulator captured /\
    scoped_step s (LStep (fiber_id entry)) = Some (shadow after) /\
    Superseded.sstep (Scoped.key_eq_dec Nat.eq_dec) Sigma
      (Scoped.prog' Nat.eq_dec Sigma (table (manifest s))) (shadow s)
      (LStep (fiber_id entry)) = Some (shadow after) /\
    observe_failure after (D.owner_instance e) = Some captured.
Proof.
  unfold next.
  destruct (D.next (direct s) (D.Fault g)) as [d|]; [|discriminate].
  cbn [D.then_check]. unfold fault_step, generation_link.
  destruct (D.episode_at (direct s) g) as [e|] eqn:Episode; [|discriminate].
  cbn [D.then_check].
  destruct (instance_link s (D.owner_instance e)) as [entry|] eqn:Linked; [|discriminate].
  cbn [D.then_check].
  destruct (Calculus.fibers Sigma (shadow s) (fiber_id entry)) as [f|] eqn:At; [|discriminate].
  cbn [D.then_check].
  destruct (Calculus.life Sigma f) as [|program acc captured| |] eqn:Life; try discriminate.
  destruct program; try discriminate.
  destruct (Calculus.target_is (Scoped.key_eq_dec Nat.eq_dec) Sigma
    (Scoped.prog' Nat.eq_dec Sigma (table (manifest s))) (shadow s) (fiber_id entry) captured)
    eqn:Current; [|discriminate].
  destruct (scoped_step s (LStep (fiber_id entry))) as [k|] eqn:Step; [|discriminate].
  cbn [D.then_check]. intros Equal; inversion Equal; subst after.
  pose proof (F.accepted_scoped_pfail_compatible_with_superseded Nat.eq_dec Sigma (table (manifest s))
    _ _ _ _ _ _ At Life Current Step) as [Superseded Shape].
  exists e, entry, f, acc, captured. repeat split; try assumption.
  unfold observe_failure, instance_link in *.
  cbn [with_shadow with_failed_views instances shadow]. rewrite Linked. cbn [D.then_check].
  rewrite Shape. unfold Calculus.set_life. rewrite fiber_lookup_after_set. reflexivity.
Qed.

Theorem failed_unload_saves_exact_physical_capture s d withdrawn n after f captured :
  Calculus.fibers Sigma withdrawn n = Some f ->
  Calculus.life Sigma f = Calculus.Unloading Sigma [] captured (Some EUser) ->
  finish_unloaded s d withdrawn n = Some after ->
  scoped_at s withdrawn (LUnloaded n) = Some (shadow after) /\
  saved_view after n = Some captured.
Proof.
  intros At Life.
  pose proof (F.scoped_unloaded_records_same_viewfail_capture Nat.eq_dec Sigma (table (manifest s))
    withdrawn (saved_view s) n f captured (Some EUser) At Life) as [Case [Unloaded Saved]].
  unfold finish_unloaded. rewrite Unloaded. cbn [D.then_check ViewFail.vcore].
  unfold Calculus.set_life in *. rewrite fiber_lookup_after_set. cbn [D.then_check Calculus.life].
  rewrite Saved. cbn [D.then_check]. intros Equal; inversion Equal; subst after.
  split; [exact Case|].
  unfold saved_view. cbn [with_failed_views failed_views]. apply D.get_put_same.
Qed.

Theorem implicit_retry_checks_refreshed_failed_view s ready i entry f :
  instance_link s i = Some entry ->
  Calculus.fibers Sigma (shadow s) (fiber_id entry) = Some f ->
  Calculus.life Sigma f = Calculus.Inactive Sigma (Some EUser) ->
  prepare_begin s i = Some ready ->
  scoped_step s (OReset (fiber_id entry)) = Some (shadow ready) /\
  exists previous,
    saved_view s (fiber_id entry) = Some previous /\
    Calculus.target_is (Scoped.key_eq_dec Nat.eq_dec) Sigma
      (Scoped.prog' Nat.eq_dec Sigma (table (manifest s)))
      (F.failure_check_state Nat.eq_dec Sigma (table (manifest s)) (shadow s) (fiber_id entry) f)
      (fiber_id entry) previous = false.
Proof.
  intros Linked At Life. unfold prepare_begin.
  rewrite Linked. cbn [D.then_check]. rewrite At. cbn [D.then_check]. rewrite Life.
  destruct (F.refresh_failure_clear Nat.eq_dec Sigma (table (manifest s)) (shadow s)
    (saved_view s) (fiber_id entry) f) as [k|] eqn:Attempt; [|discriminate].
  cbn [D.then_check]. intros Accepted; inversion Accepted; subst ready.
  split.
  - now apply F.refresh_failure_clear_projects in Attempt.
  - apply F.refresh_failure_clear_checks_view in Attempt as (actor & prior & error & _ & _ & Saved & Different).
    now exists prior.
Qed.

End DirectScopedBegin.
