(** A constructive Scoped shadow for the required-view startup fragment.
    Its fixed body rows describe only the observed Provide/Spawn order.
    Direct validation is independent from the reference transitions. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
From Cordis Require Import Service Calculus.
From CordisKeys Require Import Scoped.
Require Import Extract ScopedSelection DirectLifecycle.
Import ListNotations.

Module DirectScopedBegin.
Module D := DirectReplay.

Local Notation "'let?' x ':=' value 'in' body" :=
  (D.then_check value (fun x => body))
  (at level 10, x name, value at level 100, body at level 200).

Inductive BodyEffect := Stage (name : nat) | Child (component : nat).
Record Row := row { declaration : D.Declaration; body : list BodyEffect }.
Inductive Alias := ChildBase (component : nat) | RootAlias (component root : nat).
Definition source alias := match alias with ChildBase c | RootAlias c _ => c end.
Definition root_slot alias := match alias with ChildBase _ => 0 | RootAlias _ root => root end.

Local Abbreviation Sigma := reference_service.
Local Abbreviation Key := (Scoped.Key (N := nat)).
Local Abbreviation Instance := (Scoped.XC (N := nat) (C := Alias)).
Local Abbreviation Shadow := (@Calculus.State Key Sigma Instance).
Local Abbreviation Fiber := (@Calculus.Fiber Key Sigma Instance).
Local Abbreviation Manifest := (D.Map Row).

Fixpoint compile (effects : list BodyEffect) : @Calculus.Prog nat Sigma Alias :=
  match effects with
  | [] => PDone
  | Stage name :: rest => PProvide (Σ := Sigma) name (initial_entries []) (compile rest)
  | Child component :: rest => PSpawn (ChildBase component) (compile rest)
  end.

Definition default_row := row (D.declaration 0 [] [] []) [].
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
    (rank d) (compile (body r)) [] (root_slot alias).

Record Link := link {
  fiber_id : nat;
  scope_path : Scoped.Scope
}.
Record State := state {
  manifest : Manifest;
  direct : D.State;
  shadow : Shadow;
  instances : D.Map Link;
  bindings : D.Map (D.Map nat)
}.

Definition initial rows :=
  state rows D.initial (@Calculus.init Key Sigma Instance) [] [].
Definition scoped_step s :=
  Scoped.kstep Nat.eq_dec Sigma (table (manifest s)) (shadow s).
Definition with_shadow s d k := state (manifest s) d k (instances s) (bindings s).
Definition with_direct s d := with_shadow s d (shadow s).

Definition instance_link s i := D.get (instances s) i.
Definition generation_link s g :=
  let? e := (D.episode_at (direct s) g) in instance_link s (D.owner_instance e).
Definition binding_pid s g name :=
  let? pids := (D.get (bindings s) g) in D.get pids name.
Definition bind_pid s d k g name pid :=
  let old := match D.get (bindings s) g with Some pids => pids | None => [] end in
  state (manifest s) d k (instances s) (D.put (bindings s) g (D.put old name pid)).
Definition bind_instance s d k i entry :=
  state (manifest s) d k (D.put (instances s) i entry) (bindings s).

Definition observe s i :=
  let? entry := (instance_link s i) in
  let? f := (Calculus.fibers Sigma (shadow s) (fiber_id entry)) in
  Some ((fiber_id entry, Scoped.scope (Calculus.comp Sigma f)), Calculus.view_of Sigma (Calculus.life Sigma f)).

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

Definition next s command :=
  let? d := (D.next (direct s) command) in
  match command with
  | D.Declare c reported => D.guarded (declarations_match s c reported) (with_direct s d)
  | D.Root instance component slot => root_step s d instance component slot
  | D.Begin instance _ captured => begin_step s d instance captured
  | D.Provide g name _ => stage_step s d g name
  | D.Spawn g instance component slot => spawn_step s d g instance component slot
  | D.Publish g => publish_step s d g
  | D.Effect _ | D.EffectEnd _ _ | D.Own _ _ _ | D.StartingEvent _ | D.StartupDone _ |
    D.RoutingComplete => Some (with_direct s d)
  | _ => None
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

Theorem accepted_begin_commits_exact_scoped_view s after i g captured :
  next s (D.Begin i g captured) = Some after ->
  exists x d entry placement view,
    D.get (D.instances (direct s)) i = Some x /\
    D.definition_of (direct s) x = Some d /\
    D.compute_view (direct s) x = Some captured /\
    D.scoped_location (direct s) x = Some placement /\
    D.get (D.episodes (direct after)) g = Some (D.new_episode i captured (D.max_effects d)) /\
    instance_link s i = Some entry /\
    physical_view s captured = Some view /\
    scoped_step s (LBegin (fiber_id entry)) = Some (shadow after) /\
    observe after i = Some ((fiber_id entry, map scoped_segment placement), view).
Proof.
  unfold next.
  destruct (D.next (direct s) (D.Begin i g captured)) as [base_after|] eqn:Direct; [|discriminate].
  cbn [D.then_check]. unfold begin_step.
  destruct (instance_link s i) as [entry|] eqn:Linked; [|discriminate].
  cbn [D.then_check].
  destruct (Calculus.fibers Sigma (shadow s) (fiber_id entry)) as [f|] eqn:Fiber; [|discriminate].
  cbn [D.then_check].
  destruct (own_scope_matches s i entry f) eqn:Scope; [|discriminate].
  destruct (check_begin s captured f) as [view|] eqn:Checked; [|discriminate].
  cbn [D.then_check].
  pose proof (physical_begin_check_proves_scoped_execution _ _ _ _ _ Fiber Checked)
    as (Projected & k & f' & Stepped & Result & Committed & SameScope).
  rewrite Stepped. cbn [D.then_check]. intros Equal; inversion Equal; subst after.
  apply D.begin_uses_recomputed_view in Direct as (x & d & At & Decl & Capture & _ & Episode).
  apply scope_check_proves_paths in Scope as (owner & path & Located & Placement & Recorded & Scope).
  assert (Same : owner = x) by congruence. subst owner.
  exists x, d, entry, path, view. repeat split; try assumption.
  unfold observe.
  change ((let? entry' := (instance_link s i) in
    let? installed := (Calculus.fibers Sigma k (fiber_id entry')) in
    Some ((fiber_id entry', Scoped.scope (Calculus.comp Sigma installed)),
      Calculus.view_of Sigma (Calculus.life Sigma installed))) =
    Some ((fiber_id entry, map scoped_segment path), view)).
  rewrite Linked. cbn [D.then_check]. rewrite Result.
  cbn [D.then_check]. now rewrite Committed, SameScope, <- Scope, <- Recorded.
Qed.

Lemma reference_progress s (label : Calculus.Label) target :
  scoped_step s label = Some target ->
  exists labels, Scoped.krun Nat.eq_dec Sigma (table (manifest s)) (shadow s) labels = Some target.
Proof. unfold scoped_step; intros Step; exists [label]; cbn [Scoped.krun]; now rewrite Step. Qed.

Lemma scoped_prefix_step s command after :
  next s command = Some after ->
  manifest after = manifest s /\
  exists labels, Scoped.krun Nat.eq_dec Sigma (table (manifest s)) (shadow s) labels = Some (shadow after).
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
    split; [reflexivity|]. eapply reference_progress; exact Step.
  - unfold begin_step. destruct (instance_link s instance) as [entry|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.fibers Sigma (shadow s) (fiber_id entry)) as [f|]; [|discriminate].
    cbn [D.then_check]. destruct (own_scope_matches s instance entry f); [|discriminate].
    destruct (check_begin s captured f); [|discriminate]. cbn [D.then_check].
    destruct (scoped_step s (LBegin (fiber_id entry))) as [k|] eqn:Step; [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst after.
    split; [reflexivity|]. eapply reference_progress; exact Step.
  - unfold stage_step. destruct (generation_link s generation) as [entry|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.fibers Sigma (shadow s) (fiber_id entry)) as [f|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.life Sigma f) as [|program acc view| |]; try discriminate.
    destruct program; try discriminate.
    destruct (Scoped.key_eq_dec Nat.eq_dec (scope_path entry, service) k); [|discriminate].
    destruct (scoped_step s (LStep (fiber_id entry))) as [after_step|] eqn:Step; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.binds Sigma after_step (scope_path entry, service)); [|discriminate].
    cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [_ ->].
    split; [reflexivity|]. eapply reference_progress; exact Step.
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
    split; [reflexivity|]. eapply reference_progress; exact Step.
  - unfold publish_step. destruct (generation_link s generation) as [entry|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.fibers Sigma (shadow s) (fiber_id entry)) as [f|]; [|discriminate].
    cbn [D.then_check]. destruct (Calculus.life Sigma f) as [|program acc view| |]; try discriminate.
    destruct program; try discriminate.
    destruct (scoped_step s (LStep (fiber_id entry))) as [after_step|] eqn:Step; [|discriminate].
    cbn [D.then_check]. intros Equal; inversion Equal; subst after.
    split; [reflexivity|]. eapply reference_progress; exact Step.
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

Fixpoint run_checked s commands :=
  match commands with
  | [] => Some s
  | command :: rest => let? after := (next s command) in run_checked after rest
  end.

Theorem checked_prefix_projects_actual_scoped_run s commands after :
  run_checked s commands = Some after ->
  manifest after = manifest s /\
  exists labels, Scoped.krun Nat.eq_dec Sigma (table (manifest s)) (shadow s) labels = Some (shadow after).
Proof.
  revert s; induction commands as [|command rest IH]; intros s; cbn [run_checked].
  - intros Equal; inversion Equal; subst after. split; [reflexivity|now exists []].
  - destruct (next s command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check]. intros Tail.
    apply scoped_prefix_step in Step as [Manifest [head ReferenceHead]].
    apply IH in Tail as [Same [suffix ReferenceTail]].
    rewrite Manifest in Same, ReferenceTail. split; [assumption|].
    exists (head ++ suffix). eapply scoped_run_append; eassumption.
Qed.

Corollary checked_prefix_reaches_upstream_scoped rows commands after :
  run_checked (initial rows) commands = Some after ->
  Scoped.KReachable Nat.eq_dec Sigma (table rows) (shadow after).
Proof.
  intros Run. apply checked_prefix_projects_actual_scoped_run in Run as [_ Run]. exact Run.
Qed.

End DirectScopedBegin.
