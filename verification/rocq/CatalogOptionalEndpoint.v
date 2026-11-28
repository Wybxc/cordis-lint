From Stdlib Require Import List Bool PeanoNat.
From Cordis Require Import Service Calculus SpawnConf Ext.Optional.
From CordisKeys Require Import Scoped ScopedSpawn.
Require Import Extract.
Require CatalogRunTransport CatalogEndpointAgreement DirectScopedEndpoint DirectScopedPremises ScopedOptionalLabels.
Import ListNotations.

Module CatalogOptional.
Section Observation.
Context {K C : Type} (Sigma : Service).
Local Abbreviation State := (@Calculus.State K Sigma C).
Local Abbreviation Fiber := (@Calculus.Fiber K Sigma C).
Local Abbreviation Binding := (@Calculus.Binding Sigma).
Definition has_value {A} (v : option A) := match v with Some _ => true | None => false end.
Definition visible_at (s : State) k := has_value (visible Sigma s k).

Lemma matched_owner_visible (left right : State) lroot rroot key :
  RootInj Sigma rroot right ->
  (forall n (f : Fiber), fibers Sigma left n = Some f -> exists x, CN Sigma lroot left n x) ->
  (forall x n (f : Fiber), CN Sigma lroot left n x -> fibers Sigma left n = Some f ->
    exists m (g : Fiber), CN Sigma rroot right m x /\ fibers Sigma right m = Some g /\
      comp Sigma g = comp Sigma f /\ is_active Sigma (life Sigma g) = is_active Sigma (life Sigma f)) ->
  (forall k (b : Binding) x, binds Sigma left k = Some b -> CN Sigma lroot left (owner Sigma b) x ->
    exists other, binds Sigma right k = Some other /\ CN Sigma rroot right (owner Sigma other) x) ->
  visible_at left key = true -> visible_at right key = true.
Proof.
  intros Unique Named Corresponding Bound Live.
  unfold visible_at, visible in Live |- *.
  destruct (binds Sigma left key) as [b|] eqn:BindingAt; [|discriminate].
  destruct (fibers Sigma left (owner Sigma b)) as [f|] eqn:OwnerAt; [|discriminate].
  destruct (is_active Sigma (life Sigma f)) eqn:Active; [|discriminate].
  destruct (Named _ _ OwnerAt) as [x Name].
  destruct (Corresponding _ _ _ Name OwnerAt) as (m & g & Name' & OwnerAt' & _ & Active').
  destruct (Bound _ _ _ BindingAt Name) as (other & BindingAt' & NameOther).
  pose proof (cn_inj Sigma rroot right _ _ x Unique NameOther Name') as SameOwner.
  now rewrite BindingAt', SameOwner, OwnerAt', Active', Active.
Qed.

Theorem agreed_endpoints_have_same_key_presence (left right : State) lroot rroot :
  RootInj Sigma lroot left -> RootInj Sigma rroot right ->
  AgreeL Sigma lroot rroot left right ->
  forall key, visible_at left key = visible_at right key.
Proof.
  intros UniqueL UniqueR Agreement key.
  destruct Agreement as (NL & NR & _ & _ & LR & RL & BL & BR & _).
  destruct (visible_at left key) eqn:L, (visible_at right key) eqn:R; [reflexivity| | |reflexivity].
  - pose proof (matched_owner_visible left right lroot rroot key UniqueR NL LR BL L).
    congruence.
  - pose proof (matched_owner_visible right left rroot lroot key UniqueL NR RL BR R).
    congruence.
Qed.

Lemma presence_follows_key_projection (left right : State) keys :
  (forall key, visible_at left key = visible_at right key) ->
  filter (visible_at left) keys = filter (visible_at right) keys.
Proof.
  intro Same. induction keys as [|key keys IH]; cbn [filter]; [reflexivity|].
  now rewrite Same, IH.
Qed.

Lemma key_projection_of_resolve s keys :
  option_map (map fst) (resolve Sigma s keys) =
  if forallb (visible_at s) keys then Some keys else None.
Proof.
  induction keys as [|k keys IH]; [reflexivity|].
  cbn [resolve forallb]. unfold visible_at at 1.
  destruct (visible Sigma s k); [|reflexivity]. cbn [has_value andb].
  destruct (resolve Sigma s keys) as [w|] eqn:Resolved.
  all: cbn [option_map] in IH |- *; destruct (forallb (visible_at s) keys); inversion IH; reflexivity.
Qed.

Definition recomputed_full_capture (s : State) required planned_optionals :=
  resolve Sigma s (required ++ filter (visible_at s) planned_optionals).

Lemma fresh_full_capture_keys_follow_presence (left right : State) required optionals wl wr :
  (forall key, visible_at left key = visible_at right key) ->
  recomputed_full_capture left required optionals = Some wl ->
  recomputed_full_capture right required optionals = Some wr ->
  map fst wl = map fst wr.
Proof.
  intros Presence FreshL FreshR.
  unfold recomputed_full_capture in FreshL, FreshR.
  rewrite <- (presence_follows_key_projection left right optionals Presence) in FreshR.
  set (keys := required ++ filter (visible_at left) optionals) in *.
  pose proof (key_projection_of_resolve left keys) as L.
  pose proof (key_projection_of_resolve right keys) as R.
  rewrite FreshL in L. rewrite FreshR in R. cbn [option_map] in L, R.
  assert (forallb (visible_at left) keys = forallb (visible_at right) keys) as E.
  { clear - Presence. induction keys as [|key keys IH]; cbn [forallb]; auto. now rewrite Presence, IH. }
  rewrite E in L. congruence.
Qed.

(** Concrete provider tokens stay separate in each endpoint. Physical
    keys, multiplicity and declaration order coincide whenever the two
    full captures each pass their own exact fresh-capture check. *)
Theorem verified_full_capture_keys_agree (left right : State) lroot rroot required optionals wl wr :
  RootInj Sigma lroot left -> RootInj Sigma rroot right ->
  AgreeL Sigma lroot rroot left right ->
  recomputed_full_capture left required optionals = Some wl ->
  recomputed_full_capture right required optionals = Some wr ->
  map fst wl = map fst wr.
Proof.
  intros UniqueL UniqueR Agreement FreshL FreshR.
  eapply fresh_full_capture_keys_follow_presence; [|exact FreshL|exact FreshR].
  exact (agreed_endpoints_have_same_key_presence _ _ _ _ UniqueL UniqueR Agreement).
Qed.
End Observation.



Section ScopedOptionalKeys.
Context {N C : Type} (equal : forall x y : N, {x = y} + {x <> y}) (Sigma : Service)
  (table : C -> @Scoped.XComponent N Sigma C).
Local Abbreviation Key := (Scoped.Key (N := N)).
Local Abbreviation XC := (Scoped.XC (N := N) (C := C)).
Local Abbreviation State := (@Calculus.State Key Sigma XC).
Local Abbreviation norm s := (ScopedSpawn.norm equal Sigma table s).
Local Abbreviation select s := (Scoped.select equal Sigma table s).

Definition root_optional_key (s : State) (x : XC) (d : @Scoped.Dep N) : Key :=
  match d with
  | Scoped.Local _ => Scoped.dkey equal x d
  | Scoped.Global name => (match select s name with Some scope => scope | None => [] end, name)
  end.

Lemma root_optional_keys_follow_selected_scopes (left right : State) x deps :
  (forall name, select left name = select right name) ->
  map (root_optional_key left x) deps = map (root_optional_key right x) deps.
Proof.
  intro Select. induction deps as [|[name|name] rest IH]; cbn [map root_optional_key]; [reflexivity| |].
  - now rewrite IH.
  - now rewrite Select, IH.
Qed.

Lemma visible_norm s k : visible Sigma (norm s) k = visible Sigma s k.
Proof. unfold ScopedSpawn.norm. apply ScopedSpawn.visible_rf, ScopedSpawn.rf_norm. Qed.

Theorem verified_root_optional_capture_keys_agree (left right : State) lroot rroot x deps wl wr :
  RootInj Sigma lroot (norm left) -> RootInj Sigma rroot (norm right) ->
  AgreeL Sigma lroot rroot (norm left) (norm right) ->
  (forall name, select left name = select right name) ->
  let required := Calculus.deps Sigma (Scoped.prog' equal Sigma table x) in
  recomputed_full_capture Sigma left required (map (root_optional_key left x) deps) = Some wl ->
  recomputed_full_capture Sigma right required (map (root_optional_key right x) deps) = Some wr ->
  map fst wl = map fst wr.
Proof.
  intros UniqueL UniqueR Agreement Select required FreshL FreshR.
  assert (Same : forall key, visible_at Sigma left key = visible_at Sigma right key).
  { intro key. pose proof (agreed_endpoints_have_same_key_presence Sigma (norm left) (norm right)
      lroot rroot UniqueL UniqueR Agreement key) as E.
    unfold visible_at in *. now rewrite !visible_norm in E. }
  rewrite <- (root_optional_keys_follow_selected_scopes left right x deps Select) in FreshR.
  eapply fresh_full_capture_keys_follow_presence; eassumption.
Qed.

Definition has_name name (key : Key) := if equal name (snd key) then true else false.
Definition inherited_key name (view : @Calculus.View Key) :=
  match find (fun entry => has_name name (fst entry)) view with
  | Some entry => fst entry
  | None => ([], name)
  end.

Lemma find_inherited_key_projects name (view : @Calculus.View Key) :
  option_map fst (find (fun entry => has_name name (fst entry)) view) =
  find (has_name name) (map fst view).
Proof.
  induction view as [|entry rest IH]; cbn [find map]; [reflexivity|].
  destruct (has_name name (fst entry)); [reflexivity|exact IH].
Qed.

Definition child_optional_key (x : XC) view (d : @Scoped.Dep N) : Key :=
  match d with
  | Scoped.Local _ => Scoped.dkey equal x d
  | Scoped.Global name => inherited_key name view
  end.

Lemma child_optional_keys_follow_parent_capture x deps (lp rp : @Calculus.View Key) :
  map fst lp = map fst rp ->
  map (child_optional_key x lp) deps = map (child_optional_key x rp) deps.
Proof.
  intro Parent. induction deps as [|[name|name] rest IH]; cbn [map child_optional_key]; [reflexivity| |].
  - now rewrite IH.
  - rewrite IH. f_equal. unfold inherited_key.
    pose proof (find_inherited_key_projects name lp) as L.
    pose proof (find_inherited_key_projects name rp) as R.
    rewrite Parent in L.
    destruct (find (fun entry => has_name name (fst entry)) lp),
      (find (fun entry => has_name name (fst entry)) rp); cbn [option_map] in L, R; congruence.
Qed.

Theorem verified_child_optional_capture_keys_agree (left right : State) lroot rroot x deps lp rp wl wr :
  RootInj Sigma lroot (norm left) -> RootInj Sigma rroot (norm right) ->
  AgreeL Sigma lroot rroot (norm left) (norm right) ->
  map fst lp = map fst rp ->
  let required := Calculus.deps Sigma (Scoped.prog' equal Sigma table x) in
  recomputed_full_capture Sigma left required (map (child_optional_key x lp) deps) = Some wl ->
  recomputed_full_capture Sigma right required (map (child_optional_key x rp) deps) = Some wr ->
  map fst wl = map fst wr.
Proof.
  intros UniqueL UniqueR Agreement Parent required FreshL FreshR.
  assert (Same : forall key, visible_at Sigma left key = visible_at Sigma right key).
  { intro key. pose proof (agreed_endpoints_have_same_key_presence Sigma (norm left) (norm right)
      lroot rroot UniqueL UniqueR Agreement key) as E.
    unfold visible_at in *. now rewrite !visible_norm in E. }
  rewrite <- (child_optional_keys_follow_parent_capture x deps lp rp Parent) in FreshR.
  eapply fresh_full_capture_keys_follow_presence; eassumption.
Qed.
End ScopedOptionalKeys.


Module T := CatalogRunTransport.CatalogTransport.
Module B := T.B.
Module D := B.D.
Module A := CatalogEndpointAgreement.CatalogAgreement.
Module E := DirectScopedEndpoint.ScopedEndpoint.
Module P := DirectScopedPremises.DirectScopedPremises.

Local Abbreviation Sigma := contrib_service.
Local Abbreviation Key := (Scoped.Key (N := nat)).
Local Abbreviation XC := (Scoped.XC (N := nat) (C := B.Alias)).
Local Abbreviation Fiber := (@Calculus.Fiber Key Sigma XC).
Local Abbreviation View := (@Calculus.View Key).
Local Notation "'let?' x ':=' value 'in' body" :=
  (D.then_check value (fun x => body))
  (at level 10, x name, value at level 100, body at level 200).

Record Capture := capture {
  actor_scope : Scoped.Scope;
  actor_source : nat;
  provider_keys : list Key
}.

Definition owned_visible (s : B.State) '(key, provision) :=
  match binds Sigma (B.shadow s) key with
  | Some binding =>
      match fibers Sigma (B.shadow s) (owner Sigma binding) with
      | Some provider =>
          is_active Sigma (life Sigma provider) && Nat.eqb (pid Sigma binding) provision &&
          Scoped.scope_eqb (Scoped.scope (comp Sigma provider)) (fst key)
      | None => false
      end
  | None => false
  end.

Definition parent_matches s (x : D.Instance) (f : Fiber) :=
  match D.parent_generation x, parent Sigma f with
  | None, None => true
  | Some g, Some n =>
      match B.generation_link s g with
      | Some link => Nat.eqb n (B.fiber_id link)
      | None => false
      end
  | _, _ => false
  end.

Definition checked_active_capture s n (f : Fiber) (required_capture : View) :=
  let? entry := (find (fun pair => Nat.eqb n (B.fiber_id (snd pair))) (B.instances s)) in
  let instance := fst entry in
  let? x := (D.get (D.instances (B.direct s)) instance) in
  let? generation := (D.current_generation x) in
  let? episode := (D.episode_at (B.direct s) generation) in
  let? declaration := (D.definition_of (B.direct s) x) in
  let? stored := (D.get (B.full_views s) n) in
  let? actual := (B.physical_view s (D.view episode)) in
  let? optionals := (B.collect (B.optional_key s x f) (B.optional_deps declaration)) in
  let actor := comp Sigma f in
  let required := deps Sigma (Scoped.prog' Nat.eq_dec Sigma (B.table (B.manifest s)) actor) in
  let? raw := (resolve Sigma (B.shadow s) required) in
  let? fresh := (recomputed_full_capture Sigma (B.shadow s) required optionals) in
  D.guarded (Nat.eqb (D.owner_instance episode) instance &&
    D.active episode && D.current (B.direct s) episode &&
    Nat.eqb (D.component x) (B.source (Scoped.base actor)) &&
    B.own_scope_matches s instance (snd entry) f && parent_matches s x f &&
    B.physical_view_eq raw required_capture && B.physical_view_eq fresh stored &&
    B.physical_view_eq stored actual && forallb (owned_visible s) stored)
    (capture (Scoped.scope actor) (B.source (Scoped.base actor)) (map fst stored)).

Definition capture_at s n : option (option Capture) :=
  match fibers Sigma (B.shadow s) n with
  | Some f =>
      match life Sigma f with
      | Active _ _ required => option_map Some (checked_active_capture s n f required)
      | _ => Some None
      end
  | None => Some None
  end.

Definition linked_active_episode s '(generation, episode) :=
  match D.instance_of (B.direct s) episode, B.instance_link s (D.owner_instance episode) with
  | Some instance, Some link =>
      match D.current_generation instance, fibers Sigma (B.shadow s) (B.fiber_id link) with
      | Some current, Some f =>
          Nat.eqb current generation && D.active episode && is_active Sigma (life Sigma f)
      | _, _ => false
      end
  | _, _ => false
  end.

Definition endpoint_captures s : option (list Capture) :=
  let? result := (B.collect (capture_at s) (names Sigma (B.shadow s))) in
  D.guarded (forallb (linked_active_episode s) (D.episodes (B.direct s)))
    (Scoped.omap (fun view => view) result).

Definition endpoint_view_status s :=
  (A.quiet_healthy (B.manifest s) (B.shadow s), has_value (endpoint_captures s)).

Definition optional_endpoint_check s :=
  E.drained_calls (B.direct s) && A.quiet_healthy (B.manifest s) (B.shadow s) &&
  forallb (B.agrees_on_export s) (E.endpoint_names s) &&
  has_value (endpoint_captures s).

Definition capture_eq (a b : Capture) : {a = b} + {a <> b}.
Proof. decide equality; [apply list_eq_dec, Scoped.key_eq_dec, Nat.eq_dec | apply Nat.eq_dec | apply Scoped.scope_eq_dec]. Defined.

Fixpoint take_capture wanted captures :=
  match captures with
  | [] => None
  | first :: rest =>
      if capture_eq wanted first then Some rest
      else option_map (cons first) (take_capture wanted rest)
  end.

Fixpoint same_captures left right :=
  match left with
  | [] => negb (D.nonempty right)
  | first :: rest =>
      match take_capture first right with
      | Some remaining => same_captures rest remaining
      | None => false
      end
  end.

Definition row_entry_eq (a b : nat * B.Row) : {a = b} + {a <> b}.
Proof. decide equality; [apply T.row_eq | apply Nat.eq_dec]. Defined.
Definition exact_manifest (a b : D.Map B.Row) := if list_eq_dec row_entry_eq a b then true else false.
Definition optional_endpoint_agreement_check rows ranks left right :=
  exact_manifest rows (B.manifest left) && exact_manifest rows (B.manifest right) &&
  P.manifest_certified rows ranks &&
  optional_endpoint_check left && optional_endpoint_check right &&
  E.matching_root_signatures (ScopedSpawn.norm Nat.eq_dec Sigma (B.table rows) (B.shadow left)) (ScopedSpawn.norm Nat.eq_dec Sigma (B.table rows) (B.shadow right)) &&
  match endpoint_captures left, endpoint_captures right with
  | Some captures_left, Some captures_right => same_captures captures_left captures_right
  | _, _ => false
  end.

Definition physically_owned s (entry : Key * nat) :=
  exists binding provider,
    binds Sigma (B.shadow s) (fst entry) = Some binding /\
    pid Sigma binding = snd entry /\
    fibers Sigma (B.shadow s) (owner Sigma binding) = Some provider /\
    is_active Sigma (life Sigma provider) = true /\
    Scoped.scope (comp Sigma provider) = fst (fst entry).

Lemma visible_owner_check_reflects s entry :
  owned_visible s entry = true -> physically_owned s entry.
Proof.
  destruct entry as [key provision]. unfold owned_visible, physically_owned; cbn [fst snd].
  destruct (binds Sigma (B.shadow s) key) as [binding|] eqn:Bound; [|discriminate].
  destruct (fibers Sigma (B.shadow s) (owner Sigma binding)) as [provider|] eqn:At; [|discriminate].
  rewrite !andb_true_iff. intros [[Active Pid] Scope].
  apply Nat.eqb_eq in Pid. unfold Scoped.scope_eqb in Scope.
  destruct (Scoped.scope_eq_dec (Scoped.scope (comp Sigma provider)) (fst key)); [|discriminate].
  now exists binding, provider.
Qed.

Definition corresponding_parent s (x : D.Instance) (f : Fiber) :=
  match D.parent_generation x, parent Sigma f with
  | None, None => True
  | Some g, Some n => exists link, B.generation_link s g = Some link /\ n = B.fiber_id link
  | _, _ => False
  end.

Lemma parent_match_reflects s x f :
  parent_matches s x f = true -> corresponding_parent s x f.
Proof.
  unfold parent_matches, corresponding_parent.
  destruct (D.parent_generation x) as [g|], (parent Sigma f) as [n|]; try discriminate; [|tauto].
  destruct (B.generation_link s g) as [link|]; [|discriminate].
  intros E. apply Nat.eqb_eq in E. now exists link.
Qed.

Definition certified_capture s n f committed (observation : Capture) :=
  exists instance entry x generation episode declaration optionals stored,
    In (instance, entry) (B.instances s) /\ B.fiber_id entry = n /\
    D.get (D.instances (B.direct s)) instance = Some x /\
    D.current_generation x = Some generation /\ D.episode_at (B.direct s) generation = Some episode /\
    D.owner_instance episode = instance /\ D.active episode = true /\ D.current (B.direct s) episode = true /\
    D.definition_of (B.direct s) x = Some declaration /\
    D.component x = B.source (Scoped.base (comp Sigma f)) /\
    B.own_scope_matches s instance entry f = true /\ corresponding_parent s x f /\
    B.collect (B.optional_key s x f) (B.optional_deps declaration) = Some optionals /\
    let actor := comp Sigma f in
    let required := deps Sigma (Scoped.prog' Nat.eq_dec Sigma (B.table (B.manifest s)) actor) in
    resolve Sigma (B.shadow s) required = Some committed /\
    recomputed_full_capture Sigma (B.shadow s) required optionals = Some stored /\
    D.get (B.full_views s) n = Some stored /\ B.physical_view s (D.view episode) = Some stored /\
    observation = capture (Scoped.scope actor) (B.source (Scoped.base actor)) (map fst stored) /\
    Forall (physically_owned s) stored.

Lemma exact_capture_reflects left right : B.physical_view_eq left right = true -> left = right.
Proof. unfold B.physical_view_eq. destruct (view_eq_dec (Scoped.key_eq_dec Nat.eq_dec) left right); congruence. Qed.

Theorem checked_active_capture_has_exact_visible_owners s n f committed observation :
  checked_active_capture s n f committed = Some observation ->
  certified_capture s n f committed observation.
Proof.
  unfold checked_active_capture.
  destruct (find (fun pair => Nat.eqb n (B.fiber_id (snd pair))) (B.instances s))
    as [[instance entry]|] eqn:Linked; [|discriminate].
  cbn [D.then_check fst snd].
  destruct (D.get (D.instances (B.direct s)) instance) as [x|] eqn:At; [|discriminate].
  cbn [D.then_check].
  destruct (D.current_generation x) as [g|] eqn:Gen; [|discriminate].
  cbn [D.then_check].
  destruct (D.episode_at (B.direct s) g) as [e|] eqn:Episode; [|discriminate].
  cbn [D.then_check].
  destruct (D.definition_of (B.direct s) x) as [d|] eqn:Declaration; [|discriminate].
  cbn [D.then_check].
  destruct (D.get (B.full_views s) n) as [stored|] eqn:Stored; [|discriminate].
  cbn [D.then_check].
  destruct (B.physical_view s (D.view e)) as [actual|] eqn:Actual; [|discriminate].
  cbn [D.then_check].
  destruct (B.collect (B.optional_key s x f) (B.optional_deps d)) as [optionals|] eqn:Optionals; [|discriminate].
  cbn [D.then_check].
  set (required := deps Sigma (Scoped.prog' Nat.eq_dec Sigma (B.table (B.manifest s)) (comp Sigma f))).
  destruct (resolve Sigma (B.shadow s) required) as [raw|] eqn:Resolved; [|discriminate].
  cbn [D.then_check].
  destruct (recomputed_full_capture Sigma (B.shadow s) required optionals) as [fresh|] eqn:Fresh; [|discriminate].
  cbn [D.then_check]. intros Checked. apply D.guarded_accept in Checked as [Conditions ->].
  rewrite !andb_true_iff in Conditions.
  destruct Conditions as [[[[[[[[[Owner Active] Current] Source] Scope] Parent] Raw] Full] Phys] Visible].
  apply find_some in Linked as [InMap InFiber]. cbn [snd] in InFiber.
  apply Nat.eqb_eq in InFiber, Owner, Source.
  apply parent_match_reflects in Parent.
  apply exact_capture_reflects in Raw, Full, Phys. subst raw fresh actual.
  exists instance, entry, x, g, e, d, optionals, stored. repeat split; try assumption; try congruence.
  apply Forall_forall. intros pair InPair. apply visible_owner_check_reflects.
  now apply forallb_forall with (x := pair) in Visible.
Qed.


Lemma collect_has_output {X Y} (compute : X -> option Y) input output x :
  B.collect compute input = Some output -> In x input ->
  exists y, compute x = Some y /\ In y output.
Proof.
  revert output; induction input as [|first rest IH]; intros output Collected At; [contradiction|].
  cbn [B.collect] in Collected.
  destruct (compute first) as [head|] eqn:Head; [|discriminate].
  cbn [D.then_check] in Collected. destruct (B.collect compute rest) as [tail|] eqn:Tail; [|discriminate].
  cbn [D.then_check] in Collected. inversion Collected; subst output.
  destruct At as [<-|InTail]; [exists head; auto with datatypes|].
  destruct (IH tail eq_refl InTail) as (y & Compute & Found). exists y; auto with datatypes.
Qed.

Lemma collect_has_input {X Y} (compute : X -> option Y) input output y :
  B.collect compute input = Some output -> In y output ->
  exists x, In x input /\ compute x = Some y.
Proof.
  revert output; induction input as [|first rest IH]; intros output Collected At; cbn [B.collect] in Collected.
  - inversion Collected; subst output. contradiction.
  - destruct (compute first) as [head|] eqn:Head; [|discriminate].
    cbn [D.then_check] in Collected. destruct (B.collect compute rest) as [tail|] eqn:Tail; [|discriminate].
    cbn [D.then_check] in Collected. inversion Collected; subst output.
    destruct At as [<-|InTail]; [exists first; auto with datatypes|].
    destruct (IH tail eq_refl InTail) as (x & Found & Compute). exists x; auto with datatypes.
Qed.

Lemma present_capture_in_some (inventory : list (option Capture)) observation :
  In observation (Scoped.omap (fun identity => identity) inventory) <-> In (Some observation) inventory.
Proof.
  induction inventory as [|[item|] rest IH]; cbn [Scoped.omap In].
  - tauto.
  - rewrite IH. intuition congruence.
  - rewrite IH. intuition discriminate.
Qed.

Lemma checked_inventory_extract s inventory :
  endpoint_captures s = Some inventory ->
  exists selected, B.collect (capture_at s) (names Sigma (B.shadow s)) = Some selected /\
    inventory = Scoped.omap (fun identity => identity) selected /\
    forallb (linked_active_episode s) (D.episodes (B.direct s)) = true.
Proof.
  unfold endpoint_captures.
  destruct (B.collect (capture_at s) (names Sigma (B.shadow s))) as [selected|] eqn:At; [|discriminate].
  cbn [D.then_check]. intro Inventory.
  apply D.guarded_accept in Inventory as [Active ->]. now exists selected.
Qed.

Theorem endpoint_inventory_covers_active_fiber s inventory n f undo committed :
  endpoint_captures s = Some inventory -> In n (names Sigma (B.shadow s)) ->
  fibers Sigma (B.shadow s) n = Some f -> life Sigma f = Active Sigma undo committed ->
  exists observation, In observation inventory /\ certified_capture s n f committed observation.
Proof.
  intros Collected Named Located Active.
  destruct (checked_inventory_extract _ _ Collected) as (selected & Checks & -> & _).
  destruct (collect_has_output _ _ _ _ Checks Named) as (result & At & Found).
  unfold capture_at in At. rewrite Located, Active in At.
  destruct (checked_active_capture s n f committed) as [observation|] eqn:Checked; [|discriminate].
  cbn [option_map] in At. inversion At; subst result.
  exists observation. split.
  - apply present_capture_in_some. exact Found.
  - now apply checked_active_capture_has_exact_visible_owners.
Qed.

Theorem endpoint_inventory_has_only_active_fibers s inventory observation :
  endpoint_captures s = Some inventory -> In observation inventory ->
  exists n f undo committed, fibers Sigma (B.shadow s) n = Some f /\ life Sigma f = Active Sigma undo committed /\
    certified_capture s n f committed observation.
Proof.
  intros Collected Present.
  destruct (checked_inventory_extract _ _ Collected) as (selected & Checks & -> & _).
  apply present_capture_in_some in Present.
  destruct (collect_has_input _ _ _ _ Checks Present) as (n & Named & At).
  unfold capture_at in At. destruct (fibers Sigma (B.shadow s) n) as [f|] eqn:Located; [|discriminate].
  destruct (life Sigma f) as [| |undo committed|] eqn:Active; try discriminate.
  destruct (checked_active_capture s n f committed) as [checked|] eqn:Checked; [|discriminate].
  cbn [option_map] in At. inversion At; subst checked.
  exists n, f, undo, committed. repeat split; auto using checked_active_capture_has_exact_visible_owners.
Qed.

Lemma take_capture_sound observation inventory remaining :
  take_capture observation inventory = Some remaining ->
  Permutation.Permutation inventory (observation :: remaining).
Proof.
  revert remaining; induction inventory as [|first rest IH]; intros remaining; cbn [take_capture]; [discriminate|].
  destruct (capture_eq observation first) as [<-|].
  - intros E; inversion E; reflexivity.
  - destruct (take_capture observation rest) as [tail|] eqn:At; [|discriminate].
    cbn [option_map]. intros E; inversion E; subst remaining.
    transitivity (first :: observation :: tail).
    + apply Permutation.perm_skip. now apply IH.
    + apply Permutation.perm_swap.
Qed.

Lemma same_captures_sound left right :
  same_captures left right = true -> Permutation.Permutation left right.
Proof.
  revert right. induction left as [|first rest IH]; intros right; cbn [same_captures].
  - destruct right; [reflexivity|discriminate].
  - destruct (take_capture first right) as [remaining|] eqn:Taken; [|discriminate].
    intro Same. transitivity (first :: remaining).
    + apply Permutation.perm_skip. now apply IH.
    + apply Permutation.Permutation_sym. now apply take_capture_sound.
Qed.


Definition norm rows s := ScopedSpawn.norm Nat.eq_dec Sigma (B.table rows) (B.shadow s).
Definition named_provision rows s key provision name :=
  exists binding,
    binds Sigma (B.shadow s) key = Some binding /\ pid Sigma binding = provision /\
    CN Sigma (E.root_slot_label (norm rows s)) (norm rows s) (owner Sigma binding) name.

Lemma agrees_on_visible_provision_names rows left right key lpid rpid :
  A.final_agreement rows (B.shadow left) (B.shadow right) ->
  visible Sigma (B.shadow left) key = Some lpid ->
  visible Sigma (B.shadow right) key = Some rpid ->
  exists name, named_provision rows left key lpid name /\ named_provision rows right key rpid name.
Proof.
  intros [(NL & _ & _ & _ & _ & _ & BL & _ & _) _] VisibleL VisibleR.
  unfold visible in VisibleL, VisibleR.
  destruct (binds Sigma (B.shadow left) key) as [lbind|] eqn:BindL; [|discriminate].
  destruct (binds Sigma (B.shadow right) key) as [rbind|] eqn:BindR; [|discriminate].
  destruct (fibers Sigma (B.shadow left) (owner Sigma lbind)) as [lf|] eqn:OwnerL; [|discriminate].
  destruct (fibers Sigma (B.shadow right) (owner Sigma rbind)) as [rf|] eqn:OwnerR; [|discriminate].
  destruct (is_active Sigma (life Sigma lf)), (is_active Sigma (life Sigma rf)); try discriminate.
  injection VisibleL as <-. injection VisibleR as <-.
  assert (AtNorm : fibers Sigma (norm rows left) (owner Sigma lbind) =
    Some (ScopedSpawn.nfib Nat.eq_dec Sigma (B.table rows) (B.shadow left) lf)).
  { unfold norm, ScopedSpawn.norm. cbn [with_fibers fibers]. now rewrite OwnerL. }
  destruct (NL _ _ AtNorm) as [name NameL].
  assert (NormBindL : binds Sigma (norm rows left) key = Some lbind) by exact BindL.
  destruct (BL key lbind name NormBindL NameL) as (other & Bound & NameR).
  change (binds Sigma (B.shadow right) key = Some other) in Bound.
  assert (other = rbind) by congruence. subst other.
  exists name. split; [exists lbind|exists rbind]; auto.
Qed.

Lemma optional_endpoint_extracts_inventory s :
  optional_endpoint_check s = true ->
  A.quiet_healthy (B.manifest s) (B.shadow s) = true /\
  exists inventory, endpoint_captures s = Some inventory.
Proof.
  unfold optional_endpoint_check. rewrite !andb_true_iff.
  intros [[[_ Quiet] _] Present]. split; [exact Quiet|].
  destruct (endpoint_captures s) as [inventory|]; [now exists inventory|discriminate].
Qed.

Theorem accepted_optional_endpoint_checks_every_active_full_capture rows commands s :
  B.run_checked (B.initial rows) commands = Some s ->
  optional_endpoint_check s = true ->
  exists inventory, endpoint_captures s = Some inventory /\
  forall n f undo committed,
    fibers Sigma (B.shadow s) n = Some f -> life Sigma f = Active Sigma undo committed ->
    exists observation, In observation inventory /\ certified_capture s n f committed observation.
Proof.
  intros Replay Checked.
  apply B.checked_prefix_reaches_upstream_scoped in Replay.
  apply optional_endpoint_extracts_inventory in Checked as [_ (inventory & Full)].
  exists inventory. split; [exact Full|].
  intros n f undo committed At Active.
  eapply endpoint_inventory_covers_active_fiber; [exact Full| |exact At|exact Active].
  exact (E.fiber_list_bound Nat.eq_dec Sigma (B.table rows) _ n f Replay At).
Qed.

Lemma exact_manifest_sound a b : exact_manifest a b = true -> a = b.
Proof. unfold exact_manifest. destruct (list_eq_dec row_entry_eq a b); congruence. Qed.

(** The two accepted traces may assign different IDs to the same physical
    capture. A shared stable `(scope,lane)` identifies a binding and
    upstream agreement pairs its actual owner by the unique canonical
    root-or-spawn name. *)
Theorem certified_optional_endpoints_agree rows ranks left_commands right_commands left right :
  B.run_checked (B.initial rows) left_commands = Some left ->
  B.run_checked (B.initial rows) right_commands = Some right ->
  optional_endpoint_agreement_check rows ranks left right = true ->
  A.final_agreement rows (B.shadow left) (B.shadow right) /\
  (exists left_inventory right_inventory,
    endpoint_captures left = Some left_inventory /\ endpoint_captures right = Some right_inventory /\
    Permutation.Permutation left_inventory right_inventory) /\
  forall key lpid rpid,
    visible Sigma (B.shadow left) key = Some lpid ->
    visible Sigma (B.shadow right) key = Some rpid ->
    exists name, named_provision rows left key lpid name /\ named_provision rows right key rpid name.
Proof.
  intros ReplayL ReplayR Agreement.
  unfold optional_endpoint_agreement_check in Agreement. rewrite !andb_true_iff in Agreement.
  destruct Agreement as [[[[[[RowsL RowsR] Premises] EndpointL] EndpointR] Roots] Match].
  apply exact_manifest_sound in RowsL, RowsR.
  apply optional_endpoint_extracts_inventory in EndpointL as [QuietL (lc & Left)].
  apply optional_endpoint_extracts_inventory in EndpointR as [QuietR (rc & Right)].
  rewrite <- RowsL in QuietL. rewrite <- RowsR in QuietR.
  rewrite Left, Right in Match.
  apply B.checked_prefix_projects_actual_scoped_run in ReplayL as (_ & ll & SafeL & RunL).
  apply B.checked_prefix_projects_actual_scoped_run in ReplayR as (_ & rl & SafeR & RunR).
  pose proof (A.certified_final_runs_agree rows ranks ll rl (B.shadow left) (B.shadow right)
    Premises SafeL SafeR RunL RunR QuietL QuietR Roots) as Raw.
  split; [exact Raw|]. split.
  - exists lc, rc; repeat split; auto using same_captures_sound.
  - intros key lpid rpid. now apply agrees_on_visible_provision_names.
Qed.


Lemma certified_capture_has_stored_keys s n f committed observation :
  certified_capture s n f committed observation ->
  exists stored, D.get (B.full_views s) n = Some stored /\
    provider_keys observation = map fst stored /\ Forall (physically_owned s) stored.
Proof.
  intros (i & entry & x & g & e & d & optionals & stored & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & _ & _ & _ & Stored & _ & -> & Owned).
  exists stored. cbn [provider_keys]; auto.
Qed.

Lemma physically_owned_is_visible s entry :
  physically_owned s entry -> visible Sigma (B.shadow s) (fst entry) = Some (snd entry).
Proof.
  intros (binding & provider & Bound & Pid & At & Active & _).
  unfold visible. now rewrite Bound, At, Active, Pid.
Qed.

Definition same_named_capture_entry rows left right (l r : Key * nat) :=
  fst l = fst r /\
  exists name, named_provision rows left (fst l) (snd l) name /\
               named_provision rows right (fst r) (snd r) name.

Theorem matching_full_capture_positions_have_same_canonical_owner rows left right
    ln rn lf rf lcommitted rcommitted observation :
  A.final_agreement rows (B.shadow left) (B.shadow right) ->
  certified_capture left ln lf lcommitted observation ->
  certified_capture right rn rf rcommitted observation ->
  exists left_view right_view,
    D.get (B.full_views left) ln = Some left_view /\
    D.get (B.full_views right) rn = Some right_view /\
    Forall2 (same_named_capture_entry rows left right) left_view right_view.
Proof.
  intros Agreement CaptureL CaptureR.
  destruct (certified_capture_has_stored_keys _ _ _ _ _ CaptureL) as (lv & AtL & KeysL & OwnersL).
  destruct (certified_capture_has_stored_keys _ _ _ _ _ CaptureR) as (rv & AtR & KeysR & OwnersR).
  exists lv, rv; split; [exact AtL|split; [exact AtR|]].
  assert (Keys : map fst lv = map fst rv) by congruence.
  clear AtL AtR KeysL KeysR CaptureL CaptureR.
  revert rv OwnersR Keys. induction OwnersL as [|l ls OwnL RestL IH]; intros [|r rs] OwnersR Same;
    cbn [map] in Same; try discriminate; [constructor|].
  injection Same as Key Rest.
  inversion OwnersR as [|? ? OwnR RestR]; subst.
  constructor; [|now apply IH].
  split; [exact Key|].
  apply physically_owned_is_visible in OwnL, OwnR.
  rewrite <- Key in OwnR.
  destruct (agrees_on_visible_provision_names _ _ _ _ _ _ Agreement OwnL OwnR) as (name & L & R).
  exists name. split; [exact L|now rewrite <- Key].
Qed.


Module StaleCapture.
Module T := CatalogRunTransport.CatalogTransport.
Module B := T.B.
Module D := B.D.
Module O := ScopedOptionalLabels.ScopedOptional.
Module E := DirectScopedEndpoint.ScopedEndpoint.
Local Abbreviation Sigma := contrib_service.
Local Abbreviation Key := (Scoped.Key (N := nat)).
Local Abbreviation XC := (Scoped.XC (N := nat) (C := B.Alias)).
Local Abbreviation State := (@Calculus.State Key Sigma XC).

Definition consumer := B.row (D.declaration 0 [D.dependency 5 false true] [] []) [] false.
Definition producer := T.ExecutableWitness.exporter 10.
Definition rows : D.Map B.Row := [(9, consumer); (1, producer)].
Definition early := [OInsert (B.RootAlias 9 7)].
Definition history := early ++ [LBegin 0; LStep 0; OInsert (B.RootAlias 1 8); LBegin 1; LStep 1; LStep 1].
Definition run := Scoped.krun Nat.eq_dec Sigma (B.table rows) (@Calculus.init Key Sigma XC).

Example consumer_actually_begins_with_empty_optional_view :
  match run early with
  | Some s => O.observe_optional_begin Sigma Nat.eq_dec s 0 [] [(([], 5), None)] = Some []
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example raw_scoped_does_not_depart_but_actual_optional_does :
  match run history with
  | Some s =>
    E.quiet_check Nat.eq_dec Sigma (B.table rows) s = true /\
    Scoped.kstep Nat.eq_dec Sigma (B.table rows) s (LLeave 0) = None /\
    O.optional_allows_close Sigma Nat.eq_dec s 0 [] [(([Scoped.Rt 8], 5), Some 2)] [] [] = true
  | None => False
  end.
Proof. vm_compute. auto. Qed.

End StaleCapture.
End CatalogOptional.

Print Assumptions CatalogOptional.agreed_endpoints_have_same_key_presence.
Print Assumptions CatalogOptional.verified_full_capture_keys_agree.

Print Assumptions CatalogOptional.verified_root_optional_capture_keys_agree.
Print Assumptions CatalogOptional.verified_child_optional_capture_keys_agree.

Print Assumptions CatalogOptional.checked_active_capture_has_exact_visible_owners.
Print Assumptions CatalogOptional.accepted_optional_endpoint_checks_every_active_full_capture.
Print Assumptions CatalogOptional.certified_optional_endpoints_agree.

Print Assumptions CatalogOptional.matching_full_capture_positions_have_same_canonical_owner.
