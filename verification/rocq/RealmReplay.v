(** Realm evidence accompanies the physical lifecycle stream. The ledger
    authenticates each lane, placement, catalog extension, root and host
    access before replaying the ordinary event against the physical engine. *)
From Stdlib Require Import List Bool PeanoNat.
Require DirectLifecycle CapabilityProjection PublishedObservation RealmFlatten.
Import ListNotations.

Module RealmCheck.
Module D := DirectLifecycle.DirectReplay.
Module A := CapabilityProjection.CapabilityProjection.
Module F := RealmFlatten.RealmModel.

Local Notation "'let?' x ':=' value 'in' body" :=
  (D.then_check value (fun x => body))
  (at level 10, x name, value at level 100, body at level 200).

Record ImportRow := import_row { protocol : nat; from : nat; allow : option (list (option nat)) }.
Definition make_import := import_row.

Record Placement := placement { placement_realm : nat; definition : nat }.
Record Book := book {
  catalog : F.Catalog;
  lanes : D.Map F.Lane;
  placements : D.Map Placement;
  roots : list nat
}.
Definition empty := book [] [] [] [].
Definition enabled b := D.nonempty (catalog b).
Definition pair_is (left right : F.Lane) := Nat.eqb (fst left) (fst right) && Nat.eqb (snd left) (snd right).
Definition lane_is b id expected :=
  match D.get (lanes b) id with Some found => pair_is found expected | None => false end.

Definition handle protocol stamp := match stamp with None => 2 * protocol | Some alias => S (2 * alias) end.
Definition logical b grants handle :=
  if Nat.even handle then Some (Nat.div2 handle)
  else
    let? p := (D.get (A.known_aliases grants) (Nat.div2 handle)) in
    option_map snd (D.get (lanes b) (A.base_service p)).

Definition import_stamps_match b grants row :=
  match allow row with
  | None => true
  | Some handles =>
      match F.resolve_unchecked (catalog b) (from row) (protocol row) with
      | None => false
      | Some origin => forallb (fun stamp =>
          match stamp with
          | None => true
          | Some alias => match D.get (A.known_aliases grants) alias with
                         | Some p => lane_is b (A.base_service p) (F.lane origin)
                         | None => false end
          end) handles
      end
  end.

Definition flatten_import row := F.import (protocol row) (from row)
  (option_map (map (handle (protocol row))) (allow row)).

Definition declare_realm b grants realm imports :=
  if forallb (import_stamps_match b grants) imports then
    let? next := (F.introduce (logical b grants) (catalog b) realm (map flatten_import imports)) in
    Some (book next (lanes b) (placements b) (roots b))
  else None.

Definition declare_lane b id realm protocol :=
  D.guarded (D.has (catalog b) realm && negb (D.has (lanes b) id) &&
    forallb (fun row => negb (pair_is (snd row) (realm, protocol))) (lanes b))
    (book (catalog b) (D.put (lanes b) id (realm, protocol)) (placements b) (roots b)).

Definition declare_placement b component realm source :=
  D.guarded (D.has (catalog b) realm && negb (D.has (placements b) component) &&
    forallb (fun row => negb (Nat.eqb realm (placement_realm (snd row)) &&
      Nat.eqb source (definition (snd row)))) (placements b))
    (book (catalog b) (lanes b) (D.put (placements b) component (placement realm source)) (roots b)).

Definition local_lane_allowed b context physical :=
  match D.get (lanes b) physical with Some (realm, _) => Nat.eqb realm context | None => false end.
Definition public_lane_allowed b context physical :=
  match D.get (lanes b) physical with
  | Some (realm, protocol) =>
      match F.export (catalog b) context protocol with
      | Some expected => pair_is (realm, protocol) expected
      | None => false
      end
  | None => false
  end.

Definition through_import b grants context physical stamp :=
  match D.get (lanes b) physical with
  | None => false
  | Some (realm, protocol) =>
      match F.resolve (logical b grants) (catalog b) context (handle protocol stamp) with
      | Some expected => pair_is (realm, protocol) expected
      | None => false
      end
  end.

Definition dep_with_stamp b grants context dep stamp :=
  if D.local dep then local_lane_allowed b context (D.service dep)
  else through_import b grants context (D.service dep) stamp.

Definition dependency_on row physical :=
  find (fun dep => Nat.eqb (D.service dep) physical) (D.requirements row).
Definition declared_dependency_access b grants context row physical stamp :=
  match dependency_on row physical with
  | Some dep => dep_with_stamp b grants context dep stamp
  | None => D.has (D.provisions row) physical && local_lane_allowed b context physical
  end.

Definition valid_grants b grants context row (declared : option (list nat * list nat)) :=
  match declared with
  | None => forallb (fun dep => dep_with_stamp b grants context dep None) (D.requirements row)
  | Some (projections, bare) =>
      forallb (fun physical => declared_dependency_access b grants context row physical None) bare &&
      forallb (fun alias => match D.get (A.known_aliases grants) alias with
        | Some projection => declared_dependency_access b grants context row (A.base_service projection) (Some alias)
        | None => false
        end) projections
  end.

Definition declaration_lanes row resources :=
  map D.service (D.requirements row) ++ map fst (D.provisions row) ++ resources.

Definition validate_declaration b grants component row resources declared :=
  match D.get (placements b) component with
  | None => D.guarded (forallb (fun lane => negb (D.has (lanes b) lane)) (declaration_lanes row resources) &&
      forallb (fun child => negb (D.has (placements b) child)) (D.children row)) b
  | Some place =>
      let context := placement_realm place in
      D.guarded (valid_grants b grants context row declared && forallb (fun provision =>
        match snd provision with
        | None => local_lane_allowed b context (fst provision)
        | Some _ => public_lane_allowed b context (fst provision)
        end) (D.provisions row) && forallb (local_lane_allowed b context) resources &&
        forallb (fun child => match D.get (placements b) child with
          | Some child_placement => Nat.eqb context (placement_realm child_placement)
          | None => false
          end) (D.children row)) b
  end.

Definition mentioned_in_declared_legacy_lane b table resources lane :=
  existsb (fun '(component, row) =>
    if D.has (placements b) component then false else
      D.member lane (declaration_lanes row
        (match D.get resources component with Some assigned => assigned | None => [] end))) table.

Definition edges table parent child :=
  match D.get table parent, D.get table child with
  | Some src, Some dst =>
      D.member child (D.children src) ||
      existsb (fun dep => negb (D.local dep) &&
        match D.get (D.provisions src) (D.service dep) with Some (Some _) => true | _ => false end)
        (D.requirements dst)
  | _, _ => false
  end.

Fixpoint stable_order table fuel pending : option (list nat) :=
  match pending with
  | [] => Some []
  | _ => match fuel with
         | 0 => None
         | S rest =>
             let? ready := (find (fun dst => negb (existsb (fun src => edges table src dst) pending)) pending) in
             let? later := (stable_order table rest (filter (fun node => negb (Nat.eqb node ready)) pending)) in
             Some (ready :: later)
         end
  end.

Definition fixed_catalog_order (table : D.Map D.Declaration) :=
  let nodes := map fst table in stable_order table (length nodes) nodes.

Definition children_of table node :=
  match D.get table node with Some row => D.children row | None => [] end.
Fixpoint catalog_closure table fuel nodes :=
  match fuel with
  | 0 => nodes
  | S rest => catalog_closure table rest (nodup Nat.eq_dec (nodes ++ flat_map (children_of table) nodes))
  end.

Definition global_lanes row := map D.service (filter (fun dep => negb (D.local dep)) (D.requirements row)).
Definition private_lanes row := map fst (filter (fun provision => match snd provision with None => true | _ => false end)
  (D.provisions row)).
Definition child_globals_inherited table row := forallb (fun child =>
  match D.get table child with
  | Some declared => forallb (fun lane => D.member lane (global_lanes row)) (global_lanes declared)
  | None => false
  end) (D.children row).

Definition common_ancestry (existing supplied : list nat) := filter (fun lane => D.member lane supplied) existing.
Definition merge_parent_support support node offered :=
  D.put support node (match D.get support node with Some known => common_ancestry known offered | None => offered end).

Fixpoint supported_catalog table order support :=
  match order with
  | [] => true
  | node :: tail =>
      match D.get table node, D.get support node with
      | Some row, Some inherited =>
          let needs := filter (fun dep => D.local dep && negb (D.optional dep)) (D.requirements row) in
          forallb (fun dep => D.member (D.service dep) inherited) needs && child_globals_inherited table row &&
          supported_catalog table tail (fold_left (fun known child =>
            merge_parent_support known child (inherited ++ private_lanes row)) (D.children row) support)
      | _, _ => false
      end
  end.

Definition admit b d proposed :=
  let table := D.declarations d in
  let all_roots := nodup Nat.eq_dec (roots b ++ proposed) in
  let nodes := catalog_closure table (length table) all_roots in
  if enabled b && D.unique_ids proposed && forallb (fun node => D.has table node && D.has (placements b) node) nodes
  then
    let? order := (stable_order table (length nodes) nodes) in
    let initial_support := map (fun node : nat => (node, @nil nat)) all_roots in
    D.guarded (supported_catalog table order initial_support)
      (book (catalog b) (lanes b) (placements b) all_roots)
  else None.

Definition root_allowed b component context :=
  let? place := (D.get (placements b) component) in
  D.guarded (Nat.eqb context (placement_realm place) && D.member component (roots b)) b.
Definition host_allowed b grants realm physical (authorization : option (nat * nat)) :=
  D.guarded (through_import b grants realm physical (option_map fst authorization)) b.

Lemma pair_is_exact left right : pair_is left right = true <-> left = right.
Proof.
  destruct left as [a b], right as [c d]; unfold pair_is; cbn [fst snd].
  rewrite andb_true_iff, !Nat.eqb_eq. split; [intros [-> ->]|intros [= -> ->]]; auto.
Qed.

Theorem lane_declaration_records_exact_injective_physical_identity b after id realm protocol :
  declare_lane b id realm protocol = Some after ->
  D.has (catalog b) realm = true /\ D.get (lanes b) id = None /\
  (forall entry, In entry (lanes b) -> snd entry <> (realm, protocol)) /\
  D.get (lanes after) id = Some (realm, protocol).
Proof.
  intros Accepted. apply D.guarded_accept in Accepted as [Guard ->].
  rewrite !andb_true_iff in Guard. destruct Guard as [[Owned Fresh] Distinct].
  apply negb_true_iff in Fresh. unfold D.has in Fresh. destruct (D.get _ _) eqn:Key in Fresh;
    [discriminate|]. repeat split; try assumption.
  - intros entry Present Same. rewrite forallb_forall in Distinct. specialize (Distinct entry Present).
    apply negb_true_iff in Distinct. assert (Exact : pair_is (snd entry) (realm, protocol) = true)
      by now apply pair_is_exact. congruence.
  - cbn [lanes]. apply D.get_put_same.
Qed.

Theorem checked_host_access_uses_exact_authorized_lane b after grants realm physical authorization :
  host_allowed b grants realm physical authorization = Some after ->
  exists origin protocol,
    D.get (lanes b) physical = Some (origin, protocol) /\
    F.resolve (logical b grants) (catalog b) realm (handle protocol (option_map fst authorization)) =
      Some (origin, protocol) /\ after = b.
Proof.
  intros Accepted. apply D.guarded_accept in Accepted as [Allowed ->].
  unfold through_import in Allowed. destruct (D.get (lanes b) physical) as [[origin protocol]|] eqn:At;
    [|discriminate]. destruct (F.resolve _ _ _ _) as [expected|] eqn:Resolved; [|discriminate].
  apply pair_is_exact in Allowed as <-. exists origin, protocol. auto.
Qed.

Theorem checked_root_requires_same_admitted_realm b after component realm :
  root_allowed b component realm = Some after ->
  exists place, D.get (placements b) component = Some place /\ placement_realm place = realm /\
    In component (roots b) /\ after = b.
Proof.
  unfold root_allowed. destruct (D.get (placements b) component) as [place|] eqn:At; [|discriminate].
  cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [Guard ->].
  rewrite andb_true_iff, Nat.eqb_eq, D.member_spec in Guard.
  exists place. intuition congruence.
Qed.

Inductive FeasibleOrder table : list nat -> list nat -> Prop :=
| empty_order : FeasibleOrder table [] []
| ordered_step node pending later :
    In node pending -> (forall source, In source pending -> edges table source node = false) ->
    FeasibleOrder table (filter (fun other => negb (Nat.eqb other node)) pending) later ->
    FeasibleOrder table pending (node :: later).

Theorem stable_order_reflects_actual_predecessors table fuel pending order :
  stable_order table fuel pending = Some order -> FeasibleOrder table pending order.
Proof.
  revert pending order; induction fuel as [|fuel IH]; intros [|head tail] order;
    cbn [stable_order]; try discriminate; try solve [intros [= <-]; constructor].
  remember (head :: tail) as pending.
  assert (Choice : (match find (fun dst => negb (existsb (fun src => edges table src dst) pending)) pending with
    | Some ready =>
        let? later := (stable_order table fuel (filter (fun node => negb (Nat.eqb node ready)) pending)) in
        Some (ready :: later)
    | None => None
    end) = Some order -> FeasibleOrder table pending order).
  { destruct (find _ _) as [ready|] eqn:Found; [|discriminate].
    destruct (stable_order table fuel _) as [later|] eqn:Later; [|discriminate].
    cbn [D.then_check]. intros [= <-]. apply find_some in Found as [Present Ready].
    constructor; [exact Present| |now apply IH].
    intros source InQueue. apply negb_true_iff in Ready.
    destruct (edges table source ready) eqn:Edge; [|reflexivity].
    assert (Contradiction : existsb (fun src => edges table src ready) pending = true).
    { apply existsb_exists. exists source. auto. }
    congruence. }
  exact Choice.
Qed.

Theorem admitted_catalog_keeps_prior_placement_and_checks_prospective_graph b d proposed after :
  admit b d proposed = Some after ->
  catalog after = catalog b /\ lanes after = lanes b /\ placements after = placements b /\
  (forall component, In component (roots after) <-> In component (roots b) \/ In component proposed) /\
  exists order, FeasibleOrder (D.declarations d)
    (catalog_closure (D.declarations d) (length (D.declarations d)) (roots after)) order.
Proof.
  unfold admit. set (combined := nodup Nat.eq_dec (roots b ++ proposed)).
  set (nodes := catalog_closure (D.declarations d) (length (D.declarations d)) combined).
  destruct (_ && _ && _); [|discriminate].
  destruct (stable_order (D.declarations d) (length nodes) nodes) as [order|] eqn:Ordered; [|discriminate].
  cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [_ ->].
  do 3 (split; [reflexivity|]). split.
  - intros component. cbn [roots]. unfold combined. now rewrite nodup_In, in_app_iff.
  - exists order. cbn [roots]. fold nodes. eapply stable_order_reflects_actual_predecessors; eassumption.
Qed.

Theorem admitted_import_projection_is_on_source_lane b after grants realm imports row handles alias :
  declare_realm b grants realm imports = Some after -> In row imports -> allow row = Some handles ->
  In (Some alias) handles ->
  exists source p,
    F.resolve_unchecked (catalog b) (from row) (protocol row) = Some source /\
    D.get (A.known_aliases grants) alias = Some p /\ D.get (lanes b) (A.base_service p) = Some (F.lane source).
Proof.
  unfold declare_realm. destruct (forallb _ _) eqn:Rows; [|discriminate].
  intros _ Present Allowed Handle. rewrite forallb_forall in Rows. specialize (Rows row Present).
  unfold import_stamps_match in Rows. rewrite Allowed in Rows.
  destruct (F.resolve_unchecked (catalog b) (from row) (protocol row)) as [source|] eqn:Source in Rows;
    [|discriminate]. rewrite forallb_forall in Rows. specialize (Rows (Some alias) Handle). cbn beta iota in Rows.
  destruct (D.get (A.known_aliases grants) alias) as [projection|] eqn:Projection in Rows;
    [|discriminate]. unfold lane_is in Rows.
  destruct (D.get (lanes b) (A.base_service projection)) as [resolved|] eqn:Resolved in Rows;
    [|discriminate]. apply pair_is_exact in Rows as ->. now exists source, projection.
Qed.

Theorem two_way_prospective_edge_prevents_a_feasible_order table a b pending order :
  In a pending -> In b pending -> edges table a b = true -> edges table b a = true ->
  ~ FeasibleOrder table pending order.
Proof.
  intros A B AB BA Feasible. revert A B.
  induction Feasible as [|node pending later Found NoPredecessor Earlier IH]; intros A B; [contradiction|].
  assert (NotA : a <> node) by (intros ->; specialize (NoPredecessor b B); congruence).
  assert (NotB : b <> node) by (intros ->; specialize (NoPredecessor a A); congruence).
  apply IH; apply filter_In; split; try assumption; apply negb_true_iff, Nat.eqb_neq; assumption.
Qed.

End RealmCheck.
