(** A lexical private name pairs the physical lane with its provider's
    source placement. Occurrences keep their actual Scoped scopes. A clone
    fixes one valid nearest-first ancestry, and two clones inherit the same
    original rank if they have the same source placement.

    This rank certificate applies to a fixed accepted Realm catalog. A
    later successful admission supplies a new prospective graph and rank.
    Every clone must have a valid context in the certified graph. The
    translated bodies and reaction handlers must only target declared
    children. The theorem bounds the ancestry depth; a concrete compiler
    still has to enumerate and authenticate the clones it issues.

    Vacant denotes a private lane with no ancestor declaration. It cannot
    be provided. A declared ancestor can still be unavailable at runtime.
    Optional presence, exact provider PIDs, and operational agreement need
    the separate Scoped transition and optional-view checks. *)
From Stdlib Require Import List Bool PeanoNat Lia.
From Cordis Require Import Service Calculus Progress.
From CordisKeys Require Import Scoped ScopedTerm.
Require DirectLifecycle RealmReplay JointLifecycle.
Import ListNotations.

Module LexicalRank.
Module D := DirectLifecycle.DirectReplay.
Module R := RealmReplay.RealmCheck.

Inductive Name := Public (lane : nat) | Private (provider lane : nat) | Vacant (lane : nat).
Definition name_eq : forall a b : Name, {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Theorem feasible_order_has_bounded_rank table nodes order :
  R.FeasibleOrder table nodes order ->
  exists rank : nat -> nat, (forall node, rank node <= length order) /\
    forall provider consumer,
      In provider nodes -> In consumer nodes -> R.edges table provider consumer = true ->
      rank provider < rank consumer.
Proof.
  intros Ordered. induction Ordered as [|node pending later Found NoPredecessor Tail [rank [Bound Respect]]].
  - exists (fun _ => 0). split; [simpl; lia|intros ? ? Impossible; contradiction].
  - exists (fun p => if Nat.eqb p node then 0 else S (rank p)). split.
    + intros p. destruct (Nat.eqb p node); simpl; specialize (Bound p); lia.
    + intros provider consumer Provided Needed Edge.
      assert (Later : Nat.eqb consumer node = false).
      { apply Nat.eqb_neq. intros ->. rewrite (NoPredecessor _ Provided) in Edge. discriminate. }
      rewrite Later. destruct (Nat.eqb provider node) eqn:First; [lia|].
      apply (proj1 (Nat.succ_lt_mono _ _)), Respect; [| |exact Edge]; apply filter_In; split;
        try assumption; now apply negb_true_iff.
Qed.

Definition row_at (table : D.Map D.Declaration) p :=
  match D.get table p with Some row => row | None => D.declaration 0 [] [] [] end.
Definition private_at table p := R.private_lanes (row_at table p).
Definition requires_at table p := D.requirements (row_at table p).
Definition children_at table p := D.children (row_at table p).
Definition exports_at table p :=
  let provisions := D.provisions (row_at table p) in
  filter (fun lane => match D.get provisions lane with Some (Some _) => true | _ => false end) (map fst provisions).
Definition nearest table lane ancestors := find (fun p => D.member lane (private_at table p)) ancestors.
Definition dep_name table ancestors dep :=
  if D.local dep then
    match nearest table (D.service dep) ancestors with
    | Some provider => Private provider (D.service dep)
    | None => Vacant (D.service dep)
    end
  else Public (D.service dep).
Definition split_dep table ancestors dep :=
  if D.local dep then Scoped.Local (dep_name table ancestors dep) else Scoped.Global (dep_name table ancestors dep).

Lemma split_dep_name table ancestors dep : Scoped.dname (split_dep table ancestors dep) = dep_name table ancestors dep.
Proof. unfold split_dep. now destruct (D.local dep). Qed.

Inductive ContextOf table nodes root_nodes : nat -> list nat -> Prop :=
| RootContext source : In source root_nodes -> In source nodes -> ContextOf table nodes root_nodes source []
| ChildContext parent ancestors source :
    ContextOf table nodes root_nodes parent ancestors ->
    In source nodes -> In source (children_at table parent) ->
    ContextOf table nodes root_nodes source (parent :: ancestors).

Lemma context_source_in_nodes table nodes roots source ancestors :
  ContextOf table nodes roots source ancestors -> In source nodes.
Proof. destruct 1; assumption. Qed.

Inductive SpawnPath table : nat -> nat -> Prop :=
| one_spawn parent child : In child (children_at table parent) -> SpawnPath table parent child
| then_spawn provider parent child : SpawnPath table provider parent -> In child (children_at table parent) ->
    SpawnPath table provider child.

Theorem found_private_provider_is_a_declared_lexical_ancestor table nodes roots source ancestors lane provider :
  ContextOf table nodes roots source ancestors -> nearest table lane ancestors = Some provider ->
  In provider nodes /\ In lane (private_at table provider) /\ SpawnPath table provider source.
Proof.
  intros Context Found. unfold nearest in Found. apply find_some in Found as [Ancestor Provides].
  apply D.member_spec in Provides. split; [|split; [exact Provides|]];
    induction Context as [source _ _|parent earlier source Parent IH InNodes Child]; cbn [In] in Ancestor;
    try contradiction; destruct Ancestor as [<-|Member]; try (now apply IH).
  - eapply context_source_in_nodes. exact Parent.
  - now apply one_spawn.
  - eapply then_spawn; [now apply IH|exact Child].
Qed.

Definition Frame := (nat * Scoped.Scope)%type.
Definition scoped_bindings table (frame : Frame) : @Scoped.Env Name :=
  map (fun lane => (Private (fst frame) lane, snd frame)) (private_at table (fst frame)).
Definition rekeyed_env table frames : @Scoped.Env Name := flat_map (scoped_bindings table) frames.
Definition nearest_frame table lane (frames : list Frame) :=
  find (fun frame => D.member lane (private_at table (fst frame))) frames.

Lemma scoped_assoc_app name front rest :
  Scoped.assoc name_eq name (front ++ rest) =
  match Scoped.assoc name_eq name front with Some value => Some value | None => Scoped.assoc name_eq name rest end.
Proof.
  induction front as [|[key value] tail IH]; [reflexivity|]. cbn [app Scoped.assoc].
  destruct (Scoped.neqb name_eq name key); [reflexivity|exact IH].
Qed.

Lemma private_names_compare_exact_placement_and_lane left provider right lane :
  Scoped.neqb name_eq (Private left right) (Private provider lane) =
    (Nat.eqb left provider && Nat.eqb right lane).
Proof.
  unfold Scoped.neqb. destruct (name_eq (Private left right) (Private provider lane)) as [Same|Other].
  - injection Same as -> ->. now rewrite !Nat.eqb_refl.
  - symmetry. apply Bool.not_true_iff_false. rewrite andb_true_iff, !Nat.eqb_eq.
    intros [-> ->]; contradiction.
Qed.

Lemma scoped_lookup_in_frame names origin scope provider lane :
  Scoped.assoc name_eq (Private provider lane) (map (fun name => (Private origin name, scope)) names) =
  if Nat.eqb provider origin && D.member lane names then Some scope else None.
Proof.
  unfold D.member. induction names as [|key rest IH].
  - cbn [map Scoped.assoc existsb]. now rewrite andb_false_r.
  - cbn [map Scoped.assoc existsb]. rewrite private_names_compare_exact_placement_and_lane, IH.
    destruct (Nat.eqb provider origin), (Nat.eqb lane key), (existsb (Nat.eqb lane) rest); reflexivity.
Qed.

Lemma nearest_placement_is_projected_frame table lane frames :
  nearest table lane (map fst frames) = option_map fst (nearest_frame table lane frames).
Proof.
  induction frames as [|[provider scope] rest IH]; [reflexivity|].
  cbn [nearest nearest_frame map find fst]. destruct (D.member lane (private_at table provider)); [reflexivity|exact IH].
Qed.

Theorem rekeyed_scoped_environment_keeps_the_exact_nearest_binding_scope table lane frames provider scope :
  nearest_frame table lane frames = Some (provider, scope) ->
  Scoped.assoc name_eq (Private provider lane) (rekeyed_env table frames) = Some scope.
Proof.
  induction frames as [|[origin current_scope] rest IH]; [discriminate|].
  cbn [nearest_frame find fst rekeyed_env flat_map].
  rewrite scoped_assoc_app. unfold scoped_bindings. cbn [fst snd]. rewrite scoped_lookup_in_frame.
  destruct (D.member lane (private_at table origin)) eqn:Has.
  - intros [= <- <-]. now rewrite Nat.eqb_refl.
  - rewrite andb_false_r. apply IH.
Qed.

Theorem compiled_local_dependency_addresses_exact_scoped_key
    table dep frames provider owner_scope {C : Type} (fiber : @Scoped.XC Name C) :
  D.local dep = true -> nearest_frame table (D.service dep) frames = Some (provider, owner_scope) ->
  Scoped.env fiber = rekeyed_env table frames ->
  Scoped.dkey name_eq fiber (split_dep table (map fst frames) dep) = (owner_scope, Private provider (D.service dep)).
Proof.
  intros Local Found Environment. unfold split_dep, dep_name. rewrite Local, nearest_placement_is_projected_frame, Found.
  cbn [option_map fst Scoped.dkey]. rewrite Environment. unfold Scoped.assoc_or.
  now rewrite (rekeyed_scoped_environment_keeps_the_exact_nearest_binding_scope _ _ _ _ _ Found).
Qed.

Section RankLift.
Context (table : D.Map D.Declaration) (nodes roots : list nat) (rank : nat -> nat).
Hypothesis declared : forall p, In p nodes -> exists row, D.get table p = Some row.
Hypothesis graph_rank : forall p c, In p nodes -> In c nodes -> R.edges table p c = true -> rank p < rank c.

Lemma declared_child_increases_rank provider child :
  In provider nodes -> In child nodes -> In child (children_at table provider) -> rank provider < rank child.
Proof.
  intros Provider Consumer Child. apply graph_rank; try assumption.
  destruct (declared _ Provider) as [src Source], (declared _ Consumer) as [dst Target].
  unfold children_at, row_at in Child. rewrite Source in Child.
  unfold R.edges. rewrite Source, Target. apply orb_true_iff. left. now apply D.member_spec.
Qed.

Lemma lexical_ancestor_increases_rank source ancestors provider :
  ContextOf table nodes roots source ancestors -> In provider ancestors -> rank provider < rank source.
Proof.
  intros Context. induction Context as [source _ _|parent earlier source Above IH Source Child].
  - contradiction.
  - intros [<-|More].
    + eapply declared_child_increases_rank; [eapply context_source_in_nodes; exact Above|exact Source|exact Child].
    + eapply Nat.lt_trans; [now apply IH|].
      eapply declared_child_increases_rank; [eapply context_source_in_nodes; exact Above|exact Source|exact Child].
Qed.

Theorem certified_ancestry_depth_is_bounded_by_source_rank source ancestors :
  ContextOf table nodes roots source ancestors -> length ancestors <= rank source.
Proof.
  induction 1 as [source _ _|parent prior source Parent IH Source Child]; [cbn; lia|].
  pose proof (declared_child_increases_rank parent source (context_source_in_nodes _ _ _ _ _ Parent) Source Child) as Edge.
  cbn [length]. lia.
Qed.

Lemma public_dependency_increases_rank provider consumer lane dep :
  In provider nodes -> In consumer nodes -> In lane (exports_at table provider) ->
  In dep (requires_at table consumer) -> D.local dep = false -> D.service dep = lane -> rank provider < rank consumer.
Proof.
  intros Provider Consumer Export Require Global Key. apply graph_rank; try assumption.
  destruct (declared _ Provider) as [src Source], (declared _ Consumer) as [dst Target].
  unfold exports_at, requires_at, row_at in *. rewrite Source in Export. rewrite Target in Require.
  apply filter_In in Export as [_ Visible]. unfold R.edges. rewrite Source, Target.
  apply orb_true_iff. right. apply existsb_exists. exists dep. split; [exact Require|].
  now rewrite Global, Key.
Qed.

Context {Sigma : Service} {Clone : Type}.
Context (source : Clone -> nat) (ancestry : Clone -> list nat).
Hypothesis valid_clone : forall c, ContextOf table nodes roots (source c) (ancestry c).

Context (translated_body : Clone -> @Prog Name Sigma Clone) (translated_reacts : Clone -> list Clone).
Context (root_slot : Clone -> nat).
Definition scoped_table c : @Scoped.XComponent Name Sigma Clone :=
  @Scoped.mkX Name Sigma Clone
    (map (split_dep table (ancestry c)) (requires_at table (source c)))
    (map (Private (source c)) (private_at table (source c)))
    (map Public (exports_at table (source c)))
    (fun name => match name with
      | Public lane => match D.get (D.provisions (row_at table (source c))) lane with
                       | Some (Some priority) => priority | _ => 0 end
      | _ => 0 end) (translated_body c) (translated_reacts c) (root_slot c).

Hypothesis only_admitted_children : forall a b,
  @ScopedTerm.KSpawns Name Sigma Clone scoped_table a b -> In (source b) (children_at table (source a)).

Theorem private_name_splitting_recovers_upstream_kabove a b :
  @ScopedTerm.KAbove Name Sigma Clone scoped_table a b -> rank (source a) < rank (source b).
Proof.
  intros [(name & Provided & Required)|Spawn].
  - unfold Scoped.xprovs in Provided. cbn [scoped_table Scoped.xprivs Scoped.xexports] in Provided.
    cbn [scoped_table Scoped.xdeps] in Required. rewrite map_map in Required.
    apply in_map_iff in Required as (dep & Key & Require). rewrite split_dep_name in Key.
    apply in_app_iff in Provided as [PrivateProvided|PublicProvided].
    + apply in_map_iff in PrivateProvided as (lane & <- & DeclaredPrivate).
      unfold dep_name in Key. destruct (D.local dep) eqn:Local; [|discriminate].
      destruct (nearest table (D.service dep) (ancestry b)) as [provider|] eqn:Nearest; [|discriminate].
      injection Key as -> _. unfold nearest in Nearest. apply find_some in Nearest as [Ancestor _].
      eapply lexical_ancestor_increases_rank; [apply valid_clone|exact Ancestor].
    + apply in_map_iff in PublicProvided as (lane & <- & Exported).
      unfold dep_name in Key. destruct (D.local dep) eqn:Local.
      * now destruct (nearest _ _ _) in Key.
      * injection Key as Lane. eapply public_dependency_increases_rank; try eassumption;
          eapply context_source_in_nodes; apply valid_clone.
  - eapply declared_child_increases_rank; [eapply context_source_in_nodes; apply valid_clone|
      eapply context_source_in_nodes; apply valid_clone|]. now apply only_admitted_children.
Qed.
End RankLift.

Module J := JointLifecycle.JointReplay.
Definition admitted_placements before after :=
  let table := D.declarations (J.direct before) in
  R.catalog_closure table (length table) (R.roots (J.realm_book after)).

Lemma admitted_nodes_have_declared_source_rows before after proposed :
  J.next before (J.RealmAdmit proposed) = Some after ->
  forall p, In p (admitted_placements before after) -> exists row, D.get (D.declarations (J.direct before)) p = Some row.
Proof.
  intros Accepted. apply J.accepted_realm_plan in Accepted. cbn [J.realm_plan] in Accepted.
  unfold R.admit in Accepted. set (previous := J.realm_book before) in *.
  set (table := D.declarations (J.direct before)) in *.
  set (all_roots := nodup Nat.eq_dec (R.roots previous ++ proposed)) in *.
  set (nodes := R.catalog_closure table (length table) all_roots) in *.
  destruct (_ && _ && _) eqn:Checks in Accepted; [|discriminate].
  destruct (R.stable_order table (length nodes) nodes) in Accepted; [|discriminate].
  unfold admitted_placements. cbn [D.then_check] in Accepted. apply D.guarded_accept in Accepted as [_ ->].
  cbn [R.roots]. fold table previous all_roots nodes.
  intros p InNodes. rewrite !andb_true_iff in Checks.
  destruct Checks as [[_ _] Declared]. rewrite forallb_forall in Declared.
  specialize (Declared p InNodes). apply andb_true_iff in Declared as [Found _].
  unfold D.has in Found. destruct (D.get table p) eqn:At; [eauto|discriminate].
Qed.

Section ActualRealmCatalog.
Context (before after : J.CombinedState) (proposed : list nat).
Hypothesis accepted : J.next before (J.RealmAdmit proposed) = Some after.
Context {Sigma : Service} {Clone : Type}.
Context (source : Clone -> nat) (ancestry : Clone -> list nat)
  (body : Clone -> @Prog Name Sigma Clone) (reacts : Clone -> list Clone) (slot : Clone -> nat).
Local Definition table := D.declarations (J.direct before).
Local Definition cloned := scoped_table table source ancestry body reacts slot.
Hypothesis exact_context : forall c,
  ContextOf table (admitted_placements before after) (R.roots (J.realm_book after)) (source c) (ancestry c).
Hypothesis legal_bodies : forall a b, ScopedTerm.KSpawns Sigma cloned a b ->
  In (source b) (children_at table (source a)).

Theorem actual_admission_yields_bounded_upstream_rank_for_contextual_clones :
  exists rank bound, (forall c, length (ancestry c) <= rank c /\ rank c <= bound) /\
    (forall a b, ScopedTerm.KAbove Sigma cloned a b -> rank a < rank b).
Proof.
  pose proof (J.checked_realm_extension_is_atomic_and_validates_prospective_predecessors _ _ _ accepted)
    as (_ & _ & _ & _ & _ & order & Ordered).
  change (R.FeasibleOrder table (admitted_placements before after) order) in Ordered.
  destruct (feasible_order_has_bounded_rank _ _ _ Ordered) as (rank & Bound & Increases).
  pose proof (admitted_nodes_have_declared_source_rows _ _ _ accepted) as Declared.
  exists (fun c => rank (source c)), (length order); split.
  - intros c; split; [|apply Bound].
    eapply certified_ancestry_depth_is_bounded_by_source_rank; [exact Declared|exact Increases|apply exact_context].
  - intros a b Above. eapply private_name_splitting_recovers_upstream_kabove;
      [exact Declared|exact Increases|exact exact_context|exact legal_bodies|exact Above].
Qed.
End ActualRealmCatalog.

End LexicalRank.
Print Assumptions LexicalRank.feasible_order_has_bounded_rank.
Print Assumptions LexicalRank.found_private_provider_is_a_declared_lexical_ancestor.
Print Assumptions LexicalRank.private_name_splitting_recovers_upstream_kabove.
Print Assumptions LexicalRank.certified_ancestry_depth_is_bounded_by_source_rank.
Print Assumptions LexicalRank.compiled_local_dependency_addresses_exact_scoped_key.
Print Assumptions LexicalRank.actual_admission_yields_bounded_upstream_rank_for_contextual_clones.
