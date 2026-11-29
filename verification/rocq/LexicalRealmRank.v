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
From Cordis Require Import Services.Listeners.
From CordisKeys Require Import Scoped ScopedTerm ScopedLexicalRank.
Require DirectLifecycle RealmReplay JointLifecycle.
Import ListNotations.

Module LexicalRank.
Module D := DirectLifecycle.DirectReplay.
Module R := RealmReplay.RealmCheck.

Module U := ScopedLexicalRank.
Definition Name := U.LexicalName nat nat.
Local Notation Public := (@U.PublicName nat nat).
Local Notation Private := (@U.PrivateName nat nat).
Local Notation Vacant := (@U.VacantName nat nat).
Definition name_eq := U.lexical_name_eq_dec Nat.eq_dec Nat.eq_dec.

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
(** Project the actual private declarations into the upstream lexical
    signature. Realm public export selection uses its own provider graph. *)
Local Definition signature_service := Listeners nat Nat.eq_dec.
Local Definition private_view table p : @Scoped.XComponent nat signature_service nat :=
  @Scoped.mkX nat signature_service nat
    [] (private_at table p) [] (fun _ => 0) PDone [] 0.
Definition nearest table := U.nearest_private Nat.eq_dec signature_service (private_view table).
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
  intros Context Found. apply U.nearest_private_declares_name in Found as [Ancestor Provides].
  split; [|split; [exact Provides|]];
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
Definition nearest_frame table := U.nearest_frame Nat.eq_dec signature_service (private_view table).

Lemma rekeyed_private_name table provider lane :
  In lane (private_at table provider) ->
  U.own_name Nat.eq_dec signature_service (private_view table) provider lane = Private provider lane.
Proof.
  intro Found. apply (U.name_membership Nat.eq_dec) in Found. unfold U.own_name.
  change ((if Scoped.nmem Nat.eq_dec lane (private_at table provider)
    then Private provider lane else Public lane) = Private provider lane).
  now rewrite Found.
Qed.

Lemma rekeyed_env_is_upstream table frames :
  rekeyed_env table frames =
  U.rekey_environment Nat.eq_dec signature_service (private_view table) frames.
Proof.
  unfold rekeyed_env, U.rekey_environment.
  induction frames as [|[provider scope] later IH]; [reflexivity|].
  cbn [flat_map]. rewrite IH. f_equal.
  unfold scoped_bindings. cbn [fst snd private_view Scoped.xprivs].
  apply map_ext_in. intros lane Declared. now rewrite rekeyed_private_name.
Qed.

Lemma nearest_placement_is_projected_frame table lane frames :
  nearest table lane (map fst frames) = option_map fst (nearest_frame table lane frames).
Proof. apply U.nearest_owner_projection. Qed.

Theorem rekeyed_scoped_environment_keeps_the_exact_nearest_binding_scope table lane frames provider scope :
  nearest_frame table lane frames = Some (provider, scope) ->
  Scoped.assoc name_eq (Private provider lane) (rekeyed_env table frames) = Some scope.
Proof.
  intro Found. assert (Declared : In lane (private_at table provider)).
  { unfold nearest_frame, U.nearest_frame in Found. apply find_some in Found as [_ Has].
    cbn [fst private_view Scoped.xprivs] in Has. now apply U.name_membership in Has. }
  rewrite rekeyed_env_is_upstream, <- (rekeyed_private_name _ _ _ Declared).
  exact (U.nearest_provider_scope Nat.eq_dec signature_service (private_view table)
    Nat.eq_dec lane frames provider scope Found).
Qed.

Theorem compiled_local_dependency_addresses_exact_scoped_key
    table dep frames provider owner_scope {C : Type} (fiber : @Scoped.XC Name C) :
  D.local dep = true -> nearest_frame table (D.service dep) frames = Some (provider, owner_scope) ->
  Scoped.env fiber = rekeyed_env table frames ->
  Scoped.dkey name_eq fiber (split_dep table (map fst frames) dep) = (owner_scope, Private provider (D.service dep)).
Proof.
  intros Local Found Environment. unfold split_dep, dep_name. rewrite Local, nearest_placement_is_projected_frame, Found.
  cbn [option_map fst Scoped.dkey]. unfold Name in Environment. rewrite Environment. unfold Scoped.assoc_or.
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
      | U.PublicName lane => match D.get (D.provisions (row_at table (source c))) lane with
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
      injection Key as -> _. apply U.nearest_private_declares_name in Nearest as [Ancestor _].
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
