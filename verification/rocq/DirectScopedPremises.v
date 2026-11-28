(** Finite premises for the upstream theorem on the direct structural shadow.
    Rank witnesses are keyed by source components, including both kinds of
    shadow alias. An absent source has an empty body and no dependency edges. *)
From Stdlib Require Import List Bool PeanoNat Lia.
From Cordis Require Import Calculus Confluence Progress Termination.
From CordisKeys Require Import Scoped ScopedTerm.
Require Import Extract DirectLifecycle DirectScopedBegin.
Import ListNotations.

Module DirectScopedPremises.
Module B := DirectScopedBegin.DirectScopedBegin.
Module D := DirectLifecycle.DirectReplay.
Local Abbreviation Sigma := contrib_service.
Local Abbreviation Manifest := (D.Map B.Row).

Definition row_stages (r : B.Row) :=
  flat_map (fun effect => match effect with B.Stage name => [name] | B.Child _ => [] end)
    (B.body r).
Definition row_spawns (r : B.Row) :=
  flat_map (fun effect => match effect with B.Child component => [component] | B.Stage _ => [] end)
    (B.body r).
Definition row_needs (r : B.Row) := map D.service (B.required_deps (B.declaration r)).
Definition row_globals (r : B.Row) :=
  map D.service (filter (fun d => negb (D.local d)) (B.required_deps (B.declaration r))).
Definition row_provides (r : B.Row) := map fst (D.provisions (B.declaration r)).

Definition manifest_bound (rows : Manifest) :=
  fold_right Nat.max 0 (map (fun entry => length (B.body (snd entry))) rows).
Definition source_rank (ranks : D.Map nat) component :=
  match D.get ranks component with Some rank => rank | None => 0 end.
Definition manifest_rank ranks alias := source_rank ranks (B.source alias).
Definition manifest_rank_bound (ranks : D.Map nat) := fold_right Nat.max 0 (map snd ranks).

(** Only paths ending in PDone must supply all declared provisions. *)
Definition manifest_total_provision (rows : Manifest) :=
  forallb (fun '(_, r) =>
    B.fails r || forallb (fun name => D.member name (row_stages r)) (row_provides r)) rows.

Definition name_edge from to :=
  existsb (fun name => D.member name (row_needs to)) (row_provides from).

Definition row_ranked (rows : Manifest) (ranks : D.Map nat) (entry : nat * B.Row) :=
  let '(parent, row) := entry in
  let before child := source_rank ranks parent <? source_rank ranks child in
  forallb (fun child => D.has rows child && before child) (row_spawns row) &&
  forallb (fun '(other, target) => if name_edge row target then before other else true) rows.

Definition manifest_ranked (rows : Manifest) ranks := forallb (row_ranked rows ranks) rows.

Definition manifest_globals_inherited (rows : Manifest) :=
  forallb (fun '(_, row) =>
    forallb (fun child =>
      forallb (fun name => D.member name (row_globals row))
        (row_globals (B.row_at rows child))) (row_spawns row)) rows.

(** Trace replay may project optional dependencies away. Endpoint agreement
    uses the complete declaration only when that projection deletes no edge. *)
Definition manifest_required_only (rows : Manifest) :=
  forallb (fun '(_, row) => forallb (fun dep => negb (D.optional dep))
    (D.requirements (B.declaration row))) rows.

Definition manifest_certified rows ranks :=
  manifest_total_provision rows && manifest_ranked rows ranks && manifest_globals_inherited rows.

Lemma get_member {A} (rows : D.Map A) key value :
  D.get rows key = Some value -> In (key, value) rows.
Proof.
  unfold D.get.
  destruct (find (fun row => Nat.eqb key (fst row)) rows) as [[found current]|] eqn:At;
    cbn [option_map]; [|discriminate].
  intros E; injection E as <-.
  apply find_some in At as [Member Equal].
  cbn in Equal. apply Nat.eqb_eq in Equal. now subst found.
Qed.

Lemma manifest_required_only_spec rows :
  manifest_required_only rows = true <->
  forall component row dep, In (component, row) rows ->
    In dep (D.requirements (B.declaration row)) -> D.optional dep = false.
Proof.
  unfold manifest_required_only. split.
  - intros Checked component row dep Declared Needed.
    apply forallb_forall with (x := (component, row)) in Checked; [|exact Declared].
    cbn in Checked. apply forallb_forall with (x := dep) in Checked; [|exact Needed].
    now apply negb_true_iff in Checked.
  - intros Required. apply forallb_forall. intros [component row] Declared; cbn.
    apply forallb_forall. intros dep Needed. apply negb_true_iff.
    eapply Required; eassumption.
Qed.

Theorem certified_manifest_preserves_declared_dependencies rows :
  manifest_required_only rows = true ->
  forall component,
    B.required_deps (B.declaration (B.row_at rows component)) =
    D.requirements (B.declaration (B.row_at rows component)).
Proof.
  intros Certificate component.
  pose proof (proj1 (manifest_required_only_spec rows) Certificate) as Required.
  unfold B.row_at. destruct (D.get rows component) as [row|] eqn:Found; [|reflexivity].
  pose proof (get_member _ _ _ Found) as Listed.
  specialize (Required component row).
  unfold B.required_deps.
  assert (All : forall dep, In dep (D.requirements (B.declaration row)) -> negb (D.optional dep) = true).
  { intros dep Needed. apply negb_true_iff. now apply Required. }
  clear Required.
  revert All; induction (D.requirements (B.declaration row)) as [|dep rest IH]; intros All; cbn.
  - reflexivity.
  - rewrite All by now left. f_equal. apply IH. intros other Needed. now apply All, or_intror.
Qed.

Lemma fold_max_member numbers n :
  In n numbers -> n <= fold_right Nat.max 0 numbers.
Proof.
  induction numbers as [|value rest IH]; cbn; [contradiction|].
  intros [<-|Member]; [apply Nat.le_max_l|].
  eapply Nat.le_trans; [now apply IH|apply Nat.le_max_r].
Qed.

Lemma compiled_body_bounded effects fails bound :
  length effects <= bound -> Bounded Sigma bound (B.compile effects fails).
Proof.
  revert bound; induction effects as [|effect rest IH]; intros bound Fit.
  - destruct fails; constructor.
  - destruct bound as [|remaining]; [simpl in Fit; lia|].
    assert (TailFits : length rest <= remaining) by (simpl in Fit; lia).
    destruct effect; simpl; constructor; now apply IH.
Qed.

Lemma compiled_body_has_stage effects fails name :
  In (B.Stage name) effects -> AllDoneProv Sigma name (B.compile effects fails).
Proof.
  induction effects as [|effect rest IH]; cbn [In B.compile]; [contradiction|].
  destruct effect; intros [Here|Later].
  - inversion Here; constructor.
  - apply adp_prov. now apply IH.
  - discriminate.
  - apply adp_spawn. now apply IH.
Qed.

Lemma compiled_failed_body_total effects name :
  AllDoneProv Sigma name (B.compile effects true).
Proof.
  induction effects as [|[key|child] rest IH]; cbn [B.compile].
  - apply adp_fail.
  - now apply adp_prov.
  - now apply adp_spawn.
Qed.

Lemma manifest_bounds_row rows component :
  length (B.body (B.row_at rows component)) <= manifest_bound rows.
Proof.
  unfold B.row_at, manifest_bound.
  destruct (D.get rows component) as [row|] eqn:Found.
  - apply fold_max_member, in_map_iff. exists (component, row); split; [reflexivity |].
    now apply get_member.
  - cbn [B.default_row B.body]. apply Nat.le_0_l.
Qed.

Theorem compiled_manifest_bounded rows alias :
  Bounded Sigma (manifest_bound rows) (Scoped.xbody Sigma (B.table rows alias)).
Proof. apply compiled_body_bounded, manifest_bounds_row. Qed.

Theorem manifest_component_rank_bounded ranks alias :
  manifest_rank ranks alias <= manifest_rank_bound ranks.
Proof.
  unfold manifest_rank, source_rank, manifest_rank_bound.
  destruct (D.get ranks (B.source alias)) as [rank|] eqn:Found; [|apply Nat.le_0_l].
  apply fold_max_member, in_map_iff. exists (B.source alias, rank); split; [reflexivity |].
  now apply get_member.
Qed.

Lemma row_stage_member row name :
  In name (row_stages row) -> In (B.Stage name) (B.body row).
Proof.
  unfold row_stages. intros Member.
  apply in_flat_map in Member as ([key|child] & Effect & Name); cbn in Name; [|contradiction].
  destruct Name as [<-|[]]; exact Effect.
Qed.

Lemma table_provisions_names rows alias name :
  In name (Scoped.xprovs Sigma (B.table rows) alias) <->
  In name (row_provides (B.row_at rows (B.source alias))).
Proof.
  unfold row_provides.
  cbn [Scoped.xprovs B.table Scoped.xprivs Scoped.xexports].
  unfold B.private_keys, B.public_keys.
  split.
  - intros Provided. apply in_app_or in Provided as [Private|Public]; apply in_map_iff.
    + apply in_flat_map in Private as ([key [priority|]] & At & Name); cbn in Name; [contradiction|].
      destruct Name as [->|[]]. exists (name, None); split; [reflexivity|exact At].
    + apply in_flat_map in Public as ([key [priority|]] & At & Name); cbn in Name; [|contradiction].
      destruct Name as [->|[]]. exists (name, Some priority); split; [reflexivity|exact At].
  - intros Provided. apply in_map_iff in Provided as ([key [priority|]] & <- & At); apply in_or_app.
    + right. apply in_flat_map. exists (key, Some priority); cbn; auto.
    + left. apply in_flat_map. exists (key, None); cbn; auto.
Qed.

Theorem certified_manifest_total_provision rows :
  manifest_total_provision rows = true ->
  forall alias name, In name (Scoped.xprovs Sigma (B.table rows) alias) ->
    AllDoneProv Sigma name (Scoped.xbody Sigma (B.table rows alias)).
Proof.
  intros Checked alias name Provided.
  apply table_provisions_names in Provided.
  cbn [B.table Scoped.xbody]. unfold B.row_at in *.
  destruct (D.get rows (B.source alias)) as [row|] eqn:Found; [|contradiction].
  destruct (B.fails row) eqn:Terminal; [apply compiled_failed_body_total|].
  apply compiled_body_has_stage, row_stage_member.
  unfold manifest_total_provision in Checked.
  apply forallb_forall with (x := (B.source alias, row)) in Checked; [|now apply get_member].
  cbn in Checked. rewrite Terminal in Checked. cbn in Checked.
  apply D.member_spec. exact (proj1 (forallb_forall _ _) Checked name Provided).
Qed.

Lemma table_dependencies_names rows alias :
  map Scoped.dname (Scoped.xdeps Sigma (B.table rows alias)) =
    row_needs (B.row_at rows (B.source alias)).
Proof.
  unfold row_needs. cbn [B.table Scoped.xdeps].
  rewrite map_map. apply map_ext. intros dep. unfold B.to_dep.
  now destruct (D.local dep).
Qed.

Lemma table_globals_names rows alias :
  Scoped.globals Sigma (B.table rows) alias = row_globals (B.row_at rows (B.source alias)).
Proof.
  unfold Scoped.globals, row_globals. cbn [B.table Scoped.xdeps].
  induction (B.required_deps (B.declaration (B.row_at rows (B.source alias)))) as [|dep rest IH];
    [reflexivity|].
  cbn [map filter Scoped.omap]. unfold B.to_dep at 1.
  destruct (D.local dep); cbn; now rewrite IH.
Qed.

Lemma compiled_body_spawn effects fails child :
  SpawnIn Sigma (B.ChildBase child) (B.compile effects fails) <-> In (B.Child child) effects.
Proof.
  induction effects as [|[name|component] rest IH]; cbn [B.compile In].
  - split; [destruct fails; intro H; inversion H|contradiction].
  - split.
    + intros H. right. apply IH. now inversion H.
    + intros [Equal|Later]; [discriminate|].
      apply spi_prov. now apply IH.
  - split.
    + intros H. inversion H; subst; [now left|right; now apply IH].
    + intros [Equal|Later].
      * inversion Equal; apply spi_here.
      * apply spi_spawn. now apply IH.
Qed.

Lemma compiled_body_no_root_spawn effects fails component slot :
  ~ SpawnIn Sigma (B.RootAlias component slot) (B.compile effects fails).
Proof.
  induction effects as [|[name|child] rest IH]; cbn [B.compile]; intro Spawns.
  - destruct fails; inversion Spawns.
  - inversion Spawns; contradiction.
  - inversion Spawns; contradiction.
Qed.

Lemma row_spawn_member row child :
  In child (row_spawns row) <-> In (B.Child child) (B.body row).
Proof.
  unfold row_spawns. rewrite in_flat_map.
  split.
  - intros ([name|component] & Effect & At); cbn in At; [contradiction|].
    destruct At as [<-|[]]; exact Effect.
  - intros Effect. exists (B.Child child); cbn; auto.
Qed.

Lemma table_spawn_edge rows parent child :
  KSpawns Sigma (B.table rows) parent child <->
    exists code, child = B.ChildBase code /\ In code (row_spawns (B.row_at rows (B.source parent))).
Proof.
  unfold KSpawns. cbn [B.table Scoped.xbody Scoped.xreacts].
  destruct child as [code|code slot].
  - rewrite compiled_body_spawn, <- row_spawn_member.
    split.
    + intros [Member|[]]. now exists code.
    + intros (child & Same & Listed). inversion Same; auto.
  - split.
    + intros [Spawn|[]]. exfalso; now apply compiled_body_no_root_spawn in Spawn.
    + intros (child & Same & _); discriminate.
Qed.

Lemma name_edge_spec from to :
  name_edge from to = true <->
    exists name, In name (row_provides from) /\ In name (row_needs to).
Proof.
  unfold name_edge. rewrite existsb_exists.
  setoid_rewrite D.member_spec. reflexivity.
Qed.

Lemma checked_rank_row rows ranks component row :
  manifest_ranked rows ranks = true -> D.get rows component = Some row ->
  (forall child, In child (row_spawns row) ->
    D.has rows child = true /\ source_rank ranks component < source_rank ranks child) /\
  (forall other target, D.get rows other = Some target -> name_edge row target = true ->
    source_rank ranks component < source_rank ranks other).
Proof.
  unfold manifest_ranked.
  intros Ranked Found.
  apply forallb_forall with (x := (component, row)) in Ranked; [|now apply get_member].
  unfold row_ranked in Ranked. apply andb_true_iff in Ranked as [Children Names].
  split.
  - intros child Listed.
    apply forallb_forall with (x := child) in Children; [|exact Listed].
    apply andb_true_iff in Children as [Present Less].
    split; [exact Present|now apply Nat.ltb_lt].
  - intros other target FoundOther Edge.
    apply forallb_forall with (x := (other, target)) in Names; [|now apply get_member].
    rewrite Edge in Names. now apply Nat.ltb_lt.
Qed.

Lemma checked_rank_edge rows ranks parent child :
  manifest_ranked rows ranks = true -> KAbove Sigma (B.table rows) parent child ->
  exists row target, D.get rows (B.source parent) = Some row /\
    D.get rows (B.source child) = Some target /\ manifest_rank ranks parent < manifest_rank ranks child.
Proof.
  intros Checked Edge. unfold manifest_rank.
  destruct Edge as [(name & Provides & Needs)|Spawn].
  - apply table_provisions_names in Provides.
    rewrite table_dependencies_names in Needs.
    unfold B.row_at in Provides, Needs.
    destruct (D.get rows (B.source parent)) as [row|] eqn:Parent; [|contradiction].
    destruct (D.get rows (B.source child)) as [target|] eqn:Child; [|contradiction].
    exists row, target; split; [reflexivity|]; split; [reflexivity|].
    eapply (proj2 (checked_rank_row _ _ _ _ Checked Parent)); [exact Child|].
    apply name_edge_spec. exists name; auto.
  - apply table_spawn_edge in Spawn as (component & -> & Listed).
    unfold B.row_at in Listed.
    destruct (D.get rows (B.source parent)) as [row|] eqn:Parent; [|contradiction].
    destruct (proj1 (checked_rank_row _ _ _ _ Checked Parent) component Listed) as [Present Less].
    unfold D.has in Present.
    destruct (D.get rows component) as [target|] eqn:Child; [|discriminate].
    exists row, target; auto.
Qed.

Theorem certified_manifest_ranked rows ranks :
  manifest_ranked rows ranks = true ->
  forall parent child, KAbove Sigma (B.table rows) parent child ->
    manifest_rank ranks parent < manifest_rank ranks child.
Proof.
  intros Checked parent child Edge.
  now apply (checked_rank_edge _ ranks _ _ Checked) in Edge as (? & ? & _ & _ & ?).
Qed.

Theorem absent_manifest_source_isolated rows ranks alias :
  manifest_ranked rows ranks = true -> D.get rows (B.source alias) = None ->
  forall other, ~ KAbove Sigma (B.table rows) alias other /\
               ~ KAbove Sigma (B.table rows) other alias.
Proof.
  intros Checked Absent other; split; intro Edge.
  all: apply (checked_rank_edge _ ranks _ _ Checked) in Edge as (? & ? & Parent & Child & _);
    congruence.
Qed.

Theorem certified_manifest_globals_inherited rows :
  manifest_globals_inherited rows = true ->
  forall parent child, KSpawns Sigma (B.table rows) parent child ->
    forall name, In name (Scoped.globals Sigma (B.table rows) child) ->
      In name (Scoped.globals Sigma (B.table rows) parent).
Proof.
  intros Checked parent child Spawn name Needed.
  apply table_spawn_edge in Spawn as (component & -> & Listed).
  rewrite table_globals_names in Needed |- *.
  unfold manifest_globals_inherited in Checked.
  unfold B.row_at in Listed |- *.
  destruct (D.get rows (B.source parent)) as [row|] eqn:Parent; [|contradiction].
  apply forallb_forall with (x := (B.source parent, row)) in Checked; [|now apply get_member].
  apply forallb_forall with (x := component) in Checked; [|exact Listed].
  apply D.member_spec. exact (proj1 (forallb_forall _ _) Checked name Needed).
Qed.

Theorem certified_manifest_premises rows ranks :
  manifest_certified rows ranks = true ->
  (forall alias, Bounded Sigma (manifest_bound rows) (Scoped.xbody Sigma (B.table rows alias))) /\
  (forall alias name, In name (Scoped.xprovs Sigma (B.table rows) alias) ->
    AllDoneProv Sigma name (Scoped.xbody Sigma (B.table rows alias))) /\
  (forall parent child, KAbove Sigma (B.table rows) parent child ->
    manifest_rank ranks parent < manifest_rank ranks child) /\
  (forall alias, manifest_rank ranks alias <= manifest_rank_bound ranks) /\
  (forall parent child, KSpawns Sigma (B.table rows) parent child ->
    forall name, In name (Scoped.globals Sigma (B.table rows) child) ->
      In name (Scoped.globals Sigma (B.table rows) parent)).
Proof.
  unfold manifest_certified.
  rewrite !andb_true_iff. intros [[Total Ranked] Inherited].
  split; [apply compiled_manifest_bounded|].
  split; [now apply certified_manifest_total_provision|].
  split; [now apply certified_manifest_ranked|].
  split; [apply manifest_component_rank_bounded|].
  now apply certified_manifest_globals_inherited.
Qed.

End DirectScopedPremises.
