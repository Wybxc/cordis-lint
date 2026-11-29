(** Extending a finite structural Scoped manifest leaves every old word
    unchanged, including refusals and physical captures. A future row has
    no candidate until a later real transition creates its fibre. Rows for
    already declared spawn targets belong to the old closed support even
    when those targets have no current fibre. *)
From Stdlib Require Import List Bool PeanoNat.
From Cordis Require Import Prelude Service Calculus.
From Cordis Require CatalogExtension Progress.
From CordisKeys Require Import Scoped.
Require Import Extract.
Require DirectScopedBegin.
Import ListNotations.

Module CatalogTransport.
Module B := DirectScopedBegin.DirectScopedBegin.
Module D := B.D.
Local Abbreviation Sigma := contrib_service.
Local Abbreviation Key := (Scoped.Key (N := nat)).
Local Abbreviation XC := (Scoped.XC (N := nat) (C := B.Alias)).
Local Abbreviation State := (@Calculus.State Key Sigma XC).
Local Abbreviation Label := (@Calculus.Label B.Alias).
Local Abbreviation table := B.table.

Section Transport.
Context (old final : B.D.Map B.Row) (admitted : nat -> Prop).
Hypothesis immutable_rows : forall c, admitted c -> B.row_at old c = B.row_at final c.
Hypothesis child_closure : forall c d, admitted c ->
  In (B.Child d) (B.body (B.row_at old c)) -> admitted d.

Definition old_alias (c : B.Alias) := admitted (B.source c).
Definition old_instance (x : XC) := old_alias (Scoped.base x).

Lemma table_agrees c : old_alias c -> table old c = table final c.
Proof. intros H; unfold table; rewrite immutable_rows by exact H; reflexivity. Qed.

Lemma child_agrees x seg c : old_instance x -> old_alias c ->
  Scoped.child Nat.eq_dec Sigma (table old) x seg c =
  Scoped.child Nat.eq_dec Sigma (table final) x seg c.
Proof.
  intros Hx Hc. unfold Scoped.child, Scoped.child_env, Scoped.inherit, Scoped.globals.
  now rewrite (table_agrees _ Hx), (table_agrees _ Hc).
Qed.

Lemma lift_agrees x cursor effects fail : old_instance x ->
  (forall c, In (B.Child c) effects -> admitted c) ->
  Scoped.lift Nat.eq_dec Sigma (table old) x cursor (B.compile effects fail) =
  Scoped.lift Nat.eq_dec Sigma (table final) x cursor (B.compile effects fail).
Proof.
  revert cursor; induction effects as [|[name|c] rest IH]; intros cursor Hx Hchildren.
  - destruct fail; reflexivity.
  - simpl. f_equal. apply IH; auto. intros d Hd. apply Hchildren; now right.
  - simpl. rewrite child_agrees by (auto; apply Hchildren; now left).
    f_equal. apply IH; auto. intros d Hd. apply Hchildren; now right.
Qed.

Lemma program_agrees x : old_instance x ->
  Scoped.prog' Nat.eq_dec Sigma (table old) x = Scoped.prog' Nat.eq_dec Sigma (table final) x.
Proof.
  intros Hx. unfold Scoped.prog', Scoped.xprovs.
  rewrite (table_agrees _ Hx).
  cbn [B.table Scoped.xbody Scoped.xreacts Scoped.handlers].
  rewrite <- (immutable_rows (B.source (Scoped.base x)) Hx).
  f_equal. apply lift_agrees; auto. intros d Hd; eapply child_closure; eauto.
Qed.

Definition core rows := Scoped.prog' Nat.eq_dec Sigma (table rows).
Definition live_old (s : State) :=
  forall n f, fibers Sigma s n = Some f -> old_instance (comp Sigma f).

Fixpoint body_old (p : @Prog Key Sigma XC) : Prop :=
  match p with
  | PSpawn x rest => old_instance x /\ body_old rest
  | PProvide _ _ rest => body_old rest
  | POp _ _ resume => forall v, body_old (resume v)
  | PDone | PFail => True
  end.

Definition residuals_old (s : State) :=
  forall n f p undo view, fibers Sigma s n = Some f ->
    life Sigma f = Loading Sigma p undo view -> body_old p.
Definition supported s := live_old s /\ residuals_old s.
Definition old_label (l : Label) :=
  match l with OInsert c => old_alias c | _ => True end.

Lemma current_candidate s y n : live_old s ->
  Scoped.candidate Nat.eq_dec Sigma (table old) s y n =
  Scoped.candidate Nat.eq_dec Sigma (table final) s y n.
Proof.
  intros H. unfold Scoped.candidate.
  destruct (fibers Sigma s n) as [f|] eqn:Hf; [|reflexivity].
  now rewrite (table_agrees _ (H _ _ Hf)).
Qed.

Lemma current_candidates s y : live_old s ->
  Scoped.candidates Nat.eq_dec Sigma (table old) s y =
  Scoped.candidates Nat.eq_dec Sigma (table final) s y.
Proof.
  intros H. unfold Scoped.candidates.
  induction (names Sigma s) as [|n rest IH]; simpl; [reflexivity|].
  now rewrite (current_candidate s y n H), IH.
Qed.

Lemma current_select s y : live_old s ->
  Scoped.select Nat.eq_dec Sigma (table old) s y = Scoped.select Nat.eq_dec Sigma (table final) s y.
Proof. intros H. unfold Scoped.select. now rewrite current_candidates. Qed.

Lemma current_all_selected s c : live_old s -> old_alias c ->
  Scoped.all_selected Nat.eq_dec Sigma (table old) s c =
  Scoped.all_selected Nat.eq_dec Sigma (table final) s c.
Proof.
  intros H Hc. unfold Scoped.all_selected, Scoped.globals, Scoped.selected.
  rewrite table_agrees by exact Hc.
  induction (Scoped.omap _ _) as [|y rest IH]; simpl; [reflexivity|].
  now rewrite (current_select s y H), IH.
Qed.

Lemma current_choose s c : live_old s -> old_alias c ->
  Scoped.choose Nat.eq_dec Sigma (table old) s c = Scoped.choose Nat.eq_dec Sigma (table final) s c.
Proof.
  intros H Hc. unfold Scoped.choose, Scoped.globals.
  rewrite table_agrees by exact Hc.
  induction (Scoped.omap _ _) as [|y rest IH]; simpl; [reflexivity|].
  now rewrite (current_select s y H), IH.
Qed.

Lemma current_fresh s n f : live_old s -> fibers Sigma s n = Some f ->
  Scoped.fresh Nat.eq_dec Sigma (table old) s f = Scoped.fresh Nat.eq_dec Sigma (table final) s f.
Proof.
  intros H Hf. unfold Scoped.fresh.
  now rewrite (current_all_selected _ _ H (H _ _ Hf)), (current_choose _ _ H (H _ _ Hf)).
Qed.

Lemma live_old_replace s n f : live_old s -> old_instance (comp Sigma f) ->
  live_old (set_fiber Sigma s n f).
Proof.
  intros H Hf m other Hfound. cbn [set_fiber with_fibers fibers] in Hfound.
  unfold fupd in Hfound. destruct (Nat.eqb m n).
  - inversion Hfound; subst; exact Hf.
  - eauto.
Qed.

Lemma compiled_body_old x cursor effects fail :
  (forall c, In (B.Child c) effects -> admitted c) ->
  body_old (Scoped.lift Nat.eq_dec Sigma (table old) x cursor (B.compile effects fail)).
Proof.
  revert cursor; induction effects as [|[name|c] rest IH]; intros j Hchildren.
  - destruct fail; exact I.
  - cbn [B.compile lift body_old]. apply IH. intros d Hd. apply Hchildren; now right.
  - cbn [B.compile lift body_old]. split.
    + apply Hchildren. now left.
    + apply IH. intros d Hd. apply Hchildren; now right.
Qed.

Lemma core_body_old x : old_instance x -> body_old (body Sigma (core old x)).
Proof.
  intros Hx. unfold core, Scoped.prog'.
  change (body_old (Scoped.lift Nat.eq_dec Sigma (table old) x 0
    (B.compile (B.body (B.row_at old (B.source (Scoped.base x))))
               (B.fails (B.row_at old (B.source (Scoped.base x))))))).
  apply compiled_body_old. intros c Hc. eapply child_closure; eauto.
Qed.

Lemma core_reacts rows x : reacts Sigma (core rows x) = [].
Proof. reflexivity. Qed.

Lemma body_old_is_catalog_program p :
  body_old p <-> CatalogExtension.catalog_program Sigma old_instance p.
Proof.
  unfold CatalogExtension.catalog_program. split.
  - intros Old child Spawn. induction Spawn; cbn [body_old] in Old.
    + exact (proj1 Old).
    + apply IHSpawn. exact (Old o).
    + exact (IHSpawn Old).
    + exact (IHSpawn (proj2 Old)).
  - induction p as [| |k operation continue Later|k value rest Later|child rest Later];
      cbn [body_old]; intro Supported; try exact I.
    + intro result. apply Later. intros target Spawn.
      apply Supported. eapply Progress.spi_op; exact Spawn.
    + apply Later. intros target Spawn.
      apply Supported. now apply Progress.spi_prov.
    + split.
      * apply Supported. apply Progress.spi_here.
      * apply Later. intros target Spawn.
        apply Supported. now apply Progress.spi_spawn.
Qed.

Lemma supported_is_catalog_state s :
  supported s <-> CatalogExtension.catalog_state Sigma old_instance s.
Proof.
  split.
  - intros [Live Residuals] n f Located. split; [exact (Live n f Located)|].
    unfold CatalogExtension.catalog_life.
    destruct (life Sigma f) as [failure|program undo view|undo view|undo view failure] eqn:Life;
      try exact I.
    apply body_old_is_catalog_program. eapply Residuals; eassumption.
  - intro Supported. split.
    + intros n f Located. exact (proj1 (Supported n f Located)).
    + intros n f program undo view Located Life.
      pose proof (proj2 (Supported n f Located)) as Body.
      unfold CatalogExtension.catalog_life in Body. rewrite Life in Body.
      now apply body_old_is_catalog_program.
Qed.

Lemma core_rows_have_closed_catalog x child :
  old_instance x -> Progress.Spawns Sigma (core old) x child -> old_instance child.
Proof.
  intros Old [Spawn|Reaction].
  - exact ((proj1 (body_old_is_catalog_program _)) (core_body_old _ Old) _ Spawn).
  - rewrite core_reacts in Reaction. contradiction.
Qed.

Lemma current_core_step s (l : @Calculus.Label XC) :
  supported s ->
  (match l with OInsert c => old_instance c | _ => True end) ->
  step (Scoped.key_eq_dec Nat.eq_dec) Sigma (core old) s l =
  step (Scoped.key_eq_dec Nat.eq_dec) Sigma (core final) s l.
Proof.
  intros H Hl.
  apply (CatalogExtension.catalog_step (Scoped.key_eq_dec Nat.eq_dec) Sigma
    (core old) (core final) old_instance program_agrees core_rows_have_closed_catalog).
  - now apply supported_is_catalog_state.
  - exact Hl.
Qed.

Lemma supported_replace s n f : supported s -> old_instance (comp Sigma f) ->
  (forall p u w, life Sigma f = Loading Sigma p u w -> body_old p) ->
  supported (set_fiber Sigma s n f).
Proof.
  intros [Hs Hr] Hf Hloading. split; [eapply live_old_replace; eauto|].
  intros m other p u w Hfound Hl. cbn [set_fiber with_fibers fibers] in Hfound.
  unfold fupd in Hfound. destruct (Nat.eqb m n).
  - inversion Hfound; subst; eauto.
  - eauto.
Qed.

Lemma current_recomp s n f : live_old s -> fibers Sigma s n = Some f ->
  Scoped.recomp Nat.eq_dec Sigma (table old) s n f =
  Scoped.recomp Nat.eq_dec Sigma (table final) s n f.
Proof.
  intros H Hf. unfold Scoped.recomp.
  now rewrite (current_choose _ _ H (H _ _ Hf)).
Qed.

Lemma supported_recomp s n f : supported s -> fibers Sigma s n = Some f ->
  supported (Scoped.recomp Nat.eq_dec Sigma (table old) s n f).
Proof.
  intros H Hf. unfold Scoped.recomp.
  apply supported_replace; [exact H| |]; simpl; destruct H as [Hl Hr]; eauto.
Qed.

Lemma supported_retick s n f : supported s -> fibers Sigma s n = Some f ->
  supported (Scoped.retick Sigma s n f).
Proof.
  intros H Hf. unfold Scoped.retick.
  apply supported_replace; [exact H| |]; simpl; destruct H as [Hl Hr]; eauto.
Qed.

Theorem scoped_step_catalog_extension s l :
  supported s -> old_label l ->
  Scoped.kstep Nat.eq_dec Sigma (table old) s l =
  Scoped.kstep Nat.eq_dec Sigma (table final) s l.
Proof.
  intros H Hl. pose proof (proj1 H) as Hlive.
  destruct l; cbn [Scoped.kstep Scoped.klab]; try (apply current_core_step; [exact H|exact I]).
  - rewrite (table_agrees _ Hl).
    destruct (Scoped.taken Sigma s (Scoped.xinst Sigma (table final c))); [reflexivity|].
    apply current_core_step; [exact H|exact Hl].
  - destruct (fibers Sigma s n) as [f|] eqn:Hf; [|reflexivity].
    destruct (life Sigma f) as [[|]| | |]; try reflexivity.
    destruct (parent Sigma f) as [q|].
    + rewrite (current_fresh _ _ _ Hlive Hf).
      destruct (Scoped.fresh Nat.eq_dec Sigma (table final) s f); [|reflexivity].
      apply current_core_step; [exact H|exact I].
    + rewrite (current_all_selected _ _ Hlive (Hlive _ _ Hf)).
      destruct (Scoped.all_selected Nat.eq_dec Sigma (table final) s (Scoped.base (comp Sigma f))); [|reflexivity].
      rewrite <- (current_recomp _ _ _ Hlive Hf).
      apply current_core_step; [eapply supported_recomp; eauto|exact I].
  - destruct (fibers Sigma s n) as [f|] eqn:Hf; [|reflexivity].
    rewrite (current_fresh _ _ _ Hlive Hf).
    destruct (Scoped.fresh Nat.eq_dec Sigma (table final) s f); [|reflexivity].
    apply current_core_step; [exact H|exact I].
  - destruct (fibers Sigma s n) as [f|] eqn:Hf; [|reflexivity].
    rewrite (current_fresh _ _ _ Hlive Hf).
    destruct (Scoped.fresh Nat.eq_dec Sigma (table final) s f); [|reflexivity].
    apply current_core_step; [exact H|exact I].
  - destruct (fibers Sigma s n) as [f|] eqn:Hf; [|reflexivity].
    rewrite (current_fresh _ _ _ Hlive Hf).
    destruct (Scoped.fresh Nat.eq_dec Sigma (table final) s f); [|reflexivity].
    apply current_core_step; [exact H|exact I].
  - destruct (fibers Sigma s n) as [f|] eqn:Hf; [|reflexivity].
    destruct (life Sigma f); try reflexivity.
    apply current_core_step; [eapply supported_retick; eauto|exact I].
Qed.


Lemma core_step_preserves_support s (label : @Calculus.Label XC) after :
  supported s ->
  (match label with OInsert c => old_instance c | _ => True end) ->
  step (Scoped.key_eq_dec Nat.eq_dec) Sigma (core old) s label = Some after ->
  supported after.
Proof.
  intros Before Label Step. apply supported_is_catalog_state.
  exact (CatalogExtension.catalog_step_preserved (Scoped.key_eq_dec Nat.eq_dec) Sigma
    (core old) old_instance core_rows_have_closed_catalog s after label
    (proj1 (supported_is_catalog_state s) Before) Label Step).
Qed.

Lemma scoped_step_preserves_support s l after :
  supported s -> old_label l ->
  Scoped.kstep Nat.eq_dec Sigma (table old) s l = Some after -> supported after.
Proof.
  intros H Hl Hstep.
  apply Scoped.kstep_core in Hstep.
  destruct Hstep as [Hstep|[Hbegin|[Hrestart|Hreact]]].
  - eapply core_step_preserves_support; [exact H| |exact Hstep].
    destruct l; exact Hl.
  - destruct Hbegin as (n & f & _ & Hf & _ & _ & _ & Hcore).
    eapply (core_step_preserves_support _ (LBegin n)); [eapply supported_recomp; eauto|exact I|exact Hcore].
  - destruct Hrestart as (n & Hcore).
    eapply (core_step_preserves_support _ (ORestart n)); [exact H|exact I|exact Hcore].
  - destruct Hreact as (n & i & f & _ & Hf & Hcore).
    eapply (core_step_preserves_support _ (OReact n i)); [eapply supported_retick; eauto|exact I|exact Hcore].
Qed.

Local Abbreviation run rows := (Scoped.krun Nat.eq_dec Sigma (table rows)).
Local Abbreviation initial := (@Calculus.init Key Sigma XC).

Theorem scoped_run_catalog_extension s labels :
  supported s -> Forall old_label labels -> run old s labels = run final s labels.
Proof.
  intros Hs Hlabels. revert s Hs.
  induction Hlabels as [|l labels Hl Hlabels IH]; intros start Hstart; cbn [Scoped.krun]; [reflexivity|].
  rewrite <- (scoped_step_catalog_extension start l Hstart Hl).
  destruct (Scoped.kstep Nat.eq_dec Sigma (table old) start l) as [mid|] eqn:Hmid; [|reflexivity].
  apply IH. eapply scoped_step_preserves_support; eauto.
Qed.

Lemma initial_supported : supported initial.
Proof. split; intros n f Hf; discriminate. Qed.

Theorem old_run_is_exact_final_run labels :
  Forall old_label labels -> run old initial labels = run final initial labels.
Proof. intros H. now apply scoped_run_catalog_extension; [apply initial_supported|]. Qed.

Lemma scoped_run_app rows labels suffix s :
  run rows s (labels ++ suffix) =
  match run rows s labels with
  | Some mid => run rows mid suffix
  | None => None
  end.
Proof.
  revert s. induction labels as [|l labels IH]; intro s; cbn [app Scoped.krun]; [reflexivity|].
  destruct (Scoped.kstep Nat.eq_dec Sigma (table rows) s l); auto.
Qed.

Theorem late_admission_replays_in_final_catalog prefix suffix mid last :
  Forall old_label prefix ->
  run old initial prefix = Some mid -> run final mid suffix = Some last ->
  run final initial (prefix ++ suffix) = Some last.
Proof.
  intros Hlabels Hpre Hpost. rewrite scoped_run_app.
  rewrite <- old_run_is_exact_final_run by exact Hlabels. now rewrite Hpre.
Qed.

End Transport.

(** The executable certificate checks complete immutable source rows and
    closure under the actual observed structural body. RealmReplay
    authenticates source placements, physical lanes, declared children and
    atomic admission independently. A front-end must key both manifests by
    those same placement IDs, keep prior tapes unchanged, and preserve old
    aliases when compiling lexical contexts. The Realm predecessor check
    alone does not establish immutable observed tapes or final Scoped
    provision and rank premises. *)
Definition body_effect_eq (left right : B.BodyEffect) : {left = right} + {left <> right}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition row_eq (left right : B.Row) : {left = right} + {left <> right}.
Proof. decide equality; [apply Bool.bool_dec | apply list_eq_dec, body_effect_eq | apply B.declaration_eq]. Defined.

Definition rows_agree_at (old final : D.Map B.Row) c :=
  match D.get old c, D.get final c with
  | Some first, Some last => if row_eq first last then true else false
  | _, _ => false
  end.

Definition children_present (old : D.Map B.Row) c :=
  forallb (fun effect => match effect with B.Stage _ => true | B.Child d => D.has old d end)
    (B.body (B.row_at old c)).

Definition manifest_extension (old final : D.Map B.Row) :=
  forallb (fun c => rows_agree_at old final c && children_present old c) (map fst old).

Definition old_source (old : D.Map B.Row) c := D.has old c = true.

Lemma certified_manifest_extension old final :
  manifest_extension old final = true ->
  (forall c, old_source old c -> B.row_at old c = B.row_at final c) /\
  (forall c d, old_source old c -> In (B.Child d) (B.body (B.row_at old c)) -> old_source old d).
Proof.
  intro Pass. unfold manifest_extension in Pass. rewrite forallb_forall in Pass.
  assert (Checked : forall c, old_source old c ->
    rows_agree_at old final c = true /\ children_present old c = true).
  { intros c Hc. unfold old_source, D.has in Hc.
    destruct (D.get old c) as [row|] eqn:Found; [|discriminate].
    apply andb_true_iff, Pass.
    change (In (fst (c, row)) (map fst old)).
    apply in_map, D.get_recorded. exact Found. }
  split.
  - intros c Hc. specialize (Checked c Hc) as [Same _].
    unfold rows_agree_at in Same. unfold B.row_at.
    destruct (D.get old c) as [a|], (D.get final c) as [b|]; try discriminate.
    now destruct (row_eq a b).
  - intros c d Hc Spawn. specialize (Checked c Hc) as [_ Closed].
    unfold children_present in Closed. rewrite forallb_forall in Closed.
    apply (Closed (B.Child d)); exact Spawn.
Qed.

Theorem checked_old_word_has_exact_final_state old final labels :
  manifest_extension old final = true -> Forall (old_label (old_source old)) labels ->
  Scoped.krun Nat.eq_dec Sigma (table old) (@Calculus.init Key Sigma XC) labels =
  Scoped.krun Nat.eq_dec Sigma (table final) (@Calculus.init Key Sigma XC) labels.
Proof.
  intros Certificate Labels.
  apply certified_manifest_extension in Certificate as [Immutable Closed].
  now apply old_run_is_exact_final_run with (admitted := old_source old).
Qed.


Module ExecutableWitness.
Local Abbreviation initial := (@Calculus.init Key Sigma XC).
Local Abbreviation run rows := (Scoped.krun Nat.eq_dec Sigma (table rows) initial).
Definition parent deps := B.row (D.declaration 1 deps [] [20]) [B.Child 20] false.
Definition child deps := B.row (D.declaration 0 deps [] []) [] false.
Definition first_manifest : D.Map B.Row := [(10, parent [])].
Definition live_only_extension := first_manifest ++ [(20, child [D.dependency 5 false false])].
Definition just_begin : list Label := [OInsert (B.RootAlias 10 4); LBegin 0].
Definition pending_child_selection rows :=
  match run rows just_begin with
  | Some s =>
      match fibers Sigma s 0 with
      | Some f =>
          match life Sigma f with
          | Loading _ (PSpawn pending _) _ _ => Some (Scoped.sel pending)
          | _ => None
          end
      | None => None
      end
  | None => None
  end.

(** The actor present at LBegin still has its exact same row and both
    prefixes are accepted. Only the unborn child acquired a definition. *)
Example live_rows_alone_are_insufficient :
  B.row_at first_manifest 10 = B.row_at live_only_extension 10 /\
  pending_child_selection first_manifest = Some [] /\
  pending_child_selection live_only_extension = Some [(5, [])] /\
  manifest_extension first_manifest live_only_extension = false.
Proof. vm_compute. auto. Qed.

Definition exporter priority :=
  B.row (D.declaration 1 [] [(5, Some priority)] []) [B.Stage 5] false.
Definition deps := [D.dependency 5 false false].
Definition closed_manifest : D.Map B.Row := [(1, exporter 10); (10, parent deps); (20, child deps)].
Definition future_manifest := closed_manifest ++ [(2, exporter 20)].
Definition child_capture_run : list Label :=
  [OInsert (B.RootAlias 1 6); LBegin 0; LStep 0; LStep 0;
   OInsert (B.RootAlias 10 4); LBegin 2; LStep 2; LStep 2; LBegin 3; LStep 3].
Definition captured rows name :=
  match run rows child_capture_run with
  | Some s => option_map (fun f => view_of Sigma (life Sigma f)) (fibers Sigma s name)
  | None => None
  end.

Example unused_higher_priority_future_row_preserves_shared_physical_capture :
  manifest_extension closed_manifest future_manifest = true /\
  captured closed_manifest 2 = Some [(([Scoped.Rt 6], 5), 1)] /\
  captured future_manifest 2 = Some [(([Scoped.Rt 6], 5), 1)] /\
  captured future_manifest 3 = Some [(([Scoped.Rt 6], 5), 1)].
Proof. vm_compute. auto. Qed.
End ExecutableWitness.

End CatalogTransport.

Print Assumptions CatalogTransport.supported_is_catalog_state.
Print Assumptions CatalogTransport.scoped_step_catalog_extension.
Print Assumptions CatalogTransport.old_run_is_exact_final_run.
Print Assumptions CatalogTransport.checked_old_word_has_exact_final_state.
Print Assumptions CatalogTransport.late_admission_replays_in_final_catalog.
