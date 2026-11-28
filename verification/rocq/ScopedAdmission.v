(** Implications of the finite declaration certificate used by the
    scoped replay. It checks the upstream rank relation over name strings
    after interning, including names on both sides of local resolution. *)
From Stdlib Require Import Bool List PeanoNat Lia.
From Cordis Require Import Service Calculus Confluence Preservation Progress Termination.
From CordisKeys Require Import Scoped ScopedTerm ScopedProgress ScopedConf.
Require Import Extract FailureConfluence EffectElaboration ScopedExtract.
Import ListNotations.

Lemma rkdeclared_names row :
  map dname (xdeps reference_service (rkcompile row)) = map fst (rkdeps row).
Proof.
  unfold rkcompile, rkcomponent; cbn [xdeps].
  rewrite map_map; apply map_ext; intros [key local]; now destruct local.
Qed.

Lemma rkname_edge_spec parent child :
  rkname_edge parent child = true <->
  exists key, In key (rkprovisions parent) /\ In key (map fst (rkdeps child)).
Proof.
  unfold rkname_edge; rewrite existsb_exists.
  split; intros (key & Provides & Uses); exists key; split; auto;
    now apply key_in_spec.
Qed.

Lemma rkspawns_spec row child :
  In child (rkspawns row) <-> In (RecordSpawn child) (rkeffects row).
Proof.
  unfold rkspawns; induction (rkeffects row) as [|effect tail IH].
  - reflexivity.
  - destruct effect; cbn [flat_map app In]; rewrite IH;
      split; intros H; try (right; exact H);
      destruct H as [H|H]; try discriminate; try exact H;
      first [inversion H; now left | now right].
Qed.

Lemma rkrow_outside rows c : length rows <= c -> rkrow rows c = rkempty.
Proof. unfold rkrow; apply nth_overflow. Qed.

Lemma rkchecked_row rows ranks bound rank_bound c :
  rkcertificate rows ranks bound rank_bound = true -> c < length rows ->
  rkcertify bound (rkrow rows c) = true /\
  rkrank ranks c <= rank_bound /\
  (forall child, In child (rkspawns (rkrow rows c) ++ rkhandlers (rkrow rows c)) ->
     child < length rows /\ rkrank ranks c < rkrank ranks child) /\
  (forall child, child < length rows ->
     rkname_edge (rkrow rows c) (rkrow rows child) = true ->
     rkrank ranks c < rkrank ranks child).
Proof.
  unfold rkcertificate; intros H C; apply andb_true_iff in H as [_ H].
  apply forallb_forall with (x := c) in H; [|apply in_seq; lia].
  apply andb_true_iff in H as [H Names].
  apply andb_true_iff in H as [H Children].
  apply andb_true_iff in H as [Checked Rank].
  split; [exact Checked|]; split; [now apply Nat.leb_le|]; split.
  - intros child InChild.
    apply forallb_forall with (x := child) in Children; [|exact InChild].
    apply andb_true_iff in Children as [Index Less].
    split; now apply Nat.ltb_lt.
  - intros child Index Name.
    apply forallb_forall with (x := child) in Names; [|apply in_seq; lia].
    rewrite Name in Names; now apply Nat.ltb_lt.
Qed.

Theorem rkcertified_premises rows ranks bound rank_bound :
  rkcertificate rows ranks bound rank_bound = true ->
  (forall c, Bounded reference_service bound (xbody reference_service (rktable rows c))) /\
  (forall c key, In key (xprovs reference_service (rktable rows) c) ->
     AllDoneProv reference_service key (xbody reference_service (rktable rows c))) /\
  (forall c child, KAbove reference_service (rktable rows) c child ->
     rkrank ranks c < rkrank ranks child) /\
  (forall c, rkrank ranks c <= rank_bound).
Proof.
  intros Accepted.
  assert (Checked : forall c, rkcertify bound (rkrow rows c) = true).
  { intros c; destruct (Nat.lt_ge_cases c (length rows)) as [InTable|Outside].
    - exact (proj1 (rkchecked_row rows ranks bound rank_bound c Accepted InTable)).
    - rewrite rkrow_outside by exact Outside; unfold rkcertify, rkempty, certify_effect_depth.
      reflexivity. }
  assert (Premises : forall c,
      Bounded reference_service bound (compile_effects (rkeffects (rkrow rows c))) /\
      DeclaredProvisions reference_service (rkprovisions (rkrow rows c))
        (compile_effects (rkeffects (rkrow rows c))) /\
      forall key, In key (rkprovisions (rkrow rows c)) ->
        AllDoneProv reference_service key (compile_effects (rkeffects (rkrow rows c)))).
  { intros c; apply (certified_effect_depth_premises bound (map fst (rkdeps (rkrow rows c)))).
    exact (Checked c). }
  split; [intros c; exact (proj1 (Premises c))|].
  split; [intros c key Member; exact (proj2 (proj2 (Premises c)) key Member)|].
  split.
  - intros c child Edge.
    change ((exists key, In key (rkprovisions (rkrow rows c)) /\
                          In key (map dname (xdeps reference_service (rkcompile (rkrow rows child))))) \/
            KSpawns reference_service (rktable rows) c child) in Edge.
    rewrite rkdeclared_names in Edge.
    assert (InSource : c < length rows).
    { destruct (Nat.lt_ge_cases c (length rows)) as [InTable|Outside]; [exact InTable|].
      exfalso. unfold KSpawns, rktable in Edge; rewrite rkrow_outside in Edge by exact Outside.
      destruct Edge as [(key & Provides & _)|[Spawns|Handles]];
        try contradiction; inversion Spawns. }
    destruct (rkchecked_row rows ranks bound rank_bound c Accepted InSource) as
      (_ & _ & ChildRanks & NameRanks).
    destruct Edge as [(key & Provides & Uses)|[Spawn|Handler]].
    + apply NameRanks.
      * destruct (Nat.lt_ge_cases child (length rows)) as [InTable|Outside]; [exact InTable|].
        rewrite rkrow_outside in Uses by exact Outside; contradiction.
      * apply rkname_edge_spec; exists key; auto.
    + assert (Listed : In child (rkspawns (rkrow rows c))).
      { apply rkspawns_spec.
        specialize (Checked c); unfold rkcertify, certify_effect_depth in Checked.
        apply andb_true_iff in Checked as [_ Rec].
        eapply checked_effect_compile_spawn_iff; [exact Rec|exact Spawn]. }
      exact (proj2 (ChildRanks child (in_or_app _ _ _ (or_introl Listed)))).
    + exact (proj2 (ChildRanks child (in_or_app _ _ _ (or_intror Handler)))).
  - intros c; destruct (Nat.lt_ge_cases c (length rows)) as [InTable|Outside].
    + exact (proj1 (proj2 (rkchecked_row rows ranks bound rank_bound c Accepted InTable))).
    + unfold rkcertificate in Accepted; apply andb_true_iff in Accepted as [Size _].
      apply Nat.eqb_eq in Size.
      unfold rkrank; rewrite nth_overflow by lia; apply Nat.le_0_l.
Qed.

Lemma rkcertified_no_startup_spawn rows ranks bound rank_bound :
  rkcertificate rows ranks bound rank_bound = true -> rknospawn rows = true ->
  forall c child, ~ SpawnIn reference_service child (xbody reference_service (rktable rows c)).
Proof.
  intros Certified NoSpawn c child Spawn.
  destruct (Nat.lt_ge_cases c (length rows)) as [InTable|Outside].
  - apply forallb_forall with (x := rkrow rows c) in NoSpawn; [|apply nth_In; exact InTable].
    destruct (rkchecked_row rows ranks bound rank_bound c Certified InTable) as (Checked & _).
    unfold rkcertify, certify_effect_depth in Checked; apply andb_true_iff in Checked as [_ Checked].
    assert (Listed : In child (rkspawns (rkrow rows c))).
    { apply rkspawns_spec; eapply checked_effect_compile_spawn_iff; [exact Checked|exact Spawn]. }
    destruct (rkspawns (rkrow rows c)); [contradiction|discriminate].
  - unfold rktable in Spawn; rewrite rkrow_outside in Spawn by exact Outside; inversion Spawn.
Qed.

Lemma rk_globals_names rows component :
  globals reference_service (rktable rows) component = rkglobal_names (rkrow rows component).
Proof.
  unfold globals, rktable, rkcompile, rkcomponent, rkglobal_names.
  cbn [xdeps].
  induction (rkdeps (rkrow rows component)) as [|[key mode] rest IH]; [reflexivity|].
  destruct mode; cbn [filter snd map fst omap]; now rewrite IH.
Qed.

(** Every global dependency of a recorded spawn or reaction child must
    already be declared as global by that particular parent. *)
Lemma rk_child_globals_inherited_sound rows ranks bound rank_bound :
  rkcertificate rows ranks bound rank_bound = true ->
  rk_child_globals_inherited rows = true ->
  forall parent child, KSpawns reference_service (rktable rows) parent child ->
  forall key, In key (globals reference_service (rktable rows) child) ->
    In key (globals reference_service (rktable rows) parent).
Proof.
  intros Checked Subset parent child Spawn key Needed.
  assert (LiveParent : parent < length rows).
  { destruct (Nat.lt_ge_cases parent (length rows)) as [Listed|Missing]; [exact Listed|].
    unfold KSpawns, rktable in Spawn; rewrite rkrow_outside in Spawn by exact Missing.
    destruct Spawn as [Impossible|[]]; inversion Impossible. }
  assert (ParentRow : In (rkrow rows parent) rows) by (apply nth_In; exact LiveParent).
  unfold rk_child_globals_inherited in Subset.
  apply forallb_forall with (x := rkrow rows parent) in Subset; [|exact ParentRow].
  assert (ChildEdge : In child (rkspawns (rkrow rows parent) ++ rkhandlers (rkrow rows parent))).
  { apply in_or_app; destruct Spawn as [Spawn|Handler]; [left|now right].
    apply rkspawns_spec.
    destruct (rkchecked_row rows ranks bound rank_bound parent Checked LiveParent) as (Body & _).
    unfold rkcertify, certify_effect_depth in Body; apply andb_true_iff in Body as [_ Accepted].
    eapply checked_effect_compile_spawn_iff; [exact Accepted | exact Spawn]. }
  apply forallb_forall with (x := child) in Subset; [|exact ChildEdge].
  rewrite rk_globals_names in Needed |- *.
  apply key_in_spec.
  now apply forallb_forall with (x := key) in Subset.
Qed.

Corollary rkcertified_termination rows ranks bound rank_bound state :
  rkcertificate rows ranks bound rank_bound = true ->
  KReachable Nat.eq_dec reference_service (rktable rows) state ->
  Acc (KLStepRel Nat.eq_dec reference_service (rktable rows) bound) state.
Proof.
  intros H Reachable.
  destruct (rkcertified_premises _ _ _ _ H) as (BoundedTable & _ & Ranked & RankBound).
  exact (ktermination_reachable Nat.eq_dec reference_service Nat.eq_dec (rktable rows)
    bound BoundedTable (rkrank ranks) rank_bound Ranked RankBound state Reachable).
Qed.

Corollary rkcertified_quiet_settled rows ranks bound rank_bound state :
  rkcertificate rows ranks bound rank_bound = true ->
  rk_child_globals_inherited rows = true ->
  KReachable Nat.eq_dec reference_service (rktable rows) state ->
  kquiet Nat.eq_dec reference_service (rktable rows) state ->
  ksettled Nat.eq_dec reference_service (rktable rows) state.
Proof.
  intros H Inherited Reachable Quiet.
  destruct (rkcertified_premises _ _ _ _ H) as (_ & _ & Ranked & RankBound).
  pose proof (rk_child_globals_inherited_sound _ _ _ _ H Inherited) as ChildSubset.
  exact (kquiet_settled_reachable Nat.eq_dec reference_service Nat.eq_dec (rktable rows)
    (rkrank ranks) rank_bound Ranked RankBound ChildSubset state Reachable Quiet).
Qed.

Corollary rkcertified_selection_confluence rows ranks bound rank_bound start left right name :
  rkcertificate rows ranks bound rank_bound = true -> rknospawn rows = true ->
  rk_child_globals_inherited rows = true ->
  KCInv Nat.eq_dec reference_service (rktable rows) bound start ->
  KLRun Nat.eq_dec reference_service (rktable rows) start left ->
  KLRun Nat.eq_dec reference_service (rktable rows) start right ->
  kquiet Nat.eq_dec reference_service (rktable rows) left ->
  kquiet Nat.eq_dec reference_service (rktable rows) right ->
  NoFailed reference_service left -> NoFailed reference_service right ->
  select Nat.eq_dec reference_service (rktable rows) left name =
    select Nat.eq_dec reference_service (rktable rows) right name /\
  tied Nat.eq_dec reference_service (rktable rows) left name =
    tied Nat.eq_dec reference_service (rktable rows) right name.
Proof.
  intros H NoSpawn Inherited Start Left Right QuietLeft QuietRight CleanLeft CleanRight.
  destruct (rkcertified_premises _ _ _ _ H) as (BoundedTable & Total & Ranked & RankBound).
  pose proof (rkcertified_no_startup_spawn _ _ _ _ H NoSpawn) as NoChild.
  pose proof (rk_child_globals_inherited_sound _ _ _ _ H Inherited) as ChildSubset.
  exact (kselect_confluence Nat.eq_dec reference_service (rktable rows) bound BoundedTable
    (rkrank ranks) rank_bound Ranked RankBound NoChild Total ChildSubset start left right Start Left Right
    QuietLeft QuietRight CleanLeft CleanRight name).
Qed.


(** Installation-only input is the common start used by the differential
    fixture. It constructively supplies the control-confluence invariant. *)
Theorem rkcertified_insert_start rows ranks bound rank_bound roots state :
  rkcertificate rows ranks bound rank_bound = true -> rknospawn rows = true ->
  krun Nat.eq_dec reference_service (rktable rows) rkinit (map OInsert roots) = Some state ->
  KCInv Nat.eq_dec reference_service (rktable rows) bound state.
Proof.
  intros H NoSpawn.
  destruct (rkcertified_premises _ _ _ _ H) as (BoundedTable & Total & _).
  pose proof (rkcertified_no_startup_spawn _ _ _ _ H NoSpawn) as NoChild.
  set (table := rktable rows).
  set (program := prog' Nat.eq_dec reference_service table).
  set (kdec := key_eq_dec Nat.eq_dec).
  assert (Run : forall roots start finish,
    KCInv Nat.eq_dec reference_service table bound start ->
    krun Nat.eq_dec reference_service table start (map OInsert roots) = Some finish ->
    KCInv Nat.eq_dec reference_service table bound finish).
  { intros inputs; induction inputs as [|root rest IH]; intros start finish Inv End; cbn [map krun] in End.
    - now injection End as <-.
    - destruct (kstep Nat.eq_dec reference_service table start (OInsert root)) as [middle|]
        eqn:Step; [|discriminate].
      eapply IH; [|exact End].
      destruct Inv as [Core Unique]; split.
      + pose proof (rk_insert_core table start middle root Step) as CoreStep.
        eapply (cinv_step kdec reference_service program bound
          (HK' Nat.eq_dec reference_service table bound BoundedTable)
          (NoSpawn' Nat.eq_dec reference_service table NoChild)
          (Total' Nat.eq_dec reference_service table Total)); [|exact Core|exact CoreStep].
        intros n i; discriminate.
      + eapply ScopedSafety.si_kstep; [|exact Unique|exact Step].
        exact (t_wf kdec reference_service program bound start
          (c_t kdec reference_service program bound start Core)). }
  intros Installed; eapply Run; [|exact Installed]; split.
  - apply cinv_init.
  - apply ScopedSafety.si_init.
Qed.


Section ReplayObservations.
Context {Σ : Service}.
Local Abbreviation ReplayTable := (nat -> @XComponent nat Σ nat).
Local Abbreviation ReplayState := (@State RKKey Σ RKInst).

Lemma rk_lifecycle_replay table start finish labels :
  Forall (fun label => exists n, In label (@lifecycle_labels nat n)) labels ->
  krun Nat.eq_dec Σ table start labels = Some finish ->
  KLRun Nat.eq_dec Σ table start finish.
Proof.
  intros Lifecycle; revert start.
  induction Lifecycle as [|label labels [n IsLifecycle] _ IH]; intros start Run.
  - cbn in Run; injection Run as <-; constructor.
  - cbn [krun] in Run.
    destruct (kstep Nat.eq_dec Σ table start label) as [middle|] eqn:Step;
      [|discriminate].
    eapply klr_cons; [exact IsLifecycle | exact Step | now apply IH].
Qed.

Lemma rk_lifecycle_missing table state n label :
  In label (@lifecycle_labels nat n) ->
  fibers Σ state n = None ->
  kstep Nat.eq_dec Σ table state label = None.
Proof.
  cbn [lifecycle_labels In].
  intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]] Missing;
    cbn [Scoped.kstep klab step];
    lazymatch goal with
    | |- (match ?lookup with Some _ => _ | None => _ end) = None =>
        let E := fresh in assert (E : lookup = None) by exact Missing; now rewrite E
    end.
Qed.

Lemma rkquiet_from_enabled table state :
  KReachable Nat.eq_dec Σ table state ->
  rkenabled table state = [] ->
  kquiet Nat.eq_dec Σ table state.
Proof.
  intros Reachable Empty n label Lifecycle.
  destruct (fibers Σ state n) as [fiber|] eqn:At.
  - pose proof (kwf_reachable Nat.eq_dec Σ table state Reachable) as Wf.
    assert (Name : In n (names Σ state)).
    { apply in_seq; split; [lia|].
      eapply wf_names; [exact Wf|exact At]. }
    destruct (kstep Nat.eq_dec Σ table state label) as [successor|] eqn:Step; [|reflexivity].
    exfalso.
    assert (Enabled : In label (rkenabled table state)).
    { unfold rkenabled; apply filter_In; split.
      - apply in_flat_map; exists n; auto.
      - now rewrite Step. }
    rewrite Empty in Enabled; contradiction.
  - exact (rk_lifecycle_missing table state n label Lifecycle At).
Qed.

Definition rk_no_reported_error (state : ReplayState) : Prop :=
  Forall (fun '(_, _, _, _, _, error, _, _, _) => error = 0) (rkfibers state).

Lemma rk_no_failed_from_observation table state :
  KReachable Nat.eq_dec Σ table state ->
  rk_no_reported_error state ->
  NoFailed Σ state.
Proof.
  intros Reachable Observed n f error At Failed.
  unfold rk_no_reported_error in Observed.
  rewrite Forall_forall in Observed.
  pose proof (kwf_reachable Nat.eq_dec Σ table state Reachable) as Wf.
  assert (Name : In n (names Σ state)).
  { apply in_seq; split; [lia|]; eapply wf_names; [exact Wf|exact At]. }
  unfold rkfibers in Observed.
  remember (comp Σ f) as inst.
  remember (life Σ f) as lifecycle.
  assert (Reported : In
      (n, base inst, parent Σ f, rlife lifecycle, disposed Σ f,
       rerr lifecycle, rkscope (scope inst),
       map (fun '(key, pid) => (rkkey key, pid)) (view_of Σ lifecycle),
       map rkundo (acc_of Σ lifecycle))
      (rkfibers state)).
  { unfold rkfibers; apply in_flat_map; exists n; split; [exact Name|].
    lazymatch goal with
    | |- In _ (match ?lookup with Some _ => _ | None => _ end) =>
        let E := fresh in assert (E : lookup = Some f) by exact At; rewrite E
    end.
    subst; now left. }
  unfold rkfibers in Reported.
  specialize (Observed _ Reported); subst lifecycle.
  cbn in Observed; rewrite Failed in Observed; destruct error; discriminate.
Qed.

Lemma rk_krun_app (table : ReplayTable) start left right :
  krun Nat.eq_dec Σ table start (left ++ right) =
  match krun Nat.eq_dec Σ table start left with
  | Some middle => krun Nat.eq_dec Σ table middle right
  | None => None
  end.
Proof.
  revert start; induction left as [|label left IH]; intros start; cbn [app krun].
  - reflexivity.
  - destruct (kstep Nat.eq_dec Σ table start label); [apply IH|reflexivity].
Qed.

Lemma rk_replay_reachable (table : ReplayTable) prefix labels start finish :
  krun Nat.eq_dec Σ table (init Σ) prefix = Some start ->
  krun Nat.eq_dec Σ table start labels = Some finish ->
  KReachable Nat.eq_dec Σ table finish.
Proof.
  intros Prefix Tail; exists (prefix ++ labels).
  change (krun Nat.eq_dec Σ table (init Σ) (prefix ++ labels) = Some finish).
  now rewrite rk_krun_app, Prefix.
Qed.
End ReplayObservations.

Corollary rkcertified_replay_selection rows ranks bound rank_bound roots left_labels right_labels
    start left right name :
  rkcertificate rows ranks bound rank_bound = true -> rknospawn rows = true ->
  rk_child_globals_inherited rows = true ->
  krun Nat.eq_dec reference_service (rktable rows) rkinit (map OInsert roots) = Some start ->
  Forall (fun label => exists n, In label (@lifecycle_labels nat n)) left_labels ->
  Forall (fun label => exists n, In label (@lifecycle_labels nat n)) right_labels ->
  krun Nat.eq_dec reference_service (rktable rows) start left_labels = Some left ->
  krun Nat.eq_dec reference_service (rktable rows) start right_labels = Some right ->
  rkenabled (rktable rows) left = [] -> rkenabled (rktable rows) right = [] ->
  rk_no_reported_error left -> rk_no_reported_error right ->
  select Nat.eq_dec reference_service (rktable rows) left name =
    select Nat.eq_dec reference_service (rktable rows) right name /\
  tied Nat.eq_dec reference_service (rktable rows) left name =
    tied Nat.eq_dec reference_service (rktable rows) right name.
Proof.
  intros H NoSpawn Inherited Installed LL RL LRun RRun QL QR FL FR.
  pose proof (rk_replay_reachable _ _ _ _ _ Installed LRun) as ReachLeft.
  pose proof (rk_replay_reachable _ _ _ _ _ Installed RRun) as ReachRight.
  eapply rkcertified_selection_confluence; try eassumption.
  - exact (rkcertified_insert_start _ _ _ _ _ _ H NoSpawn Installed).
  - eapply rk_lifecycle_replay; [exact LL | exact LRun].
  - eapply rk_lifecycle_replay; [exact RL | exact RRun].
  - eapply rkquiet_from_enabled; eassumption.
  - eapply rkquiet_from_enabled; eassumption.
  - eapply rk_no_failed_from_observation; eassumption.
  - eapply rk_no_failed_from_observation; eassumption.
Qed.
