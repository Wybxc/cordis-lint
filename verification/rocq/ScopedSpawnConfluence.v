(** The scoped managed table interpreted in the erased contribution service. *)
From Stdlib Require Import Bool List PeanoNat.
From Cordis Require Import Service Calculus Recovery Progress Termination Confluence Episode
  ServiceSeq Compose Summary Contrib ContribConf SpawnConf.
From CordisKeys Require Import Scoped ScopedSafety ScopedTerm ScopedProgress ScopedConf ScopedSpawn.
Require Import Extract EffectElaboration ScopedExtract ScopedAdmission.
Import ListNotations.

Definition rkabstract_component (c : RKComponent) : @Scoped.XComponent nat contrib_service nat :=
  @Scoped.mkX nat contrib_service nat
    (xdeps reference_service c) (xprivs reference_service c) (xexports reference_service c)
    (xprio reference_service c) (abstract_program (xbody reference_service c))
    (xreacts reference_service c) (xinst reference_service c).

Definition rkabstract_table rows c := rkabstract_component (rktable rows c).

Lemma rkabstract_spawns rows parent child :
  KSpawns contrib_service (rkabstract_table rows) parent child ->
  KSpawns reference_service (rktable rows) parent child.
Proof.
  unfold KSpawns, rkabstract_table, rkabstract_component.
  cbn [xbody xreacts]; intros [Spawn|Handler].
  - left; now apply abstract_spawn.
  - now right.
Qed.

Lemma rk_erased_globals_inherit rows ranks bound rank_bound :
  rkcertificate rows ranks bound rank_bound = true ->
  rk_child_globals_inherited rows = true ->
  forall parent child,
    KSpawns contrib_service (rkabstract_table rows) parent child ->
    forall key, In key (globals contrib_service (rkabstract_table rows) child) ->
    In key (globals contrib_service (rkabstract_table rows) parent).
Proof.
  intros Checked Inherited parent child Spawn key Needed.
  eapply (rk_child_globals_inherited_sound rows ranks bound rank_bound Checked Inherited parent child).
  - now apply rkabstract_spawns.
  - exact Needed.
Qed.

Lemma rk_erased_lift_no_read rows inst cursor p k tag slot :
  ~ OpAt contrib_service k (Read tag slot)
    (lift Nat.eq_dec contrib_service (rkabstract_table rows) inst cursor (abstract_program p)).
Proof.
  revert cursor.
  induction p as [| | key op more IH | key state tail IH | child tail IH];
    intros cursor ReadAt; cbn [abstract_program lift] in ReadAt; inversion ReadAt; subst.
  all: eapply IH; eassumption.
Qed.

Lemma rk_erased_covers rows :
  Covers contrib_service (prog' Nat.eq_dec contrib_service (rkabstract_table rows))
    (contrib_meet nat nat PriorityValue Nat.eq_dec Nat.eq_dec value_eq (fun _ => true) fst).
Proof.
  apply covers_no_read; intros instance k tag slot.
  cbn [Scoped.prog' body rkabstract_table rkabstract_component xbody].
  apply rk_erased_lift_no_read.
Qed.

Lemma rk_erased_pair_undo rows key first second t u undo :
  CoPair contrib_service (prog' Nat.eq_dec contrib_service (rkabstract_table rows)) key first second ->
  t <> u -> yields first t undo ->
  forall state,
    After (CoPair contrib_service (prog' Nat.eq_dec contrib_service (rkabstract_table rows))
      key first) first t state ->
    shifted_ok undo (run second u state) (run second u (undo state)).
Proof.
  intros Pair Distinct Yields state AfterPair.
  pose proof (rk_erased_covers rows) as Cover.
  destruct erased_contrib_hyps as [_ _ _ Undo _].
  eapply Undo; [exact (Cover key first second Pair) | exact Distinct | exact Yields |].
  eapply after_mono; [intros other Meet; exact (Cover key first other Meet) | exact AfterPair].
Qed.

Lemma rk_erased_pair_commute rows key first second t u :
  CoPair contrib_service (prog' Nat.eq_dec contrib_service (rkabstract_table rows)) key first second ->
  t <> u -> Commute first t second u.
Proof.
  intros Pair Distinct.
  pose proof (rk_erased_covers rows) as Cover.
  destruct erased_contrib_hyps as [_ _ _ _ Comm].
  exact (Comm first second t u (Cover key first second Pair) Distinct).
Qed.

Section ManagedScopedSpawn.
  Context (rows : list RKDeclaration) (ranks : list nat) (bound rank_bound : nat).
  Hypothesis certified : rkcertificate rows ranks bound rank_bound = true.
  Hypothesis inherited : rk_child_globals_inherited rows = true.

  Local Abbreviation table := (rkabstract_table rows).
  Local Abbreviation program := (prog' Nat.eq_dec contrib_service table).
  Local Abbreviation ErasedState := (@State RKKey contrib_service RKInst).

  Lemma rk_erased_premises :
    (forall c, Termination.Bounded contrib_service bound (xbody contrib_service (table c))) /\
    (forall c key, In key (xprovs contrib_service table c) ->
      AllDoneProv contrib_service key (xbody contrib_service (table c))) /\
    (forall c child, KAbove contrib_service table c child ->
      rkrank ranks c < rkrank ranks child) /\
    (forall c, rkrank ranks c <= rank_bound).
  Proof.
    destruct (rkcertified_premises _ _ _ _ certified) as (BoundedTable & Total & Ranked & RankBound).
    split; [intros c; apply abstract_bounded, BoundedTable|].
    split; [intros c key InKey; apply abstract_total, Total, InKey|].
    split; [|exact RankBound].
    intros c child [Name|Spawn]; apply Ranked.
    - now left.
    - right; now apply rkabstract_spawns.
  Qed.

  (** This theorem uses the finite declaration table and operation
      recording of replay, interpreted in the erased contribution service. *)
  Theorem rk_erased_spawn_confluence (start left right : ErasedState) :
    PInv (key_eq_dec Nat.eq_dec) contrib_service program bound start ->
    SLInv contrib_service start ->
    SI Nat.eq_dec contrib_service table start ->
    KLRun Nat.eq_dec contrib_service table start left ->
    KLRun Nat.eq_dec contrib_service table start right ->
    kquiet Nat.eq_dec contrib_service table left ->
    kquiet Nat.eq_dec contrib_service table right ->
    NoFailed contrib_service left -> NoFailed contrib_service right ->
    Agree contrib_service (norm Nat.eq_dec contrib_service table left)
      (norm Nat.eq_dec contrib_service table right) /\
    (forall name, select Nat.eq_dec contrib_service table left name =
       select Nat.eq_dec contrib_service table right name /\
       tied Nat.eq_dec contrib_service table left name =
       tied Nat.eq_dec contrib_service table right name).
  Proof.
    intros P S I L R QL QR FL FR.
    destruct rk_erased_premises as (ErasedBound & ErasedTotal & ErasedRank & RankBound).
    pose proof (rk_erased_globals_inherit _ _ _ _ certified inherited) as Child.
    destruct erased_contrib_hyps as [WB UI TI _ _].
    exact (kspawn_confluence Nat.eq_dec contrib_service table bound ErasedBound
      (rkrank ranks) rank_bound ErasedRank RankBound ErasedTotal Child WB UI TI
      (rk_erased_pair_undo rows) (rk_erased_pair_commute rows) start left right P S I L R QL QR FL FR).
  Qed.

  Corollary rk_erased_scoped_slot_agreement (left right : ErasedState) :
    Agree contrib_service (norm Nat.eq_dec contrib_service table left)
      (norm Nat.eq_dec contrib_service table right) ->
    forall key b_left b_right slot,
      binds contrib_service left key = Some b_left ->
      binds contrib_service right key = Some b_right ->
      observe_slot (bst contrib_service b_left) slot = observe_slot (bst contrib_service b_right) slot.
  Proof.
    intros (_ & _ & _ & _ & _ & _ & _ & _ & Bindings) key b_left b_right slot Left Right.
    apply observe_slot_permutation.
    exact (Bindings key b_left b_right Left Right).
  Qed.

  (** Installing roots into the initial erased machine constructs the common
      invariant required by the scoped spawn theorem. *)
  Lemma rk_erased_insert_start roots (state : ErasedState) :
    krun Nat.eq_dec contrib_service table (init contrib_service) (map OInsert roots) = Some state ->
    PInv (key_eq_dec Nat.eq_dec) contrib_service program bound state /\
    SLInv contrib_service state /\ SI Nat.eq_dec contrib_service table state.
  Proof.
    destruct rk_erased_premises as (ErasedBound & ErasedTotal & ErasedRank & _).
    destruct erased_contrib_hyps as [WB UI TI _ _].
    set (kdec := key_eq_dec Nat.eq_dec).
    assert (Run : forall inputs (start finish : ErasedState),
      PInv kdec contrib_service program bound start ->
      SI Nat.eq_dec contrib_service table start ->
      (forall n f, fibers contrib_service start n = Some f ->
        life contrib_service f = Inactive contrib_service None /\ parent contrib_service f = None) ->
      krun Nat.eq_dec contrib_service table start (map OInsert inputs) = Some finish ->
      PInv kdec contrib_service program bound finish /\ SLInv contrib_service finish /\
      SI Nat.eq_dec contrib_service table finish).
    { intros inputs; induction inputs as [|root rest IH]; intros start finish P Unique Idle Run;
        cbn [map krun] in Run.
      - injection Run as <-; split; [exact P|]; split; [|exact Unique].
        constructor.
        + intros n f child Present Child.
          destruct (Idle n f Present) as [InactiveRoot _]; rewrite InactiveRoot in Child; contradiction.
        + intros n f Present.
          destruct (Idle n f Present) as [InactiveRoot _]; rewrite InactiveRoot; constructor.
        + intros n f ancestor Present Parent.
          destruct (Idle n f Present) as [_ Root]; congruence.
      - destruct (kstep Nat.eq_dec contrib_service table start (OInsert root)) as [middle|]
          eqn:Step; [|discriminate].
        pose proof (rk_insert_core table start middle root Step) as CoreStep.
        eapply IH; [| | |exact Run].
        + refine (pinv_step kdec contrib_service program bound
            (HK' Nat.eq_dec contrib_service table bound ErasedBound)
            (fun instance => rkrank ranks (base instance))
            (Hrank2 Nat.eq_dec contrib_service table (rkrank ranks) ErasedRank)
            (Total' Nat.eq_dec contrib_service table ErasedTotal) WB UI TI
            (rk_erased_pair_undo rows) (rk_erased_pair_commute rows)
            start middle _ _ P CoreStep).
          intros n i; discriminate.
        + eapply ScopedSafety.si_kstep; [|exact Unique|exact Step].
          apply (t_wf kdec contrib_service program bound).
          exact (pinv_tinv Nat.eq_dec contrib_service table bound start P).
        + intros n f Present.
          cbn [klab Calculus.step] in CoreStep.
          lazymatch type of CoreStep with
          | (if ?guard then _ else _) = _ => destruct guard; [discriminate|]
          end.
          injection CoreStep as <-.
          cbn [bump with_fibers fibers] in Present; unfold fupd in Present.
          destruct (Nat.eqb_spec n (next contrib_service start)) as [->|NotNext].
          * rewrite Nat.eqb_refl in Present; injection Present as <-; split; reflexivity.
          * apply Nat.eqb_neq in NotNext.
            lazymatch type of Present with
            | (if ?guard then _ else _) = _ =>
                let E := fresh in assert (E : guard = false) by exact NotNext; rewrite E in Present
            end.
            exact (Idle n f Present). }
    intros Installed; eapply Run; [apply pinv_init | apply ScopedSafety.si_init | |exact Installed].
    intros n f; discriminate.
  Qed.

  (** Finite checked declarations and executable observations suffice to
      invoke confluence for two lifecycle schedules after root installation. *)
  Corollary rk_erased_replay_spawn_confluence roots left_labels right_labels
      (start left right : ErasedState) :
    krun Nat.eq_dec contrib_service table (init contrib_service) (map OInsert roots) = Some start ->
    Forall (fun label => exists n, In label (@lifecycle_labels nat n)) left_labels ->
    Forall (fun label => exists n, In label (@lifecycle_labels nat n)) right_labels ->
    krun Nat.eq_dec contrib_service table start left_labels = Some left ->
    krun Nat.eq_dec contrib_service table start right_labels = Some right ->
    rkenabled table left = [] -> rkenabled table right = [] ->
    rk_no_reported_error left -> rk_no_reported_error right ->
    Agree contrib_service (norm Nat.eq_dec contrib_service table left)
      (norm Nat.eq_dec contrib_service table right) /\
    (forall name, select Nat.eq_dec contrib_service table left name =
       select Nat.eq_dec contrib_service table right name /\
       tied Nat.eq_dec contrib_service table left name =
       tied Nat.eq_dec contrib_service table right name).
  Proof.
    intros Installed LL RL LRun RRun QL QR FL FR.
    destruct (rk_erased_insert_start _ _ Installed) as (P & Service & Unique).
    pose proof (rk_replay_reachable _ _ _ _ _ Installed LRun) as ReachLeft.
    pose proof (rk_replay_reachable _ _ _ _ _ Installed RRun) as ReachRight.
    eapply rk_erased_spawn_confluence; try eassumption.
    - eapply rk_lifecycle_replay; [exact LL | exact LRun].
    - eapply rk_lifecycle_replay; [exact RL | exact RRun].
    - eapply rkquiet_from_enabled; eassumption.
    - eapply rkquiet_from_enabled; eassumption.
    - eapply rk_no_failed_from_observation; eassumption.
    - eapply rk_no_failed_from_observation; eassumption.
  Qed.

End ManagedScopedSpawn.
