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
    (xreacts reference_service c).

Definition rkabstract_table rows c := rkabstract_component (rktable rows c).

Definition rk_no_global_child rows :=
  forallb (fun row => forallb
    (fun child => negb (existsb snd (rkdeps (rkrow rows child))))
    (rkspawns row ++ rkhandlers row)) rows.

Lemma rkabstract_spawns rows parent child :
  KSpawns contrib_service (rkabstract_table rows) parent child ->
  KSpawns reference_service (rktable rows) parent child.
Proof.
  unfold KSpawns, rkabstract_table, rkabstract_component.
  cbn [xbody xreacts]; intros [Spawn|Handler].
  - left; now apply abstract_spawn.
  - now right.
Qed.

Lemma rk_erased_global_names rows child :
  existsb snd (rkdeps (rkrow rows child)) = false ->
  globals contrib_service (rkabstract_table rows) child = [].
Proof.
  unfold globals, rkabstract_table, rkabstract_component, rktable, rkcompile, rkcomponent.
  cbn [xdeps].
  induction (rkdeps (rkrow rows child)) as [|[key mode] rest IH]; [reflexivity|].
  destruct mode; cbn [existsb snd map fst omap]; [discriminate|exact IH].
Qed.

Lemma rk_no_global_child_sound rows ranks bound rank_bound :
  rkcertificate rows ranks bound rank_bound = true ->
  rk_no_global_child rows = true ->
  forall parent child,
    KSpawns contrib_service (rkabstract_table rows) parent child ->
    globals contrib_service (rkabstract_table rows) child = [].
Proof.
  intros Checked NoGlobal parent child Spawn.
  apply rkabstract_spawns in Spawn.
  assert (LiveParent : parent < length rows).
  { destruct (Nat.lt_ge_cases parent (length rows)) as [Listed|Missing]; [exact Listed|].
    unfold KSpawns, rktable in Spawn; rewrite rkrow_outside in Spawn by exact Missing.
    destruct Spawn as [Impossible|[]]; inversion Impossible. }
  assert (ParentRow : In (rkrow rows parent) rows) by (apply nth_In; exact LiveParent).
  unfold rk_no_global_child in NoGlobal.
  apply forallb_forall with (x := rkrow rows parent) in NoGlobal; [|exact ParentRow].
  assert (ChildEdge : In child (rkspawns (rkrow rows parent) ++ rkhandlers (rkrow rows parent))).
  { apply in_or_app; destruct Spawn as [Spawn|Handler]; [left|now right].
    apply rkspawns_spec.
    destruct (rkchecked_row rows ranks bound rank_bound parent Checked LiveParent) as (Body & _).
    unfold rkcertify, certify_effects in Body; apply andb_true_iff in Body as [_ Accepted].
    eapply checked_effect_compile_spawn_iff; [exact Accepted | exact Spawn]. }
  apply forallb_forall with (x := child) in NoGlobal; [|exact ChildEdge].
  apply rk_erased_global_names, negb_true_iff, NoGlobal.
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
  Hypothesis no_global_child : rk_no_global_child rows = true.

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
    pose proof (rk_no_global_child_sound _ _ _ _ certified no_global_child) as Child.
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
        eapply IH; [| | |exact Run].
        + refine (pinv_step kdec contrib_service program bound
            (HK' Nat.eq_dec contrib_service table bound ErasedBound)
            (fun instance => rkrank ranks (base instance))
            (Hrank2 Nat.eq_dec contrib_service table (rkrank ranks) ErasedRank)
            (Total' Nat.eq_dec contrib_service table ErasedTotal) WB UI TI
            (rk_erased_pair_undo rows) (rk_erased_pair_commute rows)
            start middle _ _ P Step).
          intros n i; discriminate.
        + eapply ScopedSafety.si_kstep; [|exact Unique|exact Step].
          apply (t_wf kdec contrib_service program bound).
          exact (pinv_tinv Nat.eq_dec contrib_service table bound start P).
        + intros n f Present.
          cbn [Scoped.kstep klab Calculus.step] in Step.
          lazymatch type of Step with
          | (if ?guard then _ else _) = _ => destruct guard; [discriminate|]
          end.
          injection Step as <-.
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

End ManagedScopedSpawn.
