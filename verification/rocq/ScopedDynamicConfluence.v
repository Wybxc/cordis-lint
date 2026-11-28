(** Interleaved scoped orchestration on the same fixed instance rows as the
    extracted replay. Root identities come from the orchestration inputs. *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Calculus Confluence Compose Dynamic SpawnConf.
From CordisKeys Require Import Scoped ScopedProgress ScopedSpawn ScopedDynamic.
Require Import Extract TokenErasure TokenErasureTrace ScopedExtract ScopedSpawnConfluence
  ScopedTokenErasure ScopedTokenErasureTrace.
Import ListNotations.

Section ManagedScopedDynamic.
  Context (rows : list RKDeclaration) (ranks : list nat) (bound rank_bound : nat).
  Hypothesis certified : rkcertificate rows ranks bound rank_bound = true.
  Hypothesis inherited : rk_child_globals_inherited rows = true.
  Local Abbreviation table := (rkabstract_table rows).
  Local Abbreviation ErasedState := (@State RKKey contrib_service RKInst).
  Local Abbreviation initial := (@init RKKey contrib_service RKInst).
  Local Abbreviation run := (KDRun Nat.eq_dec contrib_service table).
  Local Abbreviation quiet := (kquiet Nat.eq_dec contrib_service table).
  Local Abbreviation normalize := (norm Nat.eq_dec contrib_service table).

  Theorem rk_erased_dynamic_agree
      left_inputs right_inputs (left right : ErasedState) left_roots right_roots :
    run initial [] left_inputs left left_roots ->
    run initial [] right_inputs right right_roots ->
    scomps left_inputs = scomps right_inputs ->
    quiet left -> quiet right -> NoFailed contrib_service left -> NoFailed contrib_service right ->
    AgreeL contrib_service (slab left_roots left_inputs) (slab right_roots right_inputs)
      (normalize left) (normalize right) /\
    (forall name, select Nat.eq_dec contrib_service table left name =
       select Nat.eq_dec contrib_service table right name /\
       tied Nat.eq_dec contrib_service table left name =
       tied Nat.eq_dec contrib_service table right name).
  Proof.
    destruct (rk_erased_premises rows ranks bound rank_bound certified)
      as (ErasedBound & ErasedTotal & ErasedRank & RankBound).
    pose proof (rk_erased_globals_inherit rows ranks bound rank_bound certified inherited) as Child.
    destruct erased_contrib_hyps as [WB UI TI _ _].
    exact (kdynamic_agree Nat.eq_dec contrib_service table bound ErasedBound
      (rkrank ranks) rank_bound ErasedRank RankBound ErasedTotal Child WB UI TI
      (rk_erased_pair_undo rows) (rk_erased_pair_commute rows) _ _ _ _ _ _).
  Qed.

  Corollary rk_erased_static_assembly inputs (dynamic assembled : ErasedState) dynamic_roots assembled_roots :
    run initial [] inputs dynamic dynamic_roots ->
    run initial [] (map IIns (scomps inputs)) assembled assembled_roots ->
    quiet dynamic -> quiet assembled ->
    NoFailed contrib_service dynamic -> NoFailed contrib_service assembled ->
    AgreeL contrib_service (slab dynamic_roots inputs) (slab assembled_roots (map IIns (scomps inputs)))
      (normalize dynamic) (normalize assembled) /\
    (forall name, select Nat.eq_dec contrib_service table dynamic name =
       select Nat.eq_dec contrib_service table assembled name /\
       tied Nat.eq_dec contrib_service table dynamic name =
       tied Nat.eq_dec contrib_service table assembled name).
  Proof.
    intros DynamicRun StaticRun.
    apply (rk_erased_dynamic_agree _ _ _ _ _ _ DynamicRun StaticRun).
    rewrite scomps_static; reflexivity.
  Qed.
End ManagedScopedDynamic.



Section ConcreteDynamicBridge.
  Context (rows : list RKDeclaration) (ranks : list nat) (bound rank_bound : nat).
  Hypothesis certified : rkcertificate rows ranks bound rank_bound = true.
  Hypothesis inherited : rk_child_globals_inherited rows = true.

  Local Abbreviation concrete := (rktable rows).
  Local Abbreviation erased := (rkabstract_table rows).
  Local Abbreviation CState := (@State RKKey reference_service RKInst).
  Local Abbreviation EState := (@State RKKey contrib_service RKInst).
  Local Abbreviation concrete_run := (KDRun Nat.eq_dec reference_service concrete).
  Local Abbreviation erased_run := (KDRun Nat.eq_dec contrib_service erased).
  Local Abbreviation cstep := (kstep Nat.eq_dec reference_service concrete).
  Local Abbreviation estep := (kstep Nat.eq_dec contrib_service erased).

  Lemma rk_dynamic_erased_step (state successor : CState) (other : EState) label :
    StateErases state other -> RKServiceInv rows bound state ->
    cstep state label = Some successor ->
    exists matched, estep other label = Some matched /\ StateErases successor matched.
  Proof.
    intros Related Invariant Stepped.
    pose proof (rk_erased_kstep rows state other label Related
      (live_tokens_of_sinv (rk_scope_sinv rows bound state Invariant))) as Pair.
    rewrite Stepped in Pair.
    destruct (estep other label) as [matched|] eqn:Step; [exists matched; auto|contradiction].
  Qed.

  Lemma rk_dynamic_root_ledger (state : CState) (other : EState) roots input :
    StateErases state other ->
    kradd reference_service roots state input = kradd contrib_service roots other input.
  Proof.
    intros Related; destruct input; try reflexivity.
    exact (f_equal (fun n => roots ++ [n]) (erase_next Related)).
  Qed.

  Lemma rk_dynamic_erase_from (state final : CState) (other : EState) inputs roots kept :
    StateErases state other -> RKServiceInv rows bound state ->
    concrete_run state roots inputs final kept ->
    exists matched, erased_run other roots inputs matched kept /\ StateErases final matched.
  Proof.
    intros Pair Inv Run; revert other Pair Inv.
    induction Run as [state roots
        |state roots inputs n label next final kept Lifecycle Concrete Rest IH
        |state roots input inputs label next final kept Resolved Concrete Rest IH];
      intros other Pair Inv.
    - exists other; split; [constructor|exact Pair].
    - destruct (rk_dynamic_erased_step state next other label Pair Inv Concrete)
        as (abstract_next & Abstract & Related).
      pose proof (rk_scope_step rows ranks bound rank_bound certified state next label Inv Concrete) as NextInv.
      destruct (IH abstract_next Related NextInv) as (matched & Matched & Final).
      exists matched; split; [|exact Final].
      eapply kdr_life; eassumption.
    - destruct (rk_dynamic_erased_step state next other label Pair Inv Concrete)
        as (abstract_next & Abstract & Related).
      pose proof (rk_scope_step rows ranks bound rank_bound certified state next label Inv Concrete) as NextInv.
      destruct (IH abstract_next Related NextInv) as (matched & Matched & Final).
      exists matched; split; [|exact Final].
      eapply kdr_orch; [exact Resolved | exact Abstract |].
      rewrite <- (rk_dynamic_root_ledger state other roots input Pair); exact Matched.
  Qed.

  Theorem rk_dynamic_erases (state : CState) inputs roots :
    concrete_run rkinit [] inputs state roots ->
    exists matched,
      erased_run (init contrib_service) [] inputs matched roots /\ StateErases state matched.
  Proof.
    intros Run.
    eapply rk_dynamic_erase_from; [apply erase_init | apply rk_scope_init | exact Run].
  Qed.

  Lemma rk_dynamic_preserves state roots inputs final kept :
    concrete_run state roots inputs final kept ->
    RKServiceInv rows bound state -> RKServiceInv rows bound final.
  Proof.
    intros Run; induction Run; intros Inv; eauto using rk_scope_step.
  Qed.

  Lemma rk_dynamic_erased_quiet (state : CState) (other : EState) :
    StateErases state other -> RKServiceInv rows bound state ->
    kquiet Nat.eq_dec reference_service concrete state ->
    kquiet Nat.eq_dec contrib_service erased other.
  Proof.
    intros Related Inv Quiet n label Lifecycle.
    pose proof (rk_erased_kstep rows state other label Related
      (live_tokens_of_sinv (rk_scope_sinv rows bound state Inv))) as Pair.
    rewrite (Quiet n label Lifecycle) in Pair.
    destruct (estep other label); [contradiction|reflexivity].
  Qed.

  Lemma rk_dynamic_erased_no_failed (state : CState) (other : EState) :
    StateErases state other -> NoFailed reference_service state -> NoFailed contrib_service other.
  Proof.
    intros Related Clean n f' error Seen Failure.
    pose proof (erase_fibers Related n) as Pair; rewrite Seen in Pair.
    destruct (fibers reference_service state n) as [f|] eqn:Original; cbn in Pair; [|contradiction].
    pose proof (erase_life Pair) as Life.
    rewrite Failure in Life; inversion Life.
    apply (Clean n f error Original); congruence.
  Qed.

  (** Concrete orchestration traces have erased endpoints to which the
      original normalized service-state theorem applies. *)
  Theorem rk_concrete_dynamic_agree
      left_inputs right_inputs (left right : CState) left_roots right_roots :
    concrete_run rkinit [] left_inputs left left_roots ->
    concrete_run rkinit [] right_inputs right right_roots ->
    scomps left_inputs = scomps right_inputs ->
    kquiet Nat.eq_dec reference_service concrete left ->
    kquiet Nat.eq_dec reference_service concrete right ->
    NoFailed reference_service left -> NoFailed reference_service right ->
    exists (left_erased right_erased : EState),
      StateErases left left_erased /\ StateErases right right_erased /\
      AgreeL contrib_service (slab left_roots left_inputs) (slab right_roots right_inputs)
        (norm Nat.eq_dec contrib_service erased left_erased)
        (norm Nat.eq_dec contrib_service erased right_erased) /\
      (forall name, select Nat.eq_dec contrib_service erased left_erased name =
         select Nat.eq_dec contrib_service erased right_erased name /\
         tied Nat.eq_dec contrib_service erased left_erased name =
         tied Nat.eq_dec contrib_service erased right_erased name).
  Proof.
    intros Left Right Same QuietLeft QuietRight CleanLeft CleanRight.
    destruct (rk_dynamic_erases left left_inputs left_roots Left) as (le & LRun & LPair).
    destruct (rk_dynamic_erases right right_inputs right_roots Right) as (re & RRun & RPair).
    pose proof (rk_dynamic_preserves _ _ _ _ _ Left (rk_scope_init rows bound)) as LI.
    pose proof (rk_dynamic_preserves _ _ _ _ _ Right (rk_scope_init rows bound)) as RI.
    exists le, re; split; [exact LPair|]; split; [exact RPair|].
    eapply (rk_erased_dynamic_agree rows ranks bound rank_bound certified inherited);
      try eassumption.
    - exact (rk_dynamic_erased_quiet left le LPair LI QuietLeft).
    - exact (rk_dynamic_erased_quiet right re RPair RI QuietRight).
    - exact (rk_dynamic_erased_no_failed left le LPair CleanLeft).
    - exact (rk_dynamic_erased_no_failed right re RPair CleanRight).
  Qed.

End ConcreteDynamicBridge.
