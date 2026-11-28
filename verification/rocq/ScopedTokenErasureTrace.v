(** Reachable scoped execution satisfies the input premise of token erasure. *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Service Calculus Recovery Progress Termination Confluence StateInv.
From CordisKeys Require Import Scoped ScopedConf ScopedTerm.
Require Import Extract TokenErasure TokenErasureTrace ScopedExtract ScopedAdmission
  ScopedSpawnConfluence ScopedTokenErasure.
Import ListNotations.

Section ScopedLive.
  Context (rows : list RKDeclaration) (ranks : list nat) (bound rank_bound : nat).
  Hypothesis Certified : rkcertificate rows ranks bound rank_bound = true.
  Local Abbreviation table := (rktable rows).
  Local Abbreviation program := (prog' Nat.eq_dec reference_service table).
  Local Abbreviation kdec := (key_eq_dec Nat.eq_dec).
  Local Abbreviation State := (@Calculus.State RKKey reference_service RKInst).
  Local Abbreviation Fiber := (@Calculus.Fiber RKKey reference_service RKInst).
  Local Abbreviation augmented := (progG Nat.eq_dec reference_service Nat.eq_dec table).
  Local Abbreviation scopes := (KTInv Nat.eq_dec reference_service table bound).

  (** The scoped [KTInv] remembers child base components. The core's
      [SInv] can use the augmented table whose handler list remembers
      the exact components of live children. *)
  Record RKServiceInv (state : State) : Prop := {
    rk_scope_inv : scopes state;
    rk_provide_inv : ProvideInv reference_service program state;
    rk_item_inv : forall n f, fibers reference_service state n = Some f ->
      GF reference_service program state f;
    rk_binding_inv : INV reference_service state;
  }.

  Lemma rk_scope_sinv state :
    RKServiceInv state -> SInv kdec reference_service (augmented state) bound state.
  Proof.
    intros [Scope Provides Items Bindings].
    constructor.
    - constructor; [exact (tg Nat.eq_dec reference_service Nat.eq_dec table bound state Scope)|].
      exact Provides.
    - exact Items.
    - exact Bindings.
  Qed.

  Lemma rk_scope_init : RKServiceInv rkinit.
  Proof.
    constructor.
    - apply ktinv_init.
    - intros n f At; discriminate.
    - intros n f At; discriminate.
    - intros key b At; discriminate.
  Qed.

  Lemma rk_scope_core_step (state successor : State) label :
    RKServiceInv state -> scopes successor ->
    step kdec reference_service program state label = Some successor ->
    RKServiceInv successor.
  Proof.
    intros Invariant Successor Step.
    destruct (rkcertified_premises _ _ _ _ Certified) as (BoundedBody & Total & _).
    pose proof (step_G_any Nat.eq_dec reference_service Nat.eq_dec table state state successor label Step)
      as AugmentedStep.
    pose proof (reference_sinv_step
      (HKG Nat.eq_dec reference_service Nat.eq_dec table bound BoundedBody state)
      (Total' Nat.eq_dec reference_service table Total) label
      (rk_scope_sinv state Invariant) AugmentedStep) as Good.
    destruct Good as [[_ Provides] Items Bindings].
    constructor; assumption.
  Qed.

  Lemma rk_scope_metadata (state : State) n (original replacement : Fiber) :
    RKServiceInv state ->
    fibers reference_service state n = Some original ->
    life reference_service replacement = life reference_service original ->
    (PIF reference_service program original -> PIF reference_service program replacement) ->
    (GF reference_service program state original -> GF reference_service program state replacement) ->
    scopes (set_fiber reference_service state n replacement) ->
    RKServiceInv (set_fiber reference_service state n replacement).
  Proof.
    intros [Scope Provide Items Bindings] Original Life ProvideReplacement ItemReplacement NewScope.
    set (updated := set_fiber reference_service state n replacement).
    assert (Lookup : forall m, fibers reference_service updated m =
      if m =? n then Some replacement else fibers reference_service state m) by reflexivity.
    assert (Acc : uacc reference_service replacement = uacc reference_service original)
      by (unfold uacc; now rewrite Life).
    constructor; [exact NewScope| | |].
    - intros m f At; rewrite Lookup in At.
      destruct (Nat.eqb_spec m n) as [->|Different].
      + injection At as <-; apply ProvideReplacement; exact (Provide _ _ Original).
      + exact (Provide _ _ At).
    - intros m f At; rewrite Lookup in At.
      change (GF reference_service program state f).
      destruct (Nat.eqb_spec m n) as [->|Different].
      + injection At as <-; apply ItemReplacement; exact (Items _ _ Original).
      + exact (Items _ _ At).
    - assert (ItemsUnchanged : forall k p t,
        Item reference_service updated k p t <-> Item reference_service state k p t).
      { intros k p t; split; intros (m & f & g & At & Undo).
        - rewrite Lookup in At; destruct (Nat.eqb_spec m n) as [->|Different].
          + injection At as <-; exists n, original, g; rewrite <- Acc; auto.
          + exists m, f, g; auto.
        - destruct (Nat.eqb_spec m n) as [->|Different].
          + rewrite Original in At; injection At as <-.
            exists n, replacement, g; rewrite Lookup, Nat.eqb_refl, Acc; auto.
          + exists m, f, g; rewrite Lookup, (proj2 (Nat.eqb_neq _ _) Different); auto. }
      intros key binding At.
      change (binds reference_service state key = Some binding) in At.
      destruct (Bindings key binding At) as (initial & log & final & Initial & [Sorted Pending] & Replayed & Result).
      exists initial, log, final; split; [exact Initial|]; split; [split; [exact Sorted|]|auto].
      intros a token; rewrite Pending, ItemsUnchanged; reflexivity.
  Qed.

  Lemma rk_scope_recomp (state : State) n f :
    RKServiceInv state ->
    fibers reference_service state n = Some f ->
    life reference_service f = Inactive reference_service None ->
    parent reference_service f = None ->
    RKServiceInv (recomp Nat.eq_dec reference_service table state n f).
  Proof.
    intros Inv At Life Parent; pose proof Inv as [Scope _ _ _].
    unfold recomp; eapply rk_scope_metadata; [exact Inv | exact At | reflexivity | | |].
    - intro Prior; destruct f as [inst parent disposed current]; cbn in Life; subst current.
      exact I.
    - intro Prior; destruct f as [inst parent disposed current]; cbn in Life; subst current.
      split; [constructor | intros k p t g []].
    - exact (ktinv_recomp Nat.eq_dec reference_service table bound state n f Scope At Life Parent).
  Qed.

  Lemma rk_scope_retick (state : State) n f acc view :
    RKServiceInv state ->
    fibers reference_service state n = Some f ->
    life reference_service f = Active reference_service acc view ->
    RKServiceInv (retick reference_service state n f).
  Proof.
    intros Inv At Life; pose proof Inv as [Scope _ _ _].
    unfold retick; eapply rk_scope_metadata; [exact Inv | exact At | reflexivity | | |].
    - intro Prior; destruct f as [inst parent disposed current]; cbn in Life; subst current.
      exact Prior.
    - unfold GF, uacc; cbn [life]; intros [Sorted Operations].
      split; [exact Sorted|].
      intros key pid token undo Item.
      destruct (Operations key pid token undo Item) as (op & Logged & Exists & Run).
      exists op; split; [exact Logged|]; split; [|exact Run].
      cbn [Scoped.prog' body comp].
      apply opat_lift_tick; exact Exists.
    - exact (ktinv_retick Nat.eq_dec reference_service table bound state n f acc view Scope At Life).
  Qed.

  Lemma rk_scope_step (state successor : State) label :
    RKServiceInv state ->
    kstep Nat.eq_dec reference_service table state label = Some successor ->
    RKServiceInv successor.
  Proof.
    intros Inv Step; pose proof Inv as [Scope _ _ _].
    destruct (rkcertified_premises _ _ _ _ Certified) as (BoundedBody & _).
    pose proof (ktinv_step Nat.eq_dec reference_service Nat.eq_dec table bound
      BoundedBody state successor label Scope Step) as Result.
    destruct (kstep_core Nat.eq_dec reference_service table state successor label Step)
      as [Core|[(n & f & _ & At & Life & _ & Parent & Core)|[(n & Core)|(n & i & f & _ & At & Core)]]].
    - eapply rk_scope_core_step; eassumption.
    - eapply rk_scope_core_step; [exact (rk_scope_recomp state n f Inv At Life Parent)|exact Result|exact Core].
    - eapply rk_scope_core_step; eassumption.
    - destruct (life reference_service f) as [| |acc view|] eqn:Life;
        try (cbn [Calculus.step] in Core; unfold Scoped.retick in Core;
             rewrite fibers_refiber, Nat.eqb_refl in Core; cbn [Calculus.life] in Core;
             rewrite Life in Core; discriminate Core).
      eapply rk_scope_core_step; [exact (rk_scope_retick state n f acc view Inv At Life)|exact Result|exact Core].
  Qed.

  Lemma rk_scope_run (state successor : State) labels :
    RKServiceInv state ->
    krun Nat.eq_dec reference_service table state labels = Some successor ->
    RKServiceInv successor.
  Proof.
    revert state; induction labels as [|label rest IH]; intros state Inv Run; cbn [krun] in Run.
    - injection Run as <-; exact Inv.
    - destruct (kstep Nat.eq_dec reference_service table state label) as [next|] eqn:Step;
        [|discriminate].
      eapply IH; [exact (rk_scope_step state next label Inv Step)|exact Run].
  Qed.

  Theorem rk_reachable_live_tokens (state : State) :
    KReachable Nat.eq_dec reference_service table state -> LiveTokens state.
  Proof.
    intros [labels Run].
    apply (live_tokens_of_sinv (rk_scope_sinv state (rk_scope_run rkinit state labels rk_scope_init Run))).
  Qed.

  Theorem rk_erased_krun labels :
    option_erases StateErases
      (krun Nat.eq_dec reference_service table rkinit labels)
      (krun Nat.eq_dec contrib_service (rkabstract_table rows) (init contrib_service) labels).
  Proof.
    assert (Coupled : forall labels (state : State)
      (erased : @Calculus.State RKKey contrib_service RKInst),
      StateErases state erased -> RKServiceInv state ->
      option_erases StateErases
        (krun Nat.eq_dec reference_service table state labels)
        (krun Nat.eq_dec contrib_service (rkabstract_table rows) erased labels)).
    { intros inputs; induction inputs as [|label rest IH]; intros state erased Related Inv; cbn [krun].
      - exact Related.
      - pose proof (rk_erased_kstep rows state erased label Related
          (live_tokens_of_sinv (rk_scope_sinv state Inv))) as Step.
        destruct (kstep Nat.eq_dec reference_service table state label) as [next|] eqn:Concrete,
          (kstep Nat.eq_dec contrib_service (rkabstract_table rows) erased label) as [next_erased|];
          cbn in Step; try contradiction; [|exact I].
        eapply IH; [exact Step|exact (rk_scope_step state next label Inv Concrete)]. }
    apply Coupled; [apply erase_init|exact rk_scope_init].
  Qed.

End ScopedLive.
