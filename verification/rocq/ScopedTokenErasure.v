(** Token erasure commutes with scoped program lifting and selection. *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Service Calculus.
From CordisKeys Require Import Scoped.
Require Import Extract TokenErasure ScopedExtract ScopedSpawnConfluence.
Import ListNotations.

Lemma rk_erased_handlers rows inst index children :
  handlers Nat.eq_dec reference_service (rktable rows) inst index children =
    handlers Nat.eq_dec contrib_service (rkabstract_table rows) inst index children.
Proof.
  revert index; induction children as [|child tail IH]; intros index; [reflexivity|].
  cbn [handlers]; now rewrite IH.
Qed.

Lemma rk_erased_lift rows inst index (body : RProg) :
  abstract_core_program (lift Nat.eq_dec reference_service (rktable rows) inst index body) =
  lift Nat.eq_dec contrib_service (rkabstract_table rows) inst index (abstract_program body).
Proof.
  revert index.
  induction body as [| |key op more IH|key initial rest IH|child rest IH]; intros index;
    cbn [lift abstract_program abstract_core_program]; try reflexivity; now rewrite IH.
Qed.

Lemma rk_erased_core_table rows inst :
  abstract_core_component (prog' Nat.eq_dec reference_service (rktable rows) inst) =
  prog' Nat.eq_dec contrib_service (rkabstract_table rows) inst.
Proof.
  unfold abstract_core_component, prog'.
  cbn [Calculus.deps Calculus.provs Calculus.body Calculus.reacts].
  rewrite rk_erased_lift, rk_erased_handlers; reflexivity.
Qed.

Lemma core_step_table_pointwise {K C} Σ
    (keys : forall x y : K, {x = y} + {x <> y}) (p q : C -> @Component K Σ C) :
  (forall c, p c = q c) ->
  forall st label, step keys Σ p st label = step keys Σ q st label.
Proof.
  intros Tables st.
  assert (Conflict : forall c, conflict keys Σ p st c = conflict keys Σ q st c).
  { intros c; unfold conflict.
    induction (names Σ st) as [|m rest IH]; [reflexivity|].
    cbn [existsb]; destruct (fibers Σ st m) as [f|]; now rewrite ?IH, ?Tables. }
  assert (Target : forall n, target Σ p st n = target Σ q st n).
  { intros n; unfold target; destruct (fibers Σ st n) as [f|]; [now rewrite Tables|reflexivity]. }
  assert (TargetIs : forall n view, target_is keys Σ p st n view = target_is keys Σ q st n view).
  { intros; unfold target_is; now rewrite Target. }
  assert (May : forall n body view, may_step keys Σ p st n body view = may_step keys Σ q st n body view).
  { intros n body view; destruct body; cbn [may_step]; auto. }
  assert (Load : forall n f body acc view, load_step keys Σ p st n f body acc view =
    load_step keys Σ q st n f body acc view).
  { intros n f body acc view; destruct body; cbn [load_step];
      try reflexivity; now rewrite ?Tables, ?Conflict. }
  intros label; destruct label; cbn [step]; try reflexivity.
  - now rewrite Conflict.
  - destruct (fibers Σ st n) as [f|]; [now rewrite Target, Tables|reflexivity].
  - destruct (fibers Σ st n) as [f|]; [|reflexivity].
    destruct (life Σ f); try reflexivity; now rewrite May, Load.
  - destruct (fibers Σ st n) as [f|]; [|reflexivity].
    destruct (life Σ f); try reflexivity; now rewrite TargetIs.
  - destruct (fibers Σ st n) as [f|]; [|reflexivity].
    destruct (life Σ f); try reflexivity; now rewrite TargetIs.
  - destruct (fibers Σ st n) as [f|]; [|reflexivity].
    destruct (life Σ f); try reflexivity; rewrite Tables.
    destruct (nth_error (reacts Σ (q (comp Σ f))) i); [now rewrite Conflict|reflexivity].
Qed.

Section ScopedErasure.
  Variable rows : list RKDeclaration.
  Local Abbreviation RTable := (rktable rows).
  Local Abbreviation ATable := (rkabstract_table rows).
  Local Abbreviation RefState := (@State RKKey reference_service RKInst).
  Local Abbreviation AbsState := (@State RKKey contrib_service RKInst).

  Lemma rk_erased_candidate (concrete : RefState) (erased : AbsState) name n :
    StateErases concrete erased ->
    candidate Nat.eq_dec reference_service RTable concrete name n =
    candidate Nat.eq_dec contrib_service ATable erased name n.
  Proof.
    intros Related; pose proof (erase_fibers Related n) as Fiber.
    unfold candidate.
    lazymatch goal with
    | |- (match ?lookup with Some _ => _ | None => _ end) =
         (match ?lookup' with Some _ => _ | None => _ end) =>
        change (option_erases FiberErases lookup lookup') in Fiber;
        destruct lookup as [f|], lookup' as [f'|]; cbn in Fiber;
        try contradiction; [|reflexivity]
    end.
    rewrite (erase_comp Fiber).
    lazymatch goal with
    | |- (if _ then match ?x with Some _ => _ | None => _ end else _) =
         (if _ then match ?y with Some _ => _ | None => _ end else _) =>
        let Visible := fresh in assert (Visible : x = y)
          by exact (erase_visible (scope (comp contrib_service f'), name) Related);
        now rewrite Visible
    end.
  Qed.

  Lemma rk_erased_candidates (concrete : RefState) (erased : AbsState) name :
    StateErases concrete erased ->
    candidates Nat.eq_dec reference_service RTable concrete name =
    candidates Nat.eq_dec contrib_service ATable erased name.
  Proof.
    assert (same_inputs : forall (f g : nat -> option (Scope * nat)) xs ys,
      xs = ys -> (forall n, f n = g n) -> omap f xs = omap g ys).
    { intros f g xs ys <- Equal; induction xs as [|n rest IH]; [reflexivity|].
      cbn [omap]; now rewrite Equal, IH. }
    intros Related; unfold candidates; apply same_inputs.
    - exact (f_equal (seq 0) (erase_next Related)).
    - intros n; now apply rk_erased_candidate.
  Qed.

  Lemma rk_erased_select (concrete : RefState) (erased : AbsState) name :
    StateErases concrete erased ->
    select Nat.eq_dec reference_service RTable concrete name =
    select Nat.eq_dec contrib_service ATable erased name.
  Proof. intros Related; unfold select; now rewrite (rk_erased_candidates _ _ name Related). Qed.

  Lemma rk_erased_tied (concrete : RefState) (erased : AbsState) name :
    StateErases concrete erased ->
    tied Nat.eq_dec reference_service RTable concrete name =
    tied Nat.eq_dec contrib_service ATable erased name.
  Proof. intros Related; unfold tied; now rewrite (rk_erased_candidates _ _ name Related). Qed.

  Lemma rk_erased_all_selected (concrete : RefState) (erased : AbsState) component :
    StateErases concrete erased ->
    all_selected Nat.eq_dec reference_service RTable concrete component =
    all_selected Nat.eq_dec contrib_service ATable erased component.
  Proof.
    intros Related; unfold all_selected.
    change (globals contrib_service ATable component)
      with (globals reference_service RTable component).
    induction (globals reference_service RTable component) as [|name rest IH]; [reflexivity|].
    cbn [forallb]; rewrite IH; unfold selected; now rewrite (rk_erased_select _ _ name Related).
  Qed.

  Lemma rk_erased_choose (concrete : RefState) (erased : AbsState) component :
    StateErases concrete erased ->
    choose Nat.eq_dec reference_service RTable concrete component =
    choose Nat.eq_dec contrib_service ATable erased component.
  Proof.
    intros Related; unfold choose.
    change (globals contrib_service ATable component)
      with (globals reference_service RTable component).
    apply map_ext; intros name; now rewrite (rk_erased_select _ _ name Related).
  Qed.

  Lemma rk_erased_fresh (concrete : RefState) (erased : AbsState) f f' :
    StateErases concrete erased -> FiberErases f f' ->
    fresh Nat.eq_dec reference_service RTable concrete f =
    fresh Nat.eq_dec contrib_service ATable erased f'.
  Proof.
    intros Related Fiber; unfold fresh; rewrite (erase_comp Fiber).
    rewrite (rk_erased_all_selected _ _ _ Related), (rk_erased_choose _ _ _ Related); reflexivity.
  Qed.
End ScopedErasure.


Section ScopedSteps.
  Variable rows : list RKDeclaration.
  Local Abbreviation RTable := (rktable rows).
  Local Abbreviation ATable := (rkabstract_table rows).
  Local Abbreviation RefState := (@State RKKey reference_service RKInst).
  Local Abbreviation AbsState := (@State RKKey contrib_service RKInst).
  Local Abbreviation rprogram := (prog' Nat.eq_dec reference_service RTable).
  Local Abbreviation aprogram := (prog' Nat.eq_dec contrib_service ATable).
  Local Abbreviation kdec := (key_eq_dec Nat.eq_dec).

  Lemma rk_erased_core_step (concrete : RefState) (erased : AbsState) label :
    StateErases concrete erased -> LiveTokens concrete ->
    option_erases StateErases
      (step kdec reference_service rprogram concrete label)
      (step kdec contrib_service aprogram erased label).
  Proof.
    intros Related Live.
    pose proof (erase_step kdec rprogram label Related Live) as Step.
    change (option_erases StateErases
      (step kdec reference_service rprogram concrete label)
      (step kdec contrib_service (fun c => abstract_core_component (rprogram c)) erased label))
      in Step.
    rewrite (core_step_table_pointwise contrib_service kdec _ _ (rk_erased_core_table rows)) in Step.
    exact Step.
  Qed.

  Lemma rk_live_after_refiber (concrete : RefState) n f updated :
    LiveTokens concrete ->
    fibers reference_service concrete n = Some f ->
    life reference_service updated = life reference_service f ->
    LiveTokens (set_fiber reference_service concrete n updated).
  Proof.
    intros Live Original Life m current Present.
    change (Forall (LiveUndo concrete) (acc_of reference_service (life reference_service current))).
    change (fupd reference_service (fibers reference_service concrete) n (Some updated) m =
      Some current) in Present.
    unfold fupd in Present; destruct (Nat.eqb m n) eqn:Same.
    - injection Present as <-. rewrite Life. exact (Live n f Original).
    - exact (Live m current Present).
  Qed.

  Lemma rk_erased_recomp (concrete : RefState) (erased : AbsState) n f f' :
    StateErases concrete erased -> FiberErases f f' ->
    StateErases (recomp Nat.eq_dec reference_service RTable concrete n f)
      (recomp Nat.eq_dec contrib_service ATable erased n f').
  Proof.
    intros Related Fiber; unfold recomp; apply erase_set_fiber; [exact Related|].
    constructor; cbn [comp parent disposed life].
    - rewrite (erase_comp Fiber); now rewrite (rk_erased_choose rows _ _ _ Related).
    - exact (erase_parent Fiber).
    - exact (erase_disposed Fiber).
    - exact (erase_life Fiber).
  Qed.

  Lemma rk_live_recomp (concrete : RefState) n f :
    LiveTokens concrete -> fibers reference_service concrete n = Some f ->
    LiveTokens (recomp Nat.eq_dec reference_service RTable concrete n f).
  Proof. intros Live At; unfold recomp; eapply rk_live_after_refiber; eauto. Qed.

  Lemma rk_erased_retick (concrete : RefState) (erased : AbsState) n f f' :
    StateErases concrete erased -> FiberErases f f' ->
    StateErases (retick reference_service concrete n f) (retick contrib_service erased n f').
  Proof.
    intros Related Fiber; unfold retick; apply erase_set_fiber; [exact Related|].
    constructor; cbn [comp parent disposed life].
    - rewrite (erase_comp Fiber); apply f_equal; exact (erase_next Related).
    - exact (erase_parent Fiber).
    - exact (erase_disposed Fiber).
    - exact (erase_life Fiber).
  Qed.

  Lemma rk_live_retick (concrete : RefState) n f :
    LiveTokens concrete -> fibers reference_service concrete n = Some f ->
    LiveTokens (retick reference_service concrete n f).
  Proof. intros Live At; unfold retick; eapply rk_live_after_refiber; eauto. Qed.

  Lemma rk_erased_klab (concrete : RefState) (erased : AbsState) label :
    klab reference_service RTable concrete label = klab contrib_service ATable erased label.
  Proof. destruct label; reflexivity. Qed.

  Lemma rk_erased_taken (concrete : RefState) (erased : AbsState) instance :
    StateErases concrete erased ->
    taken reference_service concrete instance = taken contrib_service erased instance.
  Proof.
    assert (same_inputs : forall (f g : nat -> bool) xs ys,
      xs = ys -> (forall n, f n = g n) -> existsb f xs = existsb g ys).
    { intros f g xs ys <- Equal; induction xs as [|n rest IH]; [reflexivity|].
      cbn [existsb]; now rewrite Equal, IH. }
    intros Related; unfold taken; apply same_inputs.
    - exact (f_equal (seq 0) (erase_next Related)).
    - intros n; pose proof (erase_fibers Related n) as Pair.
      lazymatch goal with
      | |- (match ?actual with Some _ => _ | None => _ end) =
           (match ?abstract with Some _ => _ | None => _ end) =>
          change (option_erases FiberErases actual abstract) in Pair;
          destruct actual, abstract; cbn in Pair; try contradiction; [|reflexivity]
      end.
      now rewrite (erase_comp Pair).
  Qed.
End ScopedSteps.


Section ScopedTransitionErasure.
  Variable rows : list RKDeclaration.
  Local Abbreviation RTable := (rktable rows).
  Local Abbreviation ATable := (rkabstract_table rows).
  Local Abbreviation RefState := (@State RKKey reference_service RKInst).
  Local Abbreviation AbsState := (@State RKKey contrib_service RKInst).

  Local Ltac paired_scoped_fibers Related n f g Paired At :=
    pose proof (erase_fibers Related n) as Paired;
    lazymatch goal with
    | |- option_erases _ (match ?left with Some _ => _ | None => _ end)
                          (match ?right with Some _ => _ | None => _ end) =>
        change (option_erases FiberErases left right) in Paired;
        destruct left as [f|] eqn:At, right as [g|]; cbn in Paired;
          try contradiction; try exact Logic.I
    end.

  Local Ltac pair_scoped_lives f g Paired LifeMatch :=
    pose proof (erase_life Paired) as LifeMatch;
    let concrete := fresh "concrete_life" in
    let erased := fresh "erased_life" in
    remember (life reference_service f) as concrete;
    remember (life contrib_service g) as erased.

  (** Both scoped transition functions refuse or accept together. Accepted
      successors remain related, assuming live token membership in the
      concrete input state. This includes root choice, inherited child
      choice, stale diversion/leave, and reaction restamping. *)
  Theorem rk_erased_kstep (concrete : RefState) (erased : AbsState) label :
    StateErases concrete erased -> LiveTokens concrete ->
    option_erases StateErases
      (kstep Nat.eq_dec reference_service RTable concrete label)
      (kstep Nat.eq_dec contrib_service ATable erased label).
  Proof.
    intros Related Live.
    destruct label as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [kstep];
      try solve [apply rk_erased_core_step; assumption].
    - rewrite (rk_erased_taken concrete erased (xinst reference_service (RTable c)) Related).
      change (xinst reference_service (RTable c)) with (xinst contrib_service (ATable c)).
      destruct (taken contrib_service erased (xinst contrib_service (ATable c))); [exact Logic.I|].
      rewrite (rk_erased_klab rows concrete erased (OInsert c)).
      apply rk_erased_core_step; assumption.
    - paired_scoped_fibers Related n f g Paired At.
      pair_scoped_lives f g Paired LifeMatch.
      destruct LifeMatch as [[z|]|body acc stk view Stack|acc stk view Stack|acc stk view z Stack];
        try exact Logic.I.
      rewrite (erase_parent Paired).
      destruct (parent contrib_service g) as [owner|].
      + rewrite (rk_erased_fresh rows _ _ f g Related Paired).
        destruct (fresh Nat.eq_dec contrib_service ATable erased g); [|exact Logic.I].
        apply rk_erased_core_step; assumption.
      + rewrite (erase_comp Paired), (rk_erased_all_selected rows _ _ _ Related).
        destruct (all_selected Nat.eq_dec contrib_service ATable erased (base (comp contrib_service g)));
          [|exact Logic.I].
        apply rk_erased_core_step.
        * now apply rk_erased_recomp.
        * eapply rk_live_recomp; eassumption.
    - paired_scoped_fibers Related n f g Paired At.
      rewrite (rk_erased_fresh rows _ _ f g Related Paired).
      destruct (fresh Nat.eq_dec contrib_service ATable erased g); [|exact Logic.I].
      apply rk_erased_core_step; assumption.
    - paired_scoped_fibers Related n f g Paired At.
      rewrite (rk_erased_fresh rows _ _ f g Related Paired).
      destruct (fresh Nat.eq_dec contrib_service ATable erased g);
        [apply rk_erased_core_step; assumption|].
      pair_scoped_lives f g Paired LifeMatch.
      destruct LifeMatch as [z|body acc stk view Stack|acc stk view Stack|acc stk view z Stack];
        try exact Logic.I.
      apply erase_set_life; [exact Related | exact Paired | now constructor].
    - paired_scoped_fibers Related n f g Paired At.
      rewrite (rk_erased_fresh rows _ _ f g Related Paired).
      destruct (fresh Nat.eq_dec contrib_service ATable erased g);
        [apply rk_erased_core_step; assumption|].
      pair_scoped_lives f g Paired LifeMatch.
      destruct LifeMatch as [z|body acc stk view Stack|acc stk view Stack|acc stk view z Stack];
        try exact Logic.I.
      apply erase_set_life; [exact Related | exact Paired | now constructor].
    - paired_scoped_fibers Related n f g Paired At.
      pair_scoped_lives f g Paired LifeMatch.
      destruct LifeMatch as [z|body acc stk view Stack|acc stk view Stack|acc stk view z Stack];
        try exact Logic.I.
      apply rk_erased_core_step.
      + now apply rk_erased_retick.
      + eapply rk_live_retick; eassumption.
  Qed.
End ScopedTransitionErasure.
