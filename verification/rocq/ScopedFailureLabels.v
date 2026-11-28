(** Shared transitions of the actual pinned Scoped, Superseded and ViewFail
    machines. These are local compatibility lemmas; an entire combined run
    also needs a relation for Scoped selection changes. *)
From Stdlib Require Import List Bool PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation.
From CordisKeys Require Import Scoped.
From CordisErr Require Import ViewFail Superseded.
Import ListNotations.

Module ScopedFailure.

Section FailureLabels.
  Context {N C : Type}.
  Variable eq_name : forall a b : N, {a = b} + {a <> b}.
  Variable sigma : Service.
  Variable table : C -> @Scoped.XComponent N sigma C.

  Local Abbreviation K := (@Scoped.Key N).
  Local Abbreviation XC := (@Scoped.XC N C).
  Local Abbreviation Shadow := (@State K sigma XC).
  Local Abbreviation CFiber := (@Fiber K sigma XC).
  Local Abbreviation kdec := (Scoped.key_eq_dec eq_name).
  Local Abbreviation core := (Scoped.prog' eq_name sigma table).
  Local Abbreviation kstep := (Scoped.kstep eq_name sigma table).
  Local Abbreviation sstep := (Superseded.sstep kdec sigma core).
  Local Abbreviation vstep := (ViewFail.vstep kdec sigma core).
  Local Abbreviation target_is := (Calculus.target_is kdec sigma core).
  Local Abbreviation fresh := (Scoped.fresh eq_name sigma table).

  Theorem fresh_current_pfail_shared (state : Shadow) n f accumulator captured :
    fibers sigma state n = Some f ->
    life sigma f = Loading sigma PFail accumulator captured ->
    fresh state f = true -> target_is state n captured = true ->
    let failed := set_life sigma state n f (Unloading sigma accumulator captured (Some EUser)) in
    kstep state (LStep n) = Some failed /\ sstep state (LStep n) = Some failed.
  Proof.
    intros At Body Fresh Current; cbn zeta; split.
    - cbn [Scoped.kstep]. rewrite At, Fresh.
      cbn [Calculus.step]. rewrite At, Body. reflexivity.
    - cbn [Superseded.sstep]. rewrite At, Body.
      cbn [Calculus.may_step]. rewrite Current. reflexivity.
  Qed.

  Corollary accepted_scoped_pfail_compatible_with_superseded
    (state after : Shadow) n f accumulator captured :
    fibers sigma state n = Some f ->
    life sigma f = Loading sigma PFail accumulator captured ->
    target_is state n captured = true ->
    kstep state (LStep n) = Some after ->
    sstep state (LStep n) = Some after /\
    after = set_life sigma state n f (Unloading sigma accumulator captured (Some EUser)).
  Proof.
    intros At Body Current Accepted.
    assert (Fresh : fresh state f = true).
    { cbn [Scoped.kstep] in Accepted. rewrite At in Accepted.
      destruct (fresh state f); [reflexivity|discriminate]. }
    destruct (fresh_current_pfail_shared _ _ _ _ _ At Body Fresh Current)
      as [ScopedFailure SupersededFailure].
    assert (Same : after = set_life sigma state n f (Unloading sigma accumulator captured (Some EUser)))
      by congruence.
    now rewrite Same.
  Qed.

  Theorem obsolete_target_pfail_diverts_in_both (state : Shadow) n f accumulator captured :
    fibers sigma state n = Some f ->
    life sigma f = Loading sigma PFail accumulator captured ->
    target_is state n captured = false ->
    let diverted := set_life sigma state n f (Unloading sigma accumulator captured None) in
    kstep state (LDivert n) = Some diverted /\ sstep state (LStep n) = Some diverted.
  Proof.
    intros At Body Changed; cbn zeta; split.
    - cbn [Scoped.kstep]. rewrite At. destruct (fresh state f).
      + cbn [Calculus.step]. now rewrite At, Body, Changed.
      + now rewrite Body.
    - cbn [Superseded.sstep]. rewrite At, Body. cbn [Calculus.may_step].
      rewrite Changed. cbn [Calculus.load_step andb negb].
      unfold Superseded.failed_at, Calculus.set_life, Calculus.set_fiber, Calculus.with_fibers.
      cbn [Calculus.fibers]. unfold Calculus.fupd. now rewrite Nat.eqb_refl.
  Qed.

  Theorem stale_selection_is_stronger_than_core_obsolescence
    (state : Shadow) n f accumulator captured :
    fibers sigma state n = Some f ->
    life sigma f = Loading sigma PFail accumulator captured ->
    fresh state f = false -> target_is state n captured = true ->
    kstep state (LStep n) = None /\
    kstep state (LDivert n) = Some (set_life sigma state n f (Unloading sigma accumulator captured None)) /\
    sstep state (LStep n) =
      Some (set_life sigma state n f (Unloading sigma accumulator captured (Some EUser))).
  Proof.
    intros At Body Stale Current. split.
    - cbn [Scoped.kstep]. now rewrite At, Stale.
    - split.
      + cbn [Scoped.kstep]. now rewrite At, Stale, Body.
      + cbn [Superseded.sstep]. rewrite At, Body. cbn [Calculus.may_step].
        now rewrite Current.
  Qed.

  Theorem scoped_unloaded_records_same_viewfail_capture (state : Shadow) saved n f captured error :
    fibers sigma state n = Some f ->
    life sigma f = Unloading sigma [] captured error ->
    let after := set_life sigma state n f (Inactive sigma error) in
    let annotated := ViewFail.mkV sigma after (ViewFail.vupd saved n (Some captured)) in
    kstep state (LUnloaded n) = Some after /\
    vstep (ViewFail.mkV sigma state saved) (ViewFail.VCore (LUnloaded n)) = Some annotated /\
    ViewFail.fview sigma annotated n = Some captured.
  Proof.
    intros At Body. cbn zeta.
    assert (CoreUnloaded :
      Calculus.step kdec sigma core state (LUnloaded n) =
      Some (set_life sigma state n f (Inactive sigma error))).
    { cbn [Calculus.step]. now rewrite At, Body. }
    split; [exact CoreUnloaded|].
    split.
    - cbn [ViewFail.vstep ViewFail.vcore]. rewrite CoreUnloaded.
      unfold ViewFail.unloading_view; cbn [ViewFail.vcore]. now rewrite At, Body.
    - change ((if Nat.eqb n n then Some captured else saved n) = Some captured). now rewrite Nat.eqb_refl.
  Qed.

  Theorem viewfail_clear_uses_same_scoped_reset (state : Shadow) saved n f previous error :
    fibers sigma state n = Some f ->
    life sigma f = Inactive sigma (Some error) ->
    saved n = Some previous ->
    target_is state n previous = false ->
    let after := set_life sigma state n f (Inactive sigma None) in
    kstep state (OReset n) = Some after /\
    vstep (ViewFail.mkV sigma state saved) (ViewFail.VClear n) =
      Some (ViewFail.mkV sigma after saved).
  Proof.
    intros At Failed Saved Changed. cbn zeta.
    assert (CoreReset :
      Calculus.step kdec sigma core state (OReset n) =
        Some (set_life sigma state n f (Inactive sigma None))).
    { cbn [Calculus.step]. now rewrite At, Failed. }
    split; [exact CoreReset|].
    unfold ViewFail.vstep, ViewFail.clearable; cbn [ViewFail.vcore ViewFail.fview].
    now rewrite At, Saved, Failed, Changed, CoreReset.
  Qed.

  Corollary unchanged_saved_view_refuses_viewfail_retry (state : Shadow) saved n f previous error :
    fibers sigma state n = Some f ->
    life sigma f = Inactive sigma (Some error) ->
    saved n = Some previous ->
    target_is state n previous = true ->
    vstep (ViewFail.mkV sigma state saved) (ViewFail.VClear n) = None.
  Proof.
    intros At Failed Saved Current.
    unfold ViewFail.vstep, ViewFail.clearable; cbn [ViewFail.vcore ViewFail.fview].
    now rewrite At, Saved, Failed, Current.
  Qed.
End FailureLabels.

Section RefreshedFailure.
  Context {N C : Type}.
  Variable eq_name : forall a b : N, {a = b} + {a <> b}.
  Variable sigma : Service.
  Variable table : C -> @Scoped.XComponent N sigma C.

  Local Abbreviation K := (@Scoped.Key N).
  Local Abbreviation XC := (@Scoped.XC N C).
  Local Abbreviation Shadow := (@State K sigma XC).
  Local Abbreviation CFiber := (@Fiber K sigma XC).
  Local Abbreviation kdec := (Scoped.key_eq_dec eq_name).
  Local Abbreviation core := (Scoped.prog' eq_name sigma table).
  Local Abbreviation kstep := (Scoped.kstep eq_name sigma table).
  Local Abbreviation vstep := (ViewFail.vstep kdec sigma core).

  Definition failure_check_state (k : Shadow) n (f : CFiber) :=
    match parent sigma f with
    | None => Scoped.recomp eq_name sigma table k n f
    | Some _ => k
    end.

  (** [VClear] interprets the saved view with the selection that the next
      root [LBegin] will use. Its authorization is paired with an actual
      upstream [OReset] on the unmodified shadow. A child uses its inherited
      scoped environment. The subsequent [LBegin] has its own guards. *)
  Definition refresh_failure_clear (k : Shadow) saved n (f : CFiber) : option Shadow :=
    match vstep (ViewFail.mkV sigma (failure_check_state k n f) saved) (ViewFail.VClear n) with
    | Some _ => kstep k (OReset n)
    | None => None
    end.

  Lemma refresh_failure_clear_projects k saved n f after :
    refresh_failure_clear k saved n f = Some after ->
    kstep k (OReset n) = Some after.
  Proof.
    unfold refresh_failure_clear. now destruct (vstep _ _).
  Qed.

  Theorem refresh_failure_clear_checks_view k saved n f after :
    refresh_failure_clear k saved n f = Some after ->
    exists current historic error,
      fibers sigma (failure_check_state k n f) n = Some current /\
      life sigma current = Inactive sigma (Some error) /\
      saved n = Some historic /\
      Calculus.target_is kdec sigma core (failure_check_state k n f) n historic = false.
  Proof.
    unfold refresh_failure_clear, ViewFail.vstep.
    cbn [ViewFail.vcore ViewFail.fview]. unfold ViewFail.clearable.
    destruct (fibers sigma (failure_check_state k n f) n) as [current|] eqn:At;
      [|discriminate].
    destruct (saved n) as [historic|] eqn:Saved; [|discriminate].
    destruct (life sigma current) as [[error|]| | |] eqn:Life; try discriminate.
    destruct (Calculus.target_is kdec sigma core (failure_check_state k n f) n historic)
      eqn:Target; [discriminate|].
    cbn [negb]. destruct (step kdec sigma core (failure_check_state k n f) (OReset n));
      [|discriminate].
    intros _. exists current, historic, error. auto.
  Qed.

  Lemma viewfail_unloaded_projects (k : Shadow) saved n after :
    vstep (ViewFail.mkV sigma k saved) (ViewFail.VCore (LUnloaded n)) = Some after ->
    kstep k (LUnloaded n) = Some (ViewFail.vcore sigma after).
  Proof.
    cbn [ViewFail.vstep ViewFail.vcore].
    destruct (step kdec sigma core k (LUnloaded n)) as [cleared|] eqn:Step;
      [|discriminate].
    intros Equal; inversion Equal; subst.
    exact Step.
  Qed.

  Definition reset_life (k : Shadow) n (f : CFiber) :=
    set_life sigma k n f (Inactive sigma None).

  Definition reset_fiber_life (f : CFiber) : CFiber :=
    mkFiber sigma (comp sigma f) (parent sigma f) (disposed sigma f) (Inactive sigma None).

  Definition refreshed_fiber (k : Shadow) (f : CFiber) : CFiber :=
    let actor := comp sigma f in
    mkFiber sigma (Scoped.mkXC (Scoped.base actor) (Scoped.scope actor) (Scoped.env actor)
      (Scoped.choose eq_name sigma table k (Scoped.base actor)) (Scoped.tick actor))
      (parent sigma f) (disposed sigma f) (life sigma f).

  Lemma reset_fibers k n f m :
    fibers sigma (reset_life k n f) m =
    if Nat.eqb m n then Some (reset_fiber_life f) else fibers sigma k m.
  Proof. reflexivity. Qed.

  Lemma recomp_fibers k n f m :
    fibers sigma (Scoped.recomp eq_name sigma table k n f) m =
    if Nat.eqb m n then Some (refreshed_fiber k f) else fibers sigma k m.
  Proof. reflexivity. Qed.

  Lemma failure_reset_keeps_visible k n f error key :
    fibers sigma k n = Some f ->
    life sigma f = Inactive sigma (Some error) ->
    visible sigma (reset_life k n f) key = visible sigma k key.
  Proof.
    intros At Failed. unfold visible.
    change (binds sigma (reset_life k n f)) with (binds sigma k).
    destruct (binds sigma k key) as [b|]; [|reflexivity].
    rewrite reset_fibers.
    destruct (Nat.eqb_spec (owner sigma b) n) as [->|]; [|reflexivity].
    now rewrite At, Failed.
  Qed.

  Lemma failure_reset_keeps_exports k n f error service :
    fibers sigma k n = Some f ->
    life sigma f = Inactive sigma (Some error) ->
    Scoped.candidates eq_name sigma table (reset_life k n f) service =
    Scoped.candidates eq_name sigma table k service.
  Proof.
    intros At Failed. unfold Scoped.candidates.
    change (names sigma (reset_life k n f)) with (names sigma k).
    generalize (names sigma k) as ids. induction ids as [|m tail IH]; [reflexivity|].
    cbn [omap].
    assert (Candidate :
      Scoped.candidate eq_name sigma table (reset_life k n f) service m =
      Scoped.candidate eq_name sigma table k service m).
    { unfold Scoped.candidate. rewrite reset_fibers.
      destruct (Nat.eqb_spec m n) as [->|].
      - rewrite At. cbn [reset_fiber_life comp].
        now rewrite (failure_reset_keeps_visible k n f error) by assumption.
      - destruct (fibers sigma k m) as [other|]; [|reflexivity].
        now rewrite (failure_reset_keeps_visible k n f error) by assumption. }
    now rewrite Candidate, IH.
  Qed.

  Lemma failure_reset_keeps_choice k n f error alias :
    fibers sigma k n = Some f ->
    life sigma f = Inactive sigma (Some error) ->
    Scoped.choose eq_name sigma table (reset_life k n f) alias =
    Scoped.choose eq_name sigma table k alias.
  Proof.
    intros At Failed. unfold Scoped.choose. apply map_ext. intro name.
    unfold Scoped.select. now rewrite (failure_reset_keeps_exports k n f error) by assumption.
  Qed.

  Theorem refreshed_reset_matches_reset_refresh k n f error :
    fibers sigma k n = Some f ->
    life sigma f = Inactive sigma (Some error) ->
    let rebuilt := Scoped.recomp eq_name sigma table k n f in
    let reset := reset_life k n f in
    let authorized := reset_life rebuilt n (refreshed_fiber k f) in
    let resumed := Scoped.recomp eq_name sigma table reset n (reset_fiber_life f) in
    kstep k (OReset n) = Some reset /\
    kstep rebuilt (OReset n) = Some authorized /\
    (forall m, fibers sigma authorized m = fibers sigma resumed m) /\
    (forall key, binds sigma authorized key = binds sigma resumed key).
  Proof.
    intros At Failed; cbn zeta. split.
    - cbn [Scoped.kstep Scoped.klab Calculus.step]. now rewrite At, Failed.
    - split.
      + cbn [Scoped.kstep Scoped.klab Calculus.step]. rewrite recomp_fibers, Nat.eqb_refl.
        now cbn [refreshed_fiber life reset_life]; rewrite Failed.
      + split; [|reflexivity].
        intros m.
        rewrite (reset_fibers (Scoped.recomp eq_name sigma table k n f) n
          (refreshed_fiber k f) m).
        rewrite (recomp_fibers (reset_life k n f) n (reset_fiber_life f) m).
        destruct (Nat.eqb m n) eqn:AtName.
        * unfold refreshed_fiber, reset_fiber_life. cbn [comp parent disposed life].
          now rewrite (failure_reset_keeps_choice k n f error) by assumption.
        * now rewrite recomp_fibers, reset_fibers, AtName.
  Qed.

  Corollary upstream_reset_respects_refreshed_failure_guard k n f error saved prior :
    fibers sigma k n = Some f ->
    life sigma f = Inactive sigma (Some error) ->
    saved n = Some prior ->
    let rebuilt := Scoped.recomp eq_name sigma table k n f in
    Calculus.target_is kdec sigma core rebuilt n prior = false ->
    let reset := reset_life k n f in
    let authorized := reset_life rebuilt n (refreshed_fiber k f) in
    let resumed := Scoped.recomp eq_name sigma table reset n (reset_fiber_life f) in
    kstep k (OReset n) = Some reset /\
    vstep (ViewFail.mkV sigma rebuilt saved) (ViewFail.VClear n) =
      Some (ViewFail.mkV sigma authorized saved) /\
    (forall m, fibers sigma authorized m = fibers sigma resumed m) /\
    (forall key, binds sigma authorized key = binds sigma resumed key).
  Proof.
    intros At Failed Saved; cbn zeta. intros Changed.
    destruct (refreshed_reset_matches_reset_refresh k n f error At Failed)
      as (Raw & _ & SameFibers & SameBindings).
    split; [exact Raw|]. split; [|now split].
    assert (Present : fibers sigma (Scoped.recomp eq_name sigma table k n f) n =
      Some (refreshed_fiber k f)) by now rewrite recomp_fibers, Nat.eqb_refl.
    change (life sigma (refreshed_fiber k f) = Inactive sigma (Some error)) in Failed.
    exact (proj2 (viewfail_clear_uses_same_scoped_reset eq_name sigma table
      _ saved n (refreshed_fiber k f) prior error Present Failed Saved Changed)).
  Qed.
End RefreshedFailure.

End ScopedFailure.
