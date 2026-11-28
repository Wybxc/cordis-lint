(** Agreement of the quiet endpoints constructed by the direct Scoped
    shadow. Its abstract body contains no service operations. *)
From Stdlib Require Import List Bool PeanoNat Lia.
From Cordis Require Import Service Calculus Confluence Episode Recovery SpawnConf StateInv Termination.
From CordisKeys Require Import Scoped ScopedConf ScopedProgress ScopedSafety ScopedSpawn ScopedTerm.
Require Import Extract DirectLifecycle ScopedSelection.
Require DirectScopedBegin DirectScopedPremises DirectScopedEndpoint.
Import ListNotations.

Module DirectAgreement.
Module D := DirectReplay.
Module B := DirectScopedBegin.DirectScopedBegin.

Local Abbreviation Sigma := contrib_service.
Local Abbreviation Key := (Scoped.Key (N := nat)).
Local Abbreviation Instance := (Scoped.XC (N := nat) (C := B.Alias)).
Local Abbreviation Shadow := (@State Key Sigma Instance).
Local Abbreviation Manifest := (D.Map B.Row).

Lemma compiled_lift_has_no_operations (rows : Manifest) actor cursor effects fails key op :
  ~ OpAt Sigma key op (Scoped.lift Nat.eq_dec Sigma (B.table rows) actor cursor (B.compile effects fails)).
Proof.
  revert cursor. induction effects as [|[name|child] tail IH]; intros cursor At.
  - destruct fails; cbn [B.compile Scoped.lift] in At; inversion At.
  - cbn [B.compile Scoped.lift] in At. inversion At; subst. eapply IH; eassumption.
  - cbn [B.compile Scoped.lift] in At. inversion At; subst. eapply IH; eassumption.
Qed.

Lemma scoped_shadow_no_operation_pair rows key first second :
  ~ CoPair Sigma (Scoped.prog' Nat.eq_dec Sigma (B.table rows)) key first second.
Proof.
  intros (actor & other & First & _).
  cbn [Scoped.prog' body B.table xbody] in First.
  eapply compiled_lift_has_no_operations; exact First.
Qed.

Section Preservation.
  Context (rows : Manifest) (bound : nat) (rank : B.Alias -> nat).
  Local Abbreviation table := (B.table rows).
  Local Abbreviation program := (Scoped.prog' Nat.eq_dec Sigma table).
  Local Abbreviation ledger := (PInv (Scoped.key_eq_dec Nat.eq_dec) Sigma program bound).

  Hypothesis bounded : forall alias, Termination.Bounded Sigma bound (xbody Sigma (table alias)).
  Hypothesis provision_complete : forall alias key, In key (xprovs Sigma table alias) ->
    Confluence.AllDoneProv Sigma key (xbody Sigma (table alias)).
  Hypothesis ranked : forall predecessor successor,
    KAbove Sigma table predecessor successor -> rank predecessor < rank successor.

  Lemma core_shadow_step_preserves_pinv (s after : Shadow) label :
    (forall n i, label <> OReact n i) ->
    ledger s ->
    Calculus.step (Scoped.key_eq_dec Nat.eq_dec) Sigma program s label = Some after ->
    ledger after.
  Proof.
    destruct erased_contrib_hyps as [WellBehaved UniformInverse TokenIrrelevant _ _].
    exact (Episode.pinv_step (Scoped.key_eq_dec Nat.eq_dec) Sigma program bound
      (ScopedConf.HK' Nat.eq_dec Sigma table bound bounded)
      (fun x => rank (Scoped.base x)) (ScopedSpawn.Hrank2 Nat.eq_dec Sigma table rank ranked)
      (ScopedConf.Total' Nat.eq_dec Sigma table provision_complete)
      WellBehaved UniformInverse TokenIrrelevant
      (fun key first second t u undo pair =>
        False_rect _ (scoped_shadow_no_operation_pair rows key first second pair))
      (fun key first second t u pair =>
        False_rect _ (scoped_shadow_no_operation_pair rows key first second pair))
      s after label).
  Qed.

  Theorem scoped_shadow_step_preserves_pinv (s after : Shadow) label :
    B.non_reaction label ->
    ledger s ->
    Scoped.kstep Nat.eq_dec Sigma table s label = Some after ->
    ledger after.
  Proof.
    intros NonReaction Initial Taken.
    apply Scoped.kstep_core in Taken as [Core|[RootBegin|[Restart|Reaction]]].
    - eapply core_shadow_step_preserves_pinv; [|exact Initial|exact Core].
      intros n i Equal. destruct label; cbn [Scoped.klab] in Equal; try discriminate.
      eapply NonReaction; reflexivity.
    - destruct RootBegin as (n & fiber & _ & At & Life & _ & Parent & Began).
      assert (Inactive : is_installed Sigma (life Sigma fiber) = false) by now rewrite Life.
      pose proof (ScopedSpawn.rf2_recomp Nat.eq_dec Sigma table s n fiber At Inactive Parent) as Recompiled.
      pose proof (ScopedSpawn.rf2_pinv Nat.eq_dec Sigma table bound _ _ Initial Recompiled) as Preserved.
      rewrite <- ScopedSpawn.recomp_with in Preserved.
      eapply core_shadow_step_preserves_pinv with (label := LBegin n);
        [intros ? ? Impossible; discriminate | exact Preserved | exact Began].
    - destruct Restart as (n & Restarted).
      eapply core_shadow_step_preserves_pinv with (label := ORestart n);
        [intros ? ? Impossible; discriminate | exact Initial | exact Restarted].
    - destruct Reaction as (n & i & fiber & Label & _).
      exfalso; exact (NonReaction n i Label).
  Qed.

  Theorem scoped_shadow_run_preserves_pinv (s after : Shadow) labels :
    Forall B.non_reaction labels ->
    ledger s ->
    Scoped.krun Nat.eq_dec Sigma table s labels = Some after ->
    ledger after.
  Proof.
    intros Safe. revert s; induction Safe as [|label labels NoReaction _ Keep]; intros s Initial; cbn [Scoped.krun].
    - intros Equal; inversion Equal; now subst s.
    - destruct (Scoped.kstep Nat.eq_dec Sigma table s label) as [middle|] eqn:One; [|discriminate].
      intros Run. eapply Keep; [|exact Run].
      eapply scoped_shadow_step_preserves_pinv; eassumption.
  Qed.
  Theorem accepted_direct_prefix_has_pinv commands finish :
    B.run_checked (B.initial rows) commands = Some finish ->
    ledger (B.shadow finish).
  Proof.
    intros Accepted. apply B.checked_prefix_projects_actual_scoped_run in Accepted
      as (_ & labels & Safe & Actual).
    eapply scoped_shadow_run_preserves_pinv; [exact Safe | apply Episode.pinv_init | exact Actual].
  Qed.
End Preservation.

Section EndpointAgreement.
  Context (rows : Manifest) (bound : nat) (rank : B.Alias -> nat) (rank_bound : nat).
  Local Abbreviation table := (B.table rows).
  Local Abbreviation program := (Scoped.prog' Nat.eq_dec Sigma table).
  Local Abbreviation ledger := (PInv (Scoped.key_eq_dec Nat.eq_dec) Sigma program bound).
  Local Abbreviation hygienic := (ScopedSafety.SI Nat.eq_dec Sigma table).
  Local Abbreviation quiet := (ScopedProgress.kquiet Nat.eq_dec Sigma table).
  Local Abbreviation norm := (ScopedSpawn.norm Nat.eq_dec Sigma table).
  Local Abbreviation selector := (Scoped.select Nat.eq_dec Sigma table).
  Local Abbreviation tie := (Scoped.tied Nat.eq_dec Sigma table).

  Hypothesis ranked : forall a b, KAbove Sigma table a b -> rank a < rank b.
  Hypothesis ranks_bounded : forall alias, rank alias <= rank_bound.
  Hypothesis globals_inherited : forall parent child, KSpawns Sigma table parent child ->
    forall key, In key (globals Sigma table child) -> In key (globals Sigma table parent).

  Theorem normalized_quiet_endpoints_agree (left right : Shadow) left_root right_root :
    ledger left -> ledger right ->
    SLInv Sigma left -> SLInv Sigma right ->
    hygienic left -> hygienic right ->
    quiet left -> quiet right -> NoFailed Sigma left -> NoFailed Sigma right ->
    RootInj Sigma left_root (norm left) -> RootInj Sigma right_root (norm right) ->
    ScopedSpawn.RootsMatchX Sigma left_root right_root (norm left) (norm right) ->
    ScopedSpawn.RootsMatchX Sigma right_root left_root (norm right) (norm left) ->
    AgreeL Sigma left_root right_root (norm left) (norm right) /\
    (forall name, selector left name = selector right name /\ tie left name = tie right name).
  Proof.
    intros Left Right SpawnLeft SpawnRight HealthLeft HealthRight QuietLeft QuietRight
      FailLeft FailRight InjLeft InjRight MatchLeft MatchRight.
    destruct erased_contrib_hyps as [WellBehaved _ TokenIrrelevant _ _].
    pose proof (ScopedSpawn.final_norm2 Nat.eq_dec Sigma table bound rank rank_bound ranked ranks_bounded
      globals_inherited left Left SpawnLeft HealthLeft QuietLeft FailLeft) as FinalLeft.
    pose proof (ScopedSpawn.final_norm2 Nat.eq_dec Sigma table bound rank rank_bound ranked ranks_bounded
      globals_inherited right Right SpawnRight HealthRight QuietRight FailRight) as FinalRight.
    pose proof (ScopedSpawn.fresh_norm Nat.eq_dec Sigma table bound rank rank_bound ranked ranks_bounded
      globals_inherited left Left HealthLeft QuietLeft FailLeft) as FreshLeft.
    pose proof (ScopedSpawn.fresh_norm Nat.eq_dec Sigma table bound rank rank_bound ranked ranks_bounded
      globals_inherited right Right HealthRight QuietRight FailRight) as FreshRight.
    pose proof (ScopedSpawn.si_rf Nat.eq_dec Sigma table left _
      (StateInv.sinv_wf _ _ _ _ _ (Episode.p_s _ _ _ _ _ Left)) HealthLeft
      (ScopedSpawn.rf2_norm Nat.eq_dec Sigma table left)) as SafeLeft.
    pose proof (ScopedSpawn.si_rf Nat.eq_dec Sigma table right _
      (StateInv.sinv_wf _ _ _ _ _ (Episode.p_s _ _ _ _ _ Right)) HealthRight
      (ScopedSpawn.rf2_norm Nat.eq_dec Sigma table right)) as SafeRight.
    split.
    - eapply (ScopedSpawn.final_agreeX Nat.eq_dec Sigma table bound rank rank_bound ranked ranks_bounded
        WellBehaved TokenIrrelevant).
      + intros key first second t u Pair _. exfalso. eapply scoped_shadow_no_operation_pair; exact Pair.
      + exact FinalLeft.
      + exact FinalRight.
      + exact SafeLeft.
      + exact SafeRight.
      + exact FreshLeft.
      + exact FreshRight.
      + exact InjLeft.
      + exact InjRight.
      + exact MatchLeft.
      + exact MatchRight.
    - intros name.
      destruct (ScopedSpawn.corresp_allX Nat.eq_dec Sigma table bound rank ranked WellBehaved
        left_root right_root (norm left) (norm right)
        FinalLeft FinalRight SafeLeft SafeRight FreshLeft FreshRight InjLeft InjRight MatchLeft MatchRight
        (S rank_bound)) as [LeftToRight RightToLeft].
      assert (ExportRank : forall alias, In name (xexports Sigma (table alias)) -> rank alias < S rank_bound)
        by (intros alias _; pose proof (ranks_bounded alias); lia).
      destruct (ScopedSpawn.select_corr Nat.eq_dec Sigma table bound rank left_root right_root
        (norm left) (norm right) (S rank_bound) name
        FinalLeft FinalRight SafeLeft SafeRight InjLeft InjRight LeftToRight RightToLeft ExportRank)
        as [Selection Tie].
      unfold ScopedSpawn.norm in Selection, Tie.
      rewrite (ScopedSpawn.select_rf Nat.eq_dec Sigma table left _ name
        (ScopedSpawn.rf_norm Nat.eq_dec Sigma table left)),
        (ScopedSpawn.select_rf Nat.eq_dec Sigma table right _ name
        (ScopedSpawn.rf_norm Nat.eq_dec Sigma table right)) in Selection.
      rewrite (ScopedSpawn.tied_rf Nat.eq_dec Sigma table left _ name
        (ScopedSpawn.rf_norm Nat.eq_dec Sigma table left)),
        (ScopedSpawn.tied_rf Nat.eq_dec Sigma table right _ name
        (ScopedSpawn.rf_norm Nat.eq_dec Sigma table right)) in Tie.
      now split.
  Qed.
  (** The two command histories may interleave differently. Either
      history may be a fresh static assembly of the surviving roots. *)
  Theorem checked_scoped_endpoints_agree left_commands right_commands left right left_root right_root :
    (forall alias, Termination.Bounded Sigma bound (xbody Sigma (table alias))) ->
    (forall alias key, In key (xprovs Sigma table alias) ->
      Confluence.AllDoneProv Sigma key (xbody Sigma (table alias))) ->
    B.run_checked (B.initial rows) left_commands = Some left ->
    B.run_checked (B.initial rows) right_commands = Some right ->
    SLInv Sigma (B.shadow left) -> SLInv Sigma (B.shadow right) ->
    quiet (B.shadow left) -> quiet (B.shadow right) ->
    NoFailed Sigma (B.shadow left) -> NoFailed Sigma (B.shadow right) ->
    RootInj Sigma left_root (norm (B.shadow left)) ->
    RootInj Sigma right_root (norm (B.shadow right)) ->
    ScopedSpawn.RootsMatchX Sigma left_root right_root (norm (B.shadow left)) (norm (B.shadow right)) ->
    ScopedSpawn.RootsMatchX Sigma right_root left_root (norm (B.shadow right)) (norm (B.shadow left)) ->
    AgreeL Sigma left_root right_root (norm (B.shadow left)) (norm (B.shadow right)) /\
    (forall name, selector (B.shadow left) name = selector (B.shadow right) name /\
      tie (B.shadow left) name = tie (B.shadow right) name).
  Proof.
    intros Bound Total RunLeft RunRight.
    pose proof (accepted_direct_prefix_has_pinv rows bound rank Bound Total ranked _ _ RunLeft) as PinvLeft.
    pose proof (accepted_direct_prefix_has_pinv rows bound rank Bound Total ranked _ _ RunRight) as PinvRight.
    apply B.accepted_scoped_prefix_is_well_formed_and_hygienic in RunLeft as [_ SafeLeft].
    apply B.accepted_scoped_prefix_is_well_formed_and_hygienic in RunRight as [_ SafeRight].
    intros. apply normalized_quiet_endpoints_agree; assumption.
  Qed.
End EndpointAgreement.

Module P := DirectScopedPremises.DirectScopedPremises.
Module E := DirectScopedEndpoint.ScopedEndpoint.

Definition normalized_shadow rows s := ScopedSpawn.norm Nat.eq_dec Sigma (B.table rows) (B.shadow s).

Lemma normalized_checked_shadow_is_safe rows commands s :
  B.run_checked (B.initial rows) commands = Some s ->
  Preservation.WF (Scoped.key_eq_dec Nat.eq_dec) Sigma (Scoped.prog' Nat.eq_dec Sigma (B.table rows))
    (normalized_shadow rows s) /\
  ScopedSafety.SI Nat.eq_dec Sigma (B.table rows) (normalized_shadow rows s).
Proof.
  intros Accepted.
  apply B.accepted_scoped_prefix_is_well_formed_and_hygienic in Accepted as [WF SI].
  unfold normalized_shadow. split.
  - exact (ScopedSpawn.rf_wf Nat.eq_dec Sigma (B.table rows) (B.shadow s) _
      WF (ScopedSpawn.rf_norm Nat.eq_dec Sigma (B.table rows) (B.shadow s))).
  - exact (ScopedSpawn.si_rf Nat.eq_dec Sigma (B.table rows) (B.shadow s) _
      WF SI (ScopedSpawn.rf2_norm Nat.eq_dec Sigma (B.table rows) (B.shadow s))).
Qed.

(** Comparing the two finite endpoints does not compare schedule-assigned
    fiber or provision IDs. They are compared up to the upstream renaming
    under root labels determined by the matching stable slots. *)
Definition endpoint_agreement_check rows ranks left right :=
  P.manifest_certified rows ranks && E.endpoint_certified left && E.endpoint_certified right &&
  E.matching_root_signatures (normalized_shadow rows left) (normalized_shadow rows right).

Lemma certified_agreement_required_only rows ranks commands left right :
  B.run_checked (B.initial rows) commands = Some left ->
  endpoint_agreement_check rows ranks left right = true ->
  P.manifest_required_only rows = true.
Proof.
  intros Run Certified.
  pose proof (B.checked_prefix_projects_actual_scoped_run _ _ _ Run) as [Rows _].
  change (B.manifest left = rows) in Rows.
  unfold endpoint_agreement_check in Certified. rewrite !andb_true_iff in Certified.
  destruct Certified as [[[_ Left] _] _].
  now rewrite <- Rows; apply E.certified_endpoint_required_only.
Qed.

Theorem certified_scoped_endpoints_agree rows ranks left_commands right_commands left right :
  B.run_checked (B.initial rows) left_commands = Some left ->
  B.run_checked (B.initial rows) right_commands = Some right ->
  endpoint_agreement_check rows ranks left right = true ->
  AgreeL Sigma
    (E.root_slot_label (normalized_shadow rows left)) (E.root_slot_label (normalized_shadow rows right))
    (normalized_shadow rows left) (normalized_shadow rows right) /\
  (forall name,
    Scoped.select Nat.eq_dec Sigma (B.table rows) (B.shadow left) name =
    Scoped.select Nat.eq_dec Sigma (B.table rows) (B.shadow right) name /\
    Scoped.tied Nat.eq_dec Sigma (B.table rows) (B.shadow left) name =
    Scoped.tied Nat.eq_dec Sigma (B.table rows) (B.shadow right) name).
Proof.
  intros RunLeft RunRight Certified.
  unfold endpoint_agreement_check in Certified. rewrite !andb_true_iff in Certified.
  destruct Certified as [[[Manifest Left] Right] Roots].
  apply P.certified_manifest_premises in Manifest as (Bounded & Total & Ranked & RankBound & Inherited).
  pose proof (E.certified_endpoint_premises _ _ _ RunLeft Left) as (QuietLeft & CleanLeft & SpawnLeft).
  pose proof (E.certified_endpoint_premises _ _ _ RunRight Right) as (QuietRight & CleanRight & SpawnRight).
  pose proof (normalized_checked_shadow_is_safe _ _ _ RunLeft) as [WfLeft SafeLeft].
  pose proof (normalized_checked_shadow_is_safe _ _ _ RunRight) as [WfRight SafeRight].
  pose proof (E.matching_root_signatures_imply_agreement_premises _
    _ _ WfLeft WfRight SafeLeft SafeRight Roots) as (InjLeft & InjRight & MatchLeft & MatchRight).
  exact (checked_scoped_endpoints_agree rows (P.manifest_bound rows) (P.manifest_rank ranks)
    (P.manifest_rank_bound ranks) Ranked RankBound Inherited
    left_commands right_commands left right _ _ Bounded Total RunLeft RunRight
    SpawnLeft SpawnRight QuietLeft QuietRight CleanLeft CleanRight InjLeft InjRight MatchLeft MatchRight).
Qed.

Corollary certified_direct_export_observations_agree rows ranks
    left_commands right_commands left right name :
  B.run_checked (B.initial rows) left_commands = Some left ->
  B.run_checked (B.initial rows) right_commands = Some right ->
  endpoint_agreement_check rows ranks left right = true ->
  In name (E.endpoint_names left) -> In name (E.endpoint_names right) ->
  option_map (B.as_scope left) (D.select_export (B.direct left) name) =
    option_map (B.as_scope right) (D.select_export (B.direct right) name) /\
  ScopedSelection.tie (ScopedSelection.top (D.candidates (B.direct left) name)) =
    ScopedSelection.tie (ScopedSelection.top (D.candidates (B.direct right) name)).
Proof.
  intros RunLeft RunRight Check NameLeft NameRight.
  pose proof (certified_scoped_endpoints_agree _ _ _ _ _ _ RunLeft RunRight Check)
    as [_ Agreement].
  apply B.checked_prefix_projects_actual_scoped_run in RunLeft as [RowsLeft _].
  apply B.checked_prefix_projects_actual_scoped_run in RunRight as [RowsRight _].
  change (B.manifest left = rows) in RowsLeft. change (B.manifest right = rows) in RowsRight.
  unfold endpoint_agreement_check in Check. rewrite !andb_true_iff in Check.
  destruct Check as [[[_ Left] Right] _].
  destruct (E.certified_endpoint_export_agrees _ _ Left NameLeft) as [SelectLeft TieLeft].
  destruct (E.certified_endpoint_export_agrees _ _ Right NameRight) as [SelectRight TieRight].
  rewrite RowsLeft in SelectLeft, TieLeft. rewrite RowsRight in SelectRight, TieRight.
  specialize (Agreement name) as [Select Tie].
  split; [now rewrite <- SelectLeft, <- SelectRight | now rewrite <- TieLeft, <- TieRight].
Qed.

End DirectAgreement.
