(** Local composition of actual Optional, Superseded and ViewFail labels.
    Tables at these checkpoints use the current selected physical keys.
    Only the separately retained full capture is a historical view. *)
From Stdlib Require Import List Bool PeanoNat.
From Cordis Require Import Prelude Service Calculus Ext.Optional Ext.OptTermination.
From CordisErr Require Import ViewFail Superseded OptionalViewFail.
From CordisKeys Require Import Scoped.
Require ScopedOptionalLabels.
Import ListNotations.

Module OptionalFailure.
Module O := ScopedOptionalLabels.ScopedOptional.

Section ActualLabels.
  Context {K C : Type} (key_eq : forall a b : K, {a = b} + {a <> b}).
  Context (sigma : Service) (table : C -> @Optional.XComponent K sigma C).

  Local Abbreviation OC := (@Optional.C' K C).
  Local Abbreviation State' := (@State K sigma OC).
  Local Abbreviation Fiber' := (@Fiber K sigma OC).
  Local Abbreviation program := (Optional.prog' key_eq sigma table).
  Local Abbreviation xstep := (Optional.xstep key_eq sigma table).
  Local Abbreviation sstep := (Superseded.sstep key_eq sigma program).
  Local Abbreviation vstep := (ViewFail.vstep key_eq sigma program).
  Local Abbreviation target_is := (Calculus.target_is key_eq sigma program).
  Local Abbreviation fresh := (Optional.fresh key_eq sigma table).

  Theorem current_optional_pfail_shared (state : State') n f acc captured :
    fibers sigma state n = Some f ->
    life sigma f = Loading sigma PFail acc captured ->
    fresh state f = true -> target_is state n captured = true ->
    let failed := set_life sigma state n f (Unloading sigma acc captured (Some EUser)) in
    xstep state (LStep n) = Some failed /\ sstep state (LStep n) = Some failed.
  Proof.
    intros At Body Present Current. cbn zeta. split.
    - cbn [Optional.xstep]. rewrite At, Present.
      cbn [Calculus.step]. now rewrite At, Body.
    - cbn [Superseded.sstep]. rewrite At, Body.
      cbn [Calculus.may_step]. now rewrite Current.
  Qed.

  Theorem obsolete_optional_pfail_diverts (state : State') n f acc captured :
    fibers sigma state n = Some f ->
    life sigma f = Loading sigma PFail acc captured ->
    (fresh state f = false \/ target_is state n captured = false) ->
    xstep state (LDivert n) =
      Some (set_life sigma state n f (Unloading sigma acc captured None)).
  Proof.
    intros At Body Obsolete. cbn [Optional.xstep]. rewrite At.
    destruct (fresh state f) eqn:Present.
    - destruct Obsolete as [Impossible|Current]; [discriminate|].
      cbn [Calculus.step]. now rewrite At, Body, Current.
    - now rewrite Body.
  Qed.

  Theorem obsolete_optional_pid_diverts_in_superseded (state : State') n f acc captured :
    fibers sigma state n = Some f ->
    life sigma f = Loading sigma PFail acc captured ->
    target_is state n captured = false ->
    sstep state (LStep n) = Some (set_life sigma state n f (Unloading sigma acc captured None)).
  Proof.
    intros At Body Changed. cbn [Superseded.sstep]. rewrite At, Body. cbn [Calculus.may_step].
    rewrite Changed. cbn [Calculus.load_step andb negb].
    unfold Superseded.failed_at, Calculus.set_life, Calculus.set_fiber, Calculus.with_fibers.
    cbn [Calculus.fibers]. unfold Calculus.fupd. now rewrite Nat.eqb_refl.
  Qed.

  Theorem optional_unloaded_saves_full_capture (state : State') saved n f captured error :
    fibers sigma state n = Some f ->
    life sigma f = Unloading sigma [] captured error ->
    let after := set_life sigma state n f (Inactive sigma error) in
    let annotated := ViewFail.mkV sigma after (ViewFail.vupd saved n (Some captured)) in
    xstep state (LUnloaded n) = Some after /\
    vstep (ViewFail.mkV sigma state saved) (ViewFail.VCore (LUnloaded n)) = Some annotated /\
    ViewFail.fview sigma annotated n = Some captured.
  Proof.
    intros At Body. cbn zeta.
    assert (Transition : step key_eq sigma program state (LUnloaded n) =
      Some (set_life sigma state n f (Inactive sigma error))).
    { cbn [Calculus.step]. now rewrite At, Body. }
    split; [exact Transition|]. split.
    - cbn [ViewFail.vstep ViewFail.vcore]. rewrite Transition.
      unfold ViewFail.unloading_view. cbn [ViewFail.vcore]. now rewrite At, Body.
    - change ((if Nat.eqb n n then Some captured else saved n) = Some captured). now rewrite Nat.eqb_refl.
  Qed.

  (** When teardown has no journal to consume, the actual failure and
      unload labels compose directly and retain the complete failed view. *)
  Corollary optional_pfail_then_unload_records_full_view (state : State') saved n f captured :
    fibers sigma state n = Some f ->
    life sigma f = Loading sigma PFail [] captured ->
    fresh state f = true ->
    target_is state n captured = true ->
    exists failed after annotated,
      xstep state (LStep n) = Some failed /\
      xstep failed (LUnloaded n) = Some after /\
      vstep (ViewFail.mkV sigma failed saved) (ViewFail.VCore (LUnloaded n)) = Some annotated /\
      ViewFail.vcore sigma annotated = after /\
      ViewFail.fview sigma annotated n = Some captured.
  Proof.
    intros At Body Present Current.
    destruct (current_optional_pfail_shared _ _ _ _ _ At Body Present Current) as [Failure _].
    cbn zeta in Failure.
    pose (failed := set_life sigma state n f (Unloading sigma [] captured (Some EUser))).
    pose (actor := mkFiber sigma (comp sigma f) (parent sigma f) (disposed sigma f)
      (Unloading sigma [] captured (Some EUser))).
    assert (Actor : fibers sigma failed n = Some actor).
    { unfold failed, set_life. now rewrite O.fiber_at_update, Nat.eqb_refl. }
    destruct (optional_unloaded_saves_full_capture failed saved n actor captured (Some EUser) Actor eq_refl)
      as [Unloaded [Annotated Full]]. cbn zeta in Unloaded, Annotated, Full.
    pose (after := set_life sigma failed n actor (Inactive sigma (Some EUser))).
    exists failed, after, (ViewFail.mkV sigma after (ViewFail.vupd saved n (Some captured))).
    repeat split; try assumption; reflexivity.
  Qed.

  Definition refreshed_actor (state : State') (f : Fiber') : Fiber' :=
    mkFiber sigma (fst (comp sigma f), Optional.present sigma table state (fst (comp sigma f)))
      (parent sigma f) (disposed sigma f) (life sigma f).

  Lemma refreshed_actor_at (state : State') n f :
    fibers sigma (Optional.recomp sigma table state n f) n = Some (refreshed_actor state f).
  Proof.
    unfold Optional.recomp. now rewrite O.fiber_at_update, Nat.eqb_refl.
  Qed.

  Theorem refreshed_optional_target (state : State') n f (required : @View K) optionals :
    fibers sigma state n = Some f ->
    disposed sigma f = false ->
    Optional.xdeps sigma (table (fst (comp sigma f))) = map fst required ->
    Optional.xopt sigma (table (fst (comp sigma f))) = map fst optionals ->
    Forall (fun row => visible sigma state (fst row) = Some (snd row)) required ->
    Forall (fun row => visible sigma state (fst row) = snd row) optionals ->
    target sigma program (Optional.recomp sigma table state n f) n =
      Some (required ++ O.resolved_optionals optionals).
  Proof.
    intros At Wanted Required Optional RequiredPids OptionalPids.
    unfold target. rewrite refreshed_actor_at. cbn [refreshed_actor disposed].
    rewrite Wanted.
    assert (Keys : deps sigma (program (comp sigma (refreshed_actor state f))) =
      map fst (required ++ O.resolved_optionals optionals)).
    { cbn [refreshed_actor comp Optional.prog' deps fst snd].
      assert (Presence : Optional.present sigma table state (fst (comp sigma f)) =
        map fst (O.resolved_optionals optionals)).
      { unfold Optional.present. rewrite Optional.
        now apply O.optional_claims_compute_presence. }
      rewrite Required, Optional, Presence, map_app.
      rewrite O.members_select_themselves; [reflexivity|].
      intros key. apply O.resolved_optional_keys_are_declared. }
    rewrite Keys, (O.optional_recomp_keeps_resolve sigma table state n f _ At).
    apply O.visible_pairs_determine_resolve, Forall_app. split; [exact RequiredPids|].
    now apply O.resolved_optional_pids_are_visible.
  Qed.

  Lemma equal_optional_keys_keep_the_core_target (state : State') n f :
    fibers sigma state n = Some f ->
    fresh state f = true ->
    target sigma program state n =
      target sigma program (Optional.recomp sigma table state n f) n.
  Proof.
    intros At Fresh.
    unfold fresh, Optional.fresh in Fresh.
    destruct (list_eq_dec key_eq (Optional.present sigma table state (fst (comp sigma f))) (snd (comp sigma f)))
      as [Same|]; [|discriminate].
    unfold target. rewrite At, refreshed_actor_at.
    cbn [refreshed_actor disposed comp]. rewrite Same.
    destruct (disposed sigma f); [reflexivity|].
    rewrite (O.optional_recomp_keeps_resolve sigma table state n f _ At).
    now destruct (comp sigma f).
  Qed.

  (** The presence guard compares keys. When only their PIDs change, the
      actual departure and Superseded rules realize the same error-free
      teardown of the exact old capture. *)
  Theorem same_optional_keys_pid_change_diverts_in_both
      (state : State') n f acc (required previous : @View K) optionals :
    fibers sigma state n = Some f ->
    life sigma f = Loading sigma PFail acc (required ++ previous) ->
    disposed sigma f = false ->
    Optional.xdeps sigma (table (fst (comp sigma f))) = map fst required ->
    Optional.xopt sigma (table (fst (comp sigma f))) = map fst optionals ->
    Forall (fun row => visible sigma state (fst row) = Some (snd row)) required ->
    Forall (fun row => visible sigma state (fst row) = snd row) optionals ->
    snd (comp sigma f) = map fst previous ->
    map fst previous = map fst (O.resolved_optionals optionals) ->
    previous <> O.resolved_optionals optionals ->
    let captured := required ++ previous in
    let diverted := set_life sigma state n f (Unloading sigma acc captured None) in
    xstep state (LDivert n) = Some diverted /\
    sstep state (LStep n) = Some diverted /\
    xstep state (LStep n) =
      Some (set_life sigma state n f (Unloading sigma acc captured (Some EUser))).
  Proof.
    intros At Loading Wanted Required Optional RequiredPids OptionalPids Committed Keys Changed.
    cbn zeta.
    assert (Present : fresh state f = true).
    { unfold fresh, Optional.fresh, Optional.present.
      rewrite Optional, (O.optional_claims_compute_presence sigma state _ OptionalPids), Committed, Keys.
      now destruct (list_eq_dec key_eq _ _). }
    assert (Current : target sigma program state n = Some (required ++ O.resolved_optionals optionals)).
    { rewrite (equal_optional_keys_keep_the_core_target _ _ _ At Present).
      now apply refreshed_optional_target. }
    assert (OldTarget : target_is state n (required ++ previous) = false).
    { unfold Calculus.target_is. rewrite Current.
      destruct (view_eq_dec key_eq (required ++ previous) (required ++ O.resolved_optionals optionals))
        as [Same|]; [|reflexivity].
      now apply app_inv_head in Same. }
    split.
    - now apply obsolete_optional_pfail_diverts; [exact At|exact Loading|right].
    - split.
      + now apply obsolete_optional_pid_diverts_in_superseded.
      + cbn [Optional.xstep]. rewrite At, Present. cbn [Calculus.step]. now rewrite At, Loading.
  Qed.

  (** [VClear] compares the complete old view against the refreshed target.
      A new physical key or a new PID suffices, even with identical required PIDs. *)
  Theorem refreshed_viewfail_clear_exact (state : State') saved n f error previous prospective :
    life sigma f = Inactive sigma (Some error) ->
    saved n = Some previous ->
    target sigma program (Optional.recomp sigma table state n f) n = Some prospective ->
    let ready := Optional.recomp sigma table state n f in
    let reset := set_life sigma ready n (refreshed_actor state f) (Inactive sigma None) in
    vstep (ViewFail.mkV sigma ready saved) (ViewFail.VClear n) =
      if view_eq_dec key_eq previous prospective then None
      else Some (ViewFail.mkV sigma reset saved).
  Proof.
    intros Failed Saved Target. cbn zeta.
    unfold ViewFail.vstep, ViewFail.clearable; cbn [ViewFail.vcore ViewFail.fview].
    rewrite refreshed_actor_at, Saved. cbn [refreshed_actor life]. rewrite Failed.
    unfold Calculus.target_is. rewrite Target.
    destruct (view_eq_dec key_eq previous prospective); [reflexivity|].
    cbn [negb Calculus.step]. rewrite refreshed_actor_at. cbn [refreshed_actor life].
    now rewrite Failed.
  Qed.

  Theorem optional_replacement_requires_refresh (state : State') saved n f error previous prospective :
    fibers sigma state n = Some f ->
    life sigma f = Inactive sigma (Some error) ->
    saved n = Some previous ->
    target_is state n previous = true ->
    target sigma program (Optional.recomp sigma table state n f) n = Some prospective ->
    previous <> prospective ->
    vstep (ViewFail.mkV sigma state saved) (ViewFail.VClear n) = None /\
    exists after, vstep (ViewFail.mkV sigma (Optional.recomp sigma table state n f) saved)
      (ViewFail.VClear n) = Some after.
  Proof.
    intros At Failed Saved Historical Prospective Changed. split.
    - unfold ViewFail.vstep, ViewFail.clearable; cbn [ViewFail.vcore ViewFail.fview].
      now rewrite At, Saved, Failed, Historical.
    - rewrite (refreshed_viewfail_clear_exact _ _ _ _ _ _ _ Failed Saved Prospective).
      destruct (view_eq_dec key_eq previous prospective); [contradiction|eauto].
  Qed.
End ActualLabels.

Section ScopedSnapshot.
  Context {N C : Type} (sigma : Service).
  Variable name_eq : forall x y : N, {x = y} + {x <> y}.
  Local Abbreviation K := (@Scoped.Key N).
  Local Abbreviation Source := (@State K sigma (@Scoped.XC N C)).
  Local Abbreviation OC := (@Optional.C' K C).
  Local Abbreviation kdec := (Scoped.key_eq_dec name_eq).

  Lemma same_snapshot_pids (state : Source) required optionals :
    O.snapshot_valid sigma state required optionals = true ->
    Forall (fun row => visible sigma state (fst row) = Some (snd row)) required /\
    Forall (fun row => visible sigma state (fst row) = snd row) optionals.
  Proof.
    unfold O.snapshot_valid. rewrite andb_true_iff. intros [Required Optionals].
    split; apply Forall_forall.
    - intros [key pid] Membership. apply forallb_forall with (x := (key, pid)) in Required;
        [|exact Membership].
      cbn [fst snd]. destruct (visible sigma state key) as [actual|]; [|discriminate].
      now apply Nat.eqb_eq in Required as ->.
    - intros [key claimed] Membership.
      apply forallb_forall with (x := (key, claimed)) in Optionals; [|exact Membership].
      cbn [fst snd]. destruct (visible sigma state key) as [actual|], claimed;
        try discriminate; try reflexivity.
      now apply Nat.eqb_eq in Optionals as ->.
  Qed.

  Local Abbreviation RawFiber := (@Fiber K sigma (@Scoped.XC N C)).
  Local Abbreviation ProjectedLife := (@Life K sigma OC).
  Local Abbreviation PhysicalView := (@View K).
  Local Abbreviation same_view := (Calculus.view_eq_dec kdec).

  Definition terminal_snapshot (state : Source) n (f : RawFiber)
      (required full : PhysicalView) (next : ProjectedLife) :=
    set_fiber sigma (O.project_availability sigma state) n
      (mkFiber sigma (Scoped.base (comp sigma f), map fst (skipn (length required) full))
        (parent sigma f) (disposed sigma f) next).

  Definition observe_optional_pfail (state : Source) n required optionals (full : PhysicalView) : bool :=
    if O.snapshot_valid sigma state required optionals then
      if same_view full (required ++ O.resolved_optionals optionals) then
        match fibers sigma state n with
        | Some f =>
            match life sigma f with
            | Loading _ PFail stack captured =>
                if same_view captured required then
                  let prepared := terminal_snapshot state n f required full (Loading sigma PFail stack full) in
                  let table := O.snapshot_table sigma required optionals in
                  if Calculus.target_is kdec sigma (Optional.prog' kdec sigma table) prepared n full then
                    match Optional.xstep kdec sigma table prepared (LStep n) with
                    | Some after =>
                        match fibers sigma after n with
                        | Some actor =>
                            match life sigma actor with
                            | Unloading _ _ failed (Some EUser) => if same_view full failed then true else false
                            | _ => false
                            end
                        | None => false
                        end
                    | None => false
                    end
                  else false
                else false
            | _ => false
            end
        | None => false
        end
      else false
    else false.

  Definition observe_optional_obsolete_pfail (state : Source) n required optionals (full : PhysicalView) : bool :=
    if O.snapshot_valid sigma state required optionals then
      if same_view (firstn (length required) full) required then
        if same_view full (required ++ O.resolved_optionals optionals) then false
        else
          match fibers sigma state n with
          | Some f =>
              match life sigma f with
              | Loading _ PFail stack captured =>
                  if same_view captured required then
                    let prepared := terminal_snapshot state n f required full (Loading sigma PFail stack full) in
                    match Optional.xstep kdec sigma (O.snapshot_table sigma required optionals) prepared (LDivert n) with
                    | Some after =>
                        match fibers sigma after n with
                        | Some actor =>
                            match life sigma actor with
                            | Unloading _ _ previous None => if same_view full previous then true else false
                            | _ => false
                            end
                        | None => false
                        end
                    | None => false
                    end
                  else false
              | _ => false
              end
          | None => false
          end
      else false
    else false.

  Theorem observed_optional_obsolete_pfail_diverts_actual_label (state : Source) n required optionals full :
    observe_optional_obsolete_pfail state n required optionals full = true ->
    O.snapshot_valid sigma state required optionals = true /\
    firstn (length required) full = required /\
    full <> required ++ O.resolved_optionals optionals /\
    exists f stack after actor unloading,
      fibers sigma state n = Some f /\
      life sigma f = Loading sigma PFail stack required /\
      let prepared := terminal_snapshot state n f required full (Loading sigma PFail stack full) in
      Optional.xstep kdec sigma (O.snapshot_table sigma required optionals) prepared (LDivert n) = Some after /\
      fibers sigma after n = Some actor /\
      life sigma actor = Unloading sigma unloading full None.
  Proof.
    unfold observe_optional_obsolete_pfail.
    destruct (O.snapshot_valid sigma state required optionals) eqn:Valid; [|discriminate].
    destruct (same_view (firstn (length required) full) required) as [Prefix|]; [|discriminate].
    destruct (same_view full (required ++ O.resolved_optionals optionals)) as [|Changed]; [discriminate|].
    destruct (fibers sigma state n) as [f|] eqn:Found; [|discriminate].
    destruct (life sigma f) as [|program stack captured| |] eqn:Life; try discriminate.
    destruct program; try discriminate.
    destruct (same_view captured required) as [->|]; [|discriminate].
    destruct (Optional.xstep kdec sigma (O.snapshot_table sigma required optionals)
      (terminal_snapshot state n f required full (Loading sigma PFail stack full)) (LDivert n))
      as [after|] eqn:Diverted; [|discriminate].
    destruct (fibers sigma after n) as [actor|] eqn:Actor; [|discriminate].
    destruct (life sigma actor) as [| | |unloading previous [err|]] eqn:Unloading; try discriminate.
    destruct (same_view full previous) as [<-|]; [|discriminate].
    intros _. split; [reflexivity|]. split; [exact Prefix|]. split; [exact Changed|].
    exists f, stack, after, actor, unloading. repeat split; assumption || reflexivity.
  Qed.

  Definition observe_optional_failed_unloaded (state : Source) saved n (full : PhysicalView) : option PhysicalView :=
    match fibers sigma state n with
    | Some f =>
        match life sigma f with
        | Unloading _ [] required (Some EUser) =>
            if same_view (firstn (length required) full) required then
              let prepared := terminal_snapshot state n f required full (Unloading sigma [] full (Some EUser)) in
              let optionals := map (fun '(key, pid) => (key, Some pid)) (skipn (length required) full) in
              let table := O.snapshot_table sigma required optionals in
              match Optional.xstep kdec sigma table prepared (LUnloaded n) with
              | Some _ =>
                  match ViewFail.vstep kdec sigma (Optional.prog' kdec sigma table)
                      (ViewFail.mkV sigma prepared saved) (ViewFail.VCore (LUnloaded n)) with
                  | Some annotated =>
                      match ViewFail.fview sigma annotated n with
                      | Some recorded => if same_view recorded full then Some recorded else None
                      | None => None
                      end
                  | None => None
                  end
              | None => None
              end
            else None
        | _ => None
        end
    | None => None
    end.

  Theorem observed_optional_pfail_runs_actual_label (state : Source) n required optionals full :
    observe_optional_pfail state n required optionals full = true ->
    O.snapshot_valid sigma state required optionals = true /\
    full = required ++ O.resolved_optionals optionals /\
    exists f stack after actor unloading,
      fibers sigma state n = Some f /\
      life sigma f = Loading sigma PFail stack required /\
      let prepared := terminal_snapshot state n f required full (Loading sigma PFail stack full) in
      let table := O.snapshot_table sigma required optionals in
      Calculus.target_is kdec sigma (Optional.prog' kdec sigma table) prepared n full = true /\
      Optional.xstep kdec sigma table prepared (LStep n) = Some after /\
      fibers sigma after n = Some actor /\
      life sigma actor = Unloading sigma unloading full (Some EUser).
  Proof.
    unfold observe_optional_pfail.
    destruct (O.snapshot_valid sigma state required optionals) eqn:Valid; [|discriminate].
    destruct (same_view full (required ++ O.resolved_optionals optionals)) as [Complete|]; [|discriminate].
    destruct (fibers sigma state n) as [f|] eqn:Found; [|discriminate].
    destruct (life sigma f) as [|program stack captured| |] eqn:Life; try discriminate.
    destruct program; try discriminate.
    destruct (same_view captured required) as [->|]; [|discriminate].
    destruct (Calculus.target_is kdec sigma (Optional.prog' kdec sigma (O.snapshot_table sigma required optionals))
      (terminal_snapshot state n f required full (Loading sigma PFail stack full)) n full)
      eqn:Current; [|discriminate].
    destruct (Optional.xstep kdec sigma (O.snapshot_table sigma required optionals)
      (terminal_snapshot state n f required full (Loading sigma PFail stack full)) (LStep n))
      as [after|] eqn:Failed; [|discriminate].
    destruct (fibers sigma after n) as [actor|] eqn:Actor; [|discriminate].
    destruct (life sigma actor) as [| | |unloading recorded [err|]] eqn:Unloading; try discriminate.
    destruct err; try discriminate.
    destruct (same_view full recorded) as [<-|]; [|discriminate].
    intros _. split; [reflexivity|]. split; [exact Complete|].
    exists f, stack, after, actor, unloading. repeat split; assumption || reflexivity.
  Qed.

  Theorem observed_optional_unload_saves_full_view (state : Source) saved n full recorded :
    observe_optional_failed_unloaded state saved n full = Some recorded ->
    recorded = full /\
    exists f required unloaded annotated,
      fibers sigma state n = Some f /\
      life sigma f = Unloading sigma [] required (Some EUser) /\
      firstn (length required) full = required /\
      let prepared := terminal_snapshot state n f required full (Unloading sigma [] full (Some EUser)) in
      let optionals := map (fun '(key, pid) => (key, Some pid)) (skipn (length required) full) in
      let table := O.snapshot_table sigma required optionals in
      Optional.xstep kdec sigma table prepared (LUnloaded n) = Some unloaded /\
      ViewFail.vstep kdec sigma (Optional.prog' kdec sigma table) (ViewFail.mkV sigma prepared saved)
        (ViewFail.VCore (LUnloaded n)) = Some annotated /\
      ViewFail.vcore sigma annotated = unloaded /\
      ViewFail.fview sigma annotated n = Some full.
  Proof.
    unfold observe_optional_failed_unloaded.
    destruct (fibers sigma state n) as [f|] eqn:Found; [|discriminate].
    destruct (life sigma f) as [| | |[|undo rest] required [err|]] eqn:Life; try discriminate.
    destruct err; try discriminate.
    destruct (same_view (firstn (length required) full) required) as [Prefix|]; [|discriminate].
    pose (prepared := terminal_snapshot state n f required full (Unloading sigma [] full (Some EUser))).
    pose (optionals := map (fun '(key, pid) => (key, Some pid)) (skipn (length required) full)).
    pose (table := @O.snapshot_table N C sigma required optionals).
    cbn zeta. fold prepared optionals table.
    destruct (Optional.xstep kdec sigma table prepared (LUnloaded n)) as [unloaded|] eqn:Unloaded;
      [|discriminate].
    destruct (ViewFail.vstep kdec sigma (Optional.prog' kdec sigma table)
      (ViewFail.mkV sigma prepared saved) (ViewFail.VCore (LUnloaded n))) as [annotated|] eqn:Annotated;
      [|discriminate].
    destruct (ViewFail.fview sigma annotated n) as [stored|] eqn:Saved; [|discriminate].
    destruct (same_view stored full) as [->|]; [|discriminate].
    intros [= <-]. split; [reflexivity|].
    exists f, required, unloaded, annotated. repeat split; try assumption; try reflexivity.
    pose proof (ViewFail.vstep_core kdec sigma (Optional.prog' kdec sigma table) _ _ _ Annotated)
      as Shared.
    change (Optional.xstep kdec sigma table prepared (LUnloaded n) = Some (ViewFail.vcore sigma annotated))
      in Shared. congruence.
  Qed.

  Definition clear_on_full_snapshot (state : Source) saved n required optionals
    : option (@ViewFail.VState K sigma OC) :=
    if O.snapshot_valid sigma state required optionals then
      let projected := O.project_availability sigma state in
      let table := O.snapshot_table sigma required optionals in
      OptionalViewFail.clear_failure kdec sigma table (ViewFail.mkV sigma projected saved) n
    else None.

  Theorem checked_full_view_retry_uses_native_optional_reset
      (state : Source) saved n required optionals after :
    clear_on_full_snapshot state saved n required optionals = Some after ->
    let projected := O.project_availability sigma state in
    let table := O.snapshot_table sigma required optionals in
    Optional.xstep kdec sigma table projected (OReset n) = Some (ViewFail.vcore sigma after) /\
    ViewFail.fview sigma after = saved.
  Proof.
    unfold clear_on_full_snapshot.
    destruct (O.snapshot_valid sigma state required optionals); [|discriminate].
    intro Accepted. now apply OptionalViewFail.clear_failure_uses_optional_reset in Accepted as (Reset & History & _).
  Qed.

  Theorem checked_full_view_retry_then_begin_changes_capture
      (state : Source) saved n required optionals reset begun :
    clear_on_full_snapshot state saved n required optionals = Some reset ->
    Optional.xstep kdec sigma (O.snapshot_table sigma required optionals)
      (ViewFail.vcore sigma reset) (LBegin n) = Some begun ->
    exists previous captured f,
      saved n = Some previous /\ captured <> previous /\
      fibers sigma begun n = Some f /\ view_of sigma (life sigma f) = captured.
  Proof.
    unfold clear_on_full_snapshot.
    destruct (O.snapshot_valid sigma state required optionals); [|discriminate].
    intros Clear Begin.
    destruct (OptionalViewFail.clear_then_begin_changes_full_capture _ _ _ _ _ _ _ Clear Begin)
      as (previous & captured & fiber & Saved & _ & Changed & At & Captured).
    now exists previous, captured, fiber.
  Qed.

  Theorem checked_full_view_retry_iff (state : Source) saved n f error previous required optionals :
    fibers sigma state n = Some f ->
    life sigma f = Inactive sigma (Some error) ->
    disposed sigma f = false ->
    saved n = Some previous ->
    O.snapshot_valid sigma state required optionals = true ->
    (exists after, clear_on_full_snapshot state saved n required optionals = Some after) <->
    previous <> required ++ O.resolved_optionals optionals.
  Proof.
    intros At Failed Wanted Saved Claims.
    pose (candidate := O.project_availability sigma state).
    pose (actor := O.project_actor sigma f).
    pose (table := @O.snapshot_table N C sigma required optionals).
    assert (Actor : fibers sigma candidate n = Some actor).
    { unfold candidate. cbn [O.project_availability fibers]. now rewrite At. }
    destruct (same_snapshot_pids _ _ _ Claims) as [Required Optional].
    assert (Target : target sigma (Optional.prog' kdec sigma table)
      (Optional.recomp sigma table candidate n actor) n = Some (required ++ O.resolved_optionals optionals)).
    { apply refreshed_optional_target; try reflexivity; try assumption.
      - eapply Forall_impl; [|exact Required]. intros pair Seen; unfold candidate.
        now rewrite O.project_availability_keeps_visible.
      - eapply Forall_impl; [|exact Optional]. intros pair Seen; unfold candidate.
        now rewrite O.project_availability_keeps_visible. }
    assert (ActorFailed : life sigma actor = Inactive sigma (Some error)).
    { unfold actor. cbn [O.project_actor life]. now rewrite Failed. }
    assert (Prospective : OptTermination.bt kdec sigma table candidate n =
      Some (required ++ O.resolved_optionals optionals)).
    { now rewrite <- (OptTermination.bt_recomp kdec sigma table _ _ _ Actor). }
    unfold clear_on_full_snapshot; rewrite Claims; fold candidate table.
    rewrite (OptionalViewFail.clear_failure_exact kdec sigma table
      (ViewFail.mkV sigma candidate saved) n actor error previous Actor ActorFailed Saved).
    cbn [ViewFail.vcore]. rewrite Prospective. unfold OptionalViewFail.view_matches.
    destruct (view_eq_dec kdec previous (required ++ O.resolved_optionals optionals))
      as [Same|Different].
    - split.
      + intros [after Impossible]. discriminate.
      + contradiction.
    - split.
      + intros _. exact Different.
      + intros _. eexists. reflexivity.
  Qed.

  Variable table : C -> @Scoped.XComponent N sigma C.

  Definition scoped_full_failure_clear (state : Source) saved n required optionals : option Source :=
    match clear_on_full_snapshot state saved n required optionals with
    | Some _ => Scoped.kstep name_eq sigma table state (OReset n)
    | None => None
    end.

  Theorem scoped_full_failure_clear_projects (state : Source) saved n required optionals after :
    scoped_full_failure_clear state saved n required optionals = Some after ->
    Scoped.kstep name_eq sigma table state (OReset n) = Some after /\
    exists projected, clear_on_full_snapshot state saved n required optionals = Some projected.
  Proof.
    unfold scoped_full_failure_clear.
    destruct (clear_on_full_snapshot state saved n required optionals) as [projected|]; [|discriminate].
    intros Step. split; [exact Step|now exists projected].
  Qed.

  Theorem checked_scoped_full_view_retry_iff (state : Source) saved n f error previous required optionals :
    fibers sigma state n = Some f ->
    life sigma f = Inactive sigma (Some error) ->
    disposed sigma f = false ->
    saved n = Some previous ->
    O.snapshot_valid sigma state required optionals = true ->
    (exists after, scoped_full_failure_clear state saved n required optionals = Some after) <->
    previous <> required ++ O.resolved_optionals optionals.
  Proof.
    intros At Failed Wanted Saved Valid.
    pose proof (checked_full_view_retry_iff _ _ _ _ _ _ _ _ At Failed Wanted Saved Valid) as Equal.
    split.
    - intros (after & Step). apply scoped_full_failure_clear_projects in Step as [_ Accepted].
      now apply Equal.
    - intros Changed. apply Equal in Changed as (after & Accepted).
      unfold scoped_full_failure_clear. rewrite Accepted.
      cbn [Scoped.kstep Scoped.klab Calculus.step]. rewrite At, Failed. eauto.
  Qed.
End ScopedSnapshot.

End OptionalFailure.

Print Assumptions OptionalFailure.checked_full_view_retry_uses_native_optional_reset.
Print Assumptions OptionalFailure.checked_full_view_retry_then_begin_changes_capture.
