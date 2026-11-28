(** Actual Optional transitions over the physical availability of a Scoped
    snapshot. The Scoped scheduler supplies the selected keys. The projected
    continuation is local to the label check. Scoped replay retains the real
    provision/spawn body and its independent reachability proof. *)
From Stdlib Require Import List Bool PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Progress Ext.Optional.
From CordisKeys Require Import Scoped ScopedSafety.
Import ListNotations.

Module ScopedOptional.

Section OptionalPhysicalView.
  Context {K C : Type}.
  Variable key_eq : forall x y : K, {x = y} + {x <> y}.
  Variable sigma : Service.
  Variable table : C -> @Optional.XComponent K sigma C.

  Local Abbreviation XC := (@Optional.C' K C).
  Local Abbreviation Shadow := (@State K sigma XC).
  Local Abbreviation FiberType := (@Fiber K sigma XC).
  Local Abbreviation PhysicalView := (@View K).
  Local Abbreviation optional_step := (Optional.xstep key_eq sigma table).
  Local Abbreviation program := (Optional.prog' key_eq sigma table).

  Fixpoint resolved_optionals (claims : list (K * option nat)) : PhysicalView :=
    match claims with
    | [] => []
    | (key, Some pid) :: rest => (key, pid) :: resolved_optionals rest
    | (_, None) :: rest => resolved_optionals rest
    end.

  Lemma members_select_themselves keys subset :
    (forall key, In key subset -> In key keys) ->
    filter (fun key => Calculus.kmem key_eq key keys) subset = subset.
  Proof.
    intros Included. induction subset as [|head rest IH]; [reflexivity|].
    cbn [filter].
    assert (Found : Calculus.kmem key_eq head keys = true).
    { unfold Calculus.kmem. apply existsb_exists.
      exists head; split; [apply Included; now left|].
      unfold Calculus.keqb. now destruct (key_eq head head). }
    rewrite Found, IH; [reflexivity|].
    intros key Present. apply Included; now right.
  Qed.

  Lemma optional_claims_compute_presence (state : Shadow) claims :
    Forall (fun row => visible sigma state (fst row) = snd row) claims ->
    filter (Optional.is_visible sigma state) (map fst claims) = map fst (resolved_optionals claims).
  Proof.
    induction 1 as [|[key value] rest Seen _ IH]; [reflexivity|].
    cbn [fst snd] in Seen. cbn [map filter fst]. unfold Optional.is_visible at 1.
    rewrite Seen. destruct value; cbn [resolved_optionals map]; now rewrite IH.
  Qed.

  Lemma resolved_optional_keys_are_declared claims key :
    In key (map fst (resolved_optionals claims)) -> In key (map fst claims).
  Proof.
    induction claims as [|[other [pid|]] rest IH]; cbn [resolved_optionals map In fst].
    - contradiction.
    - intros [<-|Member]; [now left|right; now apply IH].
    - intros Member; right; now apply IH.
  Qed.

  Lemma resolved_optional_pids_are_visible (state : Shadow) claims :
    Forall (fun row => visible sigma state (fst row) = snd row) claims ->
    Forall (fun row => visible sigma state (fst row) = Some (snd row)) (resolved_optionals claims).
  Proof.
    induction 1 as [|[key value] rest Seen _ IH]; [constructor|].
    destruct value; cbn [resolved_optionals]; [constructor; assumption|exact IH].
  Qed.

  Lemma visible_pairs_determine_resolve (state : Shadow) (claimed : PhysicalView) :
    Forall (fun row => visible sigma state (fst row) = Some (snd row)) claimed ->
    resolve sigma state (map fst claimed) = Some claimed.
  Proof.
    induction 1 as [|[key pid] rest Seen _ IH]; [reflexivity|].
    cbn [fst snd] in Seen. cbn [map fst resolve]. now rewrite Seen, IH.
  Qed.

  Lemma fiber_at_update (state : Shadow) n f query :
    fibers sigma (set_fiber sigma state n f) query =
      if Nat.eqb query n then Some f else fibers sigma state query.
  Proof. reflexivity. Qed.

  Lemma optional_recomp_keeps_visibility (state : Shadow) n f :
    fibers sigma state n = Some f ->
    forall key,
      visible sigma (Optional.recomp sigma table state n f) key = visible sigma state key.
  Proof.
    intros Found key. unfold visible.
    change (binds sigma (Optional.recomp sigma table state n f) key) with (binds sigma state key).
    destruct (binds sigma state key) as [binding|]; [|reflexivity].
    unfold Optional.recomp. rewrite fiber_at_update.
    destruct (Nat.eqb (owner sigma binding) n) eqn:Owner; [|reflexivity].
    apply Nat.eqb_eq in Owner. rewrite Owner, Found. reflexivity.
  Qed.

  Lemma optional_recomp_keeps_resolve (state : Shadow) n f keys :
    fibers sigma state n = Some f ->
    resolve sigma (Optional.recomp sigma table state n f) keys = resolve sigma state keys.
  Proof.
    intros Found. induction keys as [|key rest IH]; cbn [resolve]; [reflexivity|].
    now rewrite (optional_recomp_keeps_visibility _ _ _ Found), IH.
  Qed.

  (** [required] and [optionals] are the independently enumerated scoped
      keys and PID claims, in declaration order. The theorem checks the
      resulting actual upstream view; no resolve/target oracle is assumed. *)
  Theorem actual_optional_begin_commits_exact_pids (state : Shadow) n f required optionals :
    fibers sigma state n = Some f ->
    life sigma f = Inactive sigma None ->
    disposed sigma f = false ->
    Optional.xdeps sigma (table (fst (comp sigma f))) = map fst required ->
    Optional.xopt sigma (table (fst (comp sigma f))) = map fst optionals ->
    Forall (fun row => visible sigma state (fst row) = Some (snd row)) required ->
    Forall (fun row => visible sigma state (fst row) = snd row) optionals ->
    exists after installed,
      optional_step state (LBegin n) = Some after /\
      fibers sigma after n = Some installed /\
      snd (comp sigma installed) = map fst (resolved_optionals optionals) /\
      view_of sigma (life sigma installed) = required ++ resolved_optionals optionals.
  Proof.
    intros At Idle Wanted Required Optional Requirements Claims.
    set (presence := map fst (resolved_optionals optionals)).
    assert (Present : Optional.present sigma table state (fst (comp sigma f)) = presence).
    { unfold Optional.present. rewrite Optional. now apply optional_claims_compute_presence. }
    set (ready := Optional.recomp sigma table state n f).
    set (actor := mkFiber sigma (fst (comp sigma f), presence) (parent sigma f)
      false (Inactive sigma None) : FiberType).
    assert (Actor : fibers sigma ready n = Some actor).
    { unfold ready, actor, Optional.recomp. rewrite fiber_at_update, Nat.eqb_refl.
      now rewrite Present, Wanted, Idle. }
    assert (Keys : deps sigma (program (comp sigma actor)) = map fst (required ++ resolved_optionals optionals)).
    { unfold actor, Optional.prog'. cbn [deps comp fst snd].
      rewrite Required, Optional, map_app.
      unfold presence. rewrite members_select_themselves; [reflexivity|].
      intros key. apply resolved_optional_keys_are_declared. }
    assert (Resolved : resolve sigma ready (deps sigma (program (comp sigma actor))) =
      Some (required ++ resolved_optionals optionals)).
    { rewrite Keys. unfold ready. rewrite (optional_recomp_keeps_resolve _ _ _ _ At).
      apply visible_pairs_determine_resolve, Forall_app. split; [exact Requirements|].
      now apply resolved_optional_pids_are_visible. }
    assert (Target : target sigma program ready n = Some (required ++ resolved_optionals optionals)).
    { unfold target. rewrite Actor. cbn [actor disposed]. exact Resolved. }
    cbn [Optional.xstep]. rewrite At, Idle. fold ready.
    cbn [Calculus.step]. rewrite Actor, Target. cbn [actor life].
    eexists. exists (mkFiber sigma (comp sigma actor) (parent sigma actor) (disposed sigma actor)
      (Loading sigma (body sigma (program (comp sigma actor))) [] (required ++ resolved_optionals optionals))).
    split; [reflexivity|]. split.
    - unfold set_life. now rewrite fiber_at_update, Nat.eqb_refl.
    - split; reflexivity.
  Qed.

  Lemma optional_presence_changed_is_stale (state : Shadow) (f : FiberType) :
    Optional.present sigma table state (fst (comp sigma f)) <> snd (comp sigma f) ->
    Optional.fresh key_eq sigma table state f = false.
  Proof.
    intros Changed. unfold Optional.fresh.
    match goal with
    | |- (if ?decision then _ else _) = _ => destruct decision; [contradiction | reflexivity]
    end.
  Qed.

  Theorem actual_optional_presence_change_diverts (state : Shadow) n f p acc captured :
    fibers sigma state n = Some f ->
    life sigma f = Loading sigma p acc captured ->
    Optional.present sigma table state (fst (comp sigma f)) <> snd (comp sigma f) ->
    optional_step state (LStep n) = None /\
    optional_step state (LDivert n) = Some (set_life sigma state n f (Unloading sigma acc captured None)).
  Proof.
    intros At Loading Changed. apply optional_presence_changed_is_stale in Changed.
    cbn [Optional.xstep]; rewrite At, Changed. now rewrite Loading.
  Qed.

  Theorem actual_optional_presence_change_leaves (state : Shadow) n f acc captured :
    fibers sigma state n = Some f ->
    life sigma f = Active sigma acc captured ->
    Optional.present sigma table state (fst (comp sigma f)) <> snd (comp sigma f) ->
    optional_step state (LLeave n) = Some (set_life sigma state n f (Unloading sigma acc captured None)).
  Proof.
    intros At Active Changed. apply optional_presence_changed_is_stale in Changed.
    cbn [Optional.xstep]; now rewrite At, Changed, Active.
  Qed.
End OptionalPhysicalView.

Section OptionalProjection.
  Context {N C : Type} (sigma : Service).
  Local Abbreviation K := (@Scoped.Key N).
  Local Abbreviation SC := (@Scoped.XC N C).
  Local Abbreviation OC := (@Optional.C' K C).
  Local Abbreviation Source := (@State K sigma SC).
  Local Abbreviation Projected := (@State K sigma OC).

  Definition project_life (actual : @Life K sigma SC) : @Life K sigma OC :=
    match actual with
    | Inactive _ why => Inactive sigma why
    | Loading _ _ stack captured => Loading sigma PDone stack captured
    | Active _ stack captured => Active sigma stack captured
    | Unloading _ stack captured why => Unloading sigma stack captured why
    end.

  Definition project_actor (f : @Fiber K sigma SC) : @Fiber K sigma OC :=
    mkFiber sigma (Scoped.base (comp sigma f), []) (parent sigma f)
      (disposed sigma f) (project_life (life sigma f)).

  Definition project_availability (state : Source) : Projected :=
    mkState sigma (next sigma state) (fun n => option_map project_actor (fibers sigma state n))
      (binds sigma state) (oplog sigma state) (inilog sigma state).

  Lemma project_availability_keeps_visible (state : Source) key :
    visible sigma (project_availability state) key = visible sigma state key.
  Proof.
    unfold visible. cbn [project_availability binds fibers].
    destruct (binds sigma state key) as [binding|]; [|reflexivity].
    destruct (fibers sigma state (owner sigma binding)) as [f|]; [|reflexivity].
    cbn [option_map project_actor life]. now destruct (life sigma f).
  Qed.

  Theorem optional_begin_from_scoped_visibility
      (name_eq : forall a b : N, {a = b} + {a <> b})
      (table : C -> @Optional.XComponent K sigma C) state n f required optionals :
    fibers sigma state n = Some f ->
    life sigma f = Inactive sigma None ->
    disposed sigma f = false ->
    Optional.xdeps sigma (table (Scoped.base (comp sigma f))) = map fst required ->
    Optional.xopt sigma (table (Scoped.base (comp sigma f))) = map fst optionals ->
    Forall (fun row => visible sigma state (fst row) = Some (snd row)) required ->
    Forall (fun row => visible sigma state (fst row) = snd row) optionals ->
    exists after installed,
      Optional.xstep (Scoped.key_eq_dec name_eq) sigma table
        (project_availability state) (LBegin n) = Some after /\
      fibers sigma after n = Some installed /\
      snd (comp sigma installed) = map fst (resolved_optionals optionals) /\
      view_of sigma (life sigma installed) = required ++ resolved_optionals optionals.
  Proof.
    intros Actor Idle Wanted Required Optional RequiredPids OptionalPids.
    eapply actual_optional_begin_commits_exact_pids with (f := project_actor f).
    - cbn [project_availability fibers]. now rewrite Actor.
    - cbn [project_actor life]. now rewrite Idle.
    - exact Wanted.
    - exact Required.
    - exact Optional.
    - eapply Forall_impl; [|exact RequiredPids]. intros row At.
      now rewrite project_availability_keeps_visible.
    - eapply Forall_impl; [|exact OptionalPids]. intros row At.
      now rewrite project_availability_keeps_visible.
  Qed.
End OptionalProjection.

Section MissingKey.
  Context {N C : Type}.
  Variable eq_name : forall a b : N, {a = b} + {a <> b}.
  Variable sigma : Service.
  Variable table : C -> @Scoped.XComponent N sigma C.

  Local Abbreviation K := (@Scoped.Key N).
  Local Abbreviation XC := (@Scoped.XC N C).
  Local Abbreviation Shadow := (@State K sigma XC).
  Local Abbreviation kdec := (Scoped.key_eq_dec eq_name).
  Local Abbreviation core := (Scoped.prog' eq_name sigma table).

  Theorem empty_scope_keys_are_unbound (shadow : Shadow) name :
    Preservation.WF kdec sigma core shadow ->
    ScopedSafety.SI eq_name sigma table shadow ->
    binds sigma shadow ([], name) = None.
  Proof.
    intros WF Hygienic.
    destruct (binds sigma shadow ([], name)) as [binding|] eqn:Bound; [|reflexivity].
    destruct (wf_bind kdec sigma core shadow WF ([], name) binding Bound) as
      (owner_fiber & Present & _ & Declared & _).
    apply kmem_In in Declared.
    cbn [Scoped.prog' provs] in Declared.
    apply in_map_iff in Declared as (declared & Equal & _).
    exfalso. apply (ScopedSafety.si_ne eq_name sigma table shadow Hygienic
      (owner sigma binding) owner_fiber Present).
    now inversion Equal.
  Qed.

  Corollary empty_scope_keys_are_invisible (shadow : Shadow) name :
    Scoped.KReachable eq_name sigma table shadow ->
    visible sigma shadow ([], name) = None.
  Proof.
    intros Reach. unfold visible.
    rewrite (empty_scope_keys_are_unbound shadow name).
    - reflexivity.
    - now apply Scoped.kwf_reachable.
    - now apply ScopedSafety.si_reachable.
  Qed.
End MissingKey.

Section CheckedOptionalLabels.
  Context {N C : Type} (sigma : Service).
  Variable name_eq : forall a b : N, {a = b} + {a <> b}.

  Local Abbreviation K := (@Scoped.Key N).
  Local Abbreviation Source := (@State K sigma (@Scoped.XC N C)).
  Local Abbreviation Projected := (@State K sigma (@Optional.C' K C)).
  Local Abbreviation PhysicalView := (@View K).
  Local Abbreviation kdec := (Scoped.key_eq_dec name_eq).
  Local Abbreviation same_view := (Calculus.view_eq_dec kdec).

  Definition snapshot_table (required : PhysicalView) (optionals : list (K * option nat))
    (_ : C) : @Optional.XComponent K sigma C :=
    Optional.mkX sigma (map fst required) (map fst optionals) [] (fun _ => PDone) [].

  Definition snapshot_valid (state : Source) (required : PhysicalView) (optionals : list (K * option nat)) :=
    forallb (fun '(key, pid) => match visible sigma state key with
      | Some actual => Nat.eqb actual pid | None => false end) required &&
    forallb (fun '(key, pid) => match visible sigma state key, pid with
      | Some actual, Some expected => Nat.eqb actual expected
      | None, None => true
      | _, _ => false
      end) optionals.

  Definition observe_optional_begin (state : Source) n required optionals : option PhysicalView :=
    if snapshot_valid state required optionals then
      match Optional.xstep kdec sigma (snapshot_table required optionals)
        (project_availability sigma state) (LBegin n) with
      | Some after =>
          match fibers sigma after n with
          | Some f =>
              match life sigma f with
              | Loading _ _ _ captured =>
                  if same_view captured (required ++ resolved_optionals optionals)
                  then Some captured else None
              | _ => None
              end
          | None => None
          end
      | None => None
      end
    else None.

  Theorem checked_optional_begin_commits_exact_view state n required optionals captured :
    observe_optional_begin state n required optionals = Some captured ->
    captured = required ++ resolved_optionals optionals /\
    exists after f program stack,
      Optional.xstep kdec sigma (snapshot_table required optionals)
        (project_availability sigma state) (LBegin n) = Some after /\
      fibers sigma after n = Some f /\
      life sigma f = Loading sigma program stack captured.
  Proof.
    unfold observe_optional_begin.
    destruct (snapshot_valid state required optionals); [|discriminate].
    destruct (Optional.xstep kdec sigma (snapshot_table required optionals)
      (project_availability sigma state) (LBegin n)) as [after|] eqn:Begin; [|discriminate].
    destruct (fibers sigma after n) as [f|] eqn:At; [|discriminate].
    destruct (life sigma f) as [|program stack physical| |] eqn:Life; try discriminate.
    destruct (same_view physical (required ++ resolved_optionals optionals)) as [Exact|]; [|discriminate].
    intros Equality; inversion Equality; subst captured.
    split; [exact Exact|]. exists after, f, program, stack; auto.
  Qed.

  Definition close_actor (state : Source) n (old_full : PhysicalView) (old_optional_keys : list K)
    : option (Projected * @Calculus.Label C) :=
    match fibers sigma state n with
    | Some f =>
        let actor := mkFiber sigma (Scoped.base (comp sigma f), old_optional_keys)
          (parent sigma f) (disposed sigma f) in
        let projected := project_availability sigma state in
        match life sigma f with
        | Loading _ _ stack _ =>
            Some (set_fiber sigma projected n (actor (Loading sigma PDone stack old_full)), LDivert n)
        | Active _ stack _ =>
            Some (set_fiber sigma projected n (actor (Active sigma stack old_full)), LLeave n)
        | _ => None
        end
    | None => None
    end.

  (** Only the optional suffix may change here. A changed required view is
      handled by ordinary Scoped close. The old full view is retained by the
      actual Optional transition, including when a different selected scope
      has won while the old physical key is still visible. *)
  Definition optional_allows_close (state : Source) n required optionals
      (old_full : PhysicalView) (old_optional_keys : list K) : bool :=
    if snapshot_valid state required optionals then
      if same_view (firstn (length required) old_full) required then
        if list_eq_dec kdec (map fst (skipn (length required) old_full)) old_optional_keys then
          if same_view old_full (required ++ resolved_optionals optionals) then false
          else
            match close_actor state n old_full old_optional_keys with
            | Some (prepared, label) =>
                match Optional.xstep kdec sigma (snapshot_table required optionals) prepared label with
                | Some after =>
                    match fibers sigma after n with
                    | Some f =>
                        match life sigma f with
                        | Unloading _ _ captured None =>
                            if same_view captured old_full then true else false
                        | _ => false
                        end
                    | None => false
                    end
                | None => false
                end
            | None => false
            end
        else false
      else false
    else false.

  Theorem checked_optional_close_uses_actual_label state n required optionals old_full old_optional_keys :
    optional_allows_close state n required optionals old_full old_optional_keys = true ->
    old_full <> required ++ resolved_optionals optionals /\
    exists prepared label after f stack,
      close_actor state n old_full old_optional_keys = Some (prepared, label) /\
      Optional.xstep kdec sigma (snapshot_table required optionals) prepared label = Some after /\
      fibers sigma after n = Some f /\
      life sigma f = Unloading sigma stack old_full None.
  Proof.
    unfold optional_allows_close.
    destruct (snapshot_valid state required optionals); [|discriminate].
    destruct (same_view (firstn (length required) old_full) required); [|discriminate].
    destruct (list_eq_dec kdec (map fst (skipn (length required) old_full)) old_optional_keys);
      [|discriminate].
    destruct (same_view old_full (required ++ resolved_optionals optionals)) as [|Changed]; [discriminate|].
    destruct (close_actor state n old_full old_optional_keys) as [[prepared label]|] eqn:Prepare;
      [|discriminate].
    destruct (Optional.xstep kdec sigma (snapshot_table required optionals) prepared label)
      as [after|] eqn:Closed; [|discriminate].
    destruct (fibers sigma after n) as [f|] eqn:At; [|discriminate].
    destruct (life sigma f) as [| | |stack captured [error|]] eqn:Life; try discriminate.
    destruct (same_view captured old_full) as [->|]; [|discriminate].
    intros _. split; [exact Changed|]. exists prepared, label, after, f, stack. auto.
  Qed.
End CheckedOptionalLabels.

End ScopedOptional.
