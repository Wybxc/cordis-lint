(** Construct a checked pending attachment from actual native Intersect
    readiness, with no accepted-step or resulting-state premise. *)
From Stdlib Require Import List Bool PeanoNat Lia.
From Cordis Require Import Service Calculus Preservation Dynamic Ext.Intersect.
Require PendingIntersectAttachment PendingNativePrefix.
Import ListNotations.

Module ConstructiveAttach.
Module P := PendingIntersectAttachment.PendingIntersect.
Module N := PendingNativePrefix.PendingPrefix.

Section Admission.
  Context {K C E : Type} (eq_key : forall a b : K, {a = b} + {a <> b}).
  Context (sigma : Service) (table : C -> @IComponent K sigma C E).
  Local Abbreviation S := (@P.State K C sigma).
  Local Abbreviation Step := (P.step eq_key sigma table).
  Local Abbreviation Run := (P.run eq_key sigma table).
  Local Abbreviation Valid := (P.valid eq_key sigma).
  Local Abbreviation WF0 := (WF eq_key sigma (progE sigma table None)).
  Local Abbreviation native s := (P.native sigma s).
  Local Abbreviation clock s := (Calculus.next sigma (native s)).

  Definition started_below_clock (s : S) :=
    forall kid, In kid (P.begun sigma s) -> kid < clock s.

  Lemma native_clock_grows (g g' : @Calculus.State K sigma C) label :
    istep eq_key sigma table g label = Some g' ->
    Calculus.next sigma g <= Calculus.next sigma g'.
  Proof.
    destruct label; cbn [istep]; intro Move; eapply step_next; exact Move.
  Qed.

  Lemma step_preserves_started_clock (s : S) command after :
    WF0 (native after) -> started_below_clock s ->
    Step s command = Some after -> started_below_clock after.
  Proof.
    intros WellFormed Before Accepted.
    pose proof (proj1 (P.step_projects_and_validates eq_key sigma table _ _ _ Accepted)) as NativeMove.
    pose proof (native_clock_grows _ _ _ NativeMove) as Clock.
    pose proof (P.step_checks_receipt eq_key sigma table _ _ _ Accepted) as Frame.
    unfold started_below_clock. intros kid Member.
    assert (Earlier : In kid (P.begun sigma s) -> kid < clock after)
      by (intros At; specialize (Before kid At); lia).
    destruct command as [label|owner index event key subject pid|child|child|child];
      cbn [P.check_receipt] in Frame.
    - apply P.accepted_guard in Frame as [_ Shape]. rewrite Shape in Member. now apply Earlier.
    - destruct (fibers sigma (native after) (clock s)); cbn [P.and_then] in Frame; [|discriminate].
      apply P.accepted_guard in Frame as [_ Shape]. rewrite Shape in Member. now apply Earlier.
    - destruct (P.accepted_begin_captures_exact_pid eq_key sigma table _ _ _ Accepted)
        as (row & f & Lookup & _ & _ & _ & Located & _).
      apply P.found_edge in Lookup as [_ Child]. rewrite Child in Located.
      destruct (P.edge_at sigma s child); cbn [P.and_then] in Frame; [|discriminate].
      apply P.accepted_guard in Frame as [_ Shape]. rewrite Shape in Member.
      cbn [P.note_begin P.begun] in Member.
      destruct (P.member child (P.begun sigma s)); [now apply Earlier|].
      destruct Member as [<-|Old]; [|now apply Earlier].
      exact (wf_names eq_key sigma (progE sigma table None) (native after) WellFormed _ _ Located).
    - apply P.accepted_guard in Frame as [_ Shape]. rewrite Shape in Member. now apply Earlier.
    - apply P.accepted_guard in Frame as [_ Shape]. rewrite Shape in Member.
      cbn [P.without_child P.begun] in Member. now apply filter_In in Member as [Old _]; apply Earlier.
  Qed.

  Lemma run_preserves_started_clock (s : S) word after :
    WF0 (native s) -> started_below_clock s -> Run s word = Some after ->
    started_below_clock after.
  Proof.
    revert s. induction word as [|head rest IH]; intros s WellFormed Ready Accepted;
      cbn [P.run] in Accepted.
    - now injection Accepted as <-.
    - destruct (Step s head) as [mid|] eqn:Move; cbn [P.and_then] in Accepted; [|discriminate].
      pose proof (proj1 (P.step_projects_and_validates eq_key sigma table _ _ _ Move)) as Real.
      pose proof (ipreservation eq_key sigma table _ _ _ WellFormed Real) as MidWF.
      exact (IH _ MidWF (step_preserves_started_clock _ _ _ MidWF Ready Move) Accepted).
  Qed.

  Lemma reachable_clock_lacks_fresh_started (s : S) boot :
    Run (P.initial sigma) boot = Some s ->
    P.member (clock s) (P.begun sigma s) = false.
  Proof.
    intro Accepted.
    pose proof (run_preserves_started_clock (P.initial sigma) boot s
      (wf_init eq_key sigma (progE sigma table None)) ltac:(intros ? []) Accepted) as Earlier.
    unfold P.member. destruct (existsb _ _) eqn:Been; [|reflexivity].
    apply existsb_exists in Been as (kid & Before & Equal).
    apply Nat.eqb_eq in Equal as <-. specialize (Earlier _ Before). lia.
  Qed.

  Definition idle_life (l : @Life K sigma C) :=
    match l with Inactive _ None => true | _ => false end.
  Definition observed_fiber (g : @Calculus.State K sigma C) n :=
    option_map (fun f => (parent sigma f, is_installed sigma (life sigma f),
      idle_life (life sigma f), view_of sigma (life sigma f))) (fibers sigma g n).

  Lemma installed_observes (g g' : @Calculus.State K sigma C) n :
    observed_fiber g' n = observed_fiber g n ->
    P.installed_at sigma g' n = P.installed_at sigma g n.
  Proof.
    unfold observed_fiber, P.installed_at.
    destruct (fibers sigma g' n), (fibers sigma g n); cbn; congruence.
  Qed.

  Lemma validity_observes (s after : S) row :
    observed_fiber (native after) (P.owner_fiber row) = observed_fiber (native s) (P.owner_fiber row) ->
    observed_fiber (native after) (P.subject_fiber row) = observed_fiber (native s) (P.subject_fiber row) ->
    observed_fiber (native after) (P.child_fiber row) = observed_fiber (native s) (P.child_fiber row) ->
    binds sigma (native after) = binds sigma (native s) ->
    P.begun sigma after = P.begun sigma s ->
    P.edge_valid eq_key sigma after row = P.edge_valid eq_key sigma s row.
  Proof.
    intros Owner Subject Child Bindings Begun.
    unfold P.edge_valid, P.binding_at.
    rewrite Bindings, Begun, (installed_observes _ _ _ Owner), (installed_observes _ _ _ Subject),
      (installed_observes _ _ _ Child).
    unfold observed_fiber in Child. unfold P.real_child, P.unbegun_child, P.has_capture.
    destruct (fibers sigma (native after) (P.child_fiber row)) as [fresh|],
             (fibers sigma (native s) (P.child_fiber row)) as [old|];
      cbn in Child; try discriminate; [|reflexivity].
    injection Child as Parent Installed Fresh View.
    unfold idle_life in Fresh. now rewrite Parent, Fresh, View.
  Qed.

  Theorem reachable_native_attach_constructed (before : S) boot
      actor index event key subject token f acc old_view handler :
    Run (P.initial sigma) boot = Some before ->
    fibers sigma (native before) actor = Some f ->
    life sigma f = Active sigma acc old_view ->
    disposed sigma f = false ->
    nth_error (ireacts sigma (table (comp sigma f))) index = Some handler ->
    conflict eq_key sigma (progE sigma table (Some event)) (native before) (handler event) = false ->
    In key (ideps sigma (table (handler event))) ->
    P.endpoints_accept sigma (native before) (P.edge actor key subject token (clock before)) = true ->
    exists attached, Step before (P.Attach actor index event key subject token) = Some attached.
  Proof.
    intros Boot Owner OwnerLife NotDisposed Handler NoConflict Required Open.
    pose proof (N.native_reachable_wf eq_key sigma table before boot Boot) as WF.
    pose proof (P.accepted_run_valid eq_key sigma table (P.initial sigma) boot before eq_refl Boot) as ReachValid.
    pose proof (reachable_clock_lacks_fresh_started before boot Boot) as FreshMarker.
    set (kid := clock before).
    change (P.member kid (P.begun sigma before) = false) in FreshMarker.
    set (child := @mkFiber K sigma C (handler event) (Some actor) false (Inactive sigma None)).
    set (row := P.edge actor key subject token kid).
    change (P.endpoints_accept sigma (native before) row = true) in Open.
    set (new := set_life sigma
      (bump sigma (with_fibers sigma (native before)
        (fupd sigma (fibers sigma (native before)) kid (Some child))))
      actor f (Active sigma (USpawn sigma kid :: acc) old_view)).
    set (attached := P.state sigma new (row :: P.edges sigma before) (P.begun sigma before)).
    assert (Native : istep eq_key sigma table (native before) (IReact actor index event) = Some new).
    { cbn [istep Calculus.step]. rewrite Owner, OwnerLife.
      replace (reacts sigma (progE sigma table (Some event) (comp sigma f)))
        with (map (fun h => h event) (ireacts sigma (table (comp sigma f)))) by reflexivity.
      rewrite nth_error_map, Handler, NotDisposed. cbn [option_map orb]. now rewrite NoConflict. }
    assert (NoOld : fibers sigma (native before) kid = None)
      by exact (fresh_none eq_key sigma (progE sigma table None) _ WF).
    assert (NoEdge : P.has_child_edge sigma before kid = false).
    { unfold P.has_child_edge. destruct (P.edge_at sigma before kid) as [old|] eqn:Found; [|reflexivity].
      apply P.found_edge in Found as [InRows Ident]. exfalso.
      destruct (P.valid_child_has_owner eq_key sigma before old ReachValid InRows) as (old_f & At & _).
      now rewrite Ident, NoOld in At. }
    assert (Distinct : kid <> actor).
    { intro Same. now rewrite Same, Owner in NoOld. }
    assert (New : fibers sigma new kid = Some child).
    { unfold new. rewrite fibers_set_life, (proj2 (Nat.eqb_neq _ _) Distinct).
      cbn [fibers bump with_fibers]. unfold fupd. now rewrite Nat.eqb_refl. }
    assert (Frame : forall n old, fibers sigma (native before) n = Some old ->
      observed_fiber new n = observed_fiber (native before) n).
    { intros n old At. unfold observed_fiber, new. rewrite fibers_set_life.
      destruct (Nat.eqb_spec n actor) as [->|Other].
      - rewrite Owner. cbn [option_map parent life]. now rewrite OwnerLife.
      - cbn [fibers bump with_fibers]. unfold fupd.
        assert (Old : n <> kid) by (intro Same; now rewrite Same, NoOld in At).
        now rewrite (proj2 (Nat.eqb_neq _ _) Old). }
    assert (BindFrame : binds sigma new = binds sigma (native before)) by reflexivity.
    assert (OldRow : forall old, In old (P.edges sigma before) ->
      P.edge_valid eq_key sigma attached old = true).
    { intros old InRows.
      pose proof (proj1 (forallb_forall _ _) ReachValid old InRows) as Seen.
      pose proof Seen as Fields. unfold P.edge_valid in Fields. rewrite !andb_true_iff in Fields.
      destruct Fields as [[[[OwnerLive SubjectLive] _] _] _].
      destruct (P.valid_child_has_owner eq_key sigma before _ ReachValid InRows) as (kid_f & Kid & _).
      unfold P.installed_at in OwnerLive, SubjectLive.
      destruct (fibers sigma (native before) (P.owner_fiber old)) as [owner_f|] eqn:PriorOwner; [|discriminate].
      destruct (fibers sigma (native before) (P.subject_fiber old)) as [subject_f|] eqn:PriorSubject; [|discriminate].
      rewrite (validity_observes before attached old);
        try exact Seen; try reflexivity; eapply Frame; eassumption. }
    assert (NewRow : P.edge_valid eq_key sigma attached row = true).
    { pose proof Open as Parts. unfold P.endpoints_accept in Parts.
      rewrite !andb_true_iff in Parts.
      destruct Parts as [[_ SubjectOpen] HasBinding].
      change (P.accepting_at sigma (native before) subject = true) in SubjectOpen.
      unfold P.accepting_at in SubjectOpen.
      destruct (fibers sigma (native before) subject) as [subject_f|] eqn:PriorSubject; [|discriminate].
      apply andb_true_iff in SubjectOpen as [SubjectActive _].
      assert (Installed : forall l : @Life K sigma C,
        is_active sigma l = true -> is_installed sigma l = true)
        by (destruct l; auto; discriminate).
      assert (OwnerLive : P.installed_at sigma new actor = true).
      { rewrite (installed_observes _ _ _ (Frame _ _ Owner)).
        unfold P.installed_at. now rewrite Owner, OwnerLife. }
      assert (SubjectLive : P.installed_at sigma new subject = true).
      { rewrite (installed_observes _ _ _ (Frame _ _ PriorSubject)).
        unfold P.installed_at. rewrite PriorSubject. now apply Installed. }
      assert (NewBinding : P.binding_at sigma new row = true).
      { unfold P.binding_at. now rewrite BindFrame. }
      unfold P.edge_valid. cbn [attached P.native P.begun P.owner_fiber P.subject_fiber row].
      rewrite OwnerLive, SubjectLive. fold row. rewrite NewBinding.
      unfold P.real_child, P.unbegun_child. cbn [P.child_fiber row].
      rewrite New. cbn [child parent life P.owner_fiber row]. rewrite Nat.eqb_refl.
      now rewrite FreshMarker. }
    assert (ValidAttachment : Valid attached = true).
    { unfold P.valid. apply forallb_forall. intros edge [<-|Old]; [exact NewRow|now apply OldRow]. }
    exists attached. unfold P.step. cbn [P.project]. rewrite Native.
    cbn [P.and_then P.check_receipt]. fold kid. rewrite New. cbn [P.and_then].
    unfold P.absent_at. rewrite NoOld, NoEdge, FreshMarker. fold row. rewrite Open. unfold child at 1.
    cbn [comp]. destruct (in_dec eq_key key (ideps sigma (table (handler event)))); [|contradiction].
    cbn [andb negb P.guard P.and_then]. fold attached. now rewrite ValidAttachment.
  Qed.
  Definition native_handler (before : S) actor index :=
    match fibers sigma (native before) actor with
    | Some f => nth_error (ireacts sigma (table (comp sigma f))) index
    | None => None
    end.

  Corollary reachable_open_endpoints_admit_native_attach (before : S) boot
      actor index event key subject token handler :
    Run (P.initial sigma) boot = Some before ->
    P.endpoints_accept sigma (native before) (P.edge actor key subject token (clock before)) = true ->
    native_handler before actor index = Some handler ->
    conflict eq_key sigma (progE sigma table (Some event)) (native before) (handler event) = false ->
    In key (ideps sigma (table (handler event))) ->
    exists attached, Step before (P.Attach actor index event key subject token) = Some attached.
  Proof.
    intros Boot Open Handler NoConflict Required.
    pose proof Open as Owner. unfold P.endpoints_accept in Owner.
    rewrite !andb_true_iff in Owner. destruct Owner as [[Owner _] _].
    change (P.accepting_at sigma (native before) actor = true) in Owner.
    unfold P.accepting_at in Owner. unfold native_handler in Handler.
    destruct (fibers sigma (native before) actor) as [f|] eqn:At; [|discriminate].
    destruct (life sigma f) as [| |acc view|] eqn:Life; cbn [is_active andb] in Owner;
      try discriminate.
    apply negb_true_iff in Owner.
    exact (reachable_native_attach_constructed _ _ _ _ _ _ _ _ _ _ _ _
      Boot At Life Owner Handler NoConflict Required Open).
  Qed.
End Admission.
End ConstructiveAttach.

Print Assumptions ConstructiveAttach.reachable_native_attach_constructed.
Print Assumptions ConstructiveAttach.reachable_open_endpoints_admit_native_attach.
