(** Compose accepted direct and native attachment histories with constructive
    removal. The two intervening words may have unrelated events. Their
    order is not claimed to be a whole-runtime simulation. *)
From Stdlib Require Import List Bool PeanoNat.
From Cordis Require Import Service Calculus Ext.Intersect.
Require ReactionStartupLifetimeTrace ReactionLifetimeTrace UnbegunDirectProjection
  PendingNativePrefix PendingNativeAttach.
Import ListNotations.

Module AttachmentTrajectory.
Module U := UnbegunDirectProjection.DirectUnbegun.
Module P := U.P.
Module Q := U.Q.
Module R := U.R.
Module T := U.T.
Module D := U.D.
Module J := JointLifecycle.JointReplay.
Module A := ReactionStartupLifetimeTrace.StartupLifetimeTrace.
Module N := PendingNativePrefix.PendingPrefix.
Module B := PendingNativeAttach.ConstructiveAttach.

Definition instance_coordinate source (child : nat) target :=
  if Nat.eqb source target then Some child else None.

Definition accepted_begin instance (receipt : T.Receipt) :=
  match fst receipt with
  | R.Ordinary (J.Lifecycle (D.Begin actor _ _)) => snd receipt && Nat.eqb instance actor
  | _ => false
  end.

Definition stays_unbegun instance word :=
  existsb (fun receipt => T.accepted_removal instance receipt || accepted_begin instance receipt) word = false.

Lemma unbegun_word_has_no_removal instance word :
  stays_unbegun instance word -> existsb (T.accepted_removal instance) word = false.
Proof.
  unfold stays_unbegun. induction word as [|receipt rest IH]; [reflexivity|].
  cbn [existsb]. intros Pending.
  apply orb_false_iff in Pending as [Head Tail].
  apply orb_false_iff in Head as [-> _]. exact (IH Tail).
Qed.

Section Trace.
  Context (sigma : Service) {C E : Type}
    (table : C -> @IComponent Q.Key sigma C E).
  Local Abbreviation Overlay := (@P.State Q.Key C sigma).
  Local Abbreviation Step := (P.step Q.key_eq sigma table).
  Local Abbreviation Run := (P.run Q.key_eq sigma table).
  Local Abbreviation Native s := (P.native sigma s).
  Local Abbreviation clock s := (Calculus.next sigma (Native s)).
  Local Abbreviation WF0 := (Preservation.WF Q.key_eq sigma (progE sigma table None)).

  Theorem paired_attachment_histories_construct_pending_link generation_fiber
      direct_before direct_attached direct_word direct_ready
      owner subject lane index component instance native_owner native_subject native_pid event
      boot (native_before : Overlay) native_attached native_word native_ready :
    R.next direct_before (R.AttachReaction owner subject lane index component instance) = Some direct_attached ->
    A.observed_run direct_attached direct_word = Some direct_ready ->
    stays_unbegun instance direct_word ->
    generation_fiber owner = Some native_owner ->
    generation_fiber subject = Some native_subject ->
    Run (P.initial sigma) boot = Some native_before ->
    Step native_before (P.Attach native_owner index event (lane, subject) native_subject native_pid) =
      Some native_attached ->
    Run native_attached native_word = Some native_ready ->
    Forall (N.keeps_unbegun (clock native_before)) native_word ->
    let child := clock native_before in
    inhabited (U.pending_link sigma generation_fiber (instance_coordinate instance child)
      direct_ready native_ready instance child) /\
    P.valid Q.key_eq sigma native_ready = true /\ WF0 (Native native_ready).
  Proof.
    intros DirectAttach DirectPrefix DirectPending Owner Subject Boot NativeAttach NativePrefix
      NativePending child.
    destruct (R.accepted_attachment_records_exact_subject_and_owner _ _ _ _ _ _ _ _ DirectAttach)
      as (_ & p & live & edge & capture & Row & _).
    destruct (A.checked_async_receipts_keep_hold_until_same_instance_removal direct_attached direct_word
      direct_ready instance _ Row DirectPrefix (unbegun_word_has_no_removal _ _ DirectPending))
      as [kept _].
    destruct (N.native_attach_prefix_constructs_unbegun_frontier Q.key_eq sigma table
      _ _ _ _ _ _ _ _ _ _ _ Boot NativeAttach NativePrefix NativePending)
      as (Found & Pending & Valid & WellFormed).
    split; [|now split]. constructor.
    refine (U.link sigma _ _ _ _ _ _
      (R.attachment owner subject lane index (R.subject_projection edge))
      (P.edge native_owner (lane, subject) native_subject native_pid child)
      kept _ Found Owner Subject eq_refl Pending).
    unfold instance_coordinate. now rewrite Nat.eqb_refl.
  Qed.

  Definition native_removal_projection
      (direct_after : R.State) instance child lane subject native_subject native_pid
      (boot native_word : list (@P.Command Q.Key C E)) attach (native_ready : Overlay) :=
    exists canceled removed binding,
      R.attached_instance direct_after instance = None /\
      D.get (D.instances (R.direct direct_after)) instance = None /\
      Step native_ready (P.Cancel child) = Some canceled /\
      Step canceled (P.Remove child) = Some removed /\
      fibers sigma (Native removed) child = None /\
      binds sigma (Native removed) (lane, subject) = Some binding /\
      Calculus.owner sigma binding = native_subject /\ pid sigma binding = native_pid /\
      irun Q.key_eq sigma table (@init Q.Key sigma C)
        (map P.project (boot ++ attach ::
          native_word ++ [P.Cancel child; P.Remove child])) = Some (Native removed).

  Theorem accepted_unbegun_attachment_trajectory_projects_future_removal generation_fiber
      direct_before direct_attached direct_word direct_ready direct_after
      owner subject lane index component instance native_owner native_subject native_pid event
      boot (native_before : Overlay) native_attached native_word native_ready :
    R.next direct_before (R.AttachReaction owner subject lane index component instance) = Some direct_attached ->
    A.observed_run direct_attached direct_word = Some direct_ready ->
    stays_unbegun instance direct_word ->
    A.observed_step direct_ready (T.removal instance, true) = Some direct_after ->
    generation_fiber owner = Some native_owner ->
    generation_fiber subject = Some native_subject ->
    Run (P.initial sigma) boot = Some native_before ->
    Step native_before (P.Attach native_owner index event (lane, subject) native_subject native_pid) =
      Some native_attached ->
    Run native_attached native_word = Some native_ready ->
    Forall (N.keeps_unbegun (clock native_before)) native_word ->
    let child := clock native_before in
    native_removal_projection direct_after instance child lane subject native_subject native_pid
      boot native_word (P.Attach native_owner index event (lane, subject) native_subject native_pid)
      native_ready.
  Proof.
    intros DirectAttach DirectPrefix DirectPending DirectRemove Owner Subject Boot
      NativeAttach NativePrefix NativePending child.
    destruct (paired_attachment_histories_construct_pending_link generation_fiber
      direct_before direct_attached direct_word direct_ready owner subject lane index component
      instance native_owner native_subject native_pid event boot native_before native_attached native_word
      native_ready DirectAttach DirectPrefix DirectPending Owner Subject Boot NativeAttach NativePrefix
      NativePending) as [[Related] [Valid WellFormed]].
    apply A.observed_true_is_exact_async_next in DirectRemove.
    change (R.next direct_ready (T.removal instance) = Some direct_after) in DirectRemove.
    pose proof (T.accepted_attachment_removal_is_physical _ _ _ DirectRemove)
      as (_ & _ & DirectGone & RowGone).
    set (row := P.edge native_owner (lane, subject) native_subject native_pid child).
    assert (At : P.edge_at sigma native_ready child = Some row).
    { exact (proj1 (N.native_attach_prefix_constructs_unbegun_frontier Q.key_eq sigma table
        _ _ _ _ _ _ _ _ _ _ _ Boot NativeAttach NativePrefix NativePending)). }
    destruct (P.valid_binding_exact Q.key_eq sigma native_ready row Valid
      (proj1 (P.found_edge sigma _ _ _ At))) as (binding & Bound & ExactOwner & ExactPID).
    destruct (UnbegunNativeRemove.ConstructiveRemoval.unbegun_attachment_can_cancel_and_remove
      Q.key_eq sigma table native_ready child row Valid WellFormed At
      (U.unbegun sigma _ _ _ _ _ _ Related))
      as (canceled & removed & Cancel & Remove & Gone & Frame & _).
    unfold native_removal_projection. exists canceled, removed, binding.
    repeat split; try assumption.
    - now rewrite Frame.
    - assert (Final : Run (P.initial sigma)
        (boot ++ P.Attach native_owner index event (lane, subject) native_subject native_pid ::
          native_word ++ [P.Cancel child; P.Remove child]) = Some removed).
      { rewrite N.run_append, Boot. cbn [P.and_then P.run]. rewrite NativeAttach.
        cbn [P.and_then]. rewrite N.run_append, NativePrefix. cbn [P.and_then P.run].
        rewrite Cancel. cbn [P.and_then]. now rewrite Remove. }
      exact (P.run_projects Q.key_eq sigma table _ _ _ Final).
  Qed.
  (** [native_word] can contain any actually accepted interleaving that
      neither begins nor removes this child. In particular the empty word
      gives a constructive native execution without any continuation premise. *)
  Theorem constructed_native_attach_projects_future_direct_remove generation_fiber
      direct_before direct_attached direct_word direct_ready direct_after
      owner subject lane index component instance native_owner native_subject native_pid event handler
      boot (native_before : Overlay) :
    R.next direct_before (R.AttachReaction owner subject lane index component instance) = Some direct_attached ->
    A.observed_run direct_attached direct_word = Some direct_ready ->
    stays_unbegun instance direct_word ->
    A.observed_step direct_ready (T.removal instance, true) = Some direct_after ->
    generation_fiber owner = Some native_owner ->
    generation_fiber subject = Some native_subject ->
    Run (P.initial sigma) boot = Some native_before ->
    P.endpoints_accept sigma (Native native_before)
      (P.edge native_owner (lane, subject) native_subject native_pid (clock native_before)) = true ->
    B.native_handler sigma table native_before native_owner index = Some handler ->
    conflict Q.key_eq sigma (progE sigma table (Some event)) (Native native_before) (handler event) = false ->
    In (lane, subject) (ideps sigma (table (handler event))) ->
    let child := clock native_before in
    let attach := P.Attach native_owner index event (lane, subject) native_subject native_pid in
    exists native_attached,
      Step native_before attach = Some native_attached /\
      forall native_word native_ready,
      Run native_attached native_word = Some native_ready ->
      Forall (N.keeps_unbegun child) native_word ->
      native_removal_projection direct_after instance child lane subject native_subject native_pid
        boot native_word attach native_ready.
  Proof.
    intros DirectAttach DirectPrefix DirectPending DirectRemove Owner Subject Boot Open Handler
      Conflict Required child attach.
    destruct (B.reachable_open_endpoints_admit_native_attach Q.key_eq sigma table native_before
      boot native_owner index event (lane, subject) native_subject native_pid handler Boot
      Open Handler Conflict Required) as (native_attached & NativeAttach).
    exists native_attached. split; [exact NativeAttach|].
    intros native_word native_ready NativePrefix NativePending.
    exact (accepted_unbegun_attachment_trajectory_projects_future_removal generation_fiber
      direct_before direct_attached direct_word direct_ready direct_after owner subject lane index
      component instance native_owner native_subject native_pid event boot native_before native_attached
      native_word native_ready DirectAttach DirectPrefix DirectPending DirectRemove Owner Subject Boot
      NativeAttach NativePrefix NativePending).
  Qed.
End Trace.
End AttachmentTrajectory.

Print Assumptions AttachmentTrajectory.paired_attachment_histories_construct_pending_link.
Print Assumptions AttachmentTrajectory.accepted_unbegun_attachment_trajectory_projects_future_removal.
Print Assumptions AttachmentTrajectory.constructed_native_attach_projects_future_direct_remove.
