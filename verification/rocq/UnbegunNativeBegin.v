(** Start an already allocated reaction from the current physical view. *)
From Stdlib Require Import List Bool PeanoNat.
From Cordis Require Import Service Calculus Preservation Ext.Intersect.
Require PendingIntersectAttachment UnbegunNativeRemove QualifiedIntersectCapture UnbegunDirectProjection
  PendingNativePrefix.
Import ListNotations.

Module ConstructiveBegin.
Module P := PendingIntersectAttachment.PendingIntersect.
Module R := UnbegunNativeRemove.ConstructiveRemoval.

Section Native.
  Context {K C E : Type} (key_eq : forall a b : K, {a = b} + {a <> b}).
  Context (sigma : Service) (table : C -> @IComponent K sigma C E).
  Local Abbreviation S := (@P.State K C sigma).
  Local Abbreviation Step := (P.step key_eq sigma table).
  Local Abbreviation Valid := (P.valid key_eq sigma).
  Local Abbreviation Native s := (P.native sigma s).
  Local Abbreviation Edges s := (P.edges sigma s).
  Local Abbreviation Begun s := (P.begun sigma s).

  Definition unique_children (s : S) := NoDup (map (@P.child_fiber K) (Edges s)).

  Lemma unique_child_rows s (a b : @P.Edge K) :
    unique_children s -> In a (Edges s) -> In b (Edges s) ->
    P.child_fiber a = P.child_fiber b -> a = b.
  Proof.
    unfold unique_children. generalize (Edges s) as rows.
    induction rows as [|first rest IH]; cbn; [contradiction|].
    intros Distinct [<-|A] [<-|B] Key; [reflexivity| | |].
    - inversion Distinct as [|? ? Fresh _]. exfalso. apply Fresh. rewrite Key. now apply in_map.
    - inversion Distinct as [|? ? Fresh _]. exfalso. apply Fresh. rewrite <- Key. now apply in_map.
    - inversion Distinct as [|? ? _ Tail]. eauto.
  Qed.

  Lemma absent_child_fresh (s : S) child :
    P.edge_at sigma s child = None -> ~ In child (map (@P.child_fiber K) (Edges s)).
  Proof.
    intros Missing Here. apply in_map_iff in Here as (row & <- & InRow).
    unfold P.edge_at in Missing. eapply find_none in Missing; [|exact InRow].
    now rewrite Nat.eqb_refl in Missing.
  Qed.

  Lemma native_step_preserves_unique_children s command after :
    unique_children s -> Step s command = Some after -> unique_children after.
  Proof.
    intros Unique Accepted. apply P.step_checks_receipt in Accepted.
    destruct command as [l|owner index event key subject pid|child|child|child];
      cbn [P.check_receipt] in Accepted.
    - apply P.accepted_guard in Accepted as [_ ->]. exact Unique.
    - destruct (fibers sigma (Native after) (Calculus.next sigma (Native s)));
        cbn [P.and_then] in Accepted; [|discriminate].
      apply P.accepted_guard in Accepted as [Checks ->].
      rewrite !andb_true_iff in Checks.
      destruct Checks as [[[[_ Missing] _] _] _]. apply negb_true_iff in Missing.
      unfold P.has_child_edge in Missing. destruct (P.edge_at sigma s (Calculus.next sigma (Native s)))
        eqn:NoRow; [discriminate|].
      constructor; [now apply absent_child_fresh|exact Unique].
    - destruct (P.edge_at sigma s child); cbn [P.and_then] in Accepted; [|discriminate].
      apply P.accepted_guard in Accepted as [_ ->]. exact Unique.
    - apply P.accepted_guard in Accepted as [_ ->]. exact Unique.
    - apply P.accepted_guard in Accepted as [_ ->]. unfold unique_children in *.
      cbn [P.without_child P.edges].
      set (keep := fun n => negb (Nat.eqb child n)).
      assert (Commute : forall rows : list (@P.Edge K),
        map (@P.child_fiber K) (filter (fun r => keep (P.child_fiber r)) rows) =
        filter keep (map (@P.child_fiber K) rows)).
      { induction rows as [|row rest IH]; [reflexivity|].
        cbn [map filter]. destruct (keep (P.child_fiber row)); cbn [map]; now rewrite IH. }
      rewrite Commute. now apply NoDup_filter.
  Qed.

  Theorem native_history_has_unique_children s word after :
    unique_children s -> P.run key_eq sigma table s word = Some after -> unique_children after.
  Proof.
    revert s. induction word as [|command rest IH]; intros s Unique Accepted; cbn [P.run] in Accepted.
    - now injection Accepted as <-.
    - destruct (Step s command) as [middle|] eqn:At; cbn [P.and_then] in Accepted; [|discriminate].
      eapply IH; [|exact Accepted]. eapply native_step_preserves_unique_children; eassumption.
  Qed.

  Theorem reachable_native_attachments_have_unique_children word after :
    P.run key_eq sigma table (P.initial sigma) word = Some after -> unique_children after.
  Proof. apply native_history_has_unique_children. constructor. Qed.

  Theorem unbegun_attachment_can_begin (s : S) child row f view :
    Valid s = true ->
    unique_children s ->
    P.edge_at sigma s child = Some row ->
    P.member child (Begun s) = false ->
    fibers sigma (Native s) child = Some f ->
    disposed sigma f = false ->
    P.endpoints_accept sigma (Native s) row = true ->
    resolve sigma (Native s) (ideps sigma (table (comp sigma f))) = Some view ->
    In (P.subject_key row, P.subject_pid row) view ->
    exists after,
      Step s (P.Begin child) = Some after /\
      fibers sigma (Native after) child =
        Some (mkFiber sigma (comp sigma f) (parent sigma f) false
          (Loading sigma (ibody sigma (table (comp sigma f))) [] view)).
  Proof.
    intros Validity Unique Tracked Unbegun At Undisposed Open Resolved Captures.
    pose proof (P.found_edge sigma s child row Tracked) as [Here Child].
    destruct (R.unbegun_row_is_inactive key_eq sigma s child row Validity Tracked Unbegun)
      as (old & AtOld & Inactive).
    rewrite At in AtOld. injection AtOld as <-.
    assert (NoHold : P.protects sigma s child = false).
    { eapply R.inactive_actor_has_no_hold; [exact Validity|exact At|now rewrite Inactive]. }
    assert (OtherEndpoints : forall r, In r (Edges s) ->
      P.owner_fiber r <> child /\ P.subject_fiber r <> child).
    { intros r Member. unfold P.protects in NoHold.
      assert (NotEndpoint : (Nat.eqb child (P.owner_fiber r) || Nat.eqb child (P.subject_fiber r)) = false).
      { destruct (Nat.eqb child (P.owner_fiber r) || Nat.eqb child (P.subject_fiber r)) eqn:Test;
          [|reflexivity].
        exfalso. assert (Exists : existsb (fun x => Nat.eqb child (P.owner_fiber x) ||
          Nat.eqb child (P.subject_fiber x)) (Edges s) = true).
        { apply existsb_exists. now exists r. }
        congruence. }
      apply orb_false_iff in NotEndpoint as [Owner Subject].
      apply Nat.eqb_neq in Owner, Subject. auto. }
    set (loading := Loading sigma (ibody sigma (table (comp sigma f))) [] view).
    set (continued := set_life sigma (Native s) child f loading).
    set (after := P.note_begin sigma s continued child).
    assert (Shape : fibers sigma continued child =
      Some (mkFiber sigma (comp sigma f) (parent sigma f) false loading)).
    { unfold continued. rewrite fibers_set_life, Nat.eqb_refl, Undisposed. reflexivity. }
    assert (Captured : P.has_capture key_eq sigma continued row = true).
    { unfold P.has_capture. rewrite Child, Shape. cbn [life view_of].
      apply existsb_exists. exists (P.subject_key row, P.subject_pid row). split; [exact Captures|].
      cbn [fst snd]. destruct (key_eq (P.subject_key row) (P.subject_key row)); [|congruence].
      now rewrite Nat.eqb_refl. }
    assert (Stable : forall n, n <> child -> fibers sigma continued n = fibers sigma (Native s) n).
    { intros n Other. unfold continued. rewrite fibers_set_life by assumption.
      now rewrite (proj2 (Nat.eqb_neq _ _) Other). }
    assert (ValidAfter : Valid after = true).
    { unfold P.valid. apply forallb_forall. intros r Member. change (In r (Edges s)) in Member.
      destruct (OtherEndpoints r Member) as [Owner Subject].
      assert (Prior := proj1 (forallb_forall _ _) Validity r Member).
      destruct (Nat.eq_dec (P.child_fiber r) child) as [Same|Different].
      - assert (r = row) by (eapply unique_child_rows; [exact Unique|exact Member|exact Here|congruence]).
        subst r.
        unfold P.edge_valid in Prior |- *. cbn [after P.note_begin P.native P.begun].
        rewrite Child, Unbegun. unfold P.member at 1. cbn [existsb]. rewrite Nat.eqb_refl.
        rewrite !andb_true_iff in Prior |- *.
        destruct Prior as [[[[OwnerInstalled SubjectInstalled] Binding] RealChild] _].
        unfold P.installed_at in OwnerInstalled, SubjectInstalled.
        assert (StableOwner : P.installed_at sigma continued (P.owner_fiber row) = true)
          by (unfold P.installed_at; now rewrite Stable).
        assert (StableSubject : P.installed_at sigma continued (P.subject_fiber row) = true)
          by (unfold P.installed_at; now rewrite Stable).
        assert (StableBinding : P.binding_at sigma continued row = true) by exact Binding.
        assert (StableChild : P.real_child sigma continued row = true).
        { unfold P.real_child in RealChild |- *. now rewrite Child, Shape, At in *. }
        repeat split; try assumption.
        unfold P.installed_at. rewrite Shape. exact Captured.
      - rewrite (R.edge_local_frame key_eq sigma s after r).
        + exact Prior.
        + unfold R.info. cbn [after P.note_begin P.native]. now rewrite Stable.
        + unfold R.info. cbn [after P.note_begin P.native]. now rewrite Stable.
        + unfold R.info. cbn [after P.note_begin P.native]. now rewrite Stable.
        + reflexivity.
        + cbn [after P.note_begin P.begun]. rewrite Unbegun.
          unfold P.member at 1. cbn [existsb].
          now rewrite (proj2 (Nat.eqb_neq _ _) Different). }
    assert (NativeStep : istep key_eq sigma table (Native s) (ICore (LBegin child)) = Some continued).
    { cbn [istep Calculus.step]. rewrite At, Inactive.
      unfold target. rewrite At, Undisposed.
      cbn [progE deps body]. now rewrite Resolved. }
    exists after. split; [|exact Shape].
    unfold P.step. cbn [P.project]. rewrite NativeStep.
    cbn [P.and_then P.check_receipt]. rewrite Tracked.
    cbn [P.and_then]. rewrite Open, Captured.
    cbn [andb P.guard P.and_then]. unfold after in ValidAfter |- *.
    now rewrite ValidAfter.
  Qed.
End Native.
End ConstructiveBegin.

Print Assumptions ConstructiveBegin.reachable_native_attachments_have_unique_children.
Print Assumptions ConstructiveBegin.unbegun_attachment_can_begin.

Module TrackDirectBegin.
Module B := ConstructiveBegin.
Module P := PendingIntersectAttachment.PendingIntersect.
Module Q := QualifiedIntersectCapture.QualifiedIntersect.
Module Link := UnbegunDirectProjection.DirectUnbegun.
Module Prefix := PendingNativePrefix.PendingPrefix.
Module RC := ReactionReplay.ReactionCheck.
Module J := JointLifecycle.JointReplay.
Module D := DirectLifecycle.DirectReplay.

Lemma qualified_encoding_includes_key ledger direct native key :
  Q.encode_view ledger direct = Some native -> In key direct ->
  exists row, Q.lookup ledger key = Some row.
Proof.
  revert native. induction direct as [|first rest IH]; intros native Encoding InView;
    [contradiction|cbn [Q.encode_view] in Encoding].
  destruct (Q.lookup ledger first) as [row|] eqn:At; [|discriminate].
  destruct (Q.encode_view ledger rest) as [tail|] eqn:Tail; [|discriminate].
  destruct InView as [<-|There]; [now exists row|exact (IH tail eq_refl There)].
Qed.

Section Bridge.
  Context (sigma : Service) {C E : Type}
    (table : C -> @IComponent Q.Key sigma C E).
  Local Abbreviation Native s := (P.native sigma s).
  Local Abbreviation Step := (P.step Q.key_eq sigma table).
  Local Abbreviation Run := (P.run Q.key_eq sigma table).

  (** The child was allocated earlier. Capture uses the current related
      qualified view, so unrelated native activity may precede this step. *)
  Theorem accepted_direct_begin_advances_pending_native
      generation_fiber instance_fiber direct direct_after overlay
      instance generation reported child
      (link : Link.pending_link sigma generation_fiber instance_fiber direct overlay instance child)
      direct_instance declaration native_instance history ledger encoded :
    RC.next direct (RC.Ordinary (J.Lifecycle (D.Begin instance generation reported))) =
      Some direct_after ->
    D.get (D.instances (RC.direct direct)) instance = Some direct_instance ->
    D.definition_of (RC.direct direct) direct_instance = Some declaration ->
    RC.exact_required_subject declaration (RC.attached_service (Link.direct_row _ _ _ _ _ _ _ link)) =
      true ->
    Run (P.initial sigma) history = Some overlay ->
    fibers sigma (Native overlay) child = Some native_instance ->
    disposed sigma native_instance = false ->
    P.endpoints_accept sigma (Native overlay) (Link.native_row _ _ _ _ _ _ _ link) = true ->
    ideps sigma (table (comp sigma native_instance)) = reported ->
    Q.ledger_at sigma (Native overlay) ledger ->
    Q.encode_view ledger reported = Some encoded ->
    exists begun provider,
      Step overlay (P.Begin child) = Some begun /\
      fibers sigma (Native begun) child =
        Some (mkFiber sigma (comp sigma native_instance) (parent sigma native_instance) false
          (Loading sigma (ibody sigma (table (comp sigma native_instance))) [] encoded)) /\
      fibers sigma (Native begun) (P.subject_fiber (Link.native_row _ _ _ _ _ _ _ link)) =
        Some provider /\
      held sigma (Native begun) (P.subject_fiber (Link.native_row _ _ _ _ _ _ _ link))
        (acc_of sigma (life sigma provider)) = true /\
      irun Q.key_eq sigma table (@init Q.Key sigma C)
        (map P.project (history ++ [P.Begin child])) = Some (Native begun).
  Proof.
    destruct link as [direct_row native_row DirectAt ChildAt NativeAt OwnerAt SubjectAt Key Unbegun].
    cbn. intros DirectBegin InstanceAt Declared Required NativeHistory NativeInstance Available
      Open Dependencies Ledger Encoded.
    pose proof (Q.checked_begin_captures_required_subject _ _ _ _ _ _ _ _ DirectAt
      InstanceAt Declared Required DirectBegin) as Present.
    rewrite <- Key in Present.
    destruct (qualified_encoding_includes_key _ _ _ _ Encoded Present) as (row & LedgerAt).
    pose proof (P.accepted_run_valid Q.key_eq sigma table (P.initial sigma)
      _ _ eq_refl NativeHistory) as Valid.
    pose proof (B.reachable_native_attachments_have_unique_children Q.key_eq sigma table
      _ _ NativeHistory) as Unique.
    destruct (P.valid_binding_exact Q.key_eq sigma overlay native_row Valid
      (proj1 (P.found_edge sigma overlay child native_row NativeAt))) as
      (binding & Binding & Owner & PID).
    assert (LedgerPID : Q.native_pid row = P.subject_pid native_row).
    { pose proof (Q.ledger_visibility sigma (Native overlay) ledger _ row Ledger LedgerAt) as Visible.
      unfold visible in Visible. rewrite Binding, Owner in Visible.
      destruct (fibers sigma (Native overlay) (P.subject_fiber native_row)) as [f|]; [|discriminate].
      destruct (is_active sigma (life sigma f)); [congruence|discriminate]. }
    assert (Captured : In (P.subject_key native_row, P.subject_pid native_row) encoded).
    { apply (proj2 (Q.encode_view_membership _ _ _ _ _ Encoded)).
      now exists row. }
    assert (Resolved : resolve sigma (Native overlay)
      (ideps sigma (table (comp sigma native_instance))) = Some encoded).
    { rewrite Dependencies. eapply Q.encoded_view_is_the_native_resolve; eassumption. }
    destruct (B.unbegun_attachment_can_begin Q.key_eq sigma table overlay child native_row
      native_instance encoded Valid Unique NativeAt Unbegun NativeInstance Available Open Resolved Captured)
      as (begun & Accepted & Child).
    pose proof (Prefix.native_reachable_wf Q.key_eq sigma table _ _ NativeHistory) as WF.
    destruct (P.accepted_begin_establishes_native_hold Q.key_eq sigma table _ _ _ WF Accepted)
      as (tracked & provider & Found & At & Hold).
    rewrite NativeAt in Found. injection Found as <-.
    exists begun, provider. repeat split; try assumption.
    apply (P.run_projects Q.key_eq sigma table (P.initial sigma) _ _).
    rewrite Prefix.run_append, NativeHistory. cbn [P.run P.and_then].
    now rewrite Accepted.
  Qed.
End Bridge.
End TrackDirectBegin.

Print Assumptions TrackDirectBegin.accepted_direct_begin_advances_pending_native.
