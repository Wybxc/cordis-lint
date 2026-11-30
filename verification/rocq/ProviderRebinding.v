(** A qualified export can select another generation while an already
    admitted call retains its physical record and captured dependency view.
    The physical hold lasts through the exact outer acknowledgement. *)
From Stdlib Require Import List Bool PeanoNat.
Require JointDirectProjection DirectTableDomain OrderedWitnessAuthority InvocationResourceTrace.
Import ListNotations.

Module PinnedRebinding.
Module P := JointDirectProjection.DirectProjection.
Module W := OrderedWitnessAuthority.OrderedWitness.
Module R := InvocationResourceTrace.ScopedResourceTrace.
Module J := W.J.
Module D := W.D.
Module I := W.I.

Local Lemma direct_step_frames_pending before command after call row :
  D.next before command = Some after ->
  command <> D.Ack call ->
  W.historically_admitted before call ->
  W.pending before call = Some row ->
  W.pending after call = Some row.
Proof.
  intros Step NoAck Used Pending.
  apply D.member_spec in Used.
  unfold W.pending in *.
  destruct command; try solve [
    apply D.atomic_close_checks_exact_tree in Step as [_ ->]; exact Pending].
  all: W.DK.expose_direct_write before Step.
  all: cbn [D.add_call D.with_calls D.with_routing D.calls].
  all: try exact Pending.
  all: try solve [
    rewrite W.Owners.drop_get; destruct (_ =? call) eqn:Dropped; [|exact Pending];
    apply Nat.eqb_eq in Dropped; subst; exfalso; now apply NoAck].
  all: rewrite W.B.get_put_other; [exact Pending|].
  all: intros Same; subst call;
    match type of Used with
    | ?known = true =>
        match goal with Guard : context [known] |- _ =>
          rewrite Used in Guard;
          cbn [negb] in Guard;
          repeat (rewrite andb_false_l in Guard || rewrite andb_false_r in Guard);
          discriminate
        end
    end.
Qed.

Local Lemma joined_step_frames_pending before command after call row :
  J.next before command = Some after ->
  command <> J.Lifecycle (D.Ack call) ->
  W.historically_admitted (J.direct before) call ->
  W.pending (J.direct before) call = Some row ->
  W.pending (J.direct after) call = Some row.
Proof.
  intros Step NoAck Used Pending.
  apply P.combined_step_keeps_exact_direct_state in Step.
  destruct (P.direct_label command) as [physical|] eqn:Label.
  - eapply direct_step_frames_pending; [exact Step| |exact Used|exact Pending].
    intros ->. apply NoAck. destruct command; cbn [P.direct_label J.plain_command] in Label;
      try discriminate.
    + now injection Label as ->.
    + unfold J.projected_owned_event in Label. destruct order_key; discriminate.
  - cbn [P.labeled_step] in Step. now rewrite Step.
Qed.

Theorem accepted_prefix_preserves_unacknowledged_call before word after call row :
  J.AcceptedTrace before word after ->
  ~ In (J.Lifecycle (D.Ack call)) word ->
  W.historically_admitted (J.direct before) call ->
  W.pending (J.direct before) call = Some row ->
  W.pending (J.direct after) call = Some row.
Proof.
  induction 1 as [s|s command word middle after Step Trace IH]; intros NoAck Used Pending.
  - exact Pending.
  - apply IH.
    + intros Ack. apply NoAck. now right.
    + exact (proj1 (W.joined_step_preserves_call_history _ _ _ _ Step Used)).
    + eapply joined_step_frames_pending; [exact Step| |exact Used|exact Pending].
      intros ->. apply NoAck. now left.
Qed.

Local Lemma pending_pin_blocks_cleanup s call row g :
  W.pending (J.direct s) call = Some row ->
  In g (D.pins row) ->
  J.next s (J.Lifecycle (D.Clean g)) = None /\
  J.next s (J.Lifecycle (D.Finish g)) = None.
Proof.
  intros Pending Pin.
  assert (Held : D.direct_invocation_holder (J.direct s) g).
  { unfold W.pending in Pending. exists call, row. split;
      [now apply D.get_recorded in Pending|exact Pin]. }
  split.
  - destruct (J.next s (J.Lifecycle (D.Clean g))) as [after|] eqn:Clean; [|reflexivity].
    apply P.combined_step_keeps_exact_direct_state in Clean.
    apply D.clean_requires_quiescent_holders in Clean as (_ & _ & _ & _ & _ & Unheld & _).
    contradiction.
  - destruct (J.next s (J.Lifecycle (D.Finish g))) as [after|] eqn:Finish; [|reflexivity].
    apply P.combined_step_keeps_exact_direct_state in Finish.
    apply D.finish_removes_only_unheld_empty_generation in Finish
      as (_ & _ & _ & _ & _ & _ & _ & Unheld & _).
    contradiction.
Qed.

Local Lemma physical_provider_admission_remembers_call
    before after parent ticket child lane generation reported :
  D.next before (D.ProviderCall parent ticket child lane generation reported) = Some after ->
  W.historically_admitted after child.
Proof.
  intros Step. W.DK.expose_direct_write before Step.
  cbn [W.historically_admitted D.add_call D.used_calls]. now left.
Qed.

(** An accepted scoped provider operation supplies the exact starting row,
    view and original provider pin used by the rebinding theorem. *)
Theorem scoped_provider_admission_starts_an_exact_pin
    before admitted parent ticket child lane generation reported :
  J.C.covers (J.invocation (J.lifecycle before)) ->
  J.next before (J.Lifecycle (D.ProviderCall parent ticket child lane generation reported)) =
    Some admitted ->
  exists parent_row row view,
    W.pending (J.direct before) parent = Some parent_row /\
    D.get (D.captured_view parent_row) lane = Some generation /\
    W.historically_admitted (J.direct admitted) child /\
    W.pending (J.direct admitted) child = Some row /\
    R.scope_at (J.lifecycle admitted) child = Some (view, I.running) /\
    D.registry_generation row = generation /\
    I.registry_generation view = generation /\
    In generation (D.pins row).
Proof.
  intros Cover Accepted.
  pose proof (P.combined_step_keeps_exact_direct_state _ _ _ Accepted) as Direct.
  cbn [P.direct_label J.plain_command P.labeled_step] in Direct.
  pose proof (physical_provider_admission_remembers_call _ _ _ _ _ _ _ _ Direct) as Used.
  apply D.provider_call_admits_exact_provider_view in Direct
    as (parent_row & episode & Parent & Selected & _ & _ & _ & _ & _ & Child & _).
  apply J.accepted_ordered_projection in Accepted as [Life _].
  cbn [J.lifecycle_projection J.plain_command] in Life.
  apply (J.joint_provider_call_derives_exact_provider_scope _ _ _ _ _ _ _ _ Cover) in Life
    as (provider & allowed & view & _ & _ & _ & Registry & _ & _ & _ & _ & Scope & _).
  exists parent_row, (D.call generation generation 0 (D.merged_view generation episode)
    (D.call_pins (J.direct before) generation generation episode)), view.
  repeat split; try assumption.
  now apply J.primary_pins_in_call; left.
Qed.

(** The qualified route checks its decision against the actual Realm
    export, including a replacement, a tie or absence. The accepted prefix
    still carries the original physical call and overlay view even if the
    local body has already acknowledged. *)
Theorem qualified_rebinding_keeps_the_old_call_and_pins
    before word ready routed call row view status realm request lane mode decision candidate grant :
  W.historically_admitted (J.direct before) call ->
  W.pending (J.direct before) call = Some row ->
  R.scope_at (J.lifecycle before) call = Some (view, status) ->
  J.AcceptedTrace before word ready ->
  ~ In (J.Lifecycle (D.Ack call)) word ->
  J.next ready (J.RealmRoute realm request lane mode decision candidate grant) = Some routed ->
  (exists origin protocol,
    D.get (J.R.lanes (J.realm_book ready)) lane = Some (origin, protocol) /\
    J.R.F.resolve (J.R.logical (J.realm_book ready) (J.projection_book ready))
      (J.R.catalog (J.realm_book ready)) realm
      (J.R.handle protocol (option_map fst grant)) = Some (origin, protocol) /\
    D.route_binding (J.direct ready) None lane = Some (decision, candidate)) /\
  W.pending (J.direct routed) call = Some row /\
  (exists current, R.scope_at (J.lifecycle routed) call = Some (view, current)) /\
  forall pin, In pin (D.pins row) ->
    J.next routed (J.Lifecycle (D.Clean pin)) = None /\
    J.next routed (J.Lifecycle (D.Finish pin)) = None.
Proof.
  intros Used Pending Scope Word NoAck Route.
  split; [eapply J.accepted_realm_host_route_uses_actual_qualified_lane_and_export; exact Route|].
  assert (Full : J.AcceptedTrace before
      (word ++ [J.RealmRoute realm request lane mode decision candidate grant]) routed).
  { eapply W.accepted_trace_append; [exact Word|now apply W.accepted_singleton]. }
  assert (Retained : W.pending (J.direct routed) call = Some row).
  { eapply accepted_prefix_preserves_unacknowledged_call; [exact Full| |exact Used|exact Pending].
    rewrite in_app_iff. intros [Early|[Wrong|[]]]; [exact (NoAck Early)|discriminate]. }
  split; [exact Retained|]. split.
  - destruct (R.accepted_joined_word_projects_selected_invocation _ _ _ _ _ _ Full Scope)
      as (current & Current & _). now exists current.
  - intros pin Pinned. eapply pending_pin_blocks_cleanup; eassumption.
Qed.

Definition is_outer_ack call command :=
  match command with J.Lifecycle (D.Ack id) => call =? id | _ => false end.

Local Lemma is_outer_ack_spec call command :
  is_outer_ack call command = true <-> command = J.Lifecycle (D.Ack call).
Proof.
  destruct command; try (split; discriminate).
  destruct command; try (split; discriminate).
  cbn [is_outer_ack]. rewrite Nat.eqb_eq. split; congruence.
Qed.

(** A successful cleanup start or finish of an original pin therefore
    requires the exact outer acknowledgement earlier in the accepted word. *)
Theorem retiring_a_captured_pin_requires_earlier_outer_ack
    before word ready after call row pin command :
  W.historically_admitted (J.direct before) call ->
  W.pending (J.direct before) call = Some row ->
  In pin (D.pins row) ->
  J.AcceptedTrace before word ready ->
  (command = D.Clean pin \/ command = D.Finish pin) ->
  J.next ready (J.Lifecycle command) = Some after ->
  In (J.Lifecycle (D.Ack call)) word.
Proof.
  intros Used Pending Pin Word Retiring Accepted.
  destruct (existsb (is_outer_ack call) word) eqn:Seen.
  - apply existsb_exists in Seen as (command' & Occurs & Exact).
    now apply is_outer_ack_spec in Exact as ->.
  - assert (NoAck : ~ In (J.Lifecycle (D.Ack call)) word).
    { intros Occurs.
      assert (Found : existsb (is_outer_ack call) word = true).
      { apply existsb_exists. exists (J.Lifecycle (D.Ack call)).
        split; [exact Occurs|now apply is_outer_ack_spec]. }
      congruence. }
    pose proof (accepted_prefix_preserves_unacknowledged_call _ _ _ _ _
      Word NoAck Used Pending) as StillPending.
    destruct (pending_pin_blocks_cleanup _ _ _ _ StillPending Pin) as [NoClean NoFinish].
    destruct Retiring as [-> | ->]; congruence.
Qed.

End PinnedRebinding.

Print Assumptions PinnedRebinding.accepted_prefix_preserves_unacknowledged_call.
Print Assumptions PinnedRebinding.scoped_provider_admission_starts_an_exact_pin.
Print Assumptions PinnedRebinding.qualified_rebinding_keeps_the_old_call_and_pins.
Print Assumptions PinnedRebinding.retiring_a_captured_pin_requires_earlier_outer_ack.
