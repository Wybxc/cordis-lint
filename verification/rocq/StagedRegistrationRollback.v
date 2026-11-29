(** Physical token frame for the actual direct and joined replay.
    The frame ignores payload equality. A failing host action is observed
    through its journal and effect receipts, not inferred from source. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
Require DirectLifecycle DirectTableDomain DirectOwnership JointLifecycle JointDirectProjection.
Import ListNotations.

Module StagedRollback.
Module D := DirectLifecycle.DirectReplay.
Module O := DirectOwnership.Ownership.
Module T := DirectTableDomain.DirectTableKeys.
Module P := JointDirectProjection.DirectProjection.
Module J := JointLifecycle.JointReplay.

Definition journal_at (s : D.State) owner token : option D.Owned :=
  D.then_check (D.episode_at s owner) (fun row => D.get (D.journal row) token).

Definition grant (command : D.Command) : option (nat * nat) :=
  match command with
  | D.Own g token _ | D.OwnOrdered g token _ _ | D.StartupLease g _ _ token => Some (g, token)
  | _ => None
  end.

Lemma journal_when_episode_is_absent s owner token :
  D.episode_at s owner = None -> journal_at s owner token = None.
Proof. unfold journal_at. now intros ->. Qed.

Lemma journal_after_close s closing owner token :
  journal_at (D.close_batch s closing) owner token = journal_at s owner token.
Proof.
  unfold journal_at, D.episode_at.
  cbn [D.close_batch D.with_instances D.with_episodes D.episodes].
  rewrite O.lookup_map_values.
  destruct (D.get (D.episodes s) owner), (D.member owner closing); reflexivity.
Qed.

Lemma foreign_prepend_keeps_lookup {A} (table : D.Map A) added query (item : A) :
  added <> query -> D.get ((added, item) :: table) query = D.get table query.
Proof.
  intro Different. unfold D.get at 1. cbn [find fst].
  rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym Different)). reflexivity.
Qed.

Lemma own_prepend_lookup {A} (table : D.Map A) token (item : A) :
  D.get ((token, item) :: table) token = Some item.
Proof. unfold D.get at 1. cbn [find fst]. now rewrite Nat.eqb_refl. Qed.

Local Ltac reduce_episode_record :=
  cbn [D.with_instances D.with_episodes D.with_calls D.with_routing D.set_instance
    D.set_episode D.add_episode D.add_instance D.add_token D.add_call D.episodes].

Theorem accepted_direct_step_frames_other_journal_key s command after owner token :
  O.invariant s ->
  D.next s command = Some after ->
  grant command <> Some (owner, token) ->
  command <> D.Claim owner token ->
  journal_at after owner token = journal_at s owner token.
Proof.
  intros Exact Step NotGrant NotClaim. destruct command.
  all: try solve [
    apply D.atomic_close_checks_exact_tree in Step as [_ ->]; apply journal_after_close].
  all: T.expose_direct_write s Step.
  all: unfold journal_at, D.episode_at in *; reduce_episode_record.
  all: try reflexivity.
  all: try solve [
    rewrite O.drop_get;
    match goal with |- context [if ?g =? ?q then _ else _] =>
      destruct (g =? q) eqn:Equal; [apply Nat.eqb_eq in Equal; subst g|reflexivity]
    end;

    match goal with At : D.get (D.episodes ?before) ?query = Some ?row |- _ =>
      rewrite At; cbn [D.then_check];
      assert (D.journal row = []) as Empty by
        (unfold D.both_empty, D.journal_empty in Guard;
         rewrite !andb_true_iff in Guard;
         destruct Guard as [[[[_ [[Empty _] _]] _] _] _];
         now destruct (D.journal row));
      now rewrite Empty
    end].
  all: try (rewrite O.put_get;
    match goal with
    | |- context [if ?g =? ?q then _ else _] =>
      destruct (g =? q) eqn:Equal; [apply Nat.eqb_eq in Equal; try subst g|reflexivity]
    end).
  all: try solve [
    match goal with At : D.get (D.episodes ?before) ?query = Some _ |- _ => rewrite At end;
    cbn [D.then_check D.journal D.set_phase D.debit D.finish_frame D.provide
      D.allocate_child D.push_owned D.update_startup D.set_startup_queue D.set_journal
      D.request_retire];
    first [reflexivity|apply foreign_prepend_keeps_lookup; intro Same; subst; apply NotGrant; reflexivity] ].
  all: try solve [
    match goal with At : D.get (D.episodes ?before) ?query = Some _ |- _ => rewrite At end;
    cbn [D.then_check D.set_journal D.journal];
    match goal with
    | Head : D.journal _ = (?head, ?item) :: ?tail |- _ =>
        rewrite Head; symmetry; apply foreign_prepend_keeps_lookup;
        intro Same; subst;
        rewrite !andb_true_iff, Nat.eqb_eq in Guard;
        destruct Guard as [[_ _] Same]; subst; apply NotClaim; reflexivity
    end ].
  all: try solve [
    destruct (D.get (D.episodes s) owner) as [old|] eqn:At; [|reflexivity];
    pose proof (O.generation_history _ Exact _ _ At) as Present;
    apply D.member_spec in Present; rewrite !andb_true_iff in Guard;
    rewrite Present in Guard; intuition discriminate ].
Qed.


Lemma accepted_grant_checks_fresh_token s command after owner token :
  D.next s command = Some after ->
  grant command = Some (owner, token) ->
  ~ In token (D.used_tokens s).
Proof.
  intros Step Grant. destruct command; cbn [grant] in Grant; try discriminate.
  all: injection Grant as <- <-.
  all: T.expose_direct_write s Step.
  all: rewrite !andb_true_iff, !negb_true_iff, ?D.member_false_spec in Guard; tauto.
Qed.

Lemma accepted_history_is_exact s command after :
  D.next s command = Some after ->
  D.used_tokens after =
    match grant command with
    | Some (_, token) => token :: D.used_tokens s
    | None => D.used_tokens s
    end.
Proof.
  intro Step. destruct command;
    try solve [apply D.atomic_close_checks_exact_tree in Step as [_ ->]; reflexivity].
  all: T.expose_direct_write s Step.
  all: reflexivity.
Qed.

Lemma accepted_step_keeps_history s command after token :
  D.next s command = Some after ->
  In token (D.used_tokens s) -> In token (D.used_tokens after).
Proof.
  intro Step. rewrite (accepted_history_is_exact _ _ _ Step).
  destruct (grant command) as [[owner added]|]; cbn [In]; auto.
Qed.

Lemma accepted_claim_requires_its_physical_key s after owner token :
  D.next s (D.Claim owner token) = Some after ->
  exists item, journal_at s owner token = Some item.
Proof.
  intro Step. apply D.cleanup_claims_exact_journal_head in Step
    as (before & item & rest & At & _ & _ & Head & _).
  exists item. unfold journal_at. rewrite At. cbn [D.then_check].
  rewrite Head. apply own_prepend_lookup.
Qed.

Lemma claim_matches (command : D.Command) owner token :
  {command = D.Claim owner token} + {command <> D.Claim owner token}.
Proof.
  destruct command; try (right; discriminate).
  destruct (D.view_pair_eq (generation, token0) (owner, token)) as [Same|Other].
  - injection Same as -> ->. now left.
  - right. intro Eq. injection Eq as -> ->. apply Other. reflexivity.
Defined.

Definition grant_eq (a b : option (nat * nat)) : {a = b} + {a <> b}.
Proof. decide equality; apply D.view_pair_eq. Defined.

Definition journal_covered s :=
  forall owner token item, journal_at s owner token = Some item -> In token (D.used_tokens s).

Lemma direct_step_preserves_journal_coverage s command after :
  O.invariant s -> journal_covered s ->
  D.next s command = Some after -> journal_covered after.
Proof.
  intros Exact Covered Step owner token item Live.
  destruct (grant_eq (grant command) (Some (owner, token))) as [Grant|NoGrant].
  - rewrite (accepted_history_is_exact _ _ _ Step), Grant. now left.
  - apply (accepted_step_keeps_history _ _ _ _ Step).
    destruct (claim_matches command owner token) as [->|NoClaim].
    + destruct (accepted_claim_requires_its_physical_key _ _ _ _ Step) as (former & Previous).
      eapply Covered; exact Previous.
    + rewrite (accepted_direct_step_frames_other_journal_key _ _ _ _ _ Exact Step NoGrant NoClaim) in Live.
      eapply Covered; exact Live.
Qed.

Definition direct_word (word : list J.Command) :=
  flat_map (fun command =>
    match P.direct_label command with Some event => [event] | None => [] end) word.

Theorem accepted_joint_word_projects_direct_journal before word after :
  J.AcceptedTrace before word after ->
  D.run_checked (J.direct before) (direct_word word) = Some (J.direct after).
Proof.
  induction 1 as [s|s command rest middle after Step Trace IH]; [reflexivity|].
  apply P.combined_step_keeps_exact_direct_state in Step.
  cbn [direct_word flat_map]. destruct (P.direct_label command) as [event|]; cbn [P.labeled_step] in Step.
  - cbn [app D.run_checked]. now rewrite Step.
  - now rewrite <- Step.
Qed.


Lemma accepted_step_keeps_spent_token_out_of_a_journal s command after owner token :
  O.invariant s -> D.next s command = Some after ->
  In token (D.used_tokens s) -> journal_at s owner token = None ->
  journal_at after owner token = None.
Proof.
  intros Exact Step Used Absent.
  assert (NoGrant : grant command <> Some (owner, token)).
  { intros Grant. exact (accepted_grant_checks_fresh_token _ _ _ _ _ Step Grant Used). }
  destruct (claim_matches command owner token) as [->|NoClaim].
  - destruct (accepted_claim_requires_its_physical_key _ _ _ _ Step) as (item & At).
    congruence.
  - rewrite (accepted_direct_step_frames_other_journal_key _ _ _ _ _ Exact Step NoGrant NoClaim).
    exact Absent.
Qed.

Definition confined s owner token :=
  In token (D.used_tokens s) /\
  forall other, other <> owner -> journal_at s other token = None.

Lemma accepted_own_writes_only_its_exact_physical_key s after owner token item :
  O.invariant s -> journal_covered s ->
  D.next s (D.Own owner token item) = Some after ->
  confined after owner token /\ journal_at after owner token = Some item.
Proof.
  intros Exact Covered Step.
  pose proof Step as History.
  apply D.own_records_exact_binding_and_fresh_token in Step
    as (episode & Earlier & Fresh & Binding & Owned).
  split.
  - split.
    + rewrite (accepted_history_is_exact _ _ _ History). now left.
    + intros other Foreign.
      rewrite (accepted_direct_step_frames_other_journal_key _ _ _ _ _ Exact History);
        [|intro Eq; cbn [grant] in Eq; apply Foreign; congruence|discriminate].
      destruct (journal_at s other token) as [earlier|] eqn:At; [|reflexivity].
      exfalso. apply Fresh. eapply Covered; exact At.
  - unfold journal_at. rewrite Owned. cbn [D.then_check D.push_owned D.journal].
    apply own_prepend_lookup.
Qed.

(** Acceptance may interleave arbitrary other owners and actual route actions.
    Passing through a foreign step cannot create a second owner of the token. *)
Lemma accepted_run_preserves_token_confinement s word after owner token :
  O.invariant s -> confined s owner token ->
  D.run_checked s word = Some after -> confined after owner token.
Proof.
  revert s. induction word as [|command rest IH]; intros s Exact [Used Foreign] Run;
    cbn [D.run_checked] in Run.
  - injection Run as <-. now split.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run. apply (IH middle); [| |exact Run].
    + eapply O.accepted_step_preserves_exact_ownership; eassumption.
    + split; [eapply accepted_step_keeps_history; eassumption|].
      intros other Apart. eapply accepted_step_keeps_spent_token_out_of_a_journal;
        [exact Exact|exact Step|exact Used|now apply Foreign].
Qed.

Lemma accepted_run_without_exact_claim_frames_entry s word after owner token :
  O.invariant s -> In token (D.used_tokens s) ->
  D.run_checked s word = Some after -> ~ In (D.Claim owner token) word ->
  journal_at after owner token = journal_at s owner token.
Proof.
  revert s. induction word as [|command rest IH]; intros s Exact Used Run NoClaims;
    cbn [D.run_checked] in Run.
  - now injection Run as <-.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run.
    rewrite (IH middle).
    + apply (accepted_direct_step_frames_other_journal_key _ _ _ _ _ Exact Step).
      * intros Grant. exact (accepted_grant_checks_fresh_token _ _ _ _ _ Step Grant Used).
      * intro Eq. apply NoClaims. now left.
    + eapply O.accepted_step_preserves_exact_ownership; eassumption.
    + eapply accepted_step_keeps_history; eassumption.
    + exact Run.
    + intro Found. apply NoClaims. now right.
Qed.

Lemma accepted_run_keeps_absence_of_spent_token s word after token :
  O.invariant s -> In token (D.used_tokens s) ->
  (forall owner, journal_at s owner token = None) ->
  D.run_checked s word = Some after ->
  In token (D.used_tokens after) /\ forall owner, journal_at after owner token = None.
Proof.
  revert s. induction word as [|command rest IH]; intros s Exact Used Empty Run;
    cbn [D.run_checked] in Run.
  - injection Run as <-. auto.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run. apply (IH middle); [| | |exact Run].
    + eapply O.accepted_step_preserves_exact_ownership; eassumption.
    + eapply accepted_step_keeps_history; eassumption.
    + intros owner. eapply accepted_step_keeps_spent_token_out_of_a_journal; eauto.
Qed.

Lemma claims_in_word owner token word :
  {In (D.Claim owner token) word} + {~ In (D.Claim owner token) word}.
Proof.
  induction word as [|command rest [InTail|Missing]]; cbn [In].
  - now right.
  - now left; right.
  - destruct (claim_matches command owner token); [now left; left|intuition].
Defined.

Lemma completed_owner_must_have_claimed_exact_entry s word ready finished owner token item :
  O.invariant s -> In token (D.used_tokens s) ->
  journal_at s owner token = Some item -> D.run_checked s word = Some ready ->
  D.next ready (D.Finish owner) = Some finished ->
  In (D.Claim owner token) word.
Proof.
  intros Exact Used At Run Finish.
  destruct (claims_in_word owner token word) as [Included|Missing].
  - exact Included.
  - exfalso. pose proof (accepted_run_without_exact_claim_frames_entry _ _ _ _ _ Exact Used Run Missing)
      as Frame.
    apply D.finish_removes_only_unheld_empty_generation in Finish
      as (episode & Ready & _ & Empty & _).
    rewrite At in Frame. unfold journal_at in Frame. rewrite Ready in Frame.
    cbn [D.then_check] in Frame. rewrite Empty in Frame. discriminate.
Qed.



Definition claimed_at s owner := D.then_check (D.episode_at s owner) D.claimed.

Lemma accepted_claim_sets_exact_slot s after owner token :
  D.next s (D.Claim owner token) = Some after ->
  claimed_at after owner = Some token.
Proof.
  intro Step. apply D.cleanup_claims_exact_journal_head in Step
    as (before & item & rest & _ & _ & _ & _ & Claimed).
  unfold claimed_at. now rewrite Claimed.
Qed.

Lemma accepted_step_retains_inflight_token s command after owner token :
  O.invariant s -> D.next s command = Some after ->
  claimed_at s owner = Some token ->
  command <> D.Undo owner token ->
  claimed_at after owner = Some token.
Proof.
  intros Exact Step Current NotUndo. destruct command.
  all: try solve [
    apply D.atomic_close_checks_exact_tree in Step as [_ ->];
    unfold claimed_at, D.episode_at in *;
    cbn [D.close_batch D.with_instances D.with_episodes D.episodes];
    rewrite O.lookup_map_values;
    destruct (D.get (D.episodes s) owner), (D.member owner _); exact Current].
  all: T.expose_direct_write s Step.
  all: unfold claimed_at, D.episode_at in *; reduce_episode_record.
  all: try exact Current.
  all: try solve [
    rewrite O.drop_get;
    match goal with |- context [if ?g =? ?q then _ else _] =>
      destruct (g =? q) eqn:Equal;
        [apply Nat.eqb_eq in Equal; subst g|exact Current]
    end;
    match goal with At : D.get (D.episodes ?before) ?query = Some ?row |- _ =>
      rewrite At in Current; cbn [D.then_check] in Current;
      unfold D.both_empty, D.journal_empty, D.no_claim in Guard;
      rewrite !andb_true_iff in Guard;
      destruct Guard as [[[[_ [[_ NoClaim] _]] _] _] _];
      now rewrite Current in NoClaim
    end].
  all: rewrite O.put_get;
    match goal with |- context [if ?g =? ?q then _ else _] =>
      destruct (g =? q) eqn:Equal;
        [apply Nat.eqb_eq in Equal; try subst g|exact Current]
    end.
  all: try solve [
    match goal with At : D.get (D.episodes ?before) ?query = Some _ |- _ => rewrite At in Current end;
    cbn [D.then_check D.claimed D.set_phase D.debit D.finish_frame D.provide
      D.allocate_child D.push_owned D.update_startup D.set_startup_queue D.request_retire];
    exact Current ].
  all: try solve [
    destruct (D.get (D.episodes s) owner) as [old|] eqn:At; [|discriminate];
    pose proof (O.generation_history _ Exact _ _ At) as Present;
    apply D.member_spec in Present; rewrite !andb_true_iff in Guard;
    rewrite Present in Guard; intuition discriminate ].
  all: match goal with
    | At : D.get (D.episodes ?before) ?query = Some _ |- _ =>
        rewrite At in Current; cbn [D.then_check] in Current
    end.
  - unfold D.no_claim in Guard. rewrite Current in Guard.
    rewrite !andb_true_iff in Guard. intuition discriminate.
  - rewrite andb_true_iff, Nat.eqb_eq in Guard.
    destruct Guard as [_ ->].
    match goal with
    | At : D.claimed _ = Some ?previous |- _ =>
        assert (previous = token) by congruence; subst previous
    end.
    exfalso. apply NotUndo. reflexivity.
Qed.

Lemma undo_matches (command : D.Command) owner token :
  {command = D.Undo owner token} + {command <> D.Undo owner token}.
Proof.
  destruct command; try (right; discriminate).
  destruct (D.view_pair_eq (generation, token0) (owner, token)) as [Same|Other].
  - injection Same as -> ->. now left.
  - right. intro Eq. injection Eq as -> ->. apply Other. reflexivity.
Defined.

Lemma in_flight_must_undo_before_finish s word ready finished owner token :
  O.invariant s -> claimed_at s owner = Some token ->
  D.run_checked s word = Some ready ->
  D.next ready (D.Finish owner) = Some finished ->
  In (D.Undo owner token) word.
Proof.
  revert s. induction word as [|command tail IH]; intros s Exact Claimed Run Finish;
    cbn [D.run_checked] in Run.
  - injection Run as <-.
    apply D.finish_removes_only_unheld_empty_generation in Finish as (e & Found & _ & _ & Free & _).
    unfold claimed_at in Claimed. rewrite Found in Claimed. cbn [D.then_check] in Claimed.
    congruence.
  - destruct (undo_matches command owner token) as [->|Other]; [now left|].
    destruct (D.next s command) as [mid|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run. right. eapply IH; [| |exact Run|exact Finish].
    + eapply O.accepted_step_preserves_exact_ownership; eassumption.
    + eapply accepted_step_retains_inflight_token; eassumption.
Qed.

Lemma run_checked_app_split s prefix tail ready :
  D.run_checked s (prefix ++ tail) = Some ready ->
  exists middle, D.run_checked s prefix = Some middle /\ D.run_checked middle tail = Some ready.
Proof.
  revert s. induction prefix as [|command prefix IH]; intros s Run; [exists s; auto|].
  cbn [app D.run_checked] in *. destruct (D.next s command) as [mid|]; [apply IH, Run|discriminate].
Qed.

Theorem completed_owner_has_claim_followed_by_undo s word ready finished owner token item :
  O.invariant s -> In token (D.used_tokens s) ->
  journal_at s owner token = Some item -> D.run_checked s word = Some ready ->
  D.next ready (D.Finish owner) = Some finished ->
  exists before_claim before_undo rest,
    word = before_claim ++ D.Claim owner token :: before_undo ++ D.Undo owner token :: rest.
Proof.
  intros Exact Used At Run Finish.
  pose proof (completed_owner_must_have_claimed_exact_entry _ _ _ _ _ _ _ Exact Used At Run Finish) as Claim.
  apply in_split in Claim as (before_claim & after_claim & Eq). subst word.
  apply run_checked_app_split in Run as (middle & Earlier & Later).
  cbn [D.run_checked] in Later.
  destruct (D.next middle (D.Claim owner token)) as [claimed|] eqn:Step; [|discriminate].
  cbn [D.then_check] in Later.
  assert (ClaimedExact : O.invariant claimed).
  { apply O.accepted_step_preserves_exact_ownership with (s := middle) (command := D.Claim owner token);
      [exact Step|eapply O.accepted_run_preserves_exact_ownership; eassumption]. }
  pose proof (in_flight_must_undo_before_finish _ _ _ _ _ _ ClaimedExact
    (accepted_claim_sets_exact_slot _ _ _ _ Step) Later Finish) as Undo.
  apply in_split in Undo as (before_undo & rest & ->).
  eauto.
Qed.

Lemma get_none_excludes_pair {A} (table : D.Map A) key value :
  D.get table key = None -> ~ In (key, value) table.
Proof.
  induction table as [|[other item] rest IH]; [simpl; tauto|].
  unfold D.get at 1. cbn [find fst].
  destruct (key =? other) eqn:Same; [discriminate|].
  intro Empty. apply IH in Empty. intros [Eq|Listed]; [|contradiction].
  injection Eq as -> _. now rewrite Nat.eqb_refl in Same.
Qed.

Lemma unique_key_membership_is_lookup {A} (table : D.Map A) key (item : A) :
  T.unique_keys table -> In (key, item) table -> D.get table key = Some item.
Proof.
  unfold T.unique_keys. induction table as [|[other value] rest IH]; [intros _ Missing; contradiction|].
  intros Unique [Eq|Tail].
  - injection Eq as <- <-. apply own_prepend_lookup.
  - inversion Unique as [|k keys Fresh TailUnique]; subst k keys.
    rewrite foreign_prepend_keeps_lookup; [now apply IH|].
    intro Same. apply Fresh. rewrite Same. exact (in_map fst _ _ Tail).
Qed.

Lemma eligible_entry_requires_live_journal_token s req slot entry rank :
  T.unique_keys (D.episodes s) ->
  In (entry, rank) (D.eligible_registrations s req slot) ->
  journal_at s (D.registered_owner (D.admitted_registration entry))
      (D.registered_token (D.admitted_registration entry)) <> None.
Proof.
  intros Unique Listed. apply D.eligible_registration_matches_live_pins_and_position in Listed
    as (episode & item & Episode & Cell & _).
  apply unique_key_membership_is_lookup in Episode; [|exact Unique].
  unfold journal_at, D.episode_at. rewrite Episode. cbn [D.then_check].
  intro Missing. exact (get_none_excludes_pair _ _ _ Missing Cell).
Qed.

Lemma any_output_registration_is_eligible s req slot decision chosen entry :
  D.choose_routed_registrations s req slot = (decision, chosen) ->
  In entry chosen ->
  exists rank, In (entry, rank) (D.eligible_registrations s req slot).
Proof.
  unfold D.choose_routed_registrations.
  set (eligible := D.eligible_registrations s req slot).
  destruct (D.route_mode req).
  - cbn [D.choose_registrations].
    destruct (ScopedSelection.top eligible) as [|[entry0 rank] [|other tail]] eqn:Top;
      intros Exact Listed; inversion Exact; subst; cbn [In] in Listed; try contradiction.
    destruct Listed as [->|[]]. exists rank.
    assert (Ranked : In (entry, rank) (ScopedSelection.top eligible)) by (rewrite Top; now left).
    unfold ScopedSelection.top, ScopedSelection.top_at in Ranked.
    now apply filter_In in Ranked as [Listed _].
  - destruct eligible as [|first tail]; cbn [D.choose_registrations]; intros Exact Listed;
      inversion Exact; subst; try contradiction.
    change (In entry (map fst (first :: tail))) in Listed.

    apply in_map_iff in Listed as ([admission rank] & Eq & Found).
    cbn [fst] in Eq. subst admission. now exists rank.
  - unfold D.choose_middleware.
    destruct (D.attach_order_keys (D.order_keys (D.routing_state s)) eligible)
      as [[|first tail]|] eqn:Attached; intros Exact Listed;
      try solve [inversion Exact; subst; contradiction].
    destruct (D.O.distinct (map snd (first :: tail))); [|inversion Exact; subst; contradiction].
    injection Exact as _ <-.
    pose proof (D.O.ordered_receipts_preserve_bag snd (first :: tail)) as Inventory.
    apply in_map_iff in Listed as ([admission [rank key]] & Eq & Member).
    cbn [fst] in Eq. subst admission.
    apply (Permutation_in _ Inventory) in Member.
    apply D.attach_order_keys_input in Attached as [Plain _].
    exists rank. rewrite <- Plain.
    apply in_map_iff. exists (entry, (rank, key)). auto.
Qed.

Theorem accepted_select_excludes_any_absent_token s after request slot decision reported token :
  T.unique_keys (D.episodes s) ->
  (forall owner, journal_at s owner token = None) ->
  D.next s (D.Select request slot decision reported) = Some after ->
  ~ In token reported.
Proof.
  intros Unique Absent Accepted Listed.
  apply D.selected_admission_batch_is_exact in Accepted as (req & chosen & _ & Selected & -> & _).
  unfold D.admission_tokens in Listed.
  apply in_map_iff in Listed as (entry & Token & InBatch).
  apply (any_output_registration_is_eligible _ _ _ _ _ _ Selected) in InBatch as [rank Eligible].
  apply (eligible_entry_requires_live_journal_token _ _ _ _ _ Unique) in Eligible.
  rewrite Token in Eligible. exact (Eligible (Absent _)).
Qed.

Lemma accepted_joint_step_keeps_journal_invariants s command after :
  J.next s command = Some after ->
  O.invariant (J.direct s) -> journal_covered (J.direct s) -> T.unique_keys (D.episodes (J.direct s)) ->
  O.invariant (J.direct after) /\ journal_covered (J.direct after) /\ T.unique_keys (D.episodes (J.direct after)).
Proof.
  intros Step Own Covered Unique.
  apply P.combined_step_keeps_exact_direct_state in Step.
  destruct (P.direct_label command) as [event|]; cbn [P.labeled_step] in Step.
  - split; [eapply O.accepted_step_preserves_exact_ownership; eassumption|].
    split; [eapply direct_step_preserves_journal_coverage; eassumption|].
    (* The episode uniqueness projection is independent of the instance table. *)
    destruct event; try solve [
      apply D.atomic_close_checks_exact_tree in Step as [_ ->];
      unfold D.close_batch, T.unique_keys in *;
      cbn [D.with_instances D.with_episodes D.episodes];
      now rewrite T.bulk_update_keeps_keys].
    all: T.expose_direct_write (J.direct s) Step.
    all: reduce_episode_record.
    all: solve [assumption|now apply T.put_preserves_keys|now apply T.drop_preserves_keys].
  - rewrite Step. auto.
Qed.

Lemma accepted_joint_trace_keeps_journal_invariants s word after :
  J.AcceptedTrace s word after ->
  O.invariant (J.direct s) -> journal_covered (J.direct s) -> T.unique_keys (D.episodes (J.direct s)) ->
  O.invariant (J.direct after) /\ journal_covered (J.direct after) /\ T.unique_keys (D.episodes (J.direct after)).
Proof.
  induction 1 as [s|s command rest mid after Step Trace IH]; [auto|].
  intros Own Covered Unique.
  destruct (accepted_joint_step_keeps_journal_invariants _ _ _ Step Own Covered Unique)
    as (MidOwn & MidCovered & MidUnique).
  now apply IH.
Qed.

Lemma accepted_joint_prefix_has_journal_invariants word last :
  J.AcceptedTrace J.initial word last ->
  O.invariant (J.direct last) /\ journal_covered (J.direct last) /\ T.unique_keys (D.episodes (J.direct last)).
Proof.
  intro Trace. eapply accepted_joint_trace_keeps_journal_invariants; [exact Trace| | |].
  - apply O.accepted_run_has_exact_ownership with (word := []). reflexivity.
  - intros g t item. discriminate.
  - constructor.
Qed.

(** A finite, observed finish requires an exact Claim followed by Undo,
    even with arbitrary accepted commands between stage and finish.
    After finish the token cannot recur in a journal or selected batch. *)
Theorem staged_registration_rollback_is_permanent
    history s staged rollback ready finished later last owner token item :
  J.AcceptedTrace J.initial history s ->
  J.next s (J.Lifecycle (D.Own owner token item)) = Some staged ->
  J.AcceptedTrace staged rollback ready ->
  J.next ready (J.Lifecycle (D.Finish owner)) = Some finished ->
  J.AcceptedTrace finished later last ->
  (exists before_claim before_undo rest,
    direct_word rollback =
      before_claim ++ D.Claim owner token :: before_undo ++ D.Undo owner token :: rest) /\
  In token (D.used_tokens (J.direct last)) /\
  (forall g, journal_at (J.direct last) g token = None) /\
  (forall sel req slot decision reported,
    J.next last (J.Lifecycle (D.Select req slot decision reported)) = Some sel ->
    ~ In token reported).
Proof.
  intros History Own Rollback Finish Later.
  destruct (accepted_joint_prefix_has_journal_invariants _ _ History)
    as (Exact & Covered & Unique).
  destruct (accepted_joint_step_keeps_journal_invariants _ _ _ Own Exact Covered Unique)
    as (StagedExact & StagedCovered & StagedUnique).
  destruct (accepted_joint_trace_keeps_journal_invariants _ _ _ Rollback StagedExact StagedCovered StagedUnique)
    as (ReadyExact & ReadyCovered & ReadyUnique).
  destruct (accepted_joint_step_keeps_journal_invariants _ _ _ Finish ReadyExact ReadyCovered ReadyUnique)
    as (FinishedExact & FinishedCovered & FinishedUnique).
  destruct (accepted_joint_trace_keeps_journal_invariants _ _ _ Later FinishedExact FinishedCovered FinishedUnique)
    as (_ & _ & LastUnique).
  apply P.combined_step_keeps_exact_direct_state in Own.
  apply P.combined_step_keeps_exact_direct_state in Finish.
  cbn [P.direct_label J.plain_command P.labeled_step] in Own, Finish.
  destruct (accepted_own_writes_only_its_exact_physical_key _ _ _ _ _ Exact Covered Own)
    as (StagedConfined & Owned).
  pose proof (accepted_joint_word_projects_direct_journal _ _ _ Rollback) as Steps.
  pose proof (accepted_run_preserves_token_confinement _ _ _ _ _ StagedExact StagedConfined Steps)
    as [ReadyUsed OtherOwners].
  assert (Cleanup : exists before_claim before_undo rest, direct_word rollback =
    before_claim ++ D.Claim owner token :: before_undo ++ D.Undo owner token :: rest).
  { eapply completed_owner_has_claim_followed_by_undo;
      [exact StagedExact|exact (proj1 StagedConfined)|exact Owned|exact Steps|exact Finish]. }
  assert (Empty : forall g, journal_at (J.direct finished) g token = None).
  { intros g. destruct (Nat.eq_dec g owner) as [->|Foreign].
    - apply D.finish_removes_only_unheld_empty_generation in Finish
      as (e & _ & _ & _ & _ & _ & _ & _ & Gone).
      now apply journal_when_episode_is_absent.
    - eapply accepted_step_keeps_spent_token_out_of_a_journal;
        [exact ReadyExact|exact Finish|exact ReadyUsed|now apply OtherOwners]. }
  pose proof (accepted_joint_word_projects_direct_journal _ _ _ Later) as Continuation.
  pose proof (accepted_step_keeps_history _ _ _ _ Finish ReadyUsed) as FinishedUsed.
  destruct (accepted_run_keeps_absence_of_spent_token _ _ _ _ FinishedExact FinishedUsed Empty Continuation)
    as (Used & Absent).
  repeat split; try assumption.
  intros sel req slot decision reported Select.
  apply P.combined_step_keeps_exact_direct_state in Select.
  cbn [P.direct_label J.plain_command P.labeled_step] in Select.
  eapply accepted_select_excludes_any_absent_token; eassumption.
Qed.

(** The unrelated row may have the same semantic payload as the failed
    contribution. Its physical token determines its own cleanup obligation. *)
Theorem accepted_joint_trace_frames_unclaimed_foreign_entry history s word after owner token item :
  J.AcceptedTrace J.initial history s ->
  J.AcceptedTrace s word after ->
  journal_at (J.direct s) owner token = Some item ->
  ~ In (D.Claim owner token) (direct_word word) ->
  journal_at (J.direct after) owner token = Some item.
Proof.
  intros History Accepted At NotClaim.
  destruct (accepted_joint_prefix_has_journal_invariants _ _ History) as (Own & Covered & _).
  pose proof (Covered owner token item At) as Used.
  rewrite (accepted_run_without_exact_claim_frames_entry _ _ _ _ _ Own Used
    (accepted_joint_word_projects_direct_journal _ _ _ Accepted) NotClaim).
  exact At.
Qed.

End StagedRollback.

Print Assumptions StagedRollback.accepted_direct_step_frames_other_journal_key.
Print Assumptions StagedRollback.accepted_joint_word_projects_direct_journal.
Print Assumptions StagedRollback.accepted_select_excludes_any_absent_token.
Print Assumptions StagedRollback.completed_owner_has_claim_followed_by_undo.
Print Assumptions StagedRollback.staged_registration_rollback_is_permanent.
Print Assumptions StagedRollback.accepted_joint_trace_frames_unclaimed_foreign_entry.
