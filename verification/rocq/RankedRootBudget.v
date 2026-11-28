(** Quantitative bounds for root starts on accepted direct words. Each
    pair of consecutive begins of the same root uses its own disjoint gap. *)
From Stdlib Require Import List Bool PeanoNat Lia Wf_nat.
Require DirectLifecycle DirectOwnership DirectTableDomain RankedRootViews DirectCandidateStep
  RankedRootAttempt RootAttemptCause DirectCandidateCausality DirectAttemptFrames.
Import ListNotations.

Module RootBudget.
Module D := DirectLifecycle.DirectReplay.
Module O := DirectOwnership.Ownership.
Module K := DirectTableDomain.DirectTableKeys.
Module F := RankedRootViews.RootViewRank.
Module S := DirectCandidateStep.CandidateStep.

Definition own_begin i command :=
  match command with D.Begin actor _ _ => actor =? i | _ => false end.
Definition own_restart i command :=
  match command with D.Request actor D.Restart => actor =? i | _ => false end.
Definition root_begins i word := length (filter (own_begin i) word).
Definition root_restarts i word := length (filter (own_restart i) word).

Definition lower_active_source (rank : nat -> nat) limit s generation :=
  match D.episode_at s generation with
  | None => false
  | Some e => D.active e &&
    match D.instance_of s e with
    | None => false
    | Some owner => rank (D.component owner) <? limit
    end
  end.

Definition lower_visibility (rank : nat -> nat) limit from command after :=
  match command with
  | D.Publish generation => lower_active_source rank limit after generation
  | D.Close _ members => existsb (lower_active_source rank limit from) members
  | _ => false
  end.

Definition indicator (value : bool) := if value then 1 else 0.

Fixpoint count_steps (test : D.State -> D.Command -> D.State -> bool) s word :=
  match word with
  | [] => 0
  | command :: rest =>
      match D.next s command with
      | None => 0
      | Some after => indicator (test s command after) + count_steps test after rest
      end
  end.

Definition root_charge rank limit i from command after :=
  own_restart i command || lower_visibility rank limit from command after.

Lemma count_steps_app test s prefix after suffix :
  D.run_checked s prefix = Some after ->
  count_steps test s (prefix ++ suffix) = count_steps test s prefix + count_steps test after suffix.
Proof.
  revert s. induction prefix as [|command rest IH]; intros s Prefix.
  - cbn [D.run_checked] in Prefix. now injection Prefix as <-.
  - cbn [app D.run_checked count_steps] in *. destruct (D.next s command) as [middle|]; [|discriminate].
    cbn [D.then_check] in Prefix. rewrite (IH _ Prefix). lia.
Qed.

Lemma label_cost_matches_filter test s word after :
  D.run_checked s word = Some after ->
  count_steps (fun _ command _ => test command) s word = length (filter test word).
Proof.
  revert s. induction word as [|command rest IH]; intros s Run; [reflexivity|].
  cbn [D.run_checked count_steps filter] in *. destruct (D.next s command) as [middle|]; [|discriminate].
  cbn [D.then_check] in Run. rewrite (IH _ Run).
  now destruct (test command).
Qed.

Lemma sum_count_steps_disjoint earlier later s word after :
  D.run_checked s word = Some after ->
  (forall from command to, earlier from command to = true -> later from command to = false) ->
  count_steps (fun from command to => earlier from command to || later from command to) s word =
    count_steps earlier s word + count_steps later s word.
Proof.
  revert s. induction word as [|command rest IH]; intros s Run Apart; [reflexivity|].
  cbn [D.run_checked count_steps] in *. destruct (D.next s command) as [middle|]; [|discriminate].
  cbn [D.then_check] in Run. rewrite (IH _ Run Apart).
  destruct (earlier s command middle) eqn:Hit; cbn [orb indicator].
  - rewrite (Apart _ _ _ Hit). cbn [indicator]. lia.
  - lia.
Qed.

Lemma root_charge_matches_restart_and_visibility rank limit i s word after :
  D.run_checked s word = Some after ->
  count_steps (root_charge rank limit i) s word =
    root_restarts i word + count_steps (lower_visibility rank limit) s word.
Proof.
  intro Run. unfold root_charge, root_restarts.
  rewrite (sum_count_steps_disjoint _ _ _ _ _ Run).
  - now rewrite (label_cost_matches_filter _ _ _ _ Run).
  - destruct command; cbn [own_restart lower_visibility]; try discriminate.
    destruct request; reflexivity.
Qed.

Lemma matching_begin i command :
  own_begin i command = true -> exists g v, command = D.Begin i g v.
Proof.
  destruct command; cbn [own_begin]; try discriminate.
  intro Same. apply Nat.eqb_eq in Same as ->. eauto.
Qed.

Lemma no_begin_iff_unmatched i command :
  own_begin i command = false -> forall g v, command <> D.Begin i g v.
Proof. intros Not g v ->. cbn [own_begin] in Not. now rewrite Nat.eqb_refl in Not. Qed.

Lemma first_matching_begin i word :
  root_begins i word = 0 \/
  exists prefix g v suffix,
    word = prefix ++ D.Begin i g v :: suffix /\
    Forall (fun command => own_begin i command = false) prefix.
Proof.
  induction word as [|command tail IH]; [now left|].
  destruct (own_begin i command) eqn:Match.
  - apply matching_begin in Match as (g & v & ->). right. exists [], g, v, tail. auto.
  - destruct IH as [None|(prefix & g & v & suffix & Word & Earlier)].
    + left. unfold root_begins in *. cbn [filter]. now rewrite Match.
    + right. exists (command :: prefix), g, v, suffix. cbn [app]. now rewrite <- Word; split; [|constructor].
Qed.

Lemma begins_decompose_at_first i prefix g v suffix :
  Forall (fun command => own_begin i command = false) prefix ->
  root_begins i (prefix ++ D.Begin i g v :: suffix) = S (root_begins i suffix).
Proof.
  intro Earlier. induction Earlier as [|command tail NotBegin _ IH].
  - unfold root_begins. cbn [app filter own_begin]. now rewrite Nat.eqb_refl.
  - unfold root_begins in *. cbn [app filter]. now rewrite NotBegin.
Qed.

Lemma lower_candidate_has_lower_active_source s rank consumer name generation priority :
  K.unique_keys (D.episodes s) ->
  In (generation, priority) (D.candidates s name) ->
  DirectCandidateCausality.CandidateCausality.ranked_source s rank consumer generation ->
  lower_active_source rank (rank (D.component consumer)) s generation = true.
Proof.
  intros Unique Candidate (e & owner & Episode & Owned & Lower).
  apply S.candidate_membership_uses_lookup in Candidate; [|exact Unique].
  unfold S.lookup_candidate in Candidate. rewrite Episode in Candidate.
  cbn [D.then_check] in Candidate.
  apply F.candidate_has_public_export in Candidate as (_ & _ & _ & _ & _ & _ & Active & _).
  unfold lower_active_source. rewrite Episode, Active, Owned. cbn [andb]. now apply Nat.ltb_lt.
Qed.

Lemma such_cut_has_cost before command after rank consumer name generation priority :
  K.unique_keys (D.episodes before) -> K.unique_keys (D.episodes after) ->
  DirectCandidateCausality.CandidateCausality.public_cut_for before command after rank consumer name generation priority ->
  lower_visibility rank (rank (D.component consumer)) before command after = true.
Proof.
  intros Before After [(_ & Listed & Publish & Source)| (Listed & _ & Close & Source)].
  - destruct command; cbn [S.publishes] in Publish; try contradiction. subst generation.
    cbn [lower_visibility]. eapply lower_candidate_has_lower_active_source; eassumption.
  - destruct command; cbn [S.closes] in Close; try contradiction. cbn [lower_visibility].
    apply existsb_exists. exists generation. split; [exact Close|].
    eapply lower_candidate_has_lower_active_source; eassumption.
Qed.

Lemma accepted_in_word_splits s word last command :
  D.run_checked s word = Some last -> In command word ->
  exists prefix before after suffix,
    word = prefix ++ command :: suffix /\
    D.run_checked s prefix = Some before /\
    D.next before command = Some after /\
    D.run_checked after suffix = Some last.
Proof.
  revert s. induction word as [|first rest IH]; intros s Run Listed; [contradiction|].
  cbn [D.run_checked In] in *. destruct (D.next s first) as [middle|] eqn:Step; [|discriminate].
  cbn [D.then_check] in Run. destruct Listed as [<-|Tail].
  - exists [], s, middle, rest. auto.
  - destruct (IH _ Run Tail) as (prefix & before & after & suffix & Word & Prefix & Next & Suffix).
    exists (first :: prefix), before, after, suffix.
    repeat split; try assumption; [cbn [app]; now rewrite Word|cbn [D.run_checked]; now rewrite Step].
Qed.

Lemma charged_cut_occurs_in_gap rank limit id s gap previous command next prefix suffix :
  gap = prefix ++ command :: suffix ->
  D.run_checked s prefix = Some previous ->
  D.next previous command = Some next ->
  root_charge rank limit id previous command next = true ->
  0 < count_steps (root_charge rank limit id) s gap.
Proof.
  intros -> Prefix Step Charge. rewrite (count_steps_app _ _ _ _ _ Prefix).
  cbn [count_steps]. rewrite Step, Charge. cbn [indicator]. lia.
Qed.

Lemma accepted_root_gap_spends_charge
    history s first middle after i root slot old_generation new_generation old_view new_view gap table rank :
  D.run_checked D.initial history = Some s ->
  D.get (D.instances s) i = Some root -> D.placement root = D.AtRoot slot ->
  D.next s (D.Begin i old_generation old_view) = Some first ->
  D.run_checked first gap = Some middle ->
  Forall (fun command => own_begin i command = false) gap ->
  D.next middle (D.Begin i new_generation new_view) = Some after ->
  K.subtable (D.declarations middle) table -> F.rank_edge table rank ->
  0 < count_steps (root_charge rank (rank (D.component root)) i) first gap.
Proof.
  intros History Located Root Begin Gap NoBegin Again Table Rank.
  assert (NoOther : Forall (fun command => forall g v, command <> D.Begin i g v) gap).
  { eapply Forall_impl; [|exact NoBegin]. intros command Not. now apply no_begin_iff_unmatched. }
  destruct (RankedRootAttempt.RankedAttempt.successive_ranked_root_begins_charge_a_real_transition _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    History Located Root Begin Gap NoOther Again Table Rank)
    as [Restart|(dep & declaration & prefix & command & suffix & before & next & generation & priority &
      _ & _ & _ & Word & Prefix & Step & _ & Cut)].
  - destruct (accepted_in_word_splits _ _ _ _ Gap Restart)
      as (prefix & before & next & suffix & Word & Prefix & Step & _).
    eapply charged_cut_occurs_in_gap; try eassumption. unfold root_charge. cbn [own_restart]. now rewrite Nat.eqb_refl.
  - assert (FirstAccepted : D.run_checked s [D.Begin i old_generation old_view] = Some first).
    { cbn [D.run_checked]. now rewrite Begin. }
    pose proof (O.accepted_run_append _ _ _ _ _ History FirstAccepted) as FirstReachable.
    pose proof (O.accepted_run_append _ _ _ _ _ FirstReachable Prefix) as BeforeReachable.
    pose proof (K.accepted_run_has_unique_keys _ _ BeforeReachable) as [BeforeInstances BeforeEpisodes].
    pose proof (K.accepted_step_preserves_keys _ _ _ Step BeforeInstances BeforeEpisodes) as [_ NextUnique].
    eapply charged_cut_occurs_in_gap; try eassumption.
    unfold root_charge. apply orb_true_iff. right. eapply such_cut_has_cost; eassumption.
Qed.

Lemma accepted_prefix_splits s prefix suffix last :
  D.run_checked s (prefix ++ suffix) = Some last ->
  exists middle, D.run_checked s prefix = Some middle /\ D.run_checked middle suffix = Some last.
Proof.
  revert s. induction prefix as [|command rest IH]; intros s Run.
  - exists s. cbn [app D.run_checked] in *. auto.
  - cbn [app D.run_checked] in Run. destruct (D.next s command) as [next|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run. destruct (IH _ Run) as (middle & Prefix & Suffix).
    exists middle. split; [cbn [D.run_checked]; now rewrite Step|exact Suffix].
Qed.

Lemma accepted_next_begin_has_same_root
    history start first between middle later id old_root slot old_generation new_generation old_view new_view :
  D.run_checked D.initial history = Some start ->
  D.get (D.instances start) id = Some old_root ->
  D.placement old_root = D.AtRoot slot ->
  D.next start (D.Begin id old_generation old_view) = Some first ->
  D.run_checked first between = Some middle ->
  D.next middle (D.Begin id new_generation new_view) = Some later ->
  exists new_root, D.get (D.instances middle) id = Some new_root /\ D.component new_root = D.component old_root /\ D.placement new_root = D.AtRoot slot.
Proof.
  intros History Old Root Begin Between Again.
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as Inv.
  assert (Past : D.run_checked start (D.Begin id old_generation old_view :: between) = Some middle).
  { cbn [D.run_checked]. now rewrite Begin. }
  assert (Metadata : O.instance_metadata start id = Some (O.immutable_instance old_root)).
  { unfold O.instance_metadata. now rewrite Old. }
  pose proof (DirectAttemptFrames.DemandFrame.stored_identity_never_retargets _ _ _ _ _ Past
    (O.instance_history _ Inv _ _ Old) (or_intror Metadata)) as Retained.
  destruct (D.accepted_begin _ _ _ _ _ Again) as (new_root & row & Located & _).
  unfold O.instance_metadata in Retained. rewrite Located in Retained. cbn [option_map] in Retained.
  destruct Retained as [Impossible|Identity]; [discriminate|].
  unfold O.immutable_instance in Identity.
  exists new_root. repeat split; congruence.
Qed.

Lemma accepted_intermediate_catalog_in_final
    prefix gap middle last table :
  D.run_checked D.initial prefix = Some middle ->
  D.run_checked middle gap = Some last -> K.subtable (D.declarations last) table ->
  K.subtable (D.declarations middle) table.
Proof.
  intros Reachable Gap Final key row Declared.
  destruct (K.accepted_run_has_unique_keys _ _ Reachable) as [Instances Episodes].
  pose proof (proj2 (K.accepted_run_preserves_tables _ _ _ Gap Instances Episodes)) as Monotone.
  apply Final, Monotone. exact Declared.
Qed.

(** Start immediately after a known first begin. Each subsequent begin is
    charged to at least one actual action strictly before it and after its
    preceding same-instance begin. *)
Theorem subsequent_root_begins_within_disjoint_charges table rank i word :
  forall history s first last root slot generation captured,
  D.run_checked D.initial history = Some s ->
  D.get (D.instances s) i = Some root -> D.placement root = D.AtRoot slot ->
  D.next s (D.Begin i generation captured) = Some first ->
  D.run_checked first word = Some last ->
  K.subtable (D.declarations last) table -> F.rank_edge table rank ->
  root_begins i word <= count_steps (root_charge rank (rank (D.component root)) i) first word.
Proof.
  induction word as [word IH] using (well_founded_ind (well_founded_ltof _ (@length D.Command))).
  intros history prior first last root slot old_generation old_view History Located Root Begin Segment Final Rank.
  destruct (first_matching_begin i word) as [Empty|(gap & generation & captured & suffix & -> & NoBegin)]; [rewrite Empty; apply Nat.le_0_l|].
  rewrite (begins_decompose_at_first _ _ _ _ _ NoBegin).
  destruct (accepted_prefix_splits _ _ _ _ Segment) as (middle & Gap & Remaining).
  cbn [D.run_checked] in Remaining.
  destruct (D.next middle (D.Begin i generation captured)) as [next|] eqn:Next; [|discriminate].
  cbn [D.then_check] in Remaining.
  assert (GapReachable : D.run_checked D.initial (history ++ D.Begin i old_generation old_view :: gap) = Some middle).
  { eapply O.accepted_run_append; [exact History|]. cbn [D.run_checked]. now rewrite Begin. }
  assert (MiddleTable : K.subtable (D.declarations middle) table).
  { apply (accepted_intermediate_catalog_in_final _ (D.Begin i generation captured :: suffix) middle last table GapReachable);
      [|exact Final].
    cbn [D.run_checked]. now rewrite Next. }
  assert (Spent : 0 < count_steps (root_charge rank (rank (D.component root)) i) first gap).
  { exact (accepted_root_gap_spends_charge history prior first middle next i root slot
      old_generation generation old_view captured gap table rank
      History Located Root Begin Gap NoBegin Next MiddleTable Rank). }
  destruct (accepted_next_begin_has_same_root _ _ _ _ _ _ _ _ _ _ _ _ _
    History Located Root Begin Gap Next) as (new_root & NewLocated & Component & NewRoot).
  assert (Smaller : ltof _ (@length D.Command) suffix (gap ++ D.Begin i generation captured :: suffix)).
  { unfold ltof. rewrite length_app. cbn [length]. lia. }
  pose proof (IH suffix Smaller _ _ _ _ _ _ _ _ GapReachable NewLocated NewRoot Next Remaining Final Rank) as Tail.
  rewrite Component in Tail.
  rewrite (count_steps_app _ _ _ _ _ Gap).
  cbn [count_steps]. rewrite Next. lia.
Qed.

Lemma accepted_word_keeps_used_instances s word after id :
  D.run_checked s word = Some after ->
  In id (D.used_instances s) -> In id (D.used_instances after).
Proof.
  revert s. induction word as [|command rest IH]; intros s Run Present; cbn [D.run_checked] in Run.
  - now injection Run as <-.
  - destruct (D.next s command) as [next|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run. apply (IH _ Run).
    pose proof (O.accepted_step_projects_immutable_instance_metadata _ _ _ Step) as [Kept _].
    rewrite Kept. apply in_or_app. now right.
Qed.

Lemma allocation_requires_no_previous_begin prefix s after id component slot :
  D.run_checked D.initial prefix = Some s ->
  D.next s (D.Root id component slot) = Some after ->
  root_begins id prefix = 0.
Proof.
  intros Prefix Allocates.
  destruct (first_matching_begin id prefix) as [None|(past & g & v & rest & -> & Starts)]; [exact None|].
  exfalso. destruct (accepted_prefix_splits _ _ _ _ Prefix) as (before & Past & Future).
  cbn [D.run_checked] in Future.
  destruct (D.next before (D.Begin id g v)) as [next|] eqn:Begin; [|discriminate].
  cbn [D.then_check] in Future.
  pose proof (O.accepted_run_has_exact_ownership _ _ Past) as Inv.
  destruct (D.accepted_begin _ _ _ _ _ Begin) as (owner & _ & Located & _).
  pose proof (O.instance_history _ Inv _ _ Located) as Used.
  assert (AfterUsed : In id (D.used_instances s)).
  { apply (accepted_word_keeps_used_instances before (D.Begin id g v :: rest) s id); [|exact Used].
    cbn [D.run_checked]. now rewrite Begin. }
  pose proof (O.accepted_step_projects_immutable_instance_metadata _ _ _ Allocates) as (_ & Fresh & _).
  apply (Fresh id); [cbn [O.owner_birth]; now left|exact AfterUsed].
Qed.

Theorem root_begins_after_known_allocation_within_budget
  history s word last table rank i component slot :
  D.run_checked D.initial history = Some s ->
  D.run_checked s word = Some last ->
  In i (D.used_instances s) ->
  O.instance_metadata s i = Some (component, D.AtRoot slot) ->
  K.subtable (D.declarations last) table -> F.rank_edge table rank ->
  root_begins i word <= 1 + count_steps (root_charge rank (rank component) i) s word.
Proof.
  intros History Run Allocated RootIdentity Final Rank.
  destruct (first_matching_begin i word) as [None|(prefix & generation & captured & suffix & -> & First)]; [rewrite None; apply Nat.le_0_l|].
  rewrite (begins_decompose_at_first _ _ _ _ _ First).
  destruct (accepted_prefix_splits _ _ _ _ Run) as (before & Prefix & Following).
  cbn [D.run_checked] in Following.
  destruct (D.next before (D.Begin i generation captured)) as [started|] eqn:Begin; [|discriminate].
  cbn [D.then_check] in Following.
  pose proof (DirectAttemptFrames.DemandFrame.stored_identity_never_retargets _ _ _ _ _ Prefix Allocated (or_intror RootIdentity)) as Stable.
  destruct (D.accepted_begin _ _ _ _ _ Begin) as (root & declaration & Located & _).
  unfold O.instance_metadata in Stable. rewrite Located in Stable. cbn [option_map] in Stable.
  destruct Stable as [Impossible|Same]; [discriminate|].
  unfold O.immutable_instance in Same.
  assert (Component : D.component root = component) by congruence.
  assert (Placement : D.placement root = D.AtRoot slot) by congruence.
  pose proof (O.accepted_run_append _ _ _ _ _ History Prefix) as BeforeReachable.
  pose proof (subsequent_root_begins_within_disjoint_charges table rank i suffix (history ++ prefix)
    before started last root slot generation captured BeforeReachable Located Placement Begin Following Final Rank) as Tail.
  rewrite Component in Tail. rewrite (count_steps_app _ _ _ _ _ Prefix).
  cbn [count_steps]. rewrite Begin. lia.
Qed.

Theorem accepted_root_begins_have_catalog_bound word last table rank i component slot :
  D.run_checked D.initial word = Some last ->
  In (D.Root i component slot) word ->
  K.subtable (D.declarations last) table -> F.rank_edge table rank ->
  root_begins i word <= 1 + root_restarts i word +
    count_steps (lower_visibility rank (rank component)) D.initial word.
Proof.
  intros Run Installed Final Ranked.
  pose proof (root_charge_matches_restart_and_visibility rank (rank component) i _ _ _ Run) as Charge.
  replace (1 + root_restarts i word + count_steps (lower_visibility rank (rank component)) D.initial word)
    with (1 + count_steps (root_charge rank (rank component) i) D.initial word) by lia.
  destruct (accepted_in_word_splits _ _ _ _ Run Installed)
    as (prefix & before & after & suffix & Word & Prefix & Allocate & Suffix).
  pose proof (allocation_requires_no_previous_begin _ _ _ _ _ _ Prefix Allocate) as NoneBefore.
  assert (RootStep : D.run_checked before [D.Root i component slot] = Some after).
  { cbn [D.run_checked]. now rewrite Allocate. }
  pose proof (O.accepted_run_append _ _ _ _ _ Prefix RootStep) as RootHistory.
  pose proof (O.accepted_run_has_exact_ownership _ _ RootHistory) as Inv.
  pose proof (D.root_retains_scope_slot _ _ _ _ _ Allocate) as Location.
  assert (RootIdentity : O.instance_metadata after i = Some (component, D.AtRoot slot)).
  { unfold O.instance_metadata. now rewrite Location. }
  pose proof (root_begins_after_known_allocation_within_budget _ _ _ _ _ _ _ _ _ RootHistory Suffix
    (O.instance_history _ Inv _ _ Location) RootIdentity Final Ranked) as Bound.
  rewrite Word. unfold root_begins at 1. rewrite filter_app, length_app.
  change (length (filter (own_begin i) prefix)) with (root_begins i prefix).
  rewrite NoneBefore. cbn [own_begin filter Nat.add].
  rewrite (count_steps_app _ _ _ _ _ Prefix). cbn [count_steps]. rewrite Allocate.
  cbn [root_charge own_restart lower_visibility orb indicator].
  unfold root_begins in Bound. lia.
Qed.

End RootBudget.
Print Assumptions RootBudget.subsequent_root_begins_within_disjoint_charges.
Print Assumptions RootBudget.accepted_root_begins_have_catalog_bound.
