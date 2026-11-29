(** A mandatory exact contribution across one successful Core activation.
    The trace interpreted here consists of existing [LBegin] and [LStep]
    labels. A source argument is needed to show which record applies. *)
From Stdlib Require Import List Bool PeanoNat Lia.
From Cordis Require Import Service Calculus Preservation Progress Recovery Termination Confluence Contrib CatalogExtension.
Require Import Extract TokenErasure TokenErasureTrace.
Import ListNotations.

Module ContributionRecovery.

Fixpoint needed (key : nat) (operation : Put) (body : RProg) : Prop :=
  match body with
  | PDone => False
  | PFail => True
  | POp k op next => (k = key /\ op = operation) \/ needed key operation (next None)
  | PProvide _ _ next | PSpawn _ next => needed key operation next
  end.

Lemma recorded_contribution_is_needed key operation effects :
  In (RecordContribute key operation) effects ->
  needed key operation (compile_effects effects).
Proof.
  induction effects as [|[key' value|key' op|child|] tail IH]; cbn [In]; try contradiction;
    intros [Same|Later]; try discriminate.
  - exact (IH Later).
  - inversion Same. now left.
  - right. exact (IH Later).
  - exact (IH Later).
  - exact I.
Qed.

Definition journaled key operation provider (acc : list (@Undo nat reference_service)) :=
  exists token, In (UOp reference_service key provider token (actual_inverse operation token)) acc.

Lemma journal_push key operation provider acc item :
  journaled key operation provider acc -> journaled key operation provider (item :: acc).
Proof. intros [token Present]; exists token; now right. Qed.

Local Abbreviation CapturedView := (@View nat).
Local Abbreviation Life := (@Life nat reference_service nat).
Local Abbreviation Fiber := (@Fiber nat reference_service nat).

Definition activation_obligation key operation provider (life : Life) : Prop :=
  match life with
  | Loading _ program acc _ => journaled key operation provider acc \/ needed key operation program
  | Active _ acc _ => journaled key operation provider acc
  | _ => True
  end.


Lemma lookup_captured_in key view p :
  lookup_view Nat.eq_dec key view = Some p -> In (key, p) view.
Proof.
  induction view as [|[k q] view IH]; cbn [lookup_view]; [discriminate|].
  unfold keqb. destruct (Nat.eq_dec key k) as [->|Different].
  - intros [= ->]. now left.
  - intros Lookup. right. now apply IH.
Qed.

Lemma required_in_kmem key names :
  In key names -> kmem Nat.eq_dec key names = true.
Proof.
  intro Present. apply existsb_exists. exists key. split; [exact Present|].
  unfold keqb; destruct (Nat.eq_dec key key); congruence.
Qed.

Lemma captured_operation_uses_its_pid (table : nat -> RComponent) state actor (f : Fiber) key view provider binding :
  kmem Nat.eq_dec key (deps reference_service (table (comp reference_service f))) = true ->
  lookup_view Nat.eq_dec key view = Some provider ->
  op_binding Nat.eq_dec reference_service table state actor f key view = Some binding ->
  pid reference_service binding = provider.
Proof.
  intros Required Captured. unfold op_binding. rewrite Required, Captured.
  destruct (binds reference_service state key) as [current|]; [|discriminate].
  destruct (Nat.eqb (pid reference_service current) provider) eqn:Same; [|discriminate].
  intros [= <-]. now apply Nat.eqb_eq.
Qed.

Section Actual.
Context (table : nat -> RComponent) (key : nat) (operation : Put)
  (owner : nat) (capture : CapturedView) (provider : nat).
Hypothesis Captured : lookup_view Nat.eq_dec key capture = Some provider.

Definition epoch (state : RState) : Prop :=
  exists f, fibers reference_service state owner = Some f /\
    kmem Nat.eq_dec key (deps reference_service (table (comp reference_service f))) = true /\
    match life reference_service f with
    | Loading _ current acc view => view = capture /\
        (journaled key operation provider acc \/ needed key operation current)
    | Active _ acc view => view = capture /\ journaled key operation provider acc
    | _ => True
    end.

Lemma relife_epoch state (f : Fiber) next :
  kmem Nat.eq_dec key (deps reference_service (table (comp reference_service f))) = true ->
  activation_obligation key operation provider next ->
  (match next with Loading _ _ _ w | Active _ _ w => w = capture | _ => True end) ->
  epoch (set_life reference_service state owner f next).
Proof.
  intros Required Pending View.
  eexists. split.
  - rewrite fibers_set_life, Nat.eqb_refl. reflexivity.
  - split; [exact Required|]. destruct next; cbn [activation_obligation life] in *; auto.
Qed.

Lemma begin_epoch_from_checked_record before after (f : Fiber) effects :
  fibers reference_service before owner = Some f ->
  target reference_service table before owner = Some capture ->
  body reference_service (table (comp reference_service f)) = compile_effects effects ->
  In (RecordContribute key operation) effects ->
  step Nat.eq_dec reference_service table before (LBegin owner) = Some after ->
  epoch after.
Proof.
  intros Owner Target Record Present Accepted.
  pose proof (target_spec reference_service table _ _ _ _ Owner Target) as Resolved.
  apply resolve_spec in Resolved as [Required _].
  assert (Declared : kmem Nat.eq_dec key (deps reference_service (table (comp reference_service f))) = true).
  { apply required_in_kmem. fold (fdeps reference_service table f). rewrite <- Required.
    pose proof (lookup_captured_in _ _ _ Captured) as Entry.
    exact (in_map fst _ _ Entry). }
  cbn [step] in Accepted. rewrite Owner, Target in Accepted.
  destruct (life reference_service f) as [[error|]|P acc w|acc w|acc w error]; try discriminate.
  injection Accepted as <-. apply relife_epoch; [assumption| |reflexivity].
  cbn [activation_obligation]. right. rewrite Record. now apply recorded_contribution_is_needed.
Qed.

Lemma actor_step_preserves_epoch before after :
  epoch before ->
  step Nat.eq_dec reference_service table before (LStep owner) = Some after ->
  epoch after.
Proof.
  intros (f & Actor & Required & Stable) Accepted.
  cbn [step] in Accepted. rewrite Actor in Accepted.
  destruct (life reference_service f) as [failed|P acc w|acc w|acc w failed] eqn:Before;
    try discriminate.
  destruct (may_step Nat.eq_dec reference_service table before owner P w);
    [|discriminate].
  injection Accepted as <-. destruct Stable as [Same Pending]; subst w.
  destruct P as [| |k op more|k data rest|component rest].
  - cbn [load_step]. apply relife_epoch; [assumption| |reflexivity].
    cbn [activation_obligation needed] in *. tauto.
  - cbn [load_step]. now apply relife_epoch.
  - rewrite (load_step_op Nat.eq_dec reference_service table).
    destruct (op_binding Nat.eq_dec reference_service table before owner f k capture)
      as [binding|] eqn:Binding; [|now apply relife_epoch].
    rewrite put_sets_actual_entry.
    apply relife_epoch; [assumption| |reflexivity]. cbn [activation_obligation needed] in *.
    destruct Pending as [Done|[[DifferentA DifferentB]|Due]].
    + left. now apply journal_push.
    + subst k op.
      pose proof (captured_operation_uses_its_pid _ _ _ _ _ _ _ _ Required Captured Binding) as Exact.
      left. exists (next reference_service before). rewrite Exact. now left.
    + right. exact Due.
  - cbn [load_step]. destruct (kmem Nat.eq_dec k (provs reference_service (table (comp reference_service f))));
      [|now apply relife_epoch].
    destruct (binds reference_service before k); [now apply relife_epoch|].
    apply relife_epoch; [assumption| |reflexivity]. cbn [activation_obligation needed] in *.
    destruct Pending as [Done|Due]; [left; now apply journal_push|auto].
  - cbn [load_step]. destruct (conflict Nat.eq_dec reference_service table before component);
      [now apply relife_epoch|].
    apply relife_epoch; [assumption| |reflexivity]. cbn [activation_obligation needed] in *.
    destruct Pending as [Done|Due]; [left; now apply journal_push|auto].
Qed.

Theorem accepted_activation_journals_its_mandatory_contribution
    before began final f f' effects count acc view :
  fibers reference_service before owner = Some f ->
  target reference_service table before owner = Some capture ->
  body reference_service (table (comp reference_service f)) = compile_effects effects ->
  In (RecordContribute key operation) effects ->
  step Nat.eq_dec reference_service table before (LBegin owner) = Some began ->
  run_labels Nat.eq_dec reference_service table began (repeat (LStep owner) count) = Some final ->
  fibers reference_service final owner = Some f' ->
  life reference_service f' = Active reference_service acc view ->
  view = capture /\ journaled key operation provider acc.
Proof.
  intros Actor Target Record Present Begin Run Final Active.
  pose proof (begin_epoch_from_checked_record _ _ _ _ Actor Target Record Present Begin) as Epoch.
  assert (Keeps : forall n start, epoch start ->
    run_labels Nat.eq_dec reference_service table start (repeat (LStep owner) n) = Some final ->
    epoch final).
  { induction n as [|n IH]; intros start Inv Labels.
    - cbn [repeat run_labels] in Labels. congruence.
    - cbn [repeat run_labels] in Labels.
      destruct (step Nat.eq_dec reference_service table start (LStep owner)) as [middle|]
        eqn:Next; [|discriminate].
      eapply IH; [eapply actor_step_preserves_epoch; eassumption|exact Labels]. }
  destruct (Keeps _ _ Epoch Run) as (exact_actor & At & _ & Out).
  rewrite Final in At. injection At as <-. now rewrite Active in Out.
Qed.
End Actual.

Lemma quiet_active_has_current_view table state owner (f : Fiber) acc view :
  quiet Nat.eq_dec reference_service table state ->
  fibers reference_service state owner = Some f ->
  life reference_service f = Active reference_service acc view ->
  target reference_service table state owner = Some view.
Proof.
  intros Quiet At ActiveLife.
  specialize (Quiet owner (LLeave owner) ltac:(cbn [lifecycle_labels In]; auto 8)).
  cbn [step] in Quiet. rewrite At, ActiveLife in Quiet.
  unfold target_is in Quiet.
  destruct (target reference_service table state owner) as [current|];
    [|discriminate].
  destruct (view_eq_dec Nat.eq_dec view current); congruence.
Qed.

Theorem journaled_contribution_is_live_at_current_endpoint
    table state owner (f : Fiber) acc view key operation provider :
  LiveTokens state ->
  fibers reference_service state owner = Some f ->
  life reference_service f = Active reference_service acc view ->
  target reference_service table state owner = Some view ->
  lookup_view Nat.eq_dec key view = Some provider ->
  journaled key operation provider acc ->
  exists binding token, binds reference_service state key = Some binding /\
    visible reference_service state key = Some provider /\
    pid reference_service binding = provider /\
    In (UOp reference_service key provider token (actual_inverse operation token)) acc /\
    In (live_entry operation token) (bst reference_service binding).
Proof.
  intros Live At ActiveLife Current Capture [token Journal].
  apply lookup_captured_in in Capture.
  pose proof (target_spec reference_service table _ _ _ _ At Current) as Resolved.
  apply resolve_spec in Resolved as [_ Visibility].
  specialize (Visibility _ _ Capture).
  destruct (visible_spec _ _ _ _ Visibility) as (binding & actor & Bound & PID & _).
  exists binding, token. repeat split; try assumption.
  specialize (Live owner f At). rewrite ActiveLife in Live. cbn [acc_of] in Live.
  apply Forall_forall with (x := (UOp reference_service key provider token
    (actual_inverse operation token))) in Live; [|exact Journal].
  exact (Live operation binding eq_refl Bound PID).
Qed.

Definition dynamic_candidates slot entries :=
  filter (visible_to nat nat PriorityValue Nat.eq_dec Nat.eq_dec (fun _ => true) 1 slot)
    (filter (fun e => negb (is_initial e)) (erase entries)).

Lemma dynamic_candidate_contains_live_entry entries operation token :
  In (live_entry operation token) entries ->
  In (erase_entry (live_entry operation token)) (dynamic_candidates (put_slot operation) entries).
Proof.
  intro Entry. unfold dynamic_candidates.
  apply filter_In. split.
  - apply filter_In. split; [now apply in_map|reflexivity].
  - unfold visible_to, neqb. change ((if Nat.eq_dec (put_slot operation) (put_slot operation)
      then true else false) && true = true).
    destruct (Nat.eq_dec (put_slot operation) (put_slot operation)); [reflexivity|contradiction].
Qed.

Lemma sole_dynamic_contribution_is_selected entries operation token :
  In (live_entry operation token) entries ->
  length (dynamic_candidates (put_slot operation) entries) <= 1 ->
  observe_slot entries (put_slot operation) = ROne 1 (put_data operation).
Proof.
  intros Entry Only.
  pose proof (dynamic_candidate_contains_live_entry _ _ _ Entry) as Candidate.
  assert (Singleton : dynamic_candidates (put_slot operation) entries =
    [erase_entry (live_entry operation token)]).
  { destruct (dynamic_candidates (put_slot operation) entries) as [|selected [|other rest]];
      cbn [In length] in *; try contradiction; try lia.
    destruct Candidate as [->|[]]; reflexivity. }
  unfold observe_slot, lookup_entries, resolve.
  fold (dynamic_candidates (put_slot operation) entries). rewrite Singleton.
  unfold top.
  destruct operation as [tag [slot [priority value]]].
  cbn [live_entry erase_entry is_initial put_slot put_data etag eval fst snd map list_max].
  assert (Maximum : list_max [priority] = priority) by (destruct priority; reflexivity).
  rewrite Maximum. cbn [filter eval fst snd Nat.eqb].
  rewrite Nat.eqb_refl. reflexivity.
Qed.

Theorem reachable_empty_enabled_is_quiet (table : nat -> RComponent) state labels :
  run_labels Nat.eq_dec reference_service table rinit labels = Some state ->
  renabled table state = [] ->
  quiet Nat.eq_dec reference_service table state.
Proof.
  intros Run Empty actor command Enabled.
  pose proof (wf_reachable Nat.eq_dec reference_service table _ _ Run) as WF.
  destruct (fibers reference_service state actor) as [f|] eqn:Fiber.
  - assert (Name : In actor (names reference_service state)).
    { unfold names. apply in_seq. split; [lia|].
      eapply wf_names; eassumption. }
    assert (Present : In command (rlabels state)).
    { unfold rlabels. apply in_flat_map. exists actor. auto. }
    destruct (rstep table state command) as [next|] eqn:Step; [|exact Step].
    assert (Success : In command (renabled table state)).
    { unfold renabled. apply filter_In. split; [exact Present|]. now rewrite Step. }
    now rewrite Empty in Success.
  - eapply step_absent; eassumption.
Qed.

Theorem settled_successful_activation_serves_mandatory_contribution
    table bound prefix before began final owner (f f' : Fiber)
    effects count acc view key operation capture provider :
  (forall c, Bounded reference_service bound (body reference_service (table c))) ->
  (forall c k, In k (provs reference_service (table c)) ->
       AllDoneProv reference_service k (body reference_service (table c))) ->
  run_labels Nat.eq_dec reference_service table rinit prefix = Some before ->
  fibers reference_service before owner = Some f ->
  target reference_service table before owner = Some capture ->
  lookup_view Nat.eq_dec key capture = Some provider ->
  body reference_service (table (comp reference_service f)) = compile_effects effects ->
  In (RecordContribute key operation) effects ->
  step Nat.eq_dec reference_service table before (LBegin owner) = Some began ->
  run_labels Nat.eq_dec reference_service table began (repeat (LStep owner) count) = Some final ->
  quiet Nat.eq_dec reference_service table final ->
  fibers reference_service final owner = Some f' ->
  life reference_service f' = Active reference_service acc view ->
  (forall binding, binds reference_service final key = Some binding ->
     length (dynamic_candidates (put_slot operation) (bst reference_service binding)) <= 1) ->
  exists binding token,
    binds reference_service final key = Some binding /\
    visible reference_service final key = Some provider /\
    view = capture /\
    In (UOp reference_service key provider token (actual_inverse operation token)) acc /\
    In (live_entry operation token) (bst reference_service binding) /\
    observe_slot (bst reference_service binding) (put_slot operation) = ROne 1 (put_data operation).
Proof.
  intros Bounded Total Prefix Actor Target Capture Record Present Begin Run Quiet Owner ActiveLife Sole.
  pose proof (accepted_activation_journals_its_mandatory_contribution table key operation owner capture
    provider Capture before began final f f' effects count acc view Actor Target Record Present Begin Run Owner ActiveLife)
    as [Same Journal].
  assert (Reachable : run_labels Nat.eq_dec reference_service table rinit
      (prefix ++ LBegin owner :: repeat (LStep owner) count) = Some final).
  { rewrite catalog_run_append, Prefix. cbn [run_labels]. now rewrite Begin. }
  pose proof (@reachable_core_live_tokens nat nat Nat.eq_dec table bound Bounded Total _ _ Reachable) as Live.
  pose proof (quiet_active_has_current_view _ _ _ _ _ _ Quiet Owner ActiveLife) as Current.
  assert (Lookup : lookup_view Nat.eq_dec key view = Some provider) by now rewrite Same.
  destruct (journaled_contribution_is_live_at_current_endpoint _ _ _ _ _ _ _ _ _
    Live Owner ActiveLife Current Lookup Journal)
    as (binding & token & At & Visible & Provision & ExactUndo & Contribution).
  exists binding, token. repeat split; try assumption.
  apply sole_dynamic_contribution_is_selected with (token := token); [exact Contribution|].
  now apply Sole.
Qed.
End ContributionRecovery.

Print Assumptions ContributionRecovery.accepted_activation_journals_its_mandatory_contribution.
Print Assumptions ContributionRecovery.journaled_contribution_is_live_at_current_endpoint.
Print Assumptions ContributionRecovery.settled_successful_activation_serves_mandatory_contribution.
Print Assumptions ContributionRecovery.reachable_empty_enabled_is_quiet.
