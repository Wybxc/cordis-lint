(** Deterministic stale closure at a scheduler visibility cut. Allocation
    entries determine the scan order. The current instance map is used for
    lookups. The physical close checker compares each tree by membership. *)
From Stdlib Require Import List PeanoNat Bool Lia Permutation.
Require DirectLifecycle.
Import ListNotations.

Module Sweep.
Module D := DirectLifecycle.DirectReplay.

Definition sweeping e := D.active e || D.starting e.
Definition stale_here s instance :=
  D.then_check (D.get (D.instances s) instance) (fun current =>
  D.then_check (D.current_generation current) (fun generation =>
  D.then_check (D.episode_at s generation) (fun episode =>
    D.guarded (sweeping episode && negb (D.current s episode)) generation))).

Definition order s := rev (D.used_instances s).
Definition tree s generation := D.closing_tree s (S (length (D.instances s))) generation.
Definition mark s generation := D.close_batch s (tree s generation).
Definition Close := (nat * list nat)%type.

Fixpoint scan (instances : list nat) (s : D.State) : D.State * list Close :=
  match instances with
  | [] => (s, [])
  | instance :: rest =>
      match stale_here s instance with
      | Some generation =>
          let '(after, moves) := scan rest (mark s generation) in
          (after, (generation, tree s generation) :: moves)
      | None => scan rest s
      end
  end.

Fixpoint passes fuel instances (s : D.State) : D.State * list Close :=
  match fuel with
  | 0 => (s, [])
  | S smaller =>
      let '(after, current) := scan instances s in
      match current with
      | [] => (after, [])
      | _ =>
          let '(final, remaining) := passes smaller instances after in
          (final, current ++ remaining)
      end
  end.

Definition swept_rows (rows : D.Map D.Episode) :=
  length (filter (fun '(_, episode) => sweeping episode) rows).
Definition sweep_bound s := swept_rows (D.episodes s).
Definition schedule s := passes (S (sweep_bound s)) (order s) s.
Definition plan s := snd (schedule s).
Definition itinerary s := map fst (plan s).
Definition settled s := fst (schedule s).
Definition no_stale s := forall instance, In instance (order s) -> stale_here s instance = None.

Lemma stale_here_exact s instance generation :
  stale_here s instance = Some generation ->
  exists found episode,
    D.get (D.instances s) instance = Some found /\
    D.current_generation found = Some generation /\
    D.episode_at s generation = Some episode /\
    sweeping episode = true /\ D.current s episode = false.
Proof.
  unfold stale_here.
  destruct (D.get (D.instances s) instance) as [found|] eqn:Found; [|discriminate].
  cbn [D.then_check]. destruct (D.current_generation found) as [id|] eqn:Id; [|discriminate].
  cbn [D.then_check]. destruct (D.episode_at s id) as [episode|] eqn:At; [|discriminate].
  cbn [D.then_check]. intro Stale.
  apply D.guarded_accept in Stale as [Checks ->].
  apply andb_true_iff in Checks as [Live Bad]. apply negb_true_iff in Bad.
  exists found, episode. auto.
Qed.

Lemma sweeping_is_open e : sweeping e = true -> D.open_phase e = true.
Proof. unfold sweeping, D.active, D.starting, D.open_phase. destruct (D.phase e); discriminate || reflexivity. Qed.

Lemma stale_tree_has_root s instance generation :
  stale_here s instance = Some generation -> In generation (tree s generation).
Proof.
  intros Stale. destruct (stale_here_exact _ _ _ Stale) as (found & episode & _ & _ & At & Live & _).
  unfold tree. cbn [D.closing_tree]. rewrite At, (sweeping_is_open _ Live).
  now left.
Qed.

Lemma draining_is_not_swept e :
  sweeping (D.set_phase e D.Draining (D.startup_pending e)) = false.
Proof. reflexivity. Qed.

Definition lower closed '(id, e) :=
  (id, if D.member id closed then D.set_phase e D.Draining (D.startup_pending e) else e).

Lemma close_bound_weak closed rows : swept_rows (map (lower closed) rows) <= swept_rows rows.
Proof.
  unfold swept_rows. induction rows as [|[id e] rest IH]; [apply Nat.le_refl|].
  cbn [map lower filter]. destruct (D.member id closed); cbn [snd].
  - change (length (filter (fun '(_, episode) => sweeping episode) (map (lower closed) rest)) <=
       length (if sweeping e then (id, e) :: filter (fun '(_, episode) => sweeping episode) rest
                else filter (fun '(_, episode) => sweeping episode) rest)).
    destruct (sweeping e); cbn [length]; lia.
  - destruct (sweeping e); cbn [length]; lia.
Qed.

Lemma close_bound_strict closed rows id episode :
  In (id, episode) rows -> sweeping episode = true -> D.member id closed = true ->
  swept_rows (map (lower closed) rows) < swept_rows rows.
Proof.
  unfold swept_rows. induction rows as [|[g e] rest IH]; intros Member Live InClose; [contradiction|].
  cbn [map lower filter].
  destruct Member as [Head|Tail].
  - inversion Head; subst g e. rewrite InClose, Live, draining_is_not_swept.
    cbn [sweeping D.active D.starting D.phase D.set_phase length].
    pose proof (close_bound_weak closed rest) as H. unfold swept_rows in H. lia.
  - specialize (IH Tail Live InClose).
    destruct (D.member g closed); try rewrite draining_is_not_swept;
      destruct (sweeping e); cbn [length] in *; lia.
Qed.

Lemma stale_mark_decreases_bound s instance generation :
  stale_here s instance = Some generation -> sweep_bound (mark s generation) < sweep_bound s.
Proof.
  intros Step.
  destruct (stale_here_exact _ _ _ Step) as (found & episode & _ & _ & At & Live & _).
  unfold sweep_bound, mark. cbn [D.close_batch D.with_instances D.with_episodes D.episodes].
  change (swept_rows (map (lower (tree s generation)) (D.episodes s)) < swept_rows (D.episodes s)).
  eapply close_bound_strict.
  - apply D.get_recorded. exact At.
  - exact Live.
  - apply D.member_spec. exact (stale_tree_has_root _ _ _ Step).
Qed.

Lemma scan_frames_order instances s : order (fst (scan instances s)) = order s.
Proof.
  revert s. induction instances as [|id rest IH]; intro s; cbn [scan fst]; [reflexivity|].
  destruct (stale_here s id) as [generation|].
  - pose proof (IH (mark s generation)) as Preserved.
    destruct (scan rest (mark s generation)) as [after moves]. exact Preserved.
  - apply IH.
Qed.

Lemma scan_never_increases_bound instances s :
  sweep_bound (fst (scan instances s)) <= sweep_bound s.
Proof.
  revert s. induction instances as [|id rest IH]; intro s; cbn [scan fst]; [lia|].
  destruct (stale_here s id) as [generation|] eqn:At.
  - pose proof (IH (mark s generation)) as Preserved.
    pose proof (stale_mark_decreases_bound _ _ _ At) as Lower.
    destruct (scan rest (mark s generation)) as [after moves]. cbn [fst] in *. lia.
  - apply IH.
Qed.

Lemma nonempty_scan_decreases_bound instances s after moves :
  scan instances s = (after, moves) -> moves <> [] -> sweep_bound after < sweep_bound s.
Proof.
  revert s after moves. induction instances as [|id rest IH]; intros s after moves Scan SomeMove; cbn [scan] in Scan.
  - inversion Scan; subst; contradiction.
  - destruct (stale_here s id) as [generation|] eqn:At.
    + pose proof (scan_never_increases_bound rest (mark s generation)) as Preserved.
      pose proof (stale_mark_decreases_bound _ _ _ At) as Lower.
      destruct (scan rest (mark s generation)) as [later tail]. inversion Scan; subst.
      cbn [fst] in *. lia.
    + eapply IH; eassumption.
Qed.

Lemma empty_scan_is_fixed instances s after :
  scan instances s = (after, []) ->
  after = s /\ forall instance, In instance instances -> stale_here s instance = None.
Proof.
  revert s after. induction instances as [|id rest IH]; intros s after Scan; cbn [scan] in Scan.
  - inversion Scan. split; [reflexivity|contradiction].
  - destruct (stale_here s id) as [generation|] eqn:At.
    + destruct (scan rest (mark s generation)); discriminate.
    + destruct (IH _ _ Scan) as [-> Tail]. split; [reflexivity|].
      intros instance [<-|InTail]; auto.
Qed.

Theorem sufficient_fuel_reaches_fixed_point fuel instances s :
  sweep_bound s < fuel ->
  forall instance, In instance instances -> stale_here (fst (passes fuel instances s)) instance = None.
Proof.
  revert s. induction fuel as [|fuel IH]; intros s Bound instance InScan; [lia|].
  cbn [passes]. destruct (scan instances s) as [after [|move moves]] eqn:Scan.
  - destruct (empty_scan_is_fixed _ _ _ Scan) as [-> At]. exact (At instance InScan).
  - pose proof (nonempty_scan_decreases_bound _ _ _ _ Scan ltac:(discriminate)) as Strict.
    pose proof (IH after ltac:(lia) instance InScan) as Later.
    destruct (passes fuel instances after); exact Later.
Qed.

Lemma passes_frame_order fuel instances s : order (fst (passes fuel instances s)) = order s.
Proof.
  revert s. induction fuel as [|fuel IH]; intro s; cbn [passes fst]; [reflexivity|].
  pose proof (scan_frames_order instances s) as Frame.
  destruct (scan instances s) as [after [|move moves]]; cbn [fst] in *; [exact Frame|].
  pose proof (IH after) as Later. destruct (passes fuel instances after); cbn [fst] in *; congruence.
Qed.

Theorem settled_has_no_stale_instances s : no_stale (settled s).
Proof.
  unfold no_stale, settled, schedule. intros instance At.
  rewrite passes_frame_order in At.
  eapply sufficient_fuel_reaches_fixed_point; [lia|exact At].
Qed.

Inductive Marking : D.State -> list Close -> D.State -> Prop :=
| finished s : Marking s [] s
| marked s instance generation rest after :
    stale_here s instance = Some generation ->
    Marking (mark s generation) rest after ->
    Marking s ((generation, tree s generation) :: rest) after.

Lemma marking_app s left middle right after :
  Marking s left middle -> Marking middle right after ->
  Marking s (left ++ right) after.
Proof. intros First Last. induction First; cbn [app]; [exact Last|]. econstructor; eauto. Qed.

Lemma scan_emits_only_stale_marks instances s :
  Marking s (snd (scan instances s)) (fst (scan instances s)).
Proof.
  revert s. induction instances as [|id rest IH]; intro s; cbn [scan fst snd]; [constructor|].
  destruct (stale_here s id) as [generation|] eqn:At; [|apply IH].
  pose proof (IH (mark s generation)) as Tail.
  destruct (scan rest (mark s generation)); econstructor; eauto.
Qed.

Lemma passes_emit_only_stale_marks fuel instances s :
  Marking s (snd (passes fuel instances s)) (fst (passes fuel instances s)).
Proof.
  revert s. induction fuel as [|fuel IH]; intro s; cbn [passes fst snd]; [constructor|].
  pose proof (scan_emits_only_stale_marks instances s) as Scanned.
  destruct (scan instances s) as [after [|move moves]].
  - exact Scanned.
  - pose proof (IH after) as Tail. destruct (passes fuel instances after).
    cbn [fst snd] in *. eapply marking_app; eassumption.
Qed.

Theorem generated_plan_only_marks_stale_open_roots s : Marking s (plan s) (settled s).
Proof. apply passes_emit_only_stale_marks. Qed.

Lemma marking_length_bound s moves after :
  Marking s moves after -> length moves + sweep_bound after <= sweep_bound s.
Proof.
  intros Run. induction Run as [|s instance generation rest after Stale Tail IH]; cbn [length]; [lia|].
  pose proof (stale_mark_decreases_bound _ _ _ Stale). lia.
Qed.

Theorem at_most_one_accepted_mark_per_initial_sweep_candidate s :
  length (plan s) <= sweep_bound s.
Proof. pose proof (marking_length_bound _ _ _ (generated_plan_only_marks_stale_open_roots s)). lia. Qed.

Definition same_close (expected reported : Close) :=
  fst expected = fst reported /\ Permutation (snd expected) (snd reported).

Fixpoint direct_replay s (reported : list Close) :=
  match reported with
  | [] => Some s
  | (root, closed) :: next =>
      D.then_check (D.next s (D.Close root closed)) (fun after => direct_replay after next)
  end.

Theorem accepted_close_reports_reach_exact_fixed_point s reported after :
  Forall2 same_close (plan s) reported ->
  direct_replay s reported = Some after ->
  after = settled s.
Proof.
  pose proof (generated_plan_only_marks_stale_open_roots s) as Intended.
  unfold plan, settled in *. revert reported.
  induction Intended as [s|s instance generation remainder target Stale Rest IH];
    intros reported Same Actual; inversion Same as [|first seen tail others Head Tail]; subst.
  - cbn [direct_replay] in Actual. congruence.
  - destruct seen as [root closed]. unfold same_close in Head; cbn [fst snd] in Head.
    destruct Head as [Root _]. subst root.
    cbn [direct_replay] in Actual. destruct (D.next s (D.Close generation closed)) as [mid|] eqn:Taken;
      [|discriminate].
    apply D.atomic_close_checks_exact_tree in Taken as [_ ->].
    exact (IH others Tail Actual).
Qed.

Lemma canonical_stale_mark_takes_direct_step s instance generation :
  stale_here s instance = Some generation ->
  NoDup (tree s generation) -> D.active_batch (D.routing_state s) = None ->
  D.next s (D.Close generation (tree s generation)) = Some (mark s generation).
Proof.
  intros Stale Unique InactiveRouting.
  apply stale_here_exact in Stale as (found & episode & _ & _ & At & Sweeping & Stale).
  cbn [D.next]. rewrite InactiveRouting.
  cbn [D.ordinary_next]. rewrite At. cbn [D.then_check].
  unfold D.close_generation, D.reason_to_close. rewrite (sweeping_is_open _ Sweeping), Stale.
  assert (Reports : D.equal_set (tree s generation) (tree s generation) = true).
  { apply D.equal_set_spec. repeat split; assumption || reflexivity. }
  unfold tree in Reports |- *. rewrite Reports. destruct (D.retire episode), (D.fault_free s episode); reflexivity.
Qed.

Theorem unique_canonical_groups_replay_as_actual_direct_closes s :
  Forall (fun move => NoDup (snd move)) (plan s) ->
  D.active_batch (D.routing_state s) = None ->
  direct_replay s (plan s) = Some (settled s).
Proof.
  pose proof (generated_plan_only_marks_stale_open_roots s) as Intended.
  unfold plan, settled in *. induction Intended as [state|s instance generation rest after Stale Tail IH].
  - reflexivity.
  - intros Unique OutsideRouting. inversion Unique as [|head moves Head Rest]; subst.
    cbn [direct_replay]. rewrite (canonical_stale_mark_takes_direct_step _ _ _ Stale Head OutsideRouting).
    cbn [D.then_check]. apply IH; [exact Rest|exact OutsideRouting].
Qed.

Theorem accepted_root_itinerary_reaches_exact_fixed_point s reported after :
  map fst reported = itinerary s ->
  direct_replay s reported = Some after ->
  after = settled s /\ Forall2 same_close (plan s) reported.
Proof.
  pose proof (generated_plan_only_marks_stale_open_roots s) as Intended.
  unfold itinerary, plan, settled in *. revert reported.
  induction Intended as [s|s instance generation remaining target Stale Rest IH];
    intros [|[root closed] emitted] Ids Taken; cbn [map fst direct_replay] in *; try discriminate.
  - inversion Taken; subst. split; [reflexivity|constructor].
  - injection Ids as Root Tail. subst root.
    destruct (D.next s (D.Close generation closed)) as [middle|] eqn:Actual; [|discriminate].
    apply D.atomic_close_checks_exact_tree in Actual as [Exact ->].
    cbn [D.then_check] in Taken.
    destruct (IH emitted Tail Taken) as [Final Same].
    split; [exact Final|]. constructor; [|exact Same].
    unfold same_close; cbn [fst snd]. split; [reflexivity|now symmetry].
Qed.


Module RescanWitness.
Definition provider key priority := D.declaration 1 [] [(key, Some priority)] [].
Definition requires key := D.dependency key false false.
Definition relay := D.declaration 1 [requires 10] [(20, Some 1)] [].
Definition reader key := D.declaration 0 [requires key] [] [].
Definition publish_provider g key :=
  [D.Effect g; D.Provide g key false; D.EffectEnd g true; D.Publish g].
Definition commands : list D.Command :=
  [D.Declare 0 (provider 10 1); D.Declare 1 relay; D.Declare 2 (reader 20);
   D.Declare 3 (reader 10); D.Declare 4 (provider 10 2);
   D.Root 0 2 0; D.Root 1 0 1; D.Root 2 1 2; D.Root 3 3 3; D.Root 4 4 4;
   D.Begin 1 0 []] ++ publish_provider 0 10 ++
  [D.Begin 2 1 [(10, 0)]] ++ publish_provider 1 20 ++
  [D.Begin 0 2 [(20, 1)]; D.Publish 2; D.Begin 3 3 [(10, 0)]; D.Publish 3;
   D.Begin 4 4 []] ++ publish_provider 4 10.

Fixpoint run s word :=
  match word with
  | [] => Some s
  | command :: rest => D.then_check (D.next s command) (fun after => run after rest)
  end.

Definition comparison :=
  option_map (fun s =>
    (map fst (snd (scan (order s) s)), itinerary s,
     option_map (fun final => map (fun row => D.phase (snd row)) (D.episodes final))
       (direct_replay s (plan s)))) (run D.initial commands).

Theorem new_export_requires_rescan_after_the_original_cursor_finishes :
  comparison = Some ([1; 3], [1; 3; 2],
    Some [D.Active; D.Draining; D.Draining; D.Draining; D.Active]).
Proof. vm_compute. reflexivity. Qed.
End RescanWitness.

End Sweep.
Print Assumptions Sweep.stale_mark_decreases_bound.
Print Assumptions Sweep.sufficient_fuel_reaches_fixed_point.
Print Assumptions Sweep.settled_has_no_stale_instances.

Print Assumptions Sweep.generated_plan_only_marks_stale_open_roots.
Print Assumptions Sweep.at_most_one_accepted_mark_per_initial_sweep_candidate.
Print Assumptions Sweep.accepted_close_reports_reach_exact_fixed_point.
Print Assumptions Sweep.unique_canonical_groups_replay_as_actual_direct_closes.
Print Assumptions Sweep.RescanWitness.new_export_requires_rescan_after_the_original_cursor_finishes.
Print Assumptions Sweep.accepted_root_itinerary_reaches_exact_fixed_point.

(** A joined extension may hold additional immutable edges and may use a
    different notion of a current capture. A planned mark uses that same
    model's exact close tree and update. Planning refuses an incomplete pass. *)
Module StatefulSweep.
Import Sweep.
Section Plan.
Context {Physical : Type}.
Variable inspect : Physical -> D.State.
Variable current : Physical -> D.Episode -> bool.
Variable tree : Physical -> nat -> option (list nat).
Variable mark : Physical -> list nat -> Physical.

Definition stale s instance :=
  D.then_check (D.get (D.instances (inspect s)) instance) (fun row =>
  D.then_check (D.current_generation row) (fun generation =>
  D.then_check (D.episode_at (inspect s) generation) (fun episode =>
    D.guarded (sweeping episode && negb (current s episode)) generation))).

Fixpoint scan (instances : list nat) (s : Physical) : option (Physical * list Close) :=
  match instances with
  | [] => Some (s, [])
  | instance :: rest =>
      match stale s instance with
      | None => scan rest s
      | Some generation =>
          D.then_check (tree s generation) (fun closed =>
            if D.member generation closed then
              option_map (fun '(after, moves) => (after, (generation, closed) :: moves))
                (scan rest (mark s closed))
            else None)
      end
  end.

Fixpoint passes fuel instances (s : Physical) : option (Physical * list Close) :=
  match fuel with
  | 0 => None
  | S remaining =>
      D.then_check (scan instances s) (fun '(after, moves) =>
        match moves with
        | [] => Some (after, [])
        | _ => option_map (fun '(final, later) => (final, moves ++ later))
            (passes remaining instances after)
        end)
  end.

Definition schedule s := passes (S (sweep_bound (inspect s))) (order (inspect s)) s.
Definition plan s := option_map snd (schedule s).
Definition itinerary s := option_map (map fst) (plan s).

Inductive Marking : Physical -> list Close -> Physical -> Prop :=
| finished s : Marking s [] s
| marked s instance generation closed rest after :
    stale s instance = Some generation ->
    tree s generation = Some closed ->
    In generation closed ->
    Marking (mark s closed) rest after ->
    Marking s ((generation, closed) :: rest) after.

Lemma marking_app s first middle rest after :
  Marking s first middle -> Marking middle rest after -> Marking s (first ++ rest) after.
Proof. intros First Rest. induction First; cbn [app]; [exact Rest|]. econstructor; eauto. Qed.

Lemma accepted_scan_only_marks_current_stale_roots instances s after moves :
  scan instances s = Some (after, moves) -> Marking s moves after.
Proof.
  revert s moves after. induction instances as [|id rest IH]; intros s moves after Step;
    cbn [scan] in Step.
  - intros. inversion Step; subst. constructor.
  - destruct (stale s id) as [generation|] eqn:Stale; [|now apply IH].
    destruct (tree s generation) as [closed|] eqn:Tree; cbn [D.then_check] in Step; [|discriminate].
    destruct (D.member generation closed) eqn:Present; [|discriminate].
    destruct (scan rest (mark s closed)) as [[middle later]|] eqn:Tail; cbn [option_map] in Step;
      [|discriminate].
    inversion Step; subst. econstructor; try eassumption.
    + now apply D.member_spec.
    + exact (IH (mark s closed) _ _ Tail).
Qed.

Lemma accepted_passes_only_mark_current_stale_roots fuel instances s after moves :
  passes fuel instances s = Some (after, moves) -> Marking s moves after.
Proof.
  revert s moves after. induction fuel as [|fuel IH]; intros s moves after Step; cbn [passes] in Step;
    [discriminate|].
  destruct (scan instances s) as [[middle [|first_move rest]]|] eqn:Scan; cbn [D.then_check] in Step;
    [| |discriminate].
  - inversion Step; subst. eapply accepted_scan_only_marks_current_stale_roots; eassumption.
  - destruct (passes fuel instances middle) as [[final later]|] eqn:Tail; cbn [option_map] in Step;
      [|discriminate].
    inversion Step; subst. eapply (marking_app s (first_move :: rest) middle later after).
    + exact (accepted_scan_only_marks_current_stale_roots _ _ _ _ Scan).
    + exact (IH _ _ _ Tail).
Qed.

Lemma empty_scan_is_fixed instances s after :
  scan instances s = Some (after, []) ->
  after = s /\ forall instance, In instance instances -> stale s instance = None.
Proof.
  revert s after. induction instances as [|id rest IH]; intros s after Step; cbn [scan] in Step.
  - inversion Step. split; [reflexivity|contradiction].
  - destruct (stale s id) as [generation|] eqn:Found.
    + destruct (tree s generation) as [closed|]; cbn [D.then_check] in Step; [|discriminate].
      destruct (D.member generation closed); [|discriminate].
      destruct (scan rest (mark s closed)) as [[middle later]|]; discriminate.
    + destruct (IH _ _ Step) as [-> Clear].
      split; [reflexivity|]. intros instance [<-|Other]; auto.
Qed.

Lemma accepted_passes_end_with_no_stale_rows fuel instances s after moves :
  passes fuel instances s = Some (after, moves) ->
  forall instance, In instance instances -> stale after instance = None.
Proof.
  revert s moves after. induction fuel as [|fuel IH]; intros s moves after Step; cbn [passes] in Step;
    [discriminate|].
  destruct (scan instances s) as [[middle [|first_move rest]]|] eqn:Scan; cbn [D.then_check] in Step;
    [| |discriminate].
  - inversion Step; subst. now apply empty_scan_is_fixed in Scan as [-> Clear].
  - destruct (passes fuel instances middle) as [[final later]|] eqn:Tail; cbn [option_map] in Step;
      [|discriminate].
    inversion Step; subst. eapply IH. exact Tail.
Qed.

Theorem accepted_schedule_marks_and_stabilizes_original_order s after moves :
  schedule s = Some (after, moves) ->
  Marking s moves after /\
  forall instance, In instance (order (inspect s)) -> stale after instance = None.
Proof.
  unfold schedule. intro Accepted. split.
  - eapply accepted_passes_only_mark_current_stale_roots. exact Accepted.
  - eapply accepted_passes_end_with_no_stale_rows. exact Accepted.
Qed.
End Plan.
End StatefulSweep.

Print Assumptions StatefulSweep.accepted_schedule_marks_and_stabilizes_original_order.
