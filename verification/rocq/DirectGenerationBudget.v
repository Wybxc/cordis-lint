(** Quantitative projection of the accepted direct lifecycle. No new state
    is carried by the checker. The map of phases and the existing allocation
    history suffice to count one-shot publication and closure. *)
From Stdlib Require Import List PeanoNat Bool Lia Permutation.
Require DirectLifecycle PublishedObservation.
Import ListNotations.

Module DirectBudget.
Module D := DirectLifecycle.DirectReplay.
Module B := PublishedObservation.SealedReads.

Definition phase_at s g := option_map D.phase (D.episode_at s g).
Definition birth command :=
  match command with D.Begin _ g _ => [g] | _ => [] end.
Definition phase_write (target query : nat) (next prior : option D.Phase) :=
  if Nat.eqb target query then next else prior.
Definition advance_phase s command query :=
  let old := phase_at s query in
  match command with
  | D.Begin _ g _ => phase_write g query (Some D.Activating) old
  | D.StartingEvent g => phase_write g query (Some D.Starting) old
  | D.Publish g => phase_write g query (Some D.Active) old
  | D.Close _ members => if D.member query members then Some D.Draining else old
  | D.Clean g => phase_write g query (Some D.Cleaning) old
  | D.Finish g => phase_write g query None old
  | _ => old
  end.
Definition open_value p := p = Some D.Activating \/ p = Some D.Starting \/ p = Some D.Active.
Definition admitted_phase s command : Prop :=
  match command with
  | D.Begin _ g _ => ~ In g (D.used_generations s)
  | D.StartingEvent g => phase_at s g = Some D.Activating
  | D.Publish g => phase_at s g = Some D.Activating \/ phase_at s g = Some D.Starting
  | D.Close g members => In g members /\ NoDup members /\ forall query, In query members -> open_value (phase_at s query)
  | D.Clean g => phase_at s g = Some D.Draining
  | D.Finish g => phase_at s g = Some D.Cleaning
  | _ => True
  end.
Definition observation s command after :=
  D.used_generations after = birth command ++ D.used_generations s /\
  admitted_phase s command /\
  forall query, phase_at after query = advance_phase s command query.

Lemma looked_up_put {A B0} (f : A -> B0) rows target value query :
  option_map f (D.get (D.put rows target value) query) =
  (if Nat.eqb target query then Some (f value) else option_map f (D.get rows query)).
Proof.
  destruct (target =? query) eqn:Same.
  - apply Nat.eqb_eq in Same as ->. now rewrite D.get_put_same.
  - apply Nat.eqb_neq in Same. rewrite B.get_put_other; congruence.
Qed.

Lemma looked_up_drop_preserves_other {A} (rows : D.Map A) target query :
  target <> query -> D.get (D.drop rows target) query = D.get rows query.
Proof.
  intro Other. unfold D.drop, D.get.
  induction rows as [|[key value] rest IH]; cbn [find filter fst]; [reflexivity|].
  destruct (target =? key) eqn:Dropped; cbn [negb find fst].
  - apply Nat.eqb_eq in Dropped as ->. assert ((query =? key) = false) by (apply Nat.eqb_neq; congruence).
    now rewrite H.
  - destruct (query =? key); auto.
Qed.

Lemma looked_up_drop rows target query :
  option_map D.phase (D.get (D.drop rows target) query) =
  phase_write target query None (option_map D.phase (D.get rows query)).
Proof.
  unfold phase_write. destruct (target =? query) eqn:Same.
  - apply Nat.eqb_eq in Same as ->. now rewrite D.get_drop_same.
  - apply Nat.eqb_neq in Same. now rewrite looked_up_drop_preserves_other.
Qed.

Lemma close_map_get rows generations query :
  D.get (map (fun '(id, e) => (id, if D.member id generations then
    D.set_phase e D.Draining (D.startup_pending e) else e)) rows) query =
  option_map (fun e => if D.member query generations then
    D.set_phase e D.Draining (D.startup_pending e) else e) (D.get rows query).
Proof.
  unfold D.get. induction rows as [|[id e] rest IH]; cbn [map find fst snd option_map]; [reflexivity|].
  destruct (query =? id) eqn:Same; [|exact IH]. apply Nat.eqb_eq in Same as ->. reflexivity.
Qed.

Lemma closing_tree_only_open s fuel actor query :
  In query (D.closing_tree s fuel actor) -> open_value (phase_at s query).
Proof.
  revert actor. induction fuel as [|fuel IH]; intros actor; cbn [D.closing_tree In]; [tauto|].
  destruct (D.episode_at s actor) as [e|] eqn:Located; [|cbn [In]; tauto].
  destruct (D.open_phase e) eqn:Open; [|cbn [In]; tauto]. cbn [In]. intros [<-|Child].
  - unfold phase_at. rewrite Located. unfold D.open_phase in Open. unfold open_value; cbn [option_map].
    destruct (D.phase e); cbn [option_map] in *; auto; discriminate.
  - apply in_flat_map in Child as (child & _ & At). exact (IH _ At).
Qed.

Lemma accepted_close_projection s root members after :
  D.next s (D.Close root members) = Some after -> observation s (D.Close root members) after.
Proof.
  intro Step. pose proof Step as Top.
  apply D.atomic_close_checks_exact_tree in Step as [Equivalent ->].
  cbn [D.next] in Top. destruct (D.active_batch (D.routing_state s)); [discriminate|].
  cbn [D.ordinary_next] in Top. destruct (D.episode_at s root) as [actor|] eqn:At; [|discriminate].
  cbn [D.then_check] in Top. unfold D.close_generation in Top.
  apply D.guarded_accept in Top as [Conditions _]. rewrite !andb_true_iff in Conditions.
  destruct Conditions as [[Open _] Unique].
  apply D.equal_set_spec in Unique as (NoDupReported & _ & _).
  split; [reflexivity|]. split.
  - cbn [admitted_phase]. split.
    + apply (Permutation_in root (Permutation_sym Equivalent)). cbn [D.closing_tree]. now rewrite At, Open; left.
    + split; [exact NoDupReported|]. intros query Member. eapply closing_tree_only_open. exact (Permutation_in query Equivalent Member).
  - intro query. cbn [advance_phase]. unfold phase_at, D.episode_at, D.close_batch.
    cbn [D.with_instances D.with_episodes D.episodes]. rewrite close_map_get.
    assert (Membership : D.member query (D.closing_tree s (S (length (D.instances s))) root) = D.member query members).
    { destruct (D.member query _) eqn:Tree, (D.member query members) eqn:Reported; try reflexivity.
      - apply D.member_spec in Tree. apply D.member_false_spec in Reported.
        exact (False_rect _ (Reported (Permutation_in query (Permutation_sym Equivalent) Tree))).
      - apply D.member_false_spec in Tree. apply D.member_spec in Reported.
        exact (False_rect _ (Tree (Permutation_in query Equivalent Reported))). }
    rewrite Membership. destruct (D.member query members) eqn:Reported; cbn [D.set_phase D.phase].
    + apply D.member_spec in Reported. pose proof (closing_tree_only_open s _ _ _ (Permutation_in query Equivalent Reported)) as Live.
      unfold phase_at, D.episode_at in Live. destruct (D.get (D.episodes s) query); [reflexivity|].
      unfold open_value in Live. cbn [option_map] in Live. intuition discriminate.
    + now destruct (D.get (D.episodes s) query).
Qed.

Local Ltac reduce_checks Step :=
  repeat first
    [ progress cbn [D.then_check] in Step
    | lazymatch type of Step with
      | D.then_check ?checked _ = _ => destruct checked eqn:?
      | (if ?guard then _ else _) = _ => destruct guard eqn:?
      | (match ?checked with Some _ => _ | None => _ end) = _ => destruct checked eqn:?
      | (match ?checked with [] => _ | _ :: _ => _ end) = _ => destruct checked eqn:?
      | (let '(_, _) := ?checked in _) = _ => destruct checked eqn:?
      | (match ?checked with D.Registry => _ | D.Data => _ | D.Synchronous => _ | D.Startup => _ end) = _ =>
          destruct checked eqn:?
      | (match ?checked with D.Restart => _ | D.Dispose => _ end) = _ => destruct checked eqn:?
      end ]; try discriminate.

Local Ltac reduce_writes :=
  unfold observation; cbn [birth app admitted_phase];
  split; [reflexivity|]; split;
  [ try exact I | intro query; cbn [advance_phase]; unfold phase_at, D.episode_at;
    cbn [D.used_generations D.episodes D.with_instances D.with_episodes D.with_calls D.with_routing
      D.set_instance D.set_episode D.add_episode D.add_instance D.add_token D.add_call];
    repeat first [rewrite looked_up_put | rewrite looked_up_drop];
    cbn [D.new_episode D.phase D.set_phase D.debit D.finish_frame D.provide D.allocate_child
      D.push_owned D.request_retire D.set_startup_queue D.update_startup D.set_journal];
    try reflexivity ].

Theorem accepted_direct_step_projects_generation_observation s command after :
  D.next s command = Some after -> observation s command after.
Proof.
  intro Step. destruct command; try solve [now apply accepted_close_projection].
  all: cbn [D.next] in Step.
  all: try (lazymatch type of Step with context [D.ordinary_next] =>
    destruct (D.active_batch (D.routing_state s)); [discriminate|] end).
  all: try unfold D.ordinary_next in Step.
  all: try unfold D.declare in Step.
  all: try unfold D.install in Step.
  all: try unfold D.request in Step.
  all: try unfold D.begin_generation in Step.
  all: try unfold D.charge_effect in Step.
  all: try unfold D.end_effect in Step.
  all: try unfold D.stage_provision in Step.
  all: try unfold D.spawn_child in Step.
  all: try unfold D.own_entry in Step.
  all: try unfold D.own_ordered_entry in Step.
  all: try unfold D.note_fault in Step.
  all: try unfold D.mark_starting in Step.
  all: try unfold D.schedule_startup in Step.
  all: try unfold D.start_startup_job in Step.
  all: try unfold D.reserve_startup_lease in Step.
  all: try unfold D.provide_from_startup in Step.
  all: try unfold D.end_startup_job in Step.
  all: try unfold D.mark_startup_done in Step.
  all: try unfold D.publish_generation in Step.
  all: try unfold D.start_route in Step.
  all: try unfold D.select_registrations in Step.
  all: try unfold D.routing_complete in Step.
  all: try unfold D.admit_provider_call in Step.
  all: try unfold D.admit_local_scope in Step.
  all: try unfold D.admit_routed_call in Step.
  all: try unfold D.admit_call in Step.
  all: try unfold D.finish_route in Step.
  all: try unfold D.cleanup in Step.
  all: try unfold D.claim_entry in Step.
  all: try unfold D.complete_undo in Step.
  all: try unfold D.finish in Step.
  all: try unfold D.remove in Step.
  all: reduce_checks Step.
  all: try (progress cbn [D.own_entry D.admit_call] in Step; reduce_checks Step).
  all: try discriminate.
  all: try match type of Step with
      | D.guarded _ _ = Some _ => apply D.guarded_accept in Step as [Guard ->]
      | Some _ = Some _ => injection Step as <-
      end.
  all: try match goal with H : D.own_entry _ _ _ _ _ = _ |- _ => unfold D.own_entry in H end.
  all: try match goal with H : D.admit_call _ _ _ _ _ _ = _ |- _ =>
    unfold D.admit_call in H; reduce_checks H end.
  all: try match goal with H : D.then_check _ _ = Some _ |- _ => reduce_checks H end.
  all: repeat match goal with
       | H : D.guarded _ _ = Some ?temporary |- _ => apply D.guarded_accept in H as [?Guard ->]
       end.
  all: try match goal with |- context [if D.open_phase ?e then _ else _] => destruct (D.open_phase e) end.
  all: try solve [reduce_writes].
  all: reduce_writes.
  all: try solve [lazymatch goal with
    | |- ((if ?test then _ else _) = _) =>
        destruct test eqn:Same; [apply Nat.eqb_eq in Same; subst|reflexivity]
    end;
    match goal with At : D.episode_at _ _ = Some _ |- _ => unfold D.episode_at in At; now rewrite At end].
  - rewrite !andb_true_iff in Guard. destruct Guard as [[[Fresh _] _] _].
    apply D.member_false_spec, negb_true_iff. exact Fresh.
  - apply andb_true_iff in Guard as [Starts _].
    unfold phase_at. rewrite Heqo. cbn [option_map].
    unfold D.activating in Starts. now destruct (D.phase e).
  - rewrite !andb_true_iff in Guard. destruct Guard as [[Publishes _] _].
    unfold phase_at. rewrite Heqo. cbn [option_map].
    unfold D.publish_phase, D.starting, D.activating in Publishes.
    destruct (D.has_startup_jobs e), (D.phase e); cbn [andb orb] in Publishes; auto; discriminate.
  - unfold D.clean_ready in Guard. rewrite !andb_true_iff in Guard.
    destruct Guard as [[[[[Draining _] _] _] _] _].
    unfold phase_at. rewrite Heqo. cbn [option_map].
    unfold D.draining in Draining. now destruct (D.phase e).
  - rewrite !andb_true_iff in Guard. destruct Guard as [[[[Cleaning _] _] _] _].
    unfold phase_at. rewrite Heqo. cbn [option_map].
    unfold D.cleaning in Cleaning. now destruct (D.phase e).
Qed.
(** Scope labels account for every atomically marked generation, including
    descendants which never published. Each exact ID has two independent
    permissions allocated at Begin, one to publish and one to close. *)
Inductive Mark := Publication | Retirement.
Definition marked kind command :=
  match kind, command with
  | Publication, D.Publish g => [g]
  | Retirement, D.Close _ members => members
  | _, _ => []
  end.
Definition available kind p :=
  match p with
  | Some D.Activating | Some D.Starting => 1
  | Some D.Active => match kind with Retirement => 1 | Publication => 0 end
  | _ => 0
  end.

Lemma singleton_tally g q : count_occ Nat.eq_dec [g] q = if Nat.eqb g q then 1 else 0.
Proof.
  cbn [count_occ]. destruct (Nat.eq_dec g q) as [->|Different].
  - now rewrite Nat.eqb_refl.
  - now apply Nat.eqb_neq in Different as ->.
Qed.

Lemma seen_member_tally {xs : list nat} q : NoDup xs ->
  count_occ Nat.eq_dec xs q = if D.member q xs then 1 else 0.
Proof.
  intros Unique. destruct (D.member q xs) eqn:Seen.
  - apply D.member_spec in Seen. apply (proj1 (count_occ_In Nat.eq_dec xs q)) in Seen.
    pose proof (proj1 (NoDup_count_occ Nat.eq_dec _) Unique q). lia.
  - apply D.member_false_spec in Seen. now apply count_occ_not_In.
Qed.

Theorem observed_label_spends_only_existing_generation_credit s command after kind query :
  observation s command after ->
  count_occ Nat.eq_dec (marked kind command) query + available kind (phase_at after query) <=
  available kind (phase_at s query) + count_occ Nat.eq_dec (birth command) query.
Proof.
  intros [_ [Allowed Phases]]. rewrite Phases.
  destruct command; cbn [admitted_phase birth advance_phase] in Allowed |- *;
    destruct kind; cbn [marked]; try rewrite singleton_tally; cbn [count_occ Nat.add]; try lia.
  all: try (unfold phase_write; destruct (_ =? query) eqn:Hit;
    [apply Nat.eqb_eq in Hit as ->|]; cbn [available Nat.add]; try lia).
  - rewrite Allowed. reflexivity.
  - rewrite Allowed. reflexivity.
  - destruct Allowed as [Was|Was]; rewrite Was; reflexivity.
  - destruct Allowed as [Was|Was]; rewrite Was; reflexivity.
  - destruct Allowed as (_ & Unique & Open). destruct (D.member query newly_closed) eqn:Hit.
    + apply D.member_spec in Hit. specialize (Open _ Hit).
      destruct Open as [Was|[Was|Was]]; rewrite Was; cbn [available]; lia.
    + lia.
  - destruct Allowed as (_ & Unique & Open). rewrite seen_member_tally by exact Unique.
    destruct (D.member query newly_closed) eqn:Hit.
    + apply D.member_spec in Hit. specialize (Open _ Hit).
      destruct Open as [Was|[Was|Was]]; rewrite Was; cbn [available]; lia.
    + lia.
Qed.

Definition births word := flat_map birth word.
Definition marks kind word := flat_map (marked kind) word.

(** A client may erase transitions that leave the counted projection
    unchanged without asserting acceptance of a synthetic direct label. *)
Inductive ObservedRun : D.State -> list D.Command -> D.State -> Prop :=
| observed_empty s : ObservedRun s [] s
| observed_next s command middle rest after :
    observation s command middle -> ObservedRun middle rest after ->
    ObservedRun s (command :: rest) after.

Lemma unchanged_generation_projection_is_neutral s after :
  D.used_generations after = D.used_generations s -> D.episodes after = D.episodes s ->
  observation s D.RoutingComplete after.
Proof.
  unfold observation. cbn [birth app admitted_phase advance_phase].
  intros History Episodes. repeat split; try assumption. intro query.
  unfold phase_at, D.episode_at. now rewrite Episodes.
Qed.

Lemma observed_run_append s prefix middle suffix after :
  ObservedRun s prefix middle -> ObservedRun middle suffix after ->
  ObservedRun s (prefix ++ suffix) after.
Proof.
  intro Prefix. induction Prefix as [s|s command middle rest final Step _ IH]; intros Suffix; cbn [app].
  - exact Suffix.
  - eapply observed_next with (middle := middle); [exact Step|now apply IH].
Qed.

Theorem direct_run_has_generation_observations s word after :
  D.run_checked s word = Some after -> ObservedRun s word after.
Proof.
  revert s. induction word as [|command rest IH]; intros s Run; cbn [D.run_checked] in Run.
  - injection Run as <-. constructor.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate]. cbn [D.then_check] in Run.
    eapply observed_next with (middle := middle); [exact (accepted_direct_step_projects_generation_observation _ _ _ Step)|exact (IH _ Run)].
Qed.

Lemma birth_preserves_fresh_history s command after :
  observation s command after -> NoDup (D.used_generations s) -> NoDup (D.used_generations after).
Proof.
  intros [History [Allowed _]] Unique. rewrite History.
  destruct command; cbn [birth app admitted_phase] in *; auto. now constructor.
Qed.

Theorem observed_run_records_each_begin_exactly_once s word after :
  ObservedRun s word after ->
  D.used_generations after = rev (births word) ++ D.used_generations s /\
  (NoDup (D.used_generations s) -> NoDup (D.used_generations after)).
Proof.
  intro Run. induction Run as [s|s command middle rest after Observed _ [Recorded Future]].
  - cbn [births flat_map rev app]. auto.
  - split.
    + destruct Observed as [Now _]. rewrite Recorded, Now. unfold births. cbn [flat_map].
      rewrite rev_app_distr, <- app_assoc. f_equal.
      destruct command; cbn [birth rev]; reflexivity.
    + intros Fresh. apply Future. eapply birth_preserves_fresh_history; eassumption.
Qed.

Corollary accepted_run_records_each_begin_exactly_once s word after :
  D.run_checked s word = Some after ->
  D.used_generations after = rev (births word) ++ D.used_generations s /\
  (NoDup (D.used_generations s) -> NoDup (D.used_generations after)).
Proof. intro Accepted. apply direct_run_has_generation_observations in Accepted.
  exact (observed_run_records_each_begin_exactly_once _ _ _ Accepted). Qed.

Theorem observed_run_spends_only_allocated_generation_credit s word after kind query :
  ObservedRun s word after ->
  count_occ Nat.eq_dec (marks kind word) query + available kind (phase_at after query) <=
  available kind (phase_at s query) + count_occ Nat.eq_dec (births word) query.
Proof.
  intro Run. induction Run as [s|s command middle rest after Observed _ Future].
  - unfold marks, births. cbn [flat_map count_occ]. lia.
  - pose proof (observed_label_spends_only_existing_generation_credit _ _ _ kind query Observed) as Spent.
    unfold marks, births in *. cbn [flat_map]. rewrite !count_occ_app. lia.
Qed.

Theorem observed_marks_are_unique_and_charged_to_begins word after kind :
  ObservedRun D.initial word after ->
  NoDup (births word) /\ NoDup (marks kind word) /\
  incl (marks kind word) (births word) /\ length (marks kind word) <= length (births word).
Proof.
  intro Run.
  pose proof (observed_run_records_each_begin_exactly_once _ _ _ Run) as [History Unique].
  cbn [D.used_generations D.initial] in History, Unique. rewrite app_nil_r in History.
  specialize (Unique (NoDup_nil _)). rewrite History in Unique. apply NoDup_rev in Unique.
  rewrite rev_involutive in Unique.
  assert (Credits : forall query, count_occ Nat.eq_dec (marks kind word) query <= count_occ Nat.eq_dec (births word) query).
  { intro query. pose proof (observed_run_spends_only_allocated_generation_credit _ _ _ kind query Run) as Spent.
    change (count_occ Nat.eq_dec (marks kind word) query + available kind (phase_at after query) <=
      0 + count_occ Nat.eq_dec (births word) query) in Spent. lia. }
  assert (Distinct : NoDup (marks kind word)).
  { apply (proj2 (NoDup_count_occ Nat.eq_dec _)). intro query.
    pose proof (proj1 (NoDup_count_occ Nat.eq_dec _) Unique query). specialize (Credits query). lia. }
  assert (Born : incl (marks kind word) (births word)).
  { intros query Present. apply (proj1 (count_occ_In Nat.eq_dec _ _)) in Present.
    apply (proj2 (count_occ_In Nat.eq_dec _ _)). specialize (Credits query). lia. }
  repeat split; try assumption. now apply NoDup_incl_length.
Qed.

Corollary actual_direct_marks_are_unique_and_charged_to_begins word after kind :
  D.run_checked D.initial word = Some after ->
  NoDup (births word) /\ NoDup (marks kind word) /\
  incl (marks kind word) (births word) /\ length (marks kind word) <= length (births word).
Proof. intro Accepted. apply direct_run_has_generation_observations in Accepted.
  exact (observed_marks_are_unique_and_charged_to_begins _ _ _ Accepted). Qed.

Definition physical_cut_label command := match command with D.Publish _ | D.Close _ _ => 1 | _ => 0 end.
Fixpoint physical_cut_count word :=
  match word with [] => 0 | command :: rest => physical_cut_label command + physical_cut_count rest end.

Lemma observed_cut_commands_are_backed_by_marked_members s word after :
  ObservedRun s word after ->
  physical_cut_count word <= length (marks Publication word) + length (marks Retirement word).
Proof.
  intro Run. induction Run as [s|s command middle rest after Observed _ Future].
  - reflexivity.
  - destruct Observed as (_ & Allowed & _).
    unfold marks in *. cbn [flat_map physical_cut_count]. rewrite !length_app.
    destruct command; cbn [marked physical_cut_label length] in *; try lia.
    destruct Allowed as [Root _]. destruct newly_closed; [contradiction|cbn [length]; lia].
Qed.

Theorem observed_cut_commands_at_most_twice_begins word after :
  ObservedRun D.initial word after -> physical_cut_count word <= 2 * length (births word).
Proof.
  intros Run. pose proof (observed_marks_are_unique_and_charged_to_begins _ _ Publication Run) as (_ & _ & _ & Publications).
  pose proof (observed_marks_are_unique_and_charged_to_begins _ _ Retirement Run) as (_ & _ & _ & Closures).
  pose proof (observed_cut_commands_are_backed_by_marked_members _ _ _ Run). lia.
Qed.

Theorem actual_direct_cut_commands_at_most_twice_begins word after :
  D.run_checked D.initial word = Some after -> physical_cut_count word <= 2 * length (births word).
Proof. intro Accepted. apply direct_run_has_generation_observations in Accepted.
  exact (observed_cut_commands_at_most_twice_begins _ _ Accepted). Qed.

End DirectBudget.
Print Assumptions DirectBudget.accepted_direct_step_projects_generation_observation.
Print Assumptions DirectBudget.accepted_run_records_each_begin_exactly_once.
Print Assumptions DirectBudget.actual_direct_marks_are_unique_and_charged_to_begins.
Print Assumptions DirectBudget.actual_direct_cut_commands_at_most_twice_begins.
Print Assumptions DirectBudget.observed_cut_commands_at_most_twice_begins.
