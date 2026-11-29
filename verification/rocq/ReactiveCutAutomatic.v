(** Work accounting from the actual chronological replay. A cut may
    create one credit per watch, and a reported announcement spends its
    own pending credit. No auxiliary segmentation of the input is needed. *)
From Stdlib Require Import List Bool PeanoNat Lia Permutation.
Require ChronologicalBucketCut ReactiveAttemptBound SchedulerSweep.
Import ListNotations.

Module AutomaticCutBound.
Module X := ChronologicalBucketCut.ChronologicalBucket.
Module R := ReactiveAttemptBound.AttemptBound.
Module M := R.M.
Module D := M.D.

Section Chronology.
Context {Physical PhysicalCommand : Type}.
Local Abbreviation State := (@X.State Physical).
Local Abbreviation Command := (@X.Command PhysicalCommand).
Local Abbreviation Adapter := (@X.Adapter Physical PhysicalCommand).

Definition project (command : Command) : list M.Command :=
  match command with
  | X.Announce event => [X.projected_command event]
  | X.AttemptInput owner revision draft _ => [M.Attempt owner revision draft]
  | X.Reactive action => [action]
  | _ => []
  end.

Lemma plain_projection_none (model : Adapter) (s : State) (command : PhysicalCommand) (after : State) :
  X.next model s (X.Lifecycle command) = Some after -> X.managed after = X.managed s.
Proof.
  unfold X.next. destruct (X.frame s) as [|root rest seen|[g|closed]|[|e rest] [[w d]|]];
    try discriminate.
  - destruct (X.physical_label model command) as [label|] eqn:At;
      [destruct label|]; try discriminate.
    all: try match goal with |- context [if ?check then _ else _] => destruct check end; try discriminate.
    all: destruct (X.physical_step model (X.base s) command); [|discriminate].
    all: intros [= <-]; reflexivity.
  - destruct (X.physical_label model command) as [label|]; [|discriminate].
    destruct label; try discriminate.
    match goal with |- context [if ?check then _ else _] => destruct check end; [|discriminate].
    destruct (X.physical_step model (X.base s) command); [|discriminate].
    intros [= <-]. reflexivity.
Qed.

Lemma reactive_step_projects (model : Adapter) (s : State) action (after : State) :
  X.next model s (X.Reactive action) = Some after -> M.next (X.managed s) action = Some (X.managed after).
Proof.
  unfold X.next. destruct (X.frame s) as [|root passed seen|[g|closing]|remaining [[watch draft]|]];
    try discriminate.
  - destruct action; try discriminate;
      try match goal with |- context [X.reactive_guard ?model ?s ?command] =>
        destruct (X.reactive_guard model s command) eqn:Allowed end; try discriminate.
    all: destruct (M.next (X.managed s) _) eqn:Stepped; [|discriminate].
    all: intros [= <-]; reflexivity.
  - destruct remaining;
      destruct action as [| | |other other_draft event| |]; try discriminate;
      destruct event; try discriminate.
    all: destruct ((watch =? other) && (draft =? other_draft)) eqn:Matches; [|discriminate].
    all: apply andb_true_iff in Matches as [W D];
      apply Nat.eqb_eq in W, D; subst.
    all: destruct (M.next (X.managed s) _) eqn:Stepped; [|discriminate].
    all: intros [= <-]; reflexivity.
  - destruct remaining, action; try discriminate.
Qed.

Lemma atomic_step_projects (model : Adapter) (s : State) (command : Command) (after : State) :
  X.next model s command = Some after ->
  M.run (X.managed s) (project command) = Some (X.managed after).
Proof.
  destruct command as [label|owner token target payload auth|owner output identifier sources
    | |boundary| |announcement|watch revision draft code|action]; cbn [project M.run].
  - intro Taken. symmetry. f_equal. exact (plain_projection_none _ _ _ _ Taken).
  - unfold X.next. destruct (X.frame s) as [|root passed seen|[g|closing]|[|e rest] [[w d]|]]; try discriminate.
    destruct (X.physical_step model (X.base s) (X.physical_own model owner token target auth)); [|discriminate].
    intros [= <-]. reflexivity.
  - unfold X.next. destruct (X.frame s) as [|root passed seen|[g|closing]|[|e rest] [[w d]|]]; try discriminate.
    destruct (negb (D.has (X.intents s) identifier) && D.nonempty sources &&
      forallb (X.source_allowed model s owner) sources); [|discriminate].
    destruct (X.physical_step model (X.base s) (X.physical_provide model owner output)); [|discriminate].
    intros [= <-]. reflexivity.
  - unfold X.next. destruct (X.frame s) as [|root passed seen|[g|closing]|[|e rest] [[w d]|]]; try discriminate.
    destruct (X.physical_sweep model (X.base s)) as [[|root rest]|]; try discriminate.
    intros [= <-]. reflexivity.
  - unfold X.next. destruct (X.frame s) as [|root passed seen|pending|[|e rest] [[w d]|]]; try discriminate.
    destruct pending; destruct (X.visibility_eq _ boundary); try discriminate; intros [= <-]; reflexivity.
  - unfold X.next. destruct (X.frame s) as [|root passed seen|[g|closing]|[|e rest] [[w d]|]]; try discriminate.
    intros [= <-]. reflexivity.
  - unfold X.next. destruct (X.frame s) as [|root passed seen|[g|closing]|remaining [[w d]|]]; try discriminate.
    + destruct remaining; discriminate.
    + unfold X.accept_announcement. destruct remaining as [|item rest].
      * discriminate.
      * destruct (X.take announcement (item :: rest)); [|discriminate].
        cbn [D.then_check]. destruct (M.next (X.managed s) (X.projected_command announcement)); [|discriminate].
        intros [= <-]. reflexivity.
  - intro Taken. apply X.accepted_attempt_has_current_exact_physical_membership_and_priority in Taken
      as (? & ? & _ & _ & _ & _ & _ & Managed).
    now rewrite Managed.
  - intro Taken. rewrite (reactive_step_projects _ _ _ _ Taken). reflexivity.
Qed.

Definition managed_word (word : list Command) := flat_map project word.

Lemma managed_app s left right after final :
  M.run s left = Some after -> M.run after right = Some final ->
  M.run s (left ++ right) = Some final.
Proof.
  revert s. induction left as [|head tail IH]; intros s First Rest; cbn [M.run app] in *.
  - inversion First; now subst.
  - destruct (M.next s head); [|discriminate]. cbn [D.then_check] in *.
    eauto.
Qed.

Theorem actual_chronology_projects_managed_attempt_trace (model : Adapter) s word after :
  X.run model s word = Some after ->
  M.run (X.managed s) (managed_word word) = Some (X.managed after).
Proof.
  revert s. induction word as [|event rest IH]; intros s Accepted; cbn [X.run managed_word flat_map] in *.
  - inversion Accepted; reflexivity.
  - destruct (X.next model s event) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted. eapply managed_app.
    + exact (atomic_step_projects _ _ _ _ Step).
    + exact (IH _ Accepted).
Qed.

Fixpoint announcement_credit watcher announcements :=
  match announcements with
  | [] => 0
  | event :: tail =>
      R.credits_at watcher (X.projected_command event) + announcement_credit watcher tail
  end.

Lemma announcement_credit_permutation watcher left right :
  Permutation left right ->
  announcement_credit watcher left = announcement_credit watcher right.
Proof.
  intro Equal. induction Equal; cbn [announcement_credit]; lia.
Qed.

Lemma announcement_credit_app watcher left right :
  announcement_credit watcher (left ++ right) =
  announcement_credit watcher left + announcement_credit watcher right.
Proof. induction left; cbn [announcement_credit app]; lia. Qed.

Lemma expected_watch_spends_one_with current watcher s positions managed bucket id watch :
  announcement_credit watcher (X.expected_for_with current s positions managed bucket (id, watch)) <=
    if Nat.eqb watcher id then 1 else 0.
Proof.
  unfold X.expected_for_with.
  destruct (watcher =? id) eqn:Counts;
    destruct bucket; destruct (D.get managed id) as [record|]; cbn [fst snd].
  all: repeat match goal with |- context [if ?flag then _ else _] =>
         destruct flag eqn:? end;
       cbn [announcement_credit X.projected_command R.credits_at];
       rewrite ?Counts; lia.
Qed.

Lemma expected_watch_spends_one watcher s positions managed bucket id watch :
  announcement_credit watcher (X.expected_for s positions managed bucket (id, watch)) <=
    if Nat.eqb watcher id then 1 else 0.
Proof. apply expected_watch_spends_one_with. Qed.

Theorem expected_cut_credit_counts_unique_watch_intents_with current watcher s positions intents managed boundary :
  announcement_credit watcher (X.expected_with current s positions intents managed boundary) <=
    count_occ Nat.eq_dec (map fst intents) watcher.
Proof.
  unfold X.expected_with.
  induction intents as [|[id watch] rest IH]; cbn [announcement_credit flat_map count_occ map fst]; [lia|].
  rewrite announcement_credit_app.
  pose proof (expected_watch_spends_one_with current watcher s positions managed boundary id watch) as Head.
  destruct (Nat.eq_dec id watcher) as [->|Different].
  - rewrite Nat.eqb_refl in Head. lia.
  - assert (Reverse : watcher <> id) by congruence.
    apply Nat.eqb_neq in Reverse. rewrite Reverse in Head. lia.
Qed.

Theorem expected_cut_credit_counts_unique_watch_intents watcher s positions intents managed boundary :
  announcement_credit watcher (X.expected s positions intents managed boundary) <=
    count_occ Nat.eq_dec (map fst intents) watcher.
Proof. apply expected_cut_credit_counts_unique_watch_intents_with. Qed.

Lemma credit_word_concatenation watcher left right :
  R.credit_word watcher (left ++ right) =
  R.credit_word watcher left + R.credit_word watcher right.
Proof. induction left; cbn [R.credit_word app]; lia. Qed.

Definition unique_intents (s : State) := NoDup (map fst (X.intents s)).

Lemma put_unique {A} (table : D.Map A) id value :
  NoDup (map fst table) -> NoDup (map fst (D.put table id value)).
Proof.
  intro Unique. unfold D.put. cbn [map fst]. constructor.
  - intro At. apply in_map_iff in At as ([key entry] & Equal & Present).
    cbn [fst] in Equal. subst key. apply filter_In in Present as [_ Different].
    cbn [fst] in Different. now rewrite Nat.eqb_refl in Different.
  - unfold D.drop. revert Unique. induction table as [|[key entry] tail IH]; [constructor|].
    cbn [map fst]. intro Unique. inversion Unique as [|? ? Absent Rest]; subst.
    cbn [filter fst]. destruct (negb (id =? key)); [|now apply IH].
    cbn [map fst]. constructor; [|now apply IH].
    intro Present. apply in_map_iff in Present as ([other item] & Equal & Located).
    cbn [fst] in Equal. subst other. apply filter_In in Located as [At _].
    apply Absent. exact (in_map fst tail (key, item) At).
Qed.

Lemma checked_attempt_frames_intents (model : Adapter) s watch rev id values after :
  X.checked_attempt model s watch rev id values = Some after -> X.intents after = X.intents s.
Proof.
  unfold X.checked_attempt, X.watch_at.
  destruct (D.get (X.intents s) watch); [|discriminate]. cbn [D.then_check].
  destruct (D.get (X.managed s) watch); [|discriminate]. cbn [D.then_check].
  match goal with |- context [if ?flag then _ else _] => destruct flag end; [|discriminate].
  destruct (M.next (X.managed s) _); [|discriminate].
  cbn [D.then_check]. intros [= <-]; reflexivity.
Qed.

Lemma visible_announcement_frames_intents (model : Adapter) s event remaining due after :
  X.frame s = X.Enclosed remaining due ->
  X.next model s (X.Announce event) = Some after -> X.intents after = X.intents s.
Proof.
  unfold X.next. intros Mode. rewrite Mode.
  destruct remaining as [|head rest], due as [[watched draft]|]; try discriminate.
  unfold X.accept_announcement.
  destruct (X.take event (head :: rest)); [|discriminate]. cbn [D.then_check].
  destruct (M.next (X.managed s) _); [|discriminate].
  cbn [D.then_check]. intros [= <-]; reflexivity.
Qed.

Local Ltac split_physical model label s :=
  destruct (X.physical_label model label) as [event|] eqn:Label; [destruct event|]; try discriminate;
  try match goal with |- context [if ?flag then _ else _] => destruct flag end; try discriminate;
  destruct (X.physical_step model (X.base s) label); cbn [D.then_check]; try discriminate.

Local Ltac split_reactive model s :=
  try match goal with |- context [X.reactive_guard model s ?action] =>
    destruct (X.reactive_guard model s action) end; try discriminate;
  match goal with |- context [M.next (X.managed s) ?command] =>
    destruct (M.next (X.managed s) command) end; cbn [D.then_check]; try discriminate.

Theorem accepted_step_preserves_unique_intents (model : Adapter) s command after :
  unique_intents s -> X.next model s command = Some after -> unique_intents after.
Proof.
  intro Unique. destruct command as [label|owner token target payload auth|owner output id sources
    | |boundary| |event|watch rev id values|command].
  - unfold X.next. destruct (X.frame s) as [|root rest seen|cut|[|e rest] [[w d]|]]; try discriminate.
    + split_physical model label s; intros [= <-]; exact Unique.
    + split_physical model label s; intros [= <-]; exact Unique.
  - unfold X.next. destruct (X.frame s) as [|root rest seen|cut|[|e rest] [[w d]|]]; try discriminate.
    destruct (X.physical_step model (X.base s) (X.physical_own model owner token target auth));
      [|discriminate]. intros [= <-]; exact Unique.
  - unfold X.next. destruct (X.frame s) as [|root rest seen|cut|[|e rest] [[w d]|]]; try discriminate.
    destruct (negb (D.has (X.intents s) id) && D.nonempty sources &&
      forallb (X.source_allowed model s owner) sources); [|discriminate].
    destruct (X.physical_step model (X.base s) (X.physical_provide model owner output)); [|discriminate].
    intros [= <-]. unfold unique_intents; cbn [X.intents]. now apply put_unique.
  - unfold X.next. destruct (X.frame s) as [|root rest seen|cut|[|e rest] [[w d]|]]; try discriminate.
    destruct (X.physical_sweep model (X.base s)) as [[|root rest]|]; try discriminate.
    intros [= <-]; exact Unique.
  - unfold X.next. destruct (X.frame s) as [|root rest seen|cut|[|e rest] [[w d]|]]; try discriminate.
    destruct cut; destruct (X.visibility_eq _ boundary); try discriminate; intros [= <-]; exact Unique.
  - unfold X.next. destruct (X.frame s) as [|root rest seen|cut|[|e rest] [[w d]|]]; try discriminate.
    intros [= <-]; exact Unique.
  - destruct (X.frame s) as [|root rest seen|cut|remaining due] eqn:Frame;
      try (unfold X.next; rewrite Frame; discriminate).
    intros Step. unfold unique_intents. rewrite (visible_announcement_frames_intents _ _ _ _ _ _ Frame Step).
    exact Unique.
  - unfold X.next. destruct (X.frame s) as [|root rest seen|cut|[|e rest] [[w d]|]]; try discriminate.
    intros Step. unfold unique_intents. rewrite (checked_attempt_frames_intents _ _ _ _ _ _ _ Step). exact Unique.
  - unfold X.next. destruct (X.frame s) as [|root rest seen|cut|remaining [[w d]|]]; try discriminate.
    + destruct command; try discriminate; split_reactive model s; intros [= <-]; exact Unique.
    + destruct remaining; destruct command as [| | |id slot event| |]; try discriminate;
        destruct event; try discriminate;
        destruct ((w =? id) && (d =? slot)); try discriminate;
        split_reactive model s; intros [= <-]; exact Unique.
    + destruct remaining, command; discriminate.
Qed.

Definition pending_credit watcher (s : State) :=
  match X.frame s with X.Enclosed remaining _ => announcement_credit watcher remaining | _ => 0 end.
Definition begin_count (command : Command) :=
  match command with X.VisibilityBegin _ => 1 | _ => 0 end.
Fixpoint actual_cut_count word :=
  match word with [] => 0 | command :: rest => begin_count command + actual_cut_count rest end.

Definition end_count (command : Command) :=
  match command with X.VisibilityEnd => 1 | _ => 0 end.
Fixpoint actual_end_count word :=
  match word with [] => 0 | command :: rest => end_count command + actual_end_count rest end.
Definition open_depth (s : State) :=
  match X.frame s with X.Enclosed _ _ => 1 | _ => 0 end.

Definition waiting_marker (s : State) :=
  match X.frame s with X.Pending _ => 1 | _ => 0 end.
Definition source_label (label : option D.Command) :=
  match label with Some (D.Publish _ | D.Close _ _) => 1 | _ => 0 end.
Definition physical_source (model : Adapter) (command : Command) :=
  match command with X.Lifecycle raw => source_label (X.physical_label model raw) | _ => 0 end.
Fixpoint actual_sources (model : Adapter) word :=
  match word with [] => 0 | command :: rest => physical_source model command + actual_sources model rest end.

Lemma begun_cut_grants_at_most_one_credit (model : Adapter) s boundary after watcher :
  unique_intents s -> X.next model s (X.VisibilityBegin boundary) = Some after ->
  pending_credit watcher after <= 1.
Proof.
  intros Unique Step. apply X.cut_starts_only_after_exact_accepted_physical_group in Step as [_ Opened].
  unfold pending_credit. rewrite Opened. cbn [X.cut_opened].
  eapply Nat.le_trans; [apply expected_cut_credit_counts_unique_watch_intents_with|].
  now apply NoDup_count_occ.
Qed.

Lemma accepted_announcement_spends_exact_credit (model : Adapter) s event after watcher :
  X.next model s (X.Announce event) = Some after ->
  R.credits_at watcher (X.projected_command event) + pending_credit watcher after = pending_credit watcher s.
Proof.
  destruct (X.frame s) as [|root rest seen|cut|remaining due] eqn:Frame;
    try (unfold X.next; rewrite Frame; discriminate).
  intro Step. apply (X.announcement_consumes_exactly_one _ _ _ _ _ _ Frame) in Step
    as (outstanding & Exact & New).
  unfold pending_credit. rewrite Frame, New.
  exact (eq_sym (announcement_credit_permutation _ _ _ Exact)).
Qed.

Lemma accepted_ordinary_step_cannot_increase_credit (model : Adapter) s command after watcher :
  (forall cue, command <> X.VisibilityBegin cue) ->
  (forall event, command <> X.Announce event) ->
  X.next model s command = Some after ->
  R.credit_word watcher (project command) = 0 /\
  pending_credit watcher after <= pending_credit watcher s /\
  open_depth after + end_count command = open_depth s /\
  waiting_marker after <= waiting_marker s + physical_source model command.
Proof.
  intros NotBegin NotAnnounce Step. split.
  - destruct command; cbn [project R.credit_word]; try reflexivity; try (exfalso; eapply NotAnnounce; reflexivity).
    destruct command; try reflexivity; unfold X.next in Step.
    all: destruct (X.frame s) as [|root rest seen|cut|[|event remaining] [[w d]|]]; discriminate.
  - unfold pending_credit, open_depth, waiting_marker. destruct (X.frame s) as [|root rest seen|cut|remaining due] eqn:Frame.
    + unfold X.next in Step; rewrite Frame in Step.
      destruct command as [label|owner token target payload auth|owner output id sources
        | |boundary| |event|watch rev id values|command]; try discriminate.
      * revert Step. split_physical model label s; intros [= <-]; cbn [X.with_base X.frame X.after_idle_event physical_source]; rewrite Label;
          cbn [source_label]; try (repeat split; reflexivity).
        all: match goal with |- context [X.requested_root ?base ?instance] =>
          destruct (X.requested_root base instance); repeat split; reflexivity end.
      * destruct (X.physical_step model (X.base s) (X.physical_own model owner token target auth));
          cbn [D.then_check] in Step; inversion Step; repeat split; reflexivity.
      * destruct (negb (D.has (X.intents s) id) && D.nonempty sources && forallb (X.source_allowed model s owner) sources);
          [|discriminate].
        destruct (X.physical_step model (X.base s) (X.physical_provide model owner output));
          cbn [D.then_check] in Step; inversion Step; repeat split; reflexivity.
      * destruct (X.physical_sweep model (X.base s)) as [[|root rest]|]; inversion Step; repeat split; reflexivity.
      * unfold X.checked_attempt, X.watch_at in Step.
        destruct (D.get (X.intents s) watch); [|discriminate]. cbn [D.then_check] in Step.
        destruct (D.get (X.managed s) watch); [|discriminate]. cbn [D.then_check] in Step.
        match type of Step with context [if ?flag then _ else _] => destruct flag eqn:? in Step end; [|discriminate].
        destruct (M.next (X.managed s) _); cbn [D.then_check] in Step; inversion Step; repeat split; reflexivity.
      * revert Step. destruct command; try discriminate; split_reactive model s;
          intros [= <-]; repeat split; reflexivity.
    + unfold X.next in Step; rewrite Frame in Step.
      destruct command; try discriminate.
      revert Step. split_physical model command s. intros [= <-]. cbn [X.with_base X.frame X.after_closed_mark physical_source]. rewrite Label. cbn [source_label].
      destruct rest; cbn [X.after_closed_mark Nat.add]; repeat split; lia.
    + destruct command; try (unfold X.next in Step; rewrite Frame in Step; discriminate).
      exfalso. eapply NotBegin. reflexivity.
    + destruct command; try (exfalso; eapply NotAnnounce; reflexivity).
      all: unfold X.next in Step; rewrite Frame in Step.
      all: try solve [destruct remaining, due as [[w d]|]; discriminate].
      * destruct remaining, due as [[w d]|]; inversion Step. cbn [X.reopen X.with_managed X.frame end_count physical_source]. repeat split; lia.
      * destruct remaining, due as [[w d]|]; destruct command as [| | |w' d' event| |];
          try discriminate; destruct event; try discriminate.
        all: destruct ((w =? w') && (d =? d')); [|discriminate];
          destruct (M.next (X.managed s) (M.DraftEventAt w d M.Retire));
          cbn [D.then_check] in Step; inversion Step; repeat split; reflexivity.
Qed.

Theorem accepted_step_accounts_for_cut_credit (model : Adapter) s command after watcher :
  unique_intents s -> X.next model s command = Some after ->
  R.credit_word watcher (project command) + pending_credit watcher after <=
    pending_credit watcher s + begin_count command.
Proof.
  intros Unique Step. destruct command.
  all: try solve [eapply accepted_ordinary_step_cannot_increase_credit in Step as [Zero [Bound _]];
    [rewrite Zero; cbn [Nat.add begin_count]; lia|discriminate|discriminate]].
  - pose proof (begun_cut_grants_at_most_one_credit _ _ _ _ watcher Unique Step).
    cbn [project R.credit_word begin_count]. lia.
  - pose proof (accepted_announcement_spends_exact_credit _ _ _ _ watcher Step).
    cbn [project R.credit_word begin_count]. lia.
Qed.

Theorem accepted_chronology_earns_credit_only_from_its_cut_markers (model : Adapter) s word after watcher :
  unique_intents s -> X.run model s word = Some after ->
  R.credit_word watcher (managed_word word) + pending_credit watcher after <=
    pending_credit watcher s + actual_cut_count word.
Proof.
  revert s. induction word as [|command rest IH]; intros s Unique Run; cbn [X.run actual_cut_count] in Run |- *.
  - inversion Run; cbn [managed_word flat_map R.credit_word]; lia.
  - destruct (X.next model s command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run.
    pose proof (accepted_step_preserves_unique_intents _ _ _ _ Unique Step) as Still.
    pose proof (accepted_step_accounts_for_cut_credit _ _ _ _ watcher Unique Step) as Spent.
    pose proof (IH _ Still Run) as Next.
    unfold managed_word in *. cbn [flat_map]. rewrite credit_word_concatenation. lia.
Qed.

Theorem accepted_chronology_bounds_attempts_by_its_actual_cuts (model : Adapter) word after watcher :
  X.run model (X.initial model) word = Some after ->
  length (R.attempts_at watcher (managed_word word)) <= actual_cut_count word.
Proof.
  intros Run. assert (Unique : unique_intents (X.initial model)) by constructor.
  pose proof (accepted_chronology_earns_credit_only_from_its_cut_markers _ _ _ _ watcher Unique Run) as Credit.
  change (R.credit_word watcher (managed_word word) + pending_credit watcher after <= 0 + actual_cut_count word) in Credit.
  apply actual_chronology_projects_managed_attempt_trace in Run.
  change (M.run M.initial (managed_word word) = Some (X.managed after)) in Run.
  pose proof (R.finite_watch_updates_bound_all_new_attempts _ _ watcher Run). lia.
Qed.

Theorem accepted_visibility_markers_are_balanced (model : Adapter) s command after :
  X.next model s command = Some after ->
  open_depth after + end_count command = open_depth s + begin_count command.
Proof.
  intro Step. destruct command.
  all: try solve [eapply (accepted_ordinary_step_cannot_increase_credit _ _ _ _ 0) in Step as [_ [_ [Exact _]]];
    [cbn [begin_count end_count] in Exact |- *; lia|discriminate|discriminate]].
  - apply X.cut_starts_only_after_exact_accepted_physical_group in Step as [Before After].
    unfold open_depth. rewrite Before, After. reflexivity.
  - destruct (X.frame s) as [|root rest seen|cut|remaining due] eqn:Frame;
      try (unfold X.next in Step; rewrite Frame in Step; discriminate).
    pose proof (X.announcement_consumes_exactly_one _ _ _ _ _ _ Frame Step) as (rest & _ & New).
    unfold open_depth. rewrite Frame, New. reflexivity.
Qed.

Theorem accepted_word_balances_cut_markers (model : Adapter) s word after :
  X.run model s word = Some after ->
  open_depth after + actual_end_count word = open_depth s + actual_cut_count word.
Proof.
  revert s. induction word as [|command rest IH]; intros s Accepted;
    cbn [X.run actual_end_count actual_cut_count] in *.
  - inversion Accepted; lia.
  - destruct (X.next model s command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted. pose proof (IH _ Accepted).
    pose proof (accepted_visibility_markers_are_balanced _ _ _ _ Step). lia.
Qed.

Theorem accepted_idle_endpoint_bounds_attempts_by_completed_cuts (model : Adapter) word after watcher :
  X.run model (X.initial model) word = Some after -> X.frame after = X.Idle ->
  length (R.attempts_at watcher (managed_word word)) <= actual_end_count word.
Proof.
  intros Run Idle. pose proof (accepted_word_balances_cut_markers _ _ _ _ Run) as Balance.
  unfold open_depth in Balance. rewrite Idle in Balance. cbn [X.initial X.frame Nat.add] in Balance.
  rewrite Balance. exact (accepted_chronology_bounds_attempts_by_its_actual_cuts _ _ _ watcher Run).
Qed.

Theorem one_marker_spends_one_physical_cut_source (model : Adapter) s command after :
  X.next model s command = Some after ->
  begin_count command + waiting_marker after <= waiting_marker s + physical_source model command.
Proof.
  intro Step. destruct command.
  all: try solve [eapply (accepted_ordinary_step_cannot_increase_credit _ _ _ _ 0) in Step as [_ [_ [_ Cost]]];
    [cbn [begin_count]; exact Cost|discriminate|discriminate]].
  - apply X.cut_starts_only_after_exact_accepted_physical_group in Step as [Before After].
    unfold waiting_marker. rewrite Before, After. reflexivity.
  - destruct (X.frame s) as [|root rest seen|cut|remaining due] eqn:Frame;
      try (unfold X.next in Step; rewrite Frame in Step; discriminate).
    pose proof (X.announcement_consumes_exactly_one _ _ _ _ _ _ Frame Step) as (rest & _ & New).
    unfold waiting_marker. rewrite Frame, New. reflexivity.
Qed.

Theorem accepted_cut_markers_are_bounded_by_actual_physical_sources (model : Adapter) s word after :
  X.run model s word = Some after ->
  actual_cut_count word + waiting_marker after <= waiting_marker s + actual_sources model word.
Proof.
  revert s. induction word as [|command rest IH]; intros s Accepted;
    cbn [X.run actual_sources actual_cut_count] in *.
  - inversion Accepted; lia.
  - destruct (X.next model s command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted. pose proof (IH _ Accepted).
    pose proof (one_marker_spends_one_physical_cut_source _ _ _ _ Step). lia.
Qed.

Corollary accepted_chronology_attempts_are_bounded_by_publications_and_closes
    (model : Adapter) word after watcher :
  X.run model (X.initial model) word = Some after ->
  length (R.attempts_at watcher (managed_word word)) <= actual_sources model word.
Proof.
  intro Run. pose proof (accepted_cut_markers_are_bounded_by_actual_physical_sources _ _ _ _ Run) as PhysicalBound.
  change (actual_cut_count word + waiting_marker after <= 0 + actual_sources model word) in PhysicalBound.
  pose proof (accepted_chronology_bounds_attempts_by_its_actual_cuts _ _ _ watcher Run). lia.
Qed.

End Chronology.
End AutomaticCutBound.

Print Assumptions AutomaticCutBound.accepted_step_preserves_unique_intents.
Print Assumptions AutomaticCutBound.accepted_chronology_earns_credit_only_from_its_cut_markers.
Print Assumptions AutomaticCutBound.accepted_chronology_bounds_attempts_by_its_actual_cuts.
Print Assumptions AutomaticCutBound.accepted_idle_endpoint_bounds_attempts_by_completed_cuts.
Print Assumptions AutomaticCutBound.accepted_chronology_attempts_are_bounded_by_publications_and_closes.
