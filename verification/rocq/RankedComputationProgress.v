(** Accessibility of continuing checks that spend bounded lifecycle work.
    A continuation may include zero-cost steps. *)
From Stdlib Require Import List Arith.Wf_nat Lia.
Require JointRankedGenerationBound.
Import ListNotations.

Module ProductiveContinuation.
Section Abstract.
Context {State Event : Type}.
Variable runs : State -> list Event -> State -> Prop.
Variable weight : list Event -> nat.
Hypothesis compose : forall s left middle right finish,
  runs s left middle -> runs middle right finish -> runs s (left ++ right) finish.
Hypothesis additive : forall left right, weight (left ++ right) = weight left + weight right.

Definition moves finish start :=
  exists events, runs start events finish /\ 0 < weight events.

Theorem bounded_continuations_accessible start fuel :
  (forall events finish, runs start events finish -> weight events <= fuel) ->
  Acc moves start.
Proof.
  revert start. induction fuel as [fuel IH] using lt_wf_ind.
  intros start Budget. constructor.
  intros middle (first & First & Positive).
  specialize (Budget _ _ First) as Spent.
  apply (IH (fuel - weight first)); [lia|].
  intros rest finish Rest.
  pose proof (Budget _ _ (compose _ _ _ _ _ First Rest)) as Total.
  rewrite additive in Total. lia.
Qed.
End Abstract.
End ProductiveContinuation.

Module RankedComputation.
Module P := JointDirectProjection.DirectProjection.
Module B := JointRankedGenerationBound.ChronologicalRankedGeneration.
Module G := JointGenerationBudget.ChronologicalGenerationBudget.
Module R := ReactiveCutAutomatic.AutomaticCutBound.
Module T := DirectTableDomain.DirectTableKeys.
Module A := ProductiveContinuation.
Import P.

Definition run := X.run Joined.adapter.

Definition within catalog state :=
  T.subtable (D.declarations (J.direct (X.base state))) catalog.

Definition continuations catalog start events finish :=
  run start events = Some finish /\
  Forall (fun event => B.management_input event = false) events /\
  within catalog finish.

Lemma run_app start left middle right finish :
  run start left = Some middle -> run middle right = Some finish ->
  run start (left ++ right) = Some finish.
Proof.
  revert start. induction left as [|head tail IH]; intros start First Rest.
  - change (Some start = Some middle) in First. now injection First as ->.
  - unfold run in *. cbn [X.run app] in *.
    destruct (X.next Joined.adapter start head) as [state|]; cbn [D.then_check] in *;
      [eauto|discriminate].
Qed.

Lemma continuations_compose catalog start left middle right finish :
  continuations catalog start left middle -> continuations catalog middle right finish ->
  continuations catalog start (left ++ right) finish.
Proof.
  intros (First & NoInputLeft & _) (Rest & NoInputRight & InCatalog).
  split; [exact (run_app _ _ _ _ _ First Rest)|].
  split; [now apply Forall_app|exact InCatalog].
Qed.

Lemma no_management_inputs events :
  Forall (fun event => B.management_input event = false) events ->
  filter B.management_input events = [].
Proof.
  induction 1 as [|event rest None _ IH]; cbn [filter]; [reflexivity|].
  now rewrite None.
Qed.

Lemma attempts_app watch left right :
  R.R.attempts_at watch (left ++ right) =
  R.R.attempts_at watch left ++ R.R.attempts_at watch right.
Proof.
  induction left as [|head tail IH]; cbn [app R.R.attempts_at]; [reflexivity|].
  now destruct (R.R.attempt_at watch head); cbn [app]; rewrite IH.
Qed.

Definition watch_attempts watch (events : list (@X.Command J.Command)) :=
  length (R.R.attempts_at watch (R.managed_word events)).

Lemma watch_attempts_additive watch left right :
  watch_attempts watch (left ++ right) = watch_attempts watch left + watch_attempts watch right.
Proof.
  unfold watch_attempts, R.managed_word.
  now rewrite flat_map_app, attempts_app, length_app.
Qed.

Definition attempt_work watches events :=
  fold_right (fun watch total => watch_attempts watch events + total) 0 watches.

Lemma attempt_work_additive watches left right :
  attempt_work watches (left ++ right) = attempt_work watches left + attempt_work watches right.
Proof.
  induction watches as [|watch rest IH]; [reflexivity|].
  change (watch_attempts watch (left ++ right) + attempt_work rest (left ++ right) =
    (watch_attempts watch left + attempt_work rest left) +
    (watch_attempts watch right + attempt_work rest right)).
  rewrite watch_attempts_additive, IH. lia.
Qed.

Lemma attempt_work_bounded watches events cap :
  (forall watch, watch_attempts watch events <= cap) ->
  attempt_work watches events <= length watches * cap.
Proof.
  intro Bound. induction watches as [|watch rest IH].
  - cbn [attempt_work fold_right length Nat.mul]. lia.
  - change (watch_attempts watch events + attempt_work rest events <= cap + length rest * cap).
    specialize (Bound watch). lia.
Qed.

Definition selected_work watches events :=
  length (G.actual_begins events) + attempt_work watches events.

Lemma selected_work_additive watches left right :
  selected_work watches (left ++ right) = selected_work watches left + selected_work watches right.
Proof.
  unfold selected_work, G.actual_begins.
  rewrite flat_map_app, length_app, attempt_work_additive. lia.
Qed.

(** Fix a declaration envelope carrying a strict rank and stop admitting
    further root installs or explicit restarts. Any continuation within
    that envelope that begins a generation or starts a build for one of
    the listed watchers spends a finite budget. A continuation segment
    may include arbitrarily many other receipts. *)
Theorem accepted_ranked_suffixes_are_accessible catalog order prefix start watches :
  run Joined.initial prefix = Some start ->
  RankedRootViews.RootViewRank.Realm.fixed_catalog_order catalog = Some order ->
  Acc (A.moves (continuations catalog) (selected_work watches)) start.
Proof.
  intros Prefix Order.
  set (limit := B.catalog_generation_limit catalog order (B.management_inputs prefix)).
  eapply (A.bounded_continuations_accessible (continuations catalog) (selected_work watches)
    (continuations_compose catalog) (selected_work_additive watches) start
    (limit + length watches * (2 * limit))).
  intros events finish (Suffix & NoInputs & Catalog).
  pose proof (run_app _ _ _ _ _ Prefix Suffix) as Full.
  assert (B.management_inputs (prefix ++ events) <= B.management_inputs prefix) as Inputs.
  { unfold B.management_inputs. rewrite filter_app, (no_management_inputs _ NoInputs), app_nil_r.
    lia. }
  pose proof (B.accepted_chronological_prefix_bounds_physical_begins
    _ finish catalog order _ Full Catalog Order Inputs) as Begins.
  assert (forall watch, watch_attempts watch (prefix ++ events) <= 2 * limit) as Attempts.
  { intro watch. exact (B.accepted_chronological_prefix_bounds_grouped_attempts
      _ finish catalog order _ watch Full Catalog Order Inputs). }
  pose proof (attempt_work_bounded watches _ _ Attempts) as Builds.
  assert (selected_work watches (prefix ++ events) <= limit + length watches * (2 * limit)) as Budget.
  { unfold selected_work. fold limit in Begins. lia. }
  rewrite selected_work_additive in Budget. lia.
Qed.

End RankedComputation.
Print Assumptions ProductiveContinuation.bounded_continuations_accessible.
Print Assumptions RankedComputation.accepted_ranked_suffixes_are_accessible.
