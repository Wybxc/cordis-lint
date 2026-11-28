(** Accepted physical visibility cuts can be charged to the unique
    publication or retirement mark of a lower-ranked begun generation. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require DirectLifecycle DirectGenerationBudget DirectOwnership
  DirectGenerationComponent RankedRootBudget.
Import ListNotations.
Import RankedRootBudget.RootBudget.

Module VisibilityBudget.
Module D := DirectLifecycle.DirectReplay.
Module G := DirectGenerationBudget.DirectBudget.

Fixpoint collect
    (emit : D.State -> D.Command -> D.State -> list nat) s word : list nat :=
  match word with
  | [] => []
  | command :: rest =>
      match D.next s command with
      | None => []
      | Some after => emit s command after ++ collect emit after rest
      end
  end.

Lemma collect_app emit s prefix after suffix :
  D.run_checked s prefix = Some after ->
  collect emit s (prefix ++ suffix) = collect emit s prefix ++ collect emit after suffix.
Proof.
  revert s. induction prefix as [|command rest IH]; intros s Run; cbn [app D.run_checked collect] in *.
  - now injection Run as <-.
  - destruct (D.next s command) as [middle|]; [|discriminate].
    cbn [D.then_check] in Run. rewrite (IH _ Run), app_assoc. reflexivity.
Qed.

Lemma collect_membership_has_accepted_step emit s word last key :
  D.run_checked s word = Some last -> In key (collect emit s word) ->
  exists prefix command suffix before after,
    word = prefix ++ command :: suffix /\
    D.run_checked s prefix = Some before /\ D.next before command = Some after /\
    D.run_checked after suffix = Some last /\ In key (emit before command after).
Proof.
  revert s. induction word as [|command rest IH]; intros s Run Reported; [contradiction|].
  cbn [D.run_checked collect] in *. destruct (D.next s command) as [middle|] eqn:Step; [|discriminate].
  cbn [D.then_check] in Run. apply in_app_or in Reported as [Here|Other].
  - exists [], command, rest, s, middle. repeat split; assumption || reflexivity.
  - destruct (IH _ Run Other) as (prefix & event & suffix & before & after & Word & Prefix & Next & Tail & Label).
    exists (command :: prefix), event, suffix, before, after. repeat split; try assumption.
    + cbn [app]. now rewrite Word.
    + cbn [D.run_checked]. now rewrite Step.
Qed.

Definition lower_begin (rank : nat -> nat) limit s command (_ : D.State) :=
  match command with
  | D.Begin instance _ _ =>
      match D.get (D.instances s) instance with
      | Some owner => rank (D.component owner) <? limit
      | None => false
      end
  | _ => false
  end.

Definition lower_birth_at rank limit s command after :=
  if lower_begin rank limit s command after then G.birth command else [].
Definition lower_births rank limit := collect (lower_birth_at rank limit).

Theorem lower_births_count_exactly_lower_admitted_begins rank limit s word :
  length (lower_births rank limit s word) = count_steps (lower_begin rank limit) s word.
Proof.
  revert s. induction word as [|command rest IH]; intro s; [reflexivity|].
  unfold lower_births in *. cbn [collect count_steps].
  destruct (D.next s command) as [after|]; [|reflexivity].
  rewrite length_app, IH. unfold lower_birth_at. destruct command; cbn [lower_begin indicator]; try reflexivity.
  now destruct (D.get (D.instances s) instance) as [owner|]; [destruct (rank (D.component owner) <? limit)|].
Qed.

Lemma lower_active_generation_identity rank limit s g :
  lower_active_source rank limit s g = true ->
  exists owner_id component,
    DirectGenerationComponent.GenerationComponent.generation_identity s g = Some (owner_id, component) /\
    rank component < limit.
Proof.
  unfold lower_active_source, DirectGenerationComponent.GenerationComponent.generation_identity.
  destruct (D.episode_at s g) as [e|]; [|discriminate]. cbn [D.then_check].
  destruct (D.instance_of s e) as [owner|] eqn:Found; [|destruct (D.active e); discriminate].
  cbn [D.then_check option_map]. intro Active.
  apply andb_true_iff in Active as [_ Lower]. apply Nat.ltb_lt in Lower.
  exists (D.owner_instance e), (D.component owner). auto.
Qed.

Lemma live_lower_generation_has_lower_birth rank limit word after generation :
  D.run_checked D.initial word = Some after ->
  lower_active_source rank limit after generation = true ->
  In generation (lower_births rank limit D.initial word).
Proof.
  intros Run Lower.
  apply lower_active_generation_identity in Lower as (id & component & Identity & Below).
  destruct (DirectGenerationComponent.GenerationComponent.live_generation_originates_at_actual_begin
    _ _ _ _ _ Run Identity) as (prefix & captured & suffix & before & started & owner & Word & Prefix & Begin & _ & Located & Component).
  unfold lower_births. rewrite Word, (collect_app _ _ _ _ _ Prefix). apply in_or_app. right.
  cbn [collect]. rewrite Begin. apply in_or_app. left.
  unfold lower_birth_at. cbn [lower_begin G.birth]. rewrite Located, Component.
  apply Nat.ltb_lt in Below. rewrite Below. now left.
Qed.

Definition mark_state kind (before after : D.State) :=
  match kind with G.Publication => after | G.Retirement => before end.

Definition lower_mark_at kind rank limit before command after :=
  filter (lower_active_source rank limit (mark_state kind before after)) (G.marked kind command).

Definition lower_marks kind rank limit := collect (lower_mark_at kind rank limit).

Theorem lower_marks_are_charged_to_lower_births kind rank limit word last :
  D.run_checked D.initial word = Some last ->
  incl (lower_marks kind rank limit D.initial word) (lower_births rank limit D.initial word).
Proof.
  intros Run generation Marked.
  apply (collect_membership_has_accepted_step (lower_mark_at kind rank limit) D.initial word last generation Run) in Marked
    as (prefix & command & suffix & before & after & Word & Prefix & Step & _ & Mark).
  unfold lower_mark_at in Mark. apply filter_In in Mark as [_ Low].
  unfold lower_births. destruct kind; cbn [mark_state] in Low.
  - assert (StepWord : D.run_checked before [command] = Some after)
      by (cbn [D.run_checked]; now rewrite Step).
    pose proof (DirectOwnership.Ownership.accepted_run_append _ _ _ _ _ Prefix StepWord) as Past.
    pose proof (live_lower_generation_has_lower_birth _ _ _ _ _ Past Low) as Born.
    replace word with ((prefix ++ [command]) ++ suffix) by (rewrite <- app_assoc; symmetry; exact Word).
    rewrite (collect_app _ _ _ _ _ Past). apply in_or_app. now left.
  - pose proof (live_lower_generation_has_lower_birth _ _ _ _ _ Prefix Low) as Born.
    rewrite Word, (collect_app _ _ _ _ _ Prefix). apply in_or_app. now left.
Qed.

Lemma count_filter_monotone keep items query :
  count_occ Nat.eq_dec (filter keep items) query <= count_occ Nat.eq_dec items query.
Proof.
  induction items as [|id rest IH]; cbn [filter count_occ]; [reflexivity|].
  destruct (keep id); cbn [count_occ]; destruct (Nat.eq_dec id query); lia.
Qed.

Lemma lower_marks_count_at_most_physical kind rank limit s word query :
  count_occ Nat.eq_dec (lower_marks kind rank limit s word) query <=
  count_occ Nat.eq_dec (G.marks kind word) query.
Proof.
  revert s. unfold lower_marks, G.marks.
  induction word as [|command rest IH]; intro s; cbn [collect flat_map]; [reflexivity|].
  destruct (D.next s command) as [after|]; [|apply Nat.le_0_l].
  rewrite !count_occ_app. pose proof (IH after) as Tail.
  unfold lower_mark_at. pose proof (count_filter_monotone
    (lower_active_source rank limit (mark_state kind s after)) (G.marked kind command) query) as Head.
  apply Nat.add_le_mono; [exact Head|exact Tail].
Qed.

Corollary lower_marks_are_unique kind rank limit word last :
  D.run_checked D.initial word = Some last ->
  NoDup (lower_marks kind rank limit D.initial word).
Proof.
  intro Run. pose proof (G.actual_direct_marks_are_unique_and_charged_to_begins _ _ kind Run)
    as (_ & Unique & _).
  apply (proj2 (NoDup_count_occ Nat.eq_dec _)). intro query.
  pose proof (proj1 (NoDup_count_occ Nat.eq_dec _) Unique query) as AtMostOne.
  pose proof (lower_marks_count_at_most_physical kind rank limit D.initial word query).
  lia.
Qed.

Lemma rank_visibility_has_a_lower_mark rank limit s command after :
  indicator (lower_visibility rank limit s command after) <=
  length (lower_mark_at G.Publication rank limit s command after) +
  length (lower_mark_at G.Retirement rank limit s command after).
Proof.
  destruct command; cbn [lower_visibility lower_mark_at G.marked mark_state filter indicator]; try reflexivity.
  - now destruct (lower_active_source rank limit after generation).
  - destruct (existsb (lower_active_source rank limit s) newly_closed) eqn:Visible; [|apply Nat.le_0_l].
    apply existsb_exists in Visible as (member & InBatch & Active).
    assert (Marked : In member (filter (lower_active_source rank limit s) newly_closed))
      by (apply filter_In; auto).
    destruct (filter (lower_active_source rank limit s) newly_closed); [contradiction|].
    cbn [indicator length Nat.add]. lia.
Qed.

Lemma visibility_count_charged_to_marks rank limit s word :
  count_steps (lower_visibility rank limit) s word <=
  length (lower_marks G.Publication rank limit s word) +
  length (lower_marks G.Retirement rank limit s word).
Proof.
  revert s. unfold lower_marks.
  induction word as [|command rest IH]; intro s; cbn [count_steps collect length]; [reflexivity|].
  destruct (D.next s command) as [after|]; [|reflexivity]. rewrite !length_app.
  pose proof (rank_visibility_has_a_lower_mark rank limit s command after).
  specialize (IH after). lia.
Qed.

(** Even an atomic close whose actor has a different rank can charge a
    lower marked descendant, once at most for that physical generation. *)
Theorem accepted_lower_visibility_at_most_twice_lower_births rank limit word last :
  D.run_checked D.initial word = Some last ->
  count_steps (lower_visibility rank limit) D.initial word <=
  2 * length (lower_births rank limit D.initial word).
Proof.
  intro Run. pose proof (visibility_count_charged_to_marks rank limit D.initial word) as Marks.
  assert (Bound : forall kind, length (lower_marks kind rank limit D.initial word) <=
    length (lower_births rank limit D.initial word)).
  { intro kind. apply NoDup_incl_length.
    - eapply lower_marks_are_unique; exact Run.
    - eapply lower_marks_are_charged_to_lower_births; exact Run. }
  specialize (Bound G.Publication) as Publish. specialize (Bound G.Retirement) as Close. lia.
Qed.

Corollary accepted_lower_visibility_at_most_twice_lower_begins rank limit word last :
  D.run_checked D.initial word = Some last ->
  count_steps (lower_visibility rank limit) D.initial word <=
  2 * count_steps (lower_begin rank limit) D.initial word.
Proof.
  intro Run. rewrite <- lower_births_count_exactly_lower_admitted_begins.
  eapply accepted_lower_visibility_at_most_twice_lower_births; exact Run.
Qed.

End VisibilityBudget.
Print Assumptions VisibilityBudget.lower_marks_are_charged_to_lower_births.
Print Assumptions VisibilityBudget.accepted_lower_visibility_at_most_twice_lower_begins.
