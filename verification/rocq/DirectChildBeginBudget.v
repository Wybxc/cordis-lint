(** A quantitative consequence of any sound strict-shrink law for successive
    physical begins of one child. The law can examine the exact accepted
    histories and gaps even when generation IDs have been interleaved. *)
From Stdlib Require Import List PeanoNat Lia.
Require DirectLifecycle DirectSpawnBudget.
Import ListNotations.

Module ChildBeginBudget.
Module D := DirectLifecycle.DirectReplay.

Definition capture_of i command : list D.View :=
  match command with
  | D.Begin instance _ captured => if instance =? i then [captured] else []
  | _ => []
  end.

Definition captures_of i word := flat_map (capture_of i) word.

Definition no_begin_for i command := forall generation view, command <> D.Begin i generation view.

(** The law is local to the measured word, so another trace may reuse the
    same numeral for an entirely unrelated instance. *)
Definition successive_capture_shrink i word :=
  forall history first_capture first_generation gap next_capture next_generation suffix
      before started middle later,
    word = history ++ (D.Begin i first_generation first_capture ::
      gap ++ D.Begin i next_generation next_capture :: suffix) ->
    D.run_checked D.initial history = Some before ->
    D.next before (D.Begin i first_generation first_capture) = Some started ->
    D.run_checked started gap = Some middle ->
    Forall (no_begin_for i) gap ->
    D.next middle (D.Begin i next_generation next_capture) = Some later ->
    length next_capture < length first_capture.

Lemma capture_of_is_matching_begin i c captured :
  capture_of i c = [captured] -> exists generation, c = D.Begin i generation captured.
Proof.
  destruct c; cbn [capture_of]; try discriminate.
  destruct (instance =? i) eqn:Same; [|discriminate].
  apply Nat.eqb_eq in Same as ->. intro Equal. injection Equal as ->. eauto.
Qed.

Lemma capture_of_empty_means_no_begin i c :
  capture_of i c = [] -> no_begin_for i c.
Proof.
  intros Missing generation view ->. cbn [capture_of] in Missing.
  now rewrite Nat.eqb_refl in Missing.
Qed.

Lemma empty_captures_have_no_matching_begins i word :
  captures_of i word = [] -> Forall (no_begin_for i) word.
Proof.
  induction word as [|command rest IH]; intro Empty; [constructor|].
  unfold captures_of in Empty. cbn [flat_map] in Empty.
  apply app_eq_nil in Empty as [Head Tail].
  constructor; [now apply capture_of_empty_means_no_begin|now apply IH].
Qed.

Lemma split_at_projected_capture i word prior captured later :
  captures_of i word = prior ++ captured :: later ->
  exists history generation suffix,
    word = history ++ D.Begin i generation captured :: suffix /\
    captures_of i history = prior /\ captures_of i suffix = later.
Proof.
  revert prior. induction word as [|command rest IH]; intros prior Equal.
  - unfold captures_of in Equal. cbn [flat_map] in Equal. destruct prior; discriminate.
  - unfold captures_of in Equal. cbn [flat_map] in Equal.
    assert (Head : capture_of i command = [] \/ exists v, capture_of i command = [v]).
    { destruct command; cbn [capture_of]; try (left; reflexivity).
      destruct (instance =? i); eauto. }
    destruct Head as [Missing|(v & Recorded)].
    + rewrite Missing in Equal. cbn [app] in Equal.
      destruct (IH _ Equal) as (history & generation & suffix & Word & Before & After).
      exists (command :: history), generation, suffix. split; [now rewrite <- app_comm_cons, Word|].
      split; [|exact After]. unfold captures_of in *. cbn [flat_map]. now rewrite Missing.
    + rewrite Recorded in Equal. cbn [app] in Equal. destruct prior as [|earlier prior].
      * cbn [app] in Equal. injection Equal as -> Tail.
        apply capture_of_is_matching_begin in Recorded as (g & ->).
        exists [], g, rest. repeat split; assumption || reflexivity.
      * cbn [app] in Equal. injection Equal as -> Tail.
        destruct (IH _ Tail) as (history & generation & suffix & Word & Before & After).
        exists (command :: history), generation, suffix. split; [now rewrite <- app_comm_cons, Word|].
        split; [|exact After]. unfold captures_of in *. cbn [flat_map]. now rewrite Recorded, Before.
Qed.

Lemma consecutive_projected_captures_have_gap i word prior earlier later tail :
  captures_of i word = prior ++ earlier :: later :: tail ->
  exists history first_generation gap next_generation suffix,
    word = history ++ (D.Begin i first_generation earlier ::
      gap ++ D.Begin i next_generation later :: suffix) /\
    captures_of i gap = [].
Proof.
  intro Listed. apply split_at_projected_capture in Listed as (history & first & rest & Word & _ & Captures).
  change (captures_of i rest = [] ++ later :: tail) in Captures.
  apply split_at_projected_capture in Captures as (gap & next & suffix & Rest & NoMatch & _).
  exists history, first, gap, next, suffix. now rewrite <- Rest.
Qed.

Lemma accepted_projected_neighbors_shrink i word last prior earlier later tail :
  D.run_checked D.initial word = Some last ->
  successive_capture_shrink i word ->
  captures_of i word = prior ++ earlier :: later :: tail ->
  length later < length earlier.
Proof.
  intros Accepted Shrink Listed.
  apply consecutive_projected_captures_have_gap in Listed
    as (history & g & gap & next_g & suffix & Shape & NoMatch).
  rewrite Shape in Accepted.
  apply DirectSpawnBudget.SpawnBudget.accepted_prefix_split in Accepted as (before & History & Rest).
  cbn [D.run_checked] in Rest.
  destruct (D.next before (D.Begin i g earlier)) as [started|] eqn:First; [|discriminate].
  cbn [D.then_check] in Rest.
  apply DirectSpawnBudget.SpawnBudget.accepted_prefix_split in Rest as (middle & Gap & Tail).
  cbn [D.run_checked] in Tail.
  destruct (D.next middle (D.Begin i next_g later)) as [after|] eqn:Next; [|discriminate].
  apply empty_captures_have_no_matching_begins in NoMatch.
  exact (Shrink history earlier g gap later next_g suffix before started middle after Shape History First Gap NoMatch Next).
Qed.

Fixpoint shrinking_captures (captures : list D.View) :=
  match captures with
  | [] => True
  | earlier :: rest =>
      match rest with [] => True | later :: _ => length later < length earlier end /\
      shrinking_captures rest
  end.

Lemma shrinking_captures_from_adjacent captures :
  (forall prior earlier later tail, captures = prior ++ earlier :: later :: tail -> length later < length earlier) ->
  shrinking_captures captures.
Proof.
  induction captures as [|older rest IH]; intro Shrinks; [exact I|].
  cbn [shrinking_captures]. split.
  - destruct rest as [|newer tail]; [exact I|].
    apply (Shrinks [] older newer tail). reflexivity.
  - apply IH. intros prior earlier later tail At.
    apply (Shrinks (older :: prior) earlier later tail). now rewrite <- app_comm_cons, At.
Qed.

Lemma strict_capture_chain_has_length_budget (first : D.View) rest :
  shrinking_captures (first :: rest) -> length (first :: rest) <= S (length first).
Proof.
  revert first. induction rest as [|next tail IH]; intros first Shrinks; [cbn [length]; lia|].
  cbn [shrinking_captures] in Shrinks. destruct Shrinks as [Decrease Further].
  specialize (IH _ Further). cbn [length] in *. lia.
Qed.

Theorem accepted_begins_within_first_capture i word last :
  D.run_checked D.initial word = Some last ->
  successive_capture_shrink i word ->
  let captures := captures_of i word in
  match captures with
  | [] => True
  | first :: _ => length captures <= S (length first)
  end.
Proof.
  intros Accepted Shrink. cbn zeta.
  assert (Chain : shrinking_captures (captures_of i word)).
  { apply shrinking_captures_from_adjacent. intros prior earlier later tail Listed.
    exact (accepted_projected_neighbors_shrink i word last prior earlier later tail Accepted Shrink Listed). }
  destruct (captures_of i word) as [|first rest]; [exact I|].
  now apply strict_capture_chain_has_length_budget.
Qed.

Lemma resolved_view_within_requirements s parent requirements view :
  D.resolve_requirements s parent requirements = Some view -> length view <= length requirements.
Proof.
  revert view. induction requirements as [|requirement rest IH]; intros view Resolved;
    cbn [D.resolve_requirements] in Resolved.
  - injection Resolved as <-. reflexivity.
  - destruct (D.find_requirement s parent requirement) as [provider|]; cycle 1.
    + destruct (D.optional requirement); [|discriminate]. specialize (IH _ Resolved).
      cbn [length]. lia.
    + destruct (D.resolve_requirements s parent rest) as [tail|] eqn:Tail; [|discriminate].
      specialize (IH tail eq_refl). cbn [option_map] in Resolved.
      injection Resolved as <-. cbn [length]. lia.
Qed.

Theorem accepted_begin_capture_within_declaration s after i generation view :
  D.next s (D.Begin i generation view) = Some after ->
  exists instance declaration,
    D.get (D.instances s) i = Some instance /\ D.definition_of s instance = Some declaration /\
    length view <= length (D.requirements declaration).
Proof.
  intro Accepted. apply D.accepted_begin in Accepted as (instance & declaration & At & Declared & Resolved & _).
  exists instance, declaration. repeat split; try assumption.
  unfold D.compute_view in Resolved. rewrite Declared in Resolved. cbn [D.then_check] in Resolved.
  destruct (D.parent_generation instance) as [parent|].
  - destruct (D.active_id s parent); [|discriminate]. eapply resolved_view_within_requirements; eassumption.
  - eapply resolved_view_within_requirements; eassumption.
Qed.

Lemma lost_binding_gives_strict_length (earlier later : D.View) :
  NoDup later -> incl later earlier ->
  (exists binding, In binding earlier /\ ~ In binding later) ->
  length later < length earlier.
Proof.
  intros Unique Included (binding & Before & Missing).
  assert (Extended : NoDup (binding :: later)) by now constructor.
  assert (Inside : incl (binding :: later) earlier).
  { intros key [<-|InTail]; [exact Before|now apply Included]. }
  pose proof (NoDup_incl_length Extended Inside). cbn [length] in H. lia.
Qed.

(** A nonempty count can be charged to the actual first admitted
    declaration, including declarations installed partway through the word. *)
Theorem accepted_begins_within_first_declaration i word last :
  D.run_checked D.initial word = Some last ->
  successive_capture_shrink i word ->
  captures_of i word = [] \/
  exists history generation first suffix before started instance declaration,
    word = history ++ D.Begin i generation first :: suffix /\
    captures_of i history = [] /\
    D.run_checked D.initial history = Some before /\
    D.next before (D.Begin i generation first) = Some started /\
    D.get (D.instances before) i = Some instance /\ D.definition_of before instance = Some declaration /\
    length (captures_of i word) <= S (length first) /\
    length first <= length (D.requirements declaration).
Proof.
  intros Run Shrink.
  pose proof (accepted_begins_within_first_capture i word last Run Shrink) as Bound.
  destruct (captures_of i word) as [|first rest] eqn:Captures; [now left|right].
  assert (First : captures_of i word = [] ++ first :: rest) by exact Captures.
  apply split_at_projected_capture in First as (history & generation & suffix & Whole & NoPrior & _).
  assert (Accept : D.run_checked D.initial (history ++ D.Begin i generation first :: suffix) = Some last)
    by now rewrite <- Whole.
  apply DirectSpawnBudget.SpawnBudget.accepted_prefix_split in Accept as (before & History & Tail).
  cbn [D.run_checked] in Tail.
  destruct (D.next before (D.Begin i generation first)) as [started|] eqn:Begin; [|discriminate].
  apply accepted_begin_capture_within_declaration in Begin as Declared.
  destruct Declared as (instance & declaration & At & Decl & Short).
  exists history, generation, first, suffix, before, started, instance, declaration.
  repeat split; assumption.
Qed.

End ChildBeginBudget.
Print Assumptions ChildBeginBudget.accepted_begins_within_first_capture.
Print Assumptions ChildBeginBudget.accepted_begin_capture_within_declaration.
Print Assumptions ChildBeginBudget.accepted_begins_within_first_declaration.
