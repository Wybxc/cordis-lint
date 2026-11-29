(** Finite analysis terms with one distinguished borrowed authority.
    Concrete lowering chooses which formal slots denote that same token.
    This module proves the internal transfer rules, independently of a
    TypeScript evaluator or the runtime receipt language. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Import ListNotations.

Module AffineSummary.

Definition Environment := nat -> bool.
Definition bind (borrowed : bool) (env : Environment) : Environment :=
  fun slot => match slot with 0 => borrowed | S previous => env previous end.
Definition instantiate (env : Environment) (arguments : nat -> nat) : Environment :=
  fun slot => env (arguments slot).

Inductive Exit := Falling | Returning | ReturningBorrow | Throwing.
Definition return_exit (borrowed : bool) := if borrowed then ReturningBorrow else Returning.

Section Language.
Context {Phase Atom : Type}.

Inductive Event :=
| UseBorrow
| EscapeBorrow
| Immediate (phase : Phase) (effect : Atom).

Inductive Term :=
| Skip
| Use (slot : nat)
| Escape (slot : nat)
| Perform (effect : Atom)
| Return
| ReturnSlot (slot : nat)
| Throw
| Seq (first rest : Term)
| Branch (constant : option bool) (yes no : Term)
| Alias (slot : nat) (body : Term)
| Call (arguments : nat -> nat) (body rest : Term).

Definition one_if (observed : bool) event : list Event :=
  if observed then [event] else [].

(** Normal helper returns bind their result at slot zero. The caller's
    previous slots shift by one. A borrowed result inside a direct helper
    call keeps its identity. Only an outward borrowed return or an explicit
    escape event violates the boundary checked below. *)
Inductive execution (phase : Phase) : Environment -> Term -> Exit -> list Event -> Prop :=
| exec_skip env : execution phase env Skip Falling []
| exec_use env slot :
    execution phase env (Use slot) Falling (one_if (env slot) UseBorrow)
| exec_escape env slot :
    execution phase env (Escape slot) Falling (one_if (env slot) EscapeBorrow)
| exec_effect env effect :
    execution phase env (Perform effect) Falling [Immediate phase effect]
| exec_return env : execution phase env Return Returning []
| exec_return_slot env slot :
    execution phase env (ReturnSlot slot) (return_exit (env slot)) []
| exec_throw env : execution phase env Throw Throwing []
| exec_follow env first rest out earlier later :
    execution phase env first Falling earlier ->
    execution phase env rest out later ->
    execution phase env (Seq first rest) out (earlier ++ later)
| exec_exit env first rest out events :
    out <> Falling -> execution phase env first out events ->
    execution phase env (Seq first rest) out events
| exec_yes env condition yes no out events :
    condition <> Some false -> execution phase env yes out events ->
    execution phase env (Branch condition yes no) out events
| exec_no env condition yes no out events :
    condition <> Some true -> execution phase env no out events ->
    execution phase env (Branch condition yes no) out events
| exec_alias env slot body out events :
    execution phase (bind (env slot) env) body out events ->
    execution phase env (Alias slot body) out events
| exec_call_plain env arguments body rest callee_out out earlier later :
    (callee_out = Falling \/ callee_out = Returning) ->
    execution phase (instantiate env arguments) body callee_out earlier ->
    execution phase (bind false env) rest out later ->
    execution phase env (Call arguments body rest) out (earlier ++ later)
| exec_call_borrow env arguments body rest out earlier later :
    execution phase (instantiate env arguments) body ReturningBorrow earlier ->
    execution phase (bind true env) rest out later ->
    execution phase env (Call arguments body rest) out (earlier ++ later)
| exec_call_throw env arguments body rest events :
    execution phase (instantiate env arguments) body Throwing events ->
    execution phase env (Call arguments body rest) Throwing events.

Definition Bounds := Exit -> option nat.
Definition exit_eq : forall first second : Exit, {first = second} + {first <> second}.
Proof. decide equality. Defined.

Definition at_exit (expected : Exit) (upper : nat) : Bounds :=
  fun reported => if exit_eq reported expected then Some upper else None.

Definition choice (left right : option nat) : option nat :=
  match left, right with
  | Some a, Some b => Some (Nat.max a b)
  | None, _ => right
  | _, None => left
  end.
Definition plus (left right : option nat) : option nat :=
  match left, right with Some a, Some b => Some (a + b) | _, _ => None end.

(** [None] means the exit is unreachable in the summary. The preceding
    statement's abrupt exits never pay for the rest of the sequence. *)
Definition consecutive (left right : Bounds) : Bounds := fun exit =>
  choice (match exit with Falling => None | _ => left exit end)
    (plus (left Falling) (right exit)).
Definition conditional (constant : option bool) (yes no : Bounds) : Bounds :=
  match constant with
  | Some true => yes | Some false => no
  | None => fun exit => choice (yes exit) (no exit)
  end.
Definition after_call (callee plain borrowed : Bounds) : Bounds := fun exit =>
  choice (match exit with Throwing => callee Throwing | _ => None end)
    (choice (plus (choice (callee Falling) (callee Returning)) (plain exit))
      (plus (callee ReturningBorrow) (borrowed exit))).

Fixpoint cost (weight : Event -> nat) events :=
  match events with [] => 0 | event :: rest => weight event + cost weight rest end.

(** A reusable summary is parameterized by phase, formal alias bindings,
    metric, and exit. Its call rule composes the callee summary with its
    continuations using both possible returned authority classes. *)
Fixpoint summarize (term : Term) (phase : Phase) (env : Environment) (weight : Event -> nat) : Bounds :=
  match term with
  | Skip => at_exit Falling 0
  | Use slot => at_exit Falling (cost weight (one_if (env slot) UseBorrow))
  | Escape slot => at_exit Falling (cost weight (one_if (env slot) EscapeBorrow))
  | Perform effect => at_exit Falling (weight (Immediate phase effect))
  | Return => at_exit Returning 0
  | ReturnSlot slot => at_exit (return_exit (env slot)) 0
  | Throw => at_exit Throwing 0
  | Seq first rest => consecutive (summarize first phase env weight) (summarize rest phase env weight)
  | Branch test yes no => conditional test (summarize yes phase env weight) (summarize no phase env weight)
  | Alias slot body => summarize body phase (bind (env slot) env) weight
  | Call arguments body rest =>
      after_call (summarize body phase (instantiate env arguments) weight)
        (summarize rest phase (bind false env) weight) (summarize rest phase (bind true env) weight)
  end.

Definition accounts (upper : option nat) (observed : nat) :=
  exists limit, upper = Some limit /\ observed <= limit.

Lemma exact_exit_accounts exit upper :
  accounts (at_exit exit upper exit) upper.
Proof.
  unfold at_exit. destruct (exit_eq exit exit); [exists upper; auto|contradiction].
Qed.

Lemma choice_accounts_left left right value :
  accounts left value -> accounts (choice left right) value.
Proof.
  intros (limit & -> & Bound). destruct right as [other|].
  - exists (Nat.max limit other). split; [reflexivity|lia].
  - now exists limit.
Qed.
Lemma choice_accounts_right left right value :
  accounts right value -> accounts (choice left right) value.
Proof.
  intros (limit & -> & Bound). destruct left as [other|].
  - exists (Nat.max other limit). split; [reflexivity|lia].
  - now exists limit.
Qed.
Lemma sequence_adds_bounds earlier later a b :
  accounts earlier a -> accounts later b -> accounts (plus earlier later) (a + b).
Proof.
  intros (first & -> & A) (rest & -> & B). exists (first + rest). split; [reflexivity|lia].
Qed.
Lemma trace_cost_app weight first rest :
  cost weight (first ++ rest) = cost weight first + cost weight rest.
Proof. induction first as [|event tail IH]; [reflexivity|]. cbn [cost app]. lia. Qed.

Lemma known_or_unknown_branch_accounts_left constant yes no out value :
  constant <> Some false -> accounts (yes out) value ->
  accounts (conditional constant yes no out) value.
Proof.
  intros Reach Bound. destruct constant as [[|]|]; [exact Bound|contradiction|].
  apply choice_accounts_left. exact Bound.
Qed.
Lemma known_or_unknown_branch_accounts_right constant yes no out value :
  constant <> Some true -> accounts (no out) value ->
  accounts (conditional constant yes no out) value.
Proof.
  intros Reach Bound. destruct constant as [[|]|]; [contradiction|exact Bound|].
  apply choice_accounts_right. exact Bound.
Qed.

(** All paths of the concrete source-independent term obey the same
    parameterized summary. The theorem quantifies over each metric,
    including escaped uses, total effects, and phase-specific effects. *)
Theorem inferred_summary_sound phase env term out events weight :
  execution phase env term out events ->
  accounts (summarize term phase env weight out) (cost weight events).
Proof.
  intro Run. induction Run; cbn [summarize].
  - apply exact_exit_accounts.
  - apply exact_exit_accounts.
  - apply exact_exit_accounts.
  - change (accounts (at_exit Falling (weight (Immediate phase effect)) Falling)
      (weight (Immediate phase effect) + 0)). rewrite Nat.add_0_r. apply exact_exit_accounts.
  - apply exact_exit_accounts.
  - apply exact_exit_accounts.
  - apply exact_exit_accounts.
  - unfold consecutive. apply choice_accounts_right. rewrite trace_cost_app. now apply sequence_adds_bounds.
  - unfold consecutive. apply choice_accounts_left. destruct out; contradiction || exact IHRun.
  - now apply known_or_unknown_branch_accounts_left.
  - now apply known_or_unknown_branch_accounts_right.
  - exact IHRun.
  - unfold after_call. apply choice_accounts_right, choice_accounts_left.
    rewrite trace_cost_app. apply sequence_adds_bounds; [|exact IHRun2].
    destruct H as [-> | ->].
    + now apply choice_accounts_left.
    + now apply choice_accounts_right.
  - unfold after_call. apply choice_accounts_right, choice_accounts_right.
    rewrite trace_cost_app. now apply sequence_adds_bounds.
  - unfold after_call. now apply choice_accounts_left.
Qed.

Lemma at_exit_some expected out bound maximum :
  at_exit expected bound out = Some maximum -> out = expected /\ maximum = bound.
Proof.
  unfold at_exit. destruct (exit_eq out expected); [intros [= <-]; auto|discriminate].
Qed.

Lemma choice_some_from_one side other maximum :
  choice side other = Some maximum -> side = Some maximum \/ other = Some maximum.
Proof.
  destruct side as [a|], other as [b|]; cbn [choice]; try solve [intuition discriminate].
  intros [= <-]. destruct (a <=? b) eqn:Order.
  - apply Nat.leb_le in Order. right. now rewrite Nat.max_r.
  - apply Nat.leb_gt in Order. left. rewrite Nat.max_l; lia || reflexivity.
Qed.

Lemma plus_some_from_both left right maximum :
  plus left right = Some maximum ->
  exists a b, left = Some a /\ right = Some b /\ maximum = a + b.
Proof.
  destruct left as [a|], right as [b|]; cbn [plus]; try discriminate.
  intros [= <-]. exists a, b. auto.
Qed.

(** An upper bound with a defined exit is witnessed by a path in this
    finite IR. An unknown condition allows either arm by definition.
    A path in this model alone cannot establish that its lowering from
    JavaScript has a feasible violating execution. *)
Theorem inferred_bound_has_an_ir_witness phase term weight :
  forall env out maximum, summarize term phase env weight out = Some maximum ->
  exists events, execution phase env term out events /\ cost weight events = maximum.
Proof.
  induction term; intros env out maximum Bound; cbn [summarize] in Bound.
  all: try solve [
    apply at_exit_some in Bound as [-> ->];
    eexists; split; [constructor | reflexivity || (cbn [cost]; apply Nat.add_0_r)]].
  - unfold consecutive in Bound. apply choice_some_from_one in Bound as [Early|Both].
    + assert (Abrupt : out <> Falling) by (intros ->; discriminate).
      assert (First : summarize term1 phase env weight out = Some maximum)
        by (destruct out; assumption || discriminate).
      destruct (IHterm1 _ _ _ First) as (events & Run & Cost).
      exists events. split; [now apply exec_exit|exact Cost].
    + apply plus_some_from_both in Both as (a & b & First & Rest & ->).
      destruct (IHterm1 _ _ _ First) as (earlier & RanFirst & CostA).
      destruct (IHterm2 _ _ _ Rest) as (later & RanRest & CostB).
      exists (earlier ++ later). split; [now apply exec_follow|].
      now rewrite trace_cost_app, CostA, CostB.
  - unfold conditional in Bound. destruct constant as [[|]|].
    + destruct (IHterm1 _ _ _ Bound) as (events & Run & Cost).
      exists events. split; [now apply exec_yes|exact Cost].
    + destruct (IHterm2 _ _ _ Bound) as (events & Run & Cost).
      exists events. split; [now apply exec_no|exact Cost].
    + apply choice_some_from_one in Bound as [Yes|No].
      * destruct (IHterm1 _ _ _ Yes) as (events & Run & Cost).
        exists events. split; [now apply exec_yes|exact Cost].
      * destruct (IHterm2 _ _ _ No) as (events & Run & Cost).
        exists events. split; [now apply exec_no|exact Cost].
  - destruct (IHterm _ _ _ Bound) as (events & Run & Cost).
    exists events. split; [now apply exec_alias|exact Cost].
  - unfold after_call in Bound. apply choice_some_from_one in Bound as [Abrupt|Normal].
    + destruct out; try discriminate.
      destruct (IHterm1 _ _ _ Abrupt) as (events & Run & Cost).
      exists events. split; [now apply exec_call_throw|exact Cost].
    + apply choice_some_from_one in Normal as [Plain|Borrowed].
      * apply plus_some_from_both in Plain as (a & b & Callee & Caller & ->).
        destruct (IHterm2 _ _ _ Caller) as (later & RanRest & CostB).
        apply choice_some_from_one in Callee as [Fall|Return].
        -- destruct (IHterm1 _ _ _ Fall) as (earlier & RanFirst & CostA).
           exists (earlier ++ later). split.
           ++ apply exec_call_plain with (callee_out := Falling); [now left|exact RanFirst|exact RanRest].
           ++ now rewrite trace_cost_app, CostA, CostB.
        -- destruct (IHterm1 _ _ _ Return) as (earlier & RanFirst & CostA).
           exists (earlier ++ later). split.
           ++ apply exec_call_plain with (callee_out := Returning); [now right|exact RanFirst|exact RanRest].
           ++ now rewrite trace_cost_app, CostA, CostB.
      * apply plus_some_from_both in Borrowed as (a & b & Callee & Caller & ->).
        destruct (IHterm1 _ _ _ Callee) as (earlier & RanFirst & CostA).
        destruct (IHterm2 _ _ _ Caller) as (later & RanRest & CostB).
        exists (earlier ++ later). split; [now apply exec_call_borrow|].
        now rewrite trace_cost_app, CostA, CostB.
Qed.

Theorem finite_term_has_an_execution phase term :
  forall env, exists out events, execution phase env term out events.
Proof.
  induction term; intro env; try solve [eexists; eexists; constructor].
  - destruct (IHterm1 env) as (out & earlier & First).
    destruct out.
    + destruct (IHterm2 env) as (out & later & Rest).
      exists out, (earlier ++ later). now apply exec_follow.
    + exists Returning, earlier. apply exec_exit; [discriminate|exact First].
    + exists ReturningBorrow, earlier. apply exec_exit; [discriminate|exact First].
    + exists Throwing, earlier. apply exec_exit; [discriminate|exact First].
  - destruct constant as [[|]|].
    + destruct (IHterm1 env) as (out & events & Chosen).
      exists out, events. now apply exec_yes.
    + destruct (IHterm2 env) as (out & events & Chosen).
      exists out, events. now apply exec_no.
    + destruct (IHterm1 env) as (out & events & Chosen).
      exists out, events. now apply exec_yes.
  - destruct (IHterm (bind (env slot) env)) as (out & events & Body).
    exists out, events. now apply exec_alias.
  - destruct (IHterm1 (instantiate env arguments)) as (out & earlier & Body).
    destruct out.
    + destruct (IHterm2 (bind false env)) as (out & later & Rest).
      exists out, (earlier ++ later). apply exec_call_plain with (callee_out := Falling); [now left|exact Body|exact Rest].
    + destruct (IHterm2 (bind false env)) as (out & later & Rest).
      exists out, (earlier ++ later). apply exec_call_plain with (callee_out := Returning); [now right|exact Body|exact Rest].
    + destruct (IHterm2 (bind true env)) as (out & later & Rest).
      exists out, (earlier ++ later). now apply exec_call_borrow.
    + exists Throwing, earlier. now apply exec_call_throw.
Qed.

Definition max_exit_count (upper : Bounds) := fun limit =>
  forallb (fun exit => match upper exit with Some bound => bound <=? limit | None => true end)
    [Falling; Returning; ReturningBorrow; Throwing].
Definition no_borrow_return (upper : Bounds) :=
  match upper ReturningBorrow with Some _ => false | None => true end.
Definition uses event := match event with UseBorrow => 1 | _ => 0 end.
Definition escapes event := match event with EscapeBorrow => 1 | _ => 0 end.

Definition affine_sealed (term : Term) phase env :=
  max_exit_count (summarize term phase env uses) 1 &&
  max_exit_count (summarize term phase env escapes) 0 &&
  no_borrow_return (summarize term phase env uses).

Lemma every_exit_bound upper n out count :
  max_exit_count upper n = true -> accounts (upper out) count -> count <= n.
Proof.
  unfold max_exit_count. intros Checked (limit & At & Below).
  apply forallb_forall with (x := out) in Checked.
  - rewrite At in Checked. apply Nat.leb_le in Checked. lia.
  - destruct out; cbn [In]; tauto.
Qed.

Theorem affine_sealed_is_sound term phase env out events :
  affine_sealed term phase env = true -> execution phase env term out events ->
  cost uses events <= 1 /\ cost escapes events = 0 /\ out <> ReturningBorrow.
Proof.
  unfold affine_sealed. intros Checked Run.
  rewrite !andb_true_iff in Checked. destruct Checked as [[Uses Escapes] Return].
  pose proof (inferred_summary_sound _ _ _ _ _ uses Run) as AmongUses.
  pose proof (inferred_summary_sound _ _ _ _ _ escapes Run) as AmongEscapes.
  split; [eapply every_exit_bound; eassumption|split].
  - pose proof (every_exit_bound _ _ _ _ Escapes AmongEscapes). lia.
  - intros ->. destruct AmongUses as (n & Written & _).
    unfold no_borrow_return in Return. now rewrite Written in Return.
Qed.

(** Finite summaries can use different weights for total admitted effects
    and a structural projection without treating the two bounds as equal. *)
Corollary checked_metric_upper_bound term phase env out events weight limit :
  max_exit_count (summarize term phase env weight) limit = true ->
  execution phase env term out events -> cost weight events <= limit.
Proof.
  intros Checked Run. eapply every_exit_bound; [exact Checked|].
  eapply inferred_summary_sound. exact Run.
Qed.
End Language.

Module Examples.
Definition env : Environment := fun slot => Nat.eqb slot 0.
Definition shared (_ : nat) := 0.
Definition unchanged (slot : nat) := slot.
Definition seal (term : @Term unit) := affine_sealed term tt env.

Example two_forwarders_share_the_borrow :
  seal (Call shared (Call shared (Use 0) Skip) Skip) = true.
Proof. reflexivity. Qed.

Example aliased_sequential_formals_spend_twice :
  seal (Call shared (Seq (Use 0) (Use 1)) Skip) = false.
Proof. reflexivity. Qed.

Example aliased_alternative_formals_spend_at_most_once :
  seal (Call shared (Branch None (Use 0) (Use 1)) Skip) = true.
Proof. reflexivity. Qed.

Example helper_return_transfers_to_a_same_region_binding :
  seal (Call unchanged (ReturnSlot 0) (Use 0)) = true.
Proof. reflexivity. Qed.

Example outward_return_is_an_escape :
  seal (Call unchanged (ReturnSlot 0) (ReturnSlot 0)) = false.
Proof. reflexivity. Qed.

Example explicit_escape_is_refused_by_sealing :
  seal (Escape 0) = false.
Proof. reflexivity. Qed.

Example constant_dead_branch_does_not_emit_its_escape :
  seal (Branch (Some false) (Escape 0) (Use 0)) = true.
Proof. reflexivity. Qed.

Example thrown_helper_skips_the_continuation :
  seal (Call unchanged (Seq (Use 0) Throw) (Seq (Escape 1) (Use 1))) = true.
Proof. reflexivity. Qed.

Inductive Effect := Provide | Register.
Definition all_managed (event : @Event unit Effect) :=
  match event with Immediate _ _ => 1 | _ => 0 end.
Definition structural (event : @Event unit Effect) :=
  match event with Immediate _ Provide => 1 | _ => 0 end.

Example registration_costs_a_managed_effect_and_no_structural_effect :
  max_exit_count (summarize (Perform Register) tt env all_managed) 0 = false /\
  max_exit_count (summarize (Perform Register) tt env structural) 0 = true.
Proof. now split. Qed.

End Examples.
End AffineSummary.

Print Assumptions AffineSummary.inferred_summary_sound.
Print Assumptions AffineSummary.finite_term_has_an_execution.
Print Assumptions AffineSummary.affine_sealed_is_sound.
Print Assumptions AffineSummary.checked_metric_upper_bound.
Print Assumptions AffineSummary.inferred_bound_has_an_ir_witness.
