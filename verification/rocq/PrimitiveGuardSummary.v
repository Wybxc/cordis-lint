(** Pure observations used to refine the existing affine effect IR. A bound
    subject denotes one already initialized immutable runtime value. The source
    frontend must establish that mapping and faithful effect/completion prefixes
    before using these rules. A TypeScript declared type supplies no fact here. *)
From Stdlib Require Import List Bool PeanoNat ZArith.
From Corelib Require Import SpecFloat.
Require Import AffineEffectSummary.
Import ListNotations.

Module GuardSummary.
Module A := AffineEffectSummary.AffineSummary.

Definition Order := option comparison.
Definition Mask := Order -> bool.
Definition orders : list Order := [Some Lt; Some Eq; Some Gt; None].

Inductive Comparison := Less | LessEqual | Greater | GreaterEqual | StrictEqual | StrictNotEqual.

Definition comparison_mask (op : Comparison) : Mask :=
  fun order =>
    match op, order with
    | Less, Some Lt | LessEqual, Some (Lt | Eq)
    | Greater, Some Gt | GreaterEqual, Some (Gt | Eq)
    | StrictEqual, Some Eq => true
    | StrictNotEqual, Some Eq => false
    | StrictNotEqual, _ => true
    | _, _ => false
    end.

Definition reverse_order (order : Order) : Order := option_map CompOpp order.

Lemma opposite_ieee_order x y :
  SFcompare y x = reverse_order (SFcompare x y).
Proof.
  destruct x, y; cbn [SFcompare reverse_order option_map];
    repeat match goal with b : bool |- _ => destruct b end; try reflexivity;
    fold Pos.compare; rewrite (Z.compare_antisym e e0), (Pos.compare_antisym m m0);
    destruct (Z.compare e e0), (Pos.compare m m0); reflexivity.
Qed.

(** SameValueZero joins the two zeros. Numeric pivots otherwise use a
    canonical IEEE representation; the model does not parse JS numeric text. *)
Definition pivot_key (pivot : spec_float) : spec_float :=
  match pivot with S754_zero _ => S754_zero false | _ => pivot end.

Definition pivot_eq_dec (x y : spec_float) : {x = y} + {x <> y}.
Proof. repeat first [apply Pos.eq_dec | apply Z.eq_dec | decide equality]. Defined.

Lemma pivot_key_preserves_comparison number pivot :
  SFcompare number (pivot_key pivot) = SFcompare number pivot.
Proof. destruct pivot; [destruct number; reflexivity|reflexivity|reflexivity|reflexivity]. Qed.

Inductive RuntimeValue :=
| Number (number : spec_float)
| OtherValue.

Definition is_number (value : RuntimeValue) :=
  match value with Number _ => true | OtherValue => false end.

Definition Values := nat -> RuntimeValue.

Inductive Probe :=
| IsNumber (slot : nat)
| NumericOrder (slot : nat) (pivot : spec_float) (operator : Comparison) (reversed : bool).

Definition observe (values : Values) (probe : Probe) : option bool :=
  match probe with
  | IsNumber slot => Some (is_number (values slot))
  | NumericOrder slot pivot op reversed =>
      match values slot with
      | Number number =>
          Some (comparison_mask op (if reversed then SFcompare pivot number else SFcompare number pivot))
      | OtherValue => None
      end
  end.

Definition normalized_mask operator (reversed : bool) : Mask :=
  fun order => comparison_mask operator (if reversed then reverse_order order else order).

Lemma normalized_comparison_exact number pivot operator reversed :
  observe (fun _ => Number number) (NumericOrder 0 pivot operator reversed) =
  Some (normalized_mask operator reversed (SFcompare number (pivot_key pivot))).
Proof.
  cbn [observe]. unfold normalized_mask. rewrite pivot_key_preserves_comparison.
  destruct reversed; [now rewrite (opposite_ieee_order number pivot)|reflexivity].
Qed.

Record Facts := assumptions {
  numeric : nat -> option bool;
  order_mask : nat -> spec_float -> Mask
}.

Definition no_facts : Facts := assumptions (fun _ => None) (fun _ _ _ => true).

Definition compatible (values : Values) (facts : Facts) : Prop :=
  (forall slot sign, numeric facts slot = Some sign -> is_number (values slot) = sign) /\
  (forall slot pivot number, values slot = Number number ->
    order_mask facts slot pivot (SFcompare number pivot) = true).

Lemma no_facts_compatible values : compatible values no_facts.
Proof. split; intros; try discriminate; reflexivity. Qed.

Definition type_refinement (facts : Facts) slot sign : Facts :=
  assumptions (fun other => if Nat.eq_dec slot other then Some sign else numeric facts other)
    (order_mask facts).

Definition order_refinement (facts : Facts) slot key (mask : Mask) : Facts :=
  assumptions (numeric facts)
    (fun other pivot order =>
      if Nat.eq_dec slot other then
        if pivot_eq_dec key pivot then mask order else order_mask facts other pivot order
      else order_mask facts other pivot order).

Definition refine (facts : Facts) (probe : Probe) (answer : bool) : option Facts :=
  match probe with
  | IsNumber slot =>
      match numeric facts slot with
      | Some sign => if Bool.eqb sign answer then Some facts else None
      | None => Some (type_refinement facts slot answer)
      end
  | NumericOrder slot pivot op reversed =>
      match numeric facts slot with
      | Some true =>
          let key := pivot_key pivot in
          let mask order := order_mask facts slot key order &&
                            Bool.eqb (normalized_mask op reversed order) answer in
          if existsb mask orders then Some (order_refinement facts slot key mask) else None
      | _ => Some facts
      end
  end.

Lemma refine_preserves_actual_path values facts probe answer :
  compatible values facts ->
  observe values probe = Some answer ->
  exists next, refine facts probe answer = Some next /\ compatible values next.
Proof.
  intros (Types & Orders) Seen. destruct probe as [slot|slot pivot op reversed].
  - cbn [refine observe] in *. inversion Seen; subst answer.
    destruct (numeric facts slot) as [sign|] eqn:Prior.
    + rewrite (Types _ _ Prior), Bool.eqb_reflx. exists facts; split; [reflexivity|now split].
    + eexists. split; [reflexivity|]. split; [|exact Orders].
      intros other sign At. cbn [type_refinement numeric] in At.
      destruct (Nat.eq_dec slot other) as [->|Different]; [congruence|].
      now apply Types.
  - cbn [refine observe] in *.
    destruct (numeric facts slot) as [[|]|] eqn:Prior;
      try solve [eexists; split; [reflexivity|now split]].
    destruct (values slot) as [number|] eqn:Value; [|discriminate].
    injection Seen as <-.
    set (key := pivot_key pivot).
    set (answer := comparison_mask op
      (if reversed then SFcompare pivot number else SFcompare number pivot)).
    set (mask := fun order => order_mask facts slot key order &&
                              Bool.eqb (normalized_mask op reversed order) answer).
    assert (Actual : mask (SFcompare number key) = true).
    { unfold mask. rewrite (Orders _ _ _ Value). cbn [andb].
      unfold answer, key, normalized_mask. rewrite pivot_key_preserves_comparison.
      destruct reversed; [rewrite (opposite_ieee_order number pivot)|]; apply Bool.eqb_reflx. }
    assert (Nonempty : existsb mask orders = true).
    { apply existsb_exists. exists (SFcompare number key). split; [|exact Actual].
      destruct (SFcompare number key) as [[| |]|]; simpl; auto. }
    rewrite Nonempty. eexists. split; [reflexivity|]. split; [exact Types|].
    intros other other_pivot other_number Observed. cbn [order_refinement order_mask].
    destruct (Nat.eq_dec slot other) as [<-|Different]; [|now eapply Orders].
    destruct (pivot_eq_dec key other_pivot) as [<-|Different]; [|now eapply Orders].
    rewrite Value in Observed. injection Observed as <-. exact Actual.
Qed.

Inductive Literal :=
| LiteralNumber (number : spec_float)
| LiteralBoolean (value : bool)
| LiteralString (utf16 : list N)
| LiteralNull | LiteralUndefined.

Definition literal_truth (literal : Literal) :=
  match literal with
  | LiteralBoolean value => value
  | LiteralNumber number =>
      match SFcompare number (S754_zero false) with Some (Lt | Gt) => true | _ => false end
  | LiteralString (_ :: _) => true
  | LiteralString [] | LiteralNull | LiteralUndefined => false
  end.

Fixpoint string_order (lhs rhs : list N) : comparison :=
  match lhs, rhs with
  | [], [] => Eq
  | [], _ => Lt
  | _, [] => Gt
  | x :: xs, y :: ys =>
      match N.compare x y with Eq => string_order xs ys | order => order end
  end.

Definition literal_eq (lhs rhs : Literal) : bool :=
  match lhs, rhs with
  | LiteralNumber x, LiteralNumber y => comparison_mask StrictEqual (SFcompare x y)
  | LiteralString x, LiteralString y => comparison_mask StrictEqual (Some (string_order x y))
  | LiteralBoolean x, LiteralBoolean y => Bool.eqb x y
  | LiteralNull, LiteralNull | LiteralUndefined, LiteralUndefined => true
  | _, _ => false
  end.

Definition literal_comparison operator lhs rhs : option bool :=
  match operator, lhs, rhs with
  | StrictEqual, _, _ => Some (literal_eq lhs rhs)
  | StrictNotEqual, _, _ => Some (negb (literal_eq lhs rhs))
  | _, LiteralNumber x, LiteralNumber y => Some (comparison_mask operator (SFcompare x y))
  | _, LiteralString x, LiteralString y => Some (comparison_mask operator (Some (string_order x y)))
  | _, _, _ => None
  end.

Inductive Test :=
| LiteralTest (literal : Literal)
| CheckedProbe (probe : Probe) (negated : bool)
| UnknownTest.

Definition compare_literals operator lhs rhs : Test :=
  match literal_comparison operator lhs rhs with
  | Some answer => LiteralTest (LiteralBoolean answer)
  | None => UnknownTest
  end.

Definition constant_or_unknown {F} (yes no : option F) :=
  match yes, no with
  | Some _, None => Some true
  | None, Some _ => Some false
  | _, _ => None
  end.

Definition branch_facts (facts : Facts) (test : Test) (truth : bool) : option Facts :=
  match test with
  | LiteralTest literal => if Bool.eqb (literal_truth literal) truth then Some facts else None
  | CheckedProbe probe negated => refine facts probe (xorb negated truth)
  | UnknownTest => Some facts
  end.

(** [UnknownTest] is an overapproximation for positive checking. Its
    nondeterministic result supplies no concrete JavaScript witness.
    A checked numeric probe has an actual number at the point of evaluation;
    effectful and coercing comparisons must instead use a prefix capable of
    representing their effects and abrupt completion. *)
Inductive test_result (values : Values) : Test -> bool -> Prop :=
| result_literal literal : test_result values (LiteralTest literal) (literal_truth literal)
| result_probe probe negated truth :
    observe values probe = Some (xorb negated truth) ->
    test_result values (CheckedProbe probe negated) truth
| result_unknown truth : test_result values UnknownTest truth.

Lemma branch_facts_preserve_actual_path values facts test truth :
  compatible values facts -> test_result values test truth ->
  exists next, branch_facts facts test truth = Some next /\ compatible values next.
Proof.
  intros Compatible Result. inversion Result; subst; cbn [branch_facts].
  - rewrite Bool.eqb_reflx. now exists facts.
  - now apply (refine_preserves_actual_path values).
  - now exists facts.
Qed.

Lemma actual_branch_is_retained {F} (yes no : option F) (truth : bool) next :
  (if truth then yes else no) = Some next ->
  constant_or_unknown yes no <> Some (negb truth).
Proof. destruct truth, yes, no; cbn [constant_or_unknown]; discriminate. Qed.

Section Effects.
Context {Phase Atom : Type}.
Local Notation Term := (@A.Term Atom).
Local Notation Event := (@A.Event Phase Atom).

(** The exact already supported affine term evaluates the condition's prefix.
    A normal result then branches on the pure observation. A thrown operand
    skips both the right operand and the arms. In a discarded-value or a
    condition context, returning the LHS value from a skipped RHS is observed
    through its truthiness. Ordinary operand values are not computed here. *)
Inductive Guard :=
| Read (effects : Term) (test : Test)
| Negate (operand : Guard)
| AndThen (left right : Guard)
| OrElse (left right : Guard).

Inductive Outcome :=
| Truth (answer : bool)
| Abrupt (exit : A.Exit).

Inductive evaluates (phase : Phase) (env : A.Environment) (values : Values) :
    Guard -> Outcome -> list Event -> Prop :=
| read_value effects test truth events :
    A.execution phase env effects A.Falling events -> test_result values test truth ->
    evaluates phase env values (Read effects test) (Truth truth) events
| read_abrupt effects test exit events :
    exit <> A.Falling -> A.execution phase env effects exit events ->
    evaluates phase env values (Read effects test) (Abrupt exit) events
| negate_value operand truth events :
    evaluates phase env values operand (Truth truth) events ->
    evaluates phase env values (Negate operand) (Truth (negb truth)) events
| negate_abrupt operand exit events :
    evaluates phase env values operand (Abrupt exit) events ->
    evaluates phase env values (Negate operand) (Abrupt exit) events
| and_skip left right events :
    evaluates phase env values left (Truth false) events ->
    evaluates phase env values (AndThen left right) (Truth false) events
| and_follow left right outcome before after :
    evaluates phase env values left (Truth true) before ->
    evaluates phase env values right outcome after ->
    evaluates phase env values (AndThen left right) outcome (before ++ after)
| and_abrupt left right exit events :
    evaluates phase env values left (Abrupt exit) events ->
    evaluates phase env values (AndThen left right) (Abrupt exit) events
| or_skip left right events :
    evaluates phase env values left (Truth true) events ->
    evaluates phase env values (OrElse left right) (Truth true) events
| or_follow left right outcome before after :
    evaluates phase env values left (Truth false) before ->
    evaluates phase env values right outcome after ->
    evaluates phase env values (OrElse left right) outcome (before ++ after)
| or_abrupt left right exit events :
    evaluates phase env values left (Abrupt exit) events ->
    evaluates phase env values (OrElse left right) (Abrupt exit) events.

Definition lower_read effects test facts go : Term :=
  let yes := branch_facts facts test true in
  let no := branch_facts facts test false in
  A.Seq effects (A.Branch (constant_or_unknown yes no)
    (match yes with Some next => go true next | None => A.Skip end)
    (match no with Some next => go false next | None => A.Skip end)).

Fixpoint lower_guard (guard : Guard) (facts : Facts) (go : bool -> Facts -> Term) : Term :=
  match guard with
  | Read effects test => lower_read effects test facts go
  | Negate operand => lower_guard operand facts (fun b => go (negb b))
  | AndThen lhs rhs => lower_guard lhs facts (fun b at_left =>
      if b then lower_guard rhs at_left go else go false at_left)
  | OrElse lhs rhs => lower_guard lhs facts (fun b at_left =>
      if b then go true at_left else lower_guard rhs at_left go)
  end.

Definition follows phase env values (go : bool -> Facts -> Term) outcome exit (events : list Event) :=
  match outcome with
  | Truth truth => forall facts, compatible values facts -> A.execution phase env (go truth facts) exit events
  | Abrupt early => exit = early /\ events = []
  end.

(** Actual guards lower into the existing affine semantics with the exact
    completion and ordered events, including the left operand in skipped and
    abrupt cases. The continuation receives only valid refined facts. *)
Theorem guard_lowering_preserves_execution phase env values guard outcome earlier :
  evaluates phase env values guard outcome earlier ->
  forall facts go exit later, compatible values facts ->
    follows phase env values go outcome exit later ->
    A.execution phase env (lower_guard guard facts go) exit (earlier ++ later).
Proof.
  intros Eval. induction Eval; intros facts go reported continuation Valid Rest;
    cbn [lower_guard follows] in *.
  - destruct (branch_facts_preserve_actual_path _ _ _ _ Valid H0) as (next & Live & Compatible).
    unfold lower_read. apply A.exec_follow; [exact H|].
    destruct truth.
    + apply A.exec_yes.
      * eapply (actual_branch_is_retained _ _ true); exact Live.
      * rewrite Live. now apply Rest.
    + apply A.exec_no.
      * eapply (actual_branch_is_retained _ _ false); exact Live.
      * rewrite Live. now apply Rest.
  - destruct Rest as [-> ->]. rewrite app_nil_r. unfold lower_read. now apply A.exec_exit.
  - now apply IHEval.
  - now apply IHEval.
  - apply IHEval; [exact Valid|]. exact Rest.
  - rewrite <- app_assoc. apply IHEval1; [exact Valid|].
    intros refined Compatible. now apply IHEval2.
  - now apply IHEval.
  - apply IHEval; [exact Valid|]. exact Rest.
  - rewrite <- app_assoc. apply IHEval1; [exact Valid|].
    intros refined Compatible. now apply IHEval2.
  - now apply IHEval.
Qed.

Inductive Program :=
| Run (term : Term)
| IfGuard (guard : Guard) (when_true when_false : Program).

Fixpoint lower (program : Program) (facts : Facts) : Term :=
  match program with
  | Run term => term
  | IfGuard guard yes no => lower_guard guard facts
      (fun truth refined => if truth then lower yes refined else lower no refined)
  end.

Inductive executes phase env values : Program -> A.Exit -> list Event -> Prop :=
| executes_run term exit events :
    A.execution phase env term exit events -> executes phase env values (Run term) exit events
| executes_branch guard yes no truth exit earlier later :
    evaluates phase env values guard (Truth truth) earlier ->
    executes phase env values (if truth then yes else no) exit later ->
    executes phase env values (IfGuard guard yes no) exit (earlier ++ later)
| executes_abrupt guard yes no exit events :
    evaluates phase env values guard (Abrupt exit) events ->
    executes phase env values (IfGuard guard yes no) exit events.

Theorem lowering_preserves_execution phase env values program exit events :
  executes phase env values program exit events ->
  forall facts, compatible values facts -> A.execution phase env (lower program facts) exit events.
Proof.
  intros Run. induction Run; intros facts Valid; cbn [lower].
  - exact H.
  - eapply guard_lowering_preserves_execution; [exact H|exact Valid|].
    intros refined Compatible. now destruct truth; apply IHRun.
  - rewrite <- (app_nil_r events).
    eapply guard_lowering_preserves_execution; [exact H|exact Valid|now split].
Qed.

Theorem checked_guarded_affine_is_sound phase env values program exit events :
  A.affine_sealed (lower program no_facts) phase env = true ->
  executes phase env values program exit events ->
  A.cost A.uses events <= 1 /\ A.cost A.escapes events = 0 /\ exit <> A.ReturningBorrow.
Proof.
  intros Checked Run. eapply A.affine_sealed_is_sound; [exact Checked|].
  eapply lowering_preserves_execution; [exact Run|apply no_facts_compatible].
Qed.
End Effects.

Module Examples.
Definition zero := S754_zero false.
Definition one := S754_finite false 4503599627370496%positive (-52)%Z.
Definition environment slot := Nat.eqb slot 0.
Definition check (program : @Program unit) := A.affine_sealed (lower program no_facts) tt environment.
Definition number : @Guard unit := Read A.Skip (CheckedProbe (IsNumber 0) false).
Definition positive : @Guard unit :=
  Read A.Skip (CheckedProbe (NumericOrder 0 zero Greater false) false).
Definition zero_ge_input : @Test := CheckedProbe (NumericOrder 0 (S754_zero true) GreaterEqual true) false.
Definition empty : @Program unit := Run A.Skip.
Definition use : @Program unit := Run (A.Use 0).

(** The two tests share the same immutable alias and numeric zero pivot. *)
Example complementary_numeric_tests_are_affine :
  check (IfGuard number
    (IfGuard positive
      (IfGuard (Read (A.Use 0) zero_ge_input) use empty)
      (IfGuard (Read A.Skip zero_ge_input) use empty))
    empty) = true.
Proof. reflexivity. Qed.

Definition not_nonpositive : @Guard unit :=
  Read (A.Use 0) (CheckedProbe (NumericOrder 0 zero LessEqual false) true).
Definition unordered_repeat : @Program unit :=
  IfGuard number (IfGuard (Negate positive) (IfGuard not_nonpositive use empty) empty) empty.

Example unordered_survives_both_negated_tests :
  check unordered_repeat = false.
Proof. reflexivity. Qed.

Example actual_nan_path_uses_the_borrow_twice :
  executes tt environment (fun _ => Number S754_nan) unordered_repeat A.Falling [A.UseBorrow; A.UseBorrow].
Proof.
  change (executes tt environment (fun _ => Number S754_nan) unordered_repeat A.Falling
    ([] ++ ([] ++ ([A.UseBorrow] ++ [A.UseBorrow])))).
  eapply executes_branch with (truth := true) (earlier := []); [|].
  { apply read_value; [constructor|]. apply result_probe. reflexivity. }
  eapply executes_branch with (truth := true) (earlier := []); [|].
  { change (evaluates tt environment (fun _ => Number S754_nan) (Negate positive) (Truth (negb false)) []).
    apply negate_value, read_value; [constructor|]. apply result_probe. reflexivity. }
  eapply executes_branch with (truth := true) (earlier := [A.UseBorrow]); [|].
  - apply read_value; [constructor|]. apply result_probe. reflexivity.
  - apply executes_run. constructor.
Qed.

Example short_circuit_keeps_the_effectful_left_operand :
  check (IfGuard (AndThen (Read (A.Use 0) (LiteralTest (LiteralBoolean false)))
    (Read (A.Escape 0) UnknownTest)) empty use) = false.
Proof. reflexivity. Qed.

Example early_throw_skips_both_right_operand_and_arms :
  check (IfGuard (OrElse (Read A.Throw UnknownTest)
    (Read (A.Escape 0) UnknownTest)) (Run (A.Escape 0)) (Run (A.Escape 0))) = true.
Proof. reflexivity. Qed.

Example string_relational_literals_use_utf16_code_units :
  literal_comparison Less (LiteralString [55357%N; 56832%N]) (LiteralString [57344%N]) = Some true.
Proof. reflexivity. Qed.

Example signed_zero_and_nan_are_distinct_from_nonzero_numbers :
  literal_eq (LiteralNumber zero) (LiteralNumber (S754_zero true)) = true /\
  literal_eq (LiteralNumber S754_nan) (LiteralNumber S754_nan) = false /\
  literal_truth (LiteralNumber one) = true.
Proof. repeat split. Qed.
End Examples.
End GuardSummary.

Print Assumptions GuardSummary.normalized_comparison_exact.
Print Assumptions GuardSummary.refine_preserves_actual_path.
Print Assumptions GuardSummary.guard_lowering_preserves_execution.
Print Assumptions GuardSummary.lowering_preserves_execution.
Print Assumptions GuardSummary.checked_guarded_affine_is_sound.
Print Assumptions GuardSummary.Examples.actual_nan_path_uses_the_borrow_twice.
