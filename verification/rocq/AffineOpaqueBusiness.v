(** An authority-free business region can lose ordinary values and unrelated
    events while retaining its possible completions. The pointwise semantic
    premise below concerns the chosen existing affine interpretation. A source
    frontend must establish the corresponding property of the actual code,
    including its footprint on the retained environment and guards.
    The existing semantics records finite, completed outcomes. Break,
    continue, exceptions caught by source finally, and host scheduling
    must be justified before they are represented by those outcomes. *)
From Stdlib Require Import List Bool PeanoNat.
Require AffineEffectSummary.
Import ListNotations.

Module OpaqueBusiness.
Module A := AffineEffectSummary.AffineSummary.

Section Projection.
Context {Phase Atom : Type}.
Local Notation Term := (@A.Term Atom).
Local Notation Event := (@A.Event Phase Atom).

Definition observed (keep : Event -> bool) := filter keep.

Definition projection (keep : Event -> bool) (source upper : Term) : Prop :=
  forall phase env exit events,
    A.execution phase env source exit events ->
    exists approximated, A.execution phase env upper exit approximated /\
      observed keep events = observed keep approximated.

Lemma projection_refl keep term : projection keep term term.
Proof. intros phase env exit events Run. now exists events. Qed.

Lemma projecting_app keep (before after : list Event) :
  observed keep (before ++ after) = observed keep before ++ observed keep after.
Proof. unfold observed. apply filter_app. Qed.

Lemma projection_seq keep first first_upper rest rest_upper :
  projection keep first first_upper ->
  projection keep rest rest_upper ->
  projection keep (A.Seq first rest) (A.Seq first_upper rest_upper).
Proof.
  intros First Rest phase env exit events Run.
  inversion Run; subst.
  - match goal with
    | H1 : A.execution phase _ first A.Falling ?left,
      H2 : A.execution phase _ rest _ ?right |- _ =>
        destruct (First _ _ _ _ H1) as (abstract_prefix & Prefix & EqualA);
        destruct (Rest _ _ _ _ H2) as (abstract_suffix & Suffix & EqualB)
    end.
    exists (abstract_prefix ++ abstract_suffix). split; [now apply A.exec_follow|].
    now rewrite !projecting_app, EqualA, EqualB.
  - match goal with H : A.execution phase _ first _ _ |- _ =>
      destruct (First _ _ _ _ H) as (abstract_prefix & Prefix & Equal)
    end.
    exists abstract_prefix. split; [now apply A.exec_exit|exact Equal].
Qed.

Lemma projection_branch keep condition yes yes_upper no no_upper :
  projection keep yes yes_upper ->
  projection keep no no_upper ->
  projection keep (A.Branch condition yes no) (A.Branch condition yes_upper no_upper).
Proof.
  intros Yes No phase env exit events Run. inversion Run; subst.
  - match goal with H : A.execution phase _ yes _ _ |- _ =>
      destruct (Yes _ _ _ _ H) as (upper & Runs & Equal)
    end.
    exists upper. split; [now apply A.exec_yes|exact Equal].
  - match goal with H : A.execution phase _ no _ _ |- _ =>
      destruct (No _ _ _ _ H) as (upper & Runs & Equal)
    end.
    exists upper. split; [now apply A.exec_no|exact Equal].
Qed.

Lemma projection_alias keep slot source upper :
  projection keep source upper ->
  projection keep (A.Alias slot source) (A.Alias slot upper).
Proof.
  intros Project phase env exit events Run. inversion Run; subst.
  match goal with H : A.execution phase _ source _ _ |- _ =>
    destruct (Project _ _ _ _ H) as (upper_events & Runs & Equal)
  end.
  exists upper_events. split; [now apply A.exec_alias|exact Equal].
Qed.

Lemma projection_call keep args body body_upper rest rest_upper :
  projection keep body body_upper ->
  projection keep rest rest_upper ->
  projection keep (A.Call args body rest) (A.Call args body_upper rest_upper).
Proof.
  intros Body Rest phase env exit events Run. inversion Run; subst.
  - match goal with
    | H1 : A.execution phase (A.instantiate _ args) body ?callee ?left,
      H2 : A.execution phase (A.bind false _) rest _ ?right |- _ =>
        destruct (Body _ _ _ _ H1) as (abstract_prefix & Prefix & EqualA);
        destruct (Rest _ _ _ _ H2) as (abstract_suffix & Suffix & EqualB);
        exists (abstract_prefix ++ abstract_suffix); split; [now apply A.exec_call_plain with (callee_out := callee)|]
    end.
    now rewrite !projecting_app, EqualA, EqualB.
  - match goal with
    | H1 : A.execution phase (A.instantiate _ args) body A.ReturningBorrow ?left,
      H2 : A.execution phase (A.bind true _) rest _ ?right |- _ =>
        destruct (Body _ _ _ _ H1) as (abstract_prefix & Prefix & EqualA);
        destruct (Rest _ _ _ _ H2) as (abstract_suffix & Suffix & EqualB)
    end.
    exists (abstract_prefix ++ abstract_suffix). split; [now apply A.exec_call_borrow|].
    now rewrite !projecting_app, EqualA, EqualB.
  - match goal with H : A.execution phase (A.instantiate _ args) body A.Throwing _ |- _ =>
      destruct (Body _ _ _ _ H) as (abstract_prefix & Prefix & Equal)
    end.
    exists abstract_prefix. split; [now apply A.exec_call_throw|exact Equal].
Qed.

(** A syntactic context is a one-hole use of an existing affine constructor.
    Plugging it yields an ordinary A.Term with no extra transition rule. *)
Inductive Context :=
| Hole
| SeqFirst (context : Context) (rest : Term)
| SeqRest (first : Term) (context : Context)
| BranchYes (condition : option bool) (context : Context) (no : Term)
| BranchNo (condition : option bool) (yes : Term) (context : Context)
| AliasBody (slot : nat) (context : Context)
| CallBody (args : nat -> nat) (context : Context) (rest : Term)
| CallRest (args : nat -> nat) (body : Term) (context : Context).

Fixpoint plug (context : Context) (body : Term) : Term :=
  match context with
  | Hole => body
  | SeqFirst prefix rest => A.Seq (plug prefix body) rest
  | SeqRest first suffix => A.Seq first (plug suffix body)
  | BranchYes condition yes no => A.Branch condition (plug yes body) no
  | BranchNo condition yes no => A.Branch condition yes (plug no body)
  | AliasBody slot inner => A.Alias slot (plug inner body)
  | CallBody args inner rest => A.Call args (plug inner body) rest
  | CallRest args first inner => A.Call args first (plug inner body)
  end.

Theorem projection_preserves_context keep source upper context :
  projection keep source upper ->
  projection keep (plug context source) (plug context upper).
Proof.
  intro Project. induction context; cbn [plug];
    eauto using projection_refl, projection_seq, projection_branch, projection_alias, projection_call.
Qed.

Definition allowed_exit may_return exit :=
  exit = A.Falling \/ exit = A.Throwing \/ (may_return = true /\ exit = A.Returning).

Definition unknown_business (may_return : bool) : Term :=
  A.Branch None A.Skip (if may_return then A.Branch None A.Throw A.Return else A.Throw).

Lemma unknown_choice (phase : Phase) env (lhs rhs : Term) exit (events : list Event) :
  A.execution phase env (A.Branch None lhs rhs) exit events <->
  A.execution phase env lhs exit events \/ A.execution phase env rhs exit events.
Proof.
  split.
  - intro Run. inversion Run; subst; auto.
  - intros [Left|Right]; [now apply A.exec_yes|now apply A.exec_no].
Qed.

Lemma unknown_business_exact may_return (phase : Phase) env exit (events : list Event) :
  A.execution phase env (unknown_business may_return) exit events <->
  allowed_exit may_return exit /\ events = [].
Proof.
  unfold unknown_business, allowed_exit.
  destruct may_return; rewrite !unknown_choice.
  - split.
    + intros [Falling|[Throwing|Returning]]; inversion Falling || inversion Throwing || inversion Returning;
        subst; auto.
    + intros ([-> | [-> | [_ ->]]] & ->).
      * left. constructor.
      * right. left. constructor.
      * right. right. constructor.
  - split.
    + intros [Falling|Throwing]; inversion Falling || inversion Throwing; subst; auto.
    + intros ([-> | [-> | [Impossible _]]] & ->).
      * left. constructor.
      * right. constructor.
      * discriminate.
Qed.

(** The premise rules out any visible effects of the region, including
    escaping borrowed authority, and states which ordinary completions can
    occur. It deliberately allows unrelated Immediate events to be dropped.
    The continuation after replacing the body receives the same affine
    environment and completion as before. *)
Definition business_footprint keep term may_return :=
  forall phase env exit events,
    A.execution phase env term exit events ->
    allowed_exit may_return exit /\ observed keep events = [].

Theorem opaque_region_projects_in_context keep term may_return context :
  business_footprint keep term may_return ->
  projection keep (plug context term) (plug context (unknown_business may_return)).
Proof.
  intros Footprint. apply projection_preserves_context.
  intros phase env exit events Run.
  destruct (Footprint _ _ _ _ Run) as [Exit Erased].
  exists []. split; [apply unknown_business_exact; auto|exact Erased].
Qed.

(** Upper execution inclusion does not turn an abstract execution into a
    source witness. The independent premise here requires an execution
    realizing each offered completion before the modeled projection may be
    used in the reverse direction. *)
Definition realizes_completions keep term may_return :=
  forall phase env exit,
    allowed_exit may_return exit ->
    exists events, A.execution phase env term exit events /\ observed keep events = [].

Theorem modeled_witness_lifts_through_realized_completions keep term may_return context :
  realizes_completions keep term may_return ->
  projection keep (plug context (unknown_business may_return)) (plug context term).
Proof.
  intros Realizes. apply projection_preserves_context.
  intros phase env exit events Run.
  apply unknown_business_exact in Run as [Exit ->].
  destruct (Realizes phase env exit Exit) as (concrete & Runs & Erased).
  exists concrete. split; [exact Runs|now symmetry].
Qed.

Definition keeps_metric (keep : Event -> bool) (weight : Event -> nat) :=
  forall event, keep event = false -> weight event = 0.

Lemma observed_cost keep weight events :
  keeps_metric keep weight ->
  A.cost weight (observed keep events) = A.cost weight events.
Proof.
  intro Relevant. induction events as [|event rest IH]; [reflexivity|].
  unfold observed in *. cbn [filter].
  destruct (keep event) eqn:Kept; cbn [A.cost].
  - now rewrite IH.
  - now rewrite (Relevant _ Kept), IH.
Qed.

Theorem projected_summary_bounds_actual keep weight source upper phase env exit events limit :
  projection keep source upper ->
  keeps_metric keep weight ->
  A.max_exit_count (A.summarize upper phase env weight) limit = true ->
  A.execution phase env source exit events ->
  A.cost weight events <= limit.
Proof.
  intros Project Relevant Checked Run.
  destruct (Project _ _ _ _ Run) as (approx & Runs & Same).
  apply (f_equal (A.cost weight)) in Same. rewrite !observed_cost in Same by exact Relevant.
  rewrite Same. eapply A.checked_metric_upper_bound; eassumption.
Qed.

Theorem modeled_maximum_witness_given_realized_completions
    keep weight term may_return context (phase : Phase) env exit maximum :
  realizes_completions keep term may_return ->
  keeps_metric keep weight ->
  A.summarize (plug context (unknown_business may_return)) phase env weight exit = Some maximum ->
  exists events,
    A.execution phase env (plug context term) exit events /\ A.cost weight events = maximum.
Proof.
  intros Realizes Relevant Bound.
  apply A.inferred_bound_has_an_ir_witness in Bound as (abstract_events & Abstract & Maximum).
  destruct (modeled_witness_lifts_through_realized_completions _ _ _ _ Realizes _ _ _ _ Abstract)
    as (events & Concrete & Same).
  exists events. split; [exact Concrete|].
  apply (f_equal (A.cost weight)) in Same. rewrite !observed_cost in Same by exact Relevant.
  now rewrite <- Same.
Qed.

Definition authority_event (event : Event) :=
  match event with A.UseBorrow | A.EscapeBorrow => true | A.Immediate _ _ => false end.

Lemma keeps_uses : keeps_metric authority_event A.uses.
Proof. intros []; cbn [authority_event A.uses]; congruence. Qed.
Lemma keeps_escapes : keeps_metric authority_event A.escapes.
Proof. intros []; cbn [authority_event A.escapes]; congruence. Qed.

Theorem opaque_context_affine_bound term may_return context (phase : Phase) env exit events :
  business_footprint authority_event term may_return ->
  A.affine_sealed (plug context (unknown_business may_return)) phase env = true ->
  A.execution phase env (plug context term) exit events ->
  A.cost A.uses events <= 1 /\ A.cost A.escapes events = 0 /\ exit <> A.ReturningBorrow.
Proof.
  intros Footprint Checked Run.
  destruct (opaque_region_projects_in_context _ _ _ _ Footprint _ _ _ _ Run)
    as (approx & Runs & Same).
  destruct (A.affine_sealed_is_sound _ _ _ _ _ Checked Runs) as (Used & Escaped & Return).
  pose proof (f_equal (A.cost A.uses) Same) as UsesEqual.
  pose proof (f_equal (A.cost A.escapes) Same) as EscapesEqual.
  rewrite !observed_cost in UsesEqual by apply keeps_uses.
  rewrite !observed_cost in EscapesEqual by apply keeps_escapes.
  now rewrite UsesEqual, EscapesEqual.
Qed.
End Projection.


Module Examples.
Definition env slot : bool := Nat.eqb slot 0.
Definition twice : @A.Term unit := A.Seq (A.Use 0) (A.Use 0).
Definition two_attempts_after : @Context unit := SeqFirst Hole twice.

Example an_abstract_duplicate_may_have_no_concrete_witness :
  (exists events,
    @A.execution unit unit tt env (plug two_attempts_after (unknown_business false)) A.Falling events /\
    A.cost A.uses events = 2) /\
  (forall events, ~ @A.execution unit unit tt env (plug two_attempts_after A.Throw) A.Falling events).
Proof.
  split.
  - apply A.inferred_bound_has_an_ir_witness. reflexivity.
  - intros events Run. cbn [plug two_attempts_after] in Run. inversion Run; subst.
    + match goal with H : A.execution _ _ A.Throw A.Falling _ |- _ => inversion H end.
    + contradiction.
Qed.

Definition helper_stops_before_throw : @Context unit :=
  CallBody (fun slot => slot) (SeqFirst Hole A.Throw) (A.Seq (A.Use 1) (A.Use 1)).

Example a_real_ordinary_return_can_resume_the_caller :
  @A.execution unit unit tt env (plug helper_stops_before_throw A.Return) A.Falling
    [A.UseBorrow; A.UseBorrow] /\
  @A.affine_sealed unit unit (plug helper_stops_before_throw A.Skip) tt env = true.
Proof.
  split; [|reflexivity].
  cbn [plug helper_stops_before_throw].
  change (@A.execution unit unit tt env
    (A.Call (fun slot => slot) (A.Seq A.Return A.Throw) (A.Seq (A.Use 1) (A.Use 1)))
    A.Falling ([] ++ ([A.UseBorrow] ++ [A.UseBorrow]))).
  apply A.exec_call_plain with (callee_out := A.Returning); [now right| |].
  - apply A.exec_exit; [discriminate|constructor].
  - apply A.exec_follow; constructor.
Qed.
End Examples.

End OpaqueBusiness.

Print Assumptions OpaqueBusiness.projection_preserves_context.
Print Assumptions OpaqueBusiness.opaque_region_projects_in_context.
Print Assumptions OpaqueBusiness.modeled_witness_lifts_through_realized_completions.
Print Assumptions OpaqueBusiness.projected_summary_bounds_actual.
Print Assumptions OpaqueBusiness.modeled_maximum_witness_given_realized_completions.
Print Assumptions OpaqueBusiness.opaque_context_affine_bound.

Print Assumptions OpaqueBusiness.Examples.an_abstract_duplicate_may_have_no_concrete_witness.
Print Assumptions OpaqueBusiness.Examples.a_real_ordinary_return_can_resume_the_caller.
