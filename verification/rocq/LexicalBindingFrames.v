(** A finite immutable lexical-frame profile for source certificates.
    Allocation layouts and source-symbol identities come from lowering.
    Navigation here follows allocated frames, independently of the call stack.
    Retention models lexical reachability, without specifying a host GC. *)
From Stdlib Require Import List Bool PeanoNat ZArith Lia.
From Corelib Require Import SpecFloat.
Require Import PrimitiveGuardSummary.
Import ListNotations.

Module LexicalFrames.
Module G := PrimitiveGuardSummary.GuardSummary.

Inductive Value :=
| Boolean (answer : bool)
| Numeric (number : spec_float)
| Undefined
| Opaque
| ClosureReference (closure : nat).

Definition value_eq_dec (x y : Value) : {x = y} + {x <> y}.
Proof. decide equality; first [apply Bool.bool_dec | apply Nat.eq_dec | apply G.pivot_eq_dec]. Defined.

Definition numeric_natural n := Numeric (binary_normalize 53 1024 (Z.of_nat n) 0 false).
Definition numeric_zero sign := Numeric (S754_zero sign).
Definition numeric_nan := Numeric S754_nan.

Definition guard_value (value : Value) : G.RuntimeValue :=
  match value with Numeric number => G.Number number | _ => G.OtherValue end.

Definition Table A := nat -> option A.
Definition empty {A} : Table A := fun _ => None.
Definition set {A} (table : Table A) key value : Table A :=
  fun other => if Nat.eq_dec key other then Some value else table other.

Lemma set_same {A} (table : Table A) key value :
  set table key value key = Some value.
Proof. unfold set. now destruct (Nat.eq_dec key key). Qed.

Lemma set_other {A} (table : Table A) key value other :
  other <> key -> set table key value other = table other.
Proof. unfold set. destruct (Nat.eq_dec key other); [subst; contradiction|reflexivity]. Qed.

Record Frame := frame {
  parent : option nat;
  layout : list nat;
  initialized : Table Value
}.

Definition declared (f : Frame) slot := existsb (Nat.eqb slot) (layout f).

Record State := state {
  frames : Table Frame;
  next_frame : nat;
  captures : Table nat;
  next_closure : nat;
  stack : list nat
}.

Definition initial := state empty 0 empty 0 [].
Definition current s id := match stack s with [] => false | top :: _ => Nat.eqb id top end.

Fixpoint unique ids :=
  match ids with
  | [] => true
  | id :: rest => negb (existsb (Nat.eqb id) rest) && unique rest
  end.

Definition parent_ready s (p : option nat) id :=
  match p with
  | None => true
  | Some earlier =>
      match frames s earlier with Some _ => earlier <? id | None => false end
  end.

Definition allocate s id p slots :=
  if Nat.eqb id (next_frame s) && unique slots && parent_ready s p id then
    match frames s id with
    | Some _ => None
    | None => Some (state (set (frames s) id (frame p slots empty)) (S id)
                     (captures s) (next_closure s) (id :: stack s))
    end
  else None.

Definition capture s closure :=
  if Nat.eqb closure (next_closure s) then
    match stack s, captures s closure with
    | defining :: _, None =>
        match frames s defining with
        | Some _ => Some (state (frames s) (next_frame s)
                            (set (captures s) closure defining) (S closure) (stack s))
        | None => None
        end
    | _, _ => None
    end
  else None.

Definition initialize s id slot value :=
  if current s id then
    match frames s id with
    | Some f =>
        if declared f slot then
          match initialized f slot with
          | Some _ => None
          | None => Some (state
              (set (frames s) id (frame (parent f) (layout f) (set (initialized f) slot value)))
              (next_frame s) (captures s) (next_closure s) (stack s))
          end
        else None
    | None => None
    end
  else None.

Definition leave s id :=
  match stack s with
  | top :: rest =>
      if Nat.eqb id top then
        Some (state (frames s) (next_frame s) (captures s) (next_closure s) rest)
      else None
  | [] => None
  end.

(** None is absent. A present row with an empty value is the temporal dead
    zone and stops lookup. The bound exceeds every valid lexical path because
    parent frame identifiers strictly decrease. *)
Definition Binding := (nat * option Value)%type.

Fixpoint lookup_fuel (fuel : nat) (heap : Table Frame) start slot : option Binding :=
  match fuel, heap start with
  | S remaining, Some f =>
      if declared f slot then Some (start, initialized f slot)
      else match parent f with
           | Some earlier => lookup_fuel remaining heap earlier slot
           | None => None
           end
  | _, _ => None
  end.

Definition lookup s start slot := lookup_fuel (S start) (frames s) start slot.

Inductive lexical_lookup (heap : Table Frame) : nat -> nat -> Binding -> Prop :=
| at_declaration id slot f :
    heap id = Some f -> declared f slot = true ->
    lexical_lookup heap id slot (id, initialized f slot)
| through_parent id slot f earlier binding :
    heap id = Some f -> declared f slot = false -> parent f = Some earlier ->
    lexical_lookup heap earlier slot binding ->
    lexical_lookup heap id slot binding.

Lemma lookup_fuel_sound fuel heap start slot binding :
  lookup_fuel fuel heap start slot = Some binding -> lexical_lookup heap start slot binding.
Proof.
  revert start. induction fuel as [|fuel IH]; intros start Read; cbn [lookup_fuel] in Read; [discriminate|].
  destruct (heap start) as [f|] eqn:Found; [|discriminate].
  destruct (declared f slot) eqn:Declared.
  - injection Read as <-. now apply at_declaration with (f := f).
  - destruct (parent f) as [earlier|] eqn:Parent; [|discriminate].
    eapply through_parent; eauto.
Qed.

Definition older_parents (heap : Table Frame) :=
  forall id f earlier, heap id = Some f -> parent f = Some earlier -> earlier < id.

Lemma lookup_fuel_complete fuel heap start slot binding :
  older_parents heap -> start < fuel -> lexical_lookup heap start slot binding ->
  lookup_fuel fuel heap start slot = Some binding.
Proof.
  intros Earlier Enough Read. revert fuel Enough. induction Read; intros [|fuel] Enough.
  - inversion Enough.
  - cbn [lookup_fuel]. now rewrite H, H0.
  - inversion Enough.
  - cbn [lookup_fuel]. rewrite H, H0, H1. apply IHRead.
    pose proof (Earlier _ _ _ H H1). lia.
Qed.

Theorem lookup_reflects_lexical_resolution s start slot binding :
  older_parents (frames s) ->
  (lookup s start slot = Some binding <-> lexical_lookup (frames s) start slot binding).
Proof.
  intro Older. split.
  - apply lookup_fuel_sound.
  - apply lookup_fuel_complete; [exact Older|apply Nat.lt_succ_diag_r].
Qed.

Definition value_at s id slot owner expected :=
  match lookup s id slot with
  | Some (defining, Some value) =>
      Nat.eqb owner defining && if value_eq_dec expected value then true else false
  | _ => false
  end.

Definition tdz_at s id slot owner :=
  match lookup s id slot with
  | Some (defining, None) => Nat.eqb owner defining
  | _ => false
  end.

Definition probe_slot (probe : G.Probe) :=
  match probe with G.IsNumber slot | G.NumericOrder slot _ _ _ => slot end.

Definition guard_at s id defining probe negated answer :=
  match lookup s id (probe_slot probe) with
  | Some (owner, Some value) =>
      Nat.eqb defining owner &&
      match G.observe (fun _ => guard_value value) probe with
      | Some observed => Bool.eqb observed (xorb negated answer)
      | None => false
      end
  | _ => false
  end.

Inductive Command :=
| EnterRoot (id : nat) (slots : list nat)
| EnterBlock (id : nat) (slots : list nat)
| Capture (closure : nat)
| Invoke (closure id : nat) (slots : list nat)
| Initialize (id slot : nat) (value : Value)
| Leave (id : nat)
| ReadValue (id slot owner : nat) (expected : Value)
| ReadTDZ (id slot owner : nat)
| ReadMissing (id slot : nat)
| CheckProbe (id owner : nat) (probe : G.Probe) (negated answer : bool).

Definition unchanged_if (s : State) (passed : bool) := if passed then Some s else None.

Definition next s command :=
  match command with
  | EnterRoot id slots =>
      match stack s with [] => allocate s id None slots | _ => None end
  | EnterBlock id slots =>
      match stack s with top :: _ => allocate s id (Some top) slots | [] => None end
  | Capture closure => capture s closure
  | Invoke closure id slots =>
      match captures s closure with
      | Some defining => allocate s id (Some defining) slots
      | None => None
      end
  | Initialize id slot value => initialize s id slot value
  | Leave id => leave s id
  | ReadValue id slot owner value => unchanged_if s (current s id && value_at s id slot owner value)
  | ReadTDZ id slot owner => unchanged_if s (current s id && tdz_at s id slot owner)
  | ReadMissing id slot => unchanged_if s (current s id &&
      match lookup s id slot with None => true | Some _ => false end)
  | CheckProbe id owner probe negated answer =>
      unchanged_if s (current s id && guard_at s id owner probe negated answer)
  end.

Fixpoint run s word :=
  match word with
  | [] => Some s
  | command :: tail =>
      match next s command with Some middle => run middle tail | None => None end
  end.

Lemma unchanged_if_true s passed after :
  unchanged_if s passed = Some after -> passed = true /\ after = s.
Proof. destruct passed; cbn [unchanged_if]; intros [= <-]; easy. Qed.

Lemma value_at_exact s id slot owner value :
  value_at s id slot owner value = true <-> lookup s id slot = Some (owner, Some value).
Proof.
  unfold value_at. destruct (lookup s id slot) as [[defining [actual|]]|];
    try solve [split; discriminate].
  rewrite andb_true_iff, Nat.eqb_eq. destruct (value_eq_dec value actual) as [->|Different].
  - split; [intros [-> _]; reflexivity|injection 1 as ->; auto].
  - split; [intros [_ Impossible]; discriminate|intros Equal; exfalso; apply Different; now inversion Equal].
Qed.

Theorem accepted_value_read_uses_defining_frame s id slot owner value after :
  next s (ReadValue id slot owner value) = Some after ->
  after = s /\ current s id = true /\ lexical_lookup (frames s) id slot (owner, Some value).
Proof.
  cbn [next]. intro Accepted. apply unchanged_if_true in Accepted as [Guard ->].
  apply andb_true_iff in Guard as [Top Read]. apply value_at_exact in Read.
  split; [reflexivity|]. split; [exact Top|now apply lookup_fuel_sound in Read].
Qed.

Theorem declared_uninitialized_stops_lookup s id slot f :
  frames s id = Some f -> declared f slot = true -> initialized f slot = None ->
  lookup s id slot = Some (id, None).
Proof. intros Found Declared Empty. unfold lookup. cbn [lookup_fuel]. now rewrite Found, Declared, Empty. Qed.

Theorem accepted_tdz_read_stops_at_uninitialized_declaration s id slot owner after :
  next s (ReadTDZ id slot owner) = Some after ->
  after = s /\ current s id = true /\ lexical_lookup (frames s) id slot (owner, None).
Proof.
  cbn [next]. intro Accepted. apply unchanged_if_true in Accepted as [Guard ->].
  apply andb_true_iff in Guard as [Top Read]. unfold tdz_at in Read.
  destruct (lookup s id slot) as [[defining [value|]]|] eqn:At; try discriminate.
  apply Nat.eqb_eq in Read as ->.
  split; [reflexivity|]. split; [exact Top|now apply lookup_fuel_sound in At].
Qed.

Theorem accepted_probe_uses_immutable_value s id owner probe negated answer after :
  next s (CheckProbe id owner probe negated answer) = Some after ->
  after = s /\ current s id = true /\ exists value,
    lexical_lookup (frames s) id (probe_slot probe) (owner, Some value) /\
    G.test_result (fun _ => guard_value value) (G.CheckedProbe probe negated) answer.
Proof.
  cbn [next]. intro Accepted. apply unchanged_if_true in Accepted as [Guard ->].
  apply andb_true_iff in Guard as [Top Read]. unfold guard_at in Read.
  destruct (lookup s id (probe_slot probe)) as [[defining [value|]]|] eqn:At; try discriminate.
  apply andb_true_iff in Read as [Owner Observed]. apply Nat.eqb_eq in Owner as ->.
  destruct (G.observe (fun _ => guard_value value) probe) as [truth|] eqn:Signal; try discriminate.
  apply Bool.eqb_true_iff in Observed as ->.
  split; [reflexivity|]; split; [exact Top|].
  exists value. split; [now apply lookup_fuel_sound in At|now constructor].
Qed.

Record frame_extension (before after : Frame) : Prop := {
  same_parent : parent after = parent before;
  same_layout : layout after = layout before;
  retain_initialized : forall slot value,
    initialized before slot = Some value -> initialized after slot = Some value
}.

Lemma frame_extension_refl f : frame_extension f f.
Proof. now constructor. Qed.

Lemma frame_extensions_compose first middle last :
  frame_extension first middle -> frame_extension middle last -> frame_extension first last.
Proof.
  intros [Parent Layout Values] [Parent' Layout' Values']. constructor.
  - now rewrite Parent', Parent.
  - now rewrite Layout', Layout.
  - intros slot value Old. now apply Values', Values.
Qed.

Record extends (before after : State) : Prop := {
  retain_frame : forall id f, frames before id = Some f ->
    exists current_frame, frames after id = Some current_frame /\ frame_extension f current_frame;
  retain_capture : forall closure defining, captures before closure = Some defining ->
    captures after closure = Some defining
}.

Lemma extends_refl s : extends s s.
Proof. constructor; [intros; eexists; split; [eassumption|apply frame_extension_refl]|auto]. Qed.

Lemma extensions_compose before middle after :
  extends before middle -> extends middle after -> extends before after.
Proof.
  intros [Frames Captures] [Frames' Captures']. constructor.
  - intros id f Found. destruct (Frames _ _ Found) as (mf & At & Next).
    destruct (Frames' _ _ At) as (af & At' & Next').
    exists af. split; [exact At'|now apply frame_extensions_compose with (middle := mf)].
  - intros closure defining Found. now apply Captures', Captures.
Qed.

Lemma allocation_exact s id p slots after :
  allocate s id p slots = Some after ->
  id = next_frame s /\ frames s id = None /\ parent_ready s p id = true /\
  after = state (set (frames s) id (frame p slots empty)) (S id)
                (captures s) (next_closure s) (id :: stack s).
Proof.
  unfold allocate.
  destruct (Nat.eqb id (next_frame s) && unique slots && parent_ready s p id) eqn:Ready; try discriminate.
  destruct (frames s id); try discriminate.
  intros [= <-]. apply andb_true_iff in Ready as [Left Parent].
  apply andb_true_iff in Left as [Fresh _]. apply Nat.eqb_eq in Fresh. auto.
Qed.

Lemma capture_exact s closure after :
  next s (Capture closure) = Some after ->
  exists defining callers,
    stack s = defining :: callers /\ captures s closure = None /\
    captures after closure = Some defining /\ frames after = frames s.
Proof.
  cbn [next]. unfold capture.
  destruct (Nat.eqb closure (next_closure s)); try discriminate.
  destruct (stack s) as [|defining callers]; try discriminate.
  destruct (captures s closure); try discriminate.
  destruct (frames s defining); try discriminate.
  intros [= <-]. exists defining, callers. cbn [captures frames]. rewrite set_same. auto.
Qed.

Theorem accepted_invoke_has_captured_lexical_parent s closure id slots after :
  next s (Invoke closure id slots) = Some after ->
  exists defining,
    captures s closure = Some defining /\ frames s id = None /\ id = next_frame s /\
    frames after id = Some (frame (Some defining) slots empty) /\ stack after = id :: stack s.
Proof.
  cbn [next]. destruct (captures s closure) as [defining|] eqn:Saved; try discriminate.
  intro Accepted. apply allocation_exact in Accepted as (Fresh & Absent & _ & ->).
  exists defining. cbn [frames stack]. rewrite set_same. auto.
Qed.

Theorem leave_retains_defining_frames s id after :
  next s (Leave id) = Some after ->
  frames after = frames s /\ captures after = captures s.
Proof.
  cbn [next]. unfold leave. destruct (stack s); try discriminate.
  destruct (Nat.eqb id n); intros [= <-]; auto.
Qed.

Lemma initialize_exact s id slot value after :
  initialize s id slot value = Some after ->
  exists f, frames s id = Some f /\ initialized f slot = None /\ declared f slot = true /\
    after = state (set (frames s) id (frame (parent f) (layout f) (set (initialized f) slot value)))
              (next_frame s) (captures s) (next_closure s) (stack s).
Proof.
  unfold initialize. destruct (current s id); try discriminate.
  destruct (frames s id) as [f|]; try discriminate.
  destruct (declared f slot) eqn:Declared; try discriminate.
  destruct (initialized f slot) eqn:Empty; try discriminate.
  intros [= <-]. exists f. auto.
Qed.

Lemma allocate_extends s id p slots after :
  allocate s id p slots = Some after -> extends s after.
Proof.
  intro Accepted. apply allocation_exact in Accepted as (_ & Absent & _ & ->).
  constructor; cbn [captures frames]; [|auto].
  intros other f Found. exists f. split; [|apply frame_extension_refl].
  rewrite set_other; [exact Found|]. intros ->. congruence.
Qed.

Lemma capture_extends s closure after :
  capture s closure = Some after -> extends s after.
Proof.
  unfold capture. destruct (Nat.eqb closure (next_closure s)); try discriminate.
  destruct (stack s); try discriminate.
  destruct (captures s closure) eqn:Absent; try discriminate.
  destruct (frames s n); try discriminate.
  intros [= <-]. constructor; cbn [frames captures].
  - intros. eexists. split; [eassumption|apply frame_extension_refl].
  - intros other defining Found. rewrite set_other; [exact Found|]. intros ->. congruence.
Qed.

Lemma initialize_extends s id slot value after :
  initialize s id slot value = Some after -> extends s after.
Proof.
  intro Accepted. apply initialize_exact in Accepted as (f & Found & Empty & _ & ->).
  constructor; cbn [frames captures]; [|auto].
  intros other previous Before. destruct (Nat.eq_dec other id) as [->|Different].
  - rewrite Found in Before. injection Before as <-.
    rewrite set_same. eexists. split; [reflexivity|constructor; try reflexivity].
    intros previous_slot previous_value Old. cbn [initialized].
    rewrite set_other; [exact Old|]. intro At. subst previous_slot. congruence.
  - rewrite set_other by exact Different. exists previous. now split; [|apply frame_extension_refl].
Qed.

Theorem accepted_command_extends s command after : next s command = Some after -> extends s after.
Proof.
  destruct command; cbn [next]; intro Accepted.
  - destruct (stack s); [eapply allocate_extends; eassumption|discriminate].
  - destruct (stack s); [discriminate|eapply allocate_extends; eassumption].
  - eapply capture_extends; eassumption.
  - destruct (captures s closure); [eapply allocate_extends; eassumption|discriminate].
  - eapply initialize_extends; eassumption.
  - pose proof (leave_retains_defining_frames _ _ _ Accepted) as [Frames Captures].
    constructor; rewrite ?Frames, ?Captures; [intros; eexists; split; [eassumption|apply frame_extension_refl]|auto].
  - apply unchanged_if_true in Accepted as [_ ->]. apply extends_refl.
  - apply unchanged_if_true in Accepted as [_ ->]. apply extends_refl.
  - apply unchanged_if_true in Accepted as [_ ->]. apply extends_refl.
  - apply unchanged_if_true in Accepted as [_ ->]. apply extends_refl.
Qed.

Theorem accepted_run_retains_lexical_frames s word after :
  run s word = Some after -> extends s after.
Proof.
  revert s. induction word as [|command word IH]; intros s Run; cbn [run] in Run.
  - injection Run as <-. apply extends_refl.
  - destruct (next s command) as [middle|] eqn:Step; try discriminate.
    eapply extensions_compose; [eapply accepted_command_extends; eassumption|now apply IH].
Qed.

Lemma allocate_preserves_older_parents s id p slots after :
  older_parents (frames s) -> allocate s id p slots = Some after -> older_parents (frames after).
Proof.
  intros Older Accepted. apply allocation_exact in Accepted as (_ & _ & Parent & ->).
  intros other f earlier Found At. cbn [frames] in Found.
  destruct (Nat.eq_dec other id) as [->|Different].
  - rewrite set_same in Found. injection Found as <-. cbn [parent] in At. subst p.
    unfold parent_ready in Parent. destruct (frames s earlier); try discriminate.
    now apply Nat.ltb_lt.
  - rewrite set_other in Found by exact Different. eapply Older; eassumption.
Qed.

Lemma command_preserves_older_parents s command after :
  older_parents (frames s) -> next s command = Some after -> older_parents (frames after).
Proof.
  intros Older Accepted. destruct command; cbn [next] in Accepted.
  - destruct (stack s); [eapply allocate_preserves_older_parents; eassumption|discriminate].
  - destruct (stack s); [discriminate|eapply allocate_preserves_older_parents; eassumption].
  - apply capture_exact in Accepted as (defining & callers & _ & _ & _ & Equal). now rewrite Equal.
  - destruct (captures s closure); [eapply allocate_preserves_older_parents; eassumption|discriminate].
  - apply initialize_exact in Accepted as (f & At & _ & _ & ->).
    intros other f' earlier Found Parent. cbn [frames] in Found.
    destruct (Nat.eq_dec other id) as [->|Different].
    + rewrite set_same in Found. injection Found as <-. cbn [parent] in Parent. eapply Older; eassumption.
    + rewrite set_other in Found by exact Different. eapply Older; eassumption.
  - apply leave_retains_defining_frames in Accepted as [Equal _]. now rewrite Equal.
  - apply unchanged_if_true in Accepted as [_ ->]. exact Older.
  - apply unchanged_if_true in Accepted as [_ ->]. exact Older.
  - apply unchanged_if_true in Accepted as [_ ->]. exact Older.
  - apply unchanged_if_true in Accepted as [_ ->]. exact Older.
Qed.

Corollary reachable_frames_have_earlier_lexical_parents word after :
  run initial word = Some after -> older_parents (frames after).
Proof.
  assert (Preserved : forall s word after, older_parents (frames s) ->
    run s word = Some after -> older_parents (frames after)).
  { intros s word0. revert s. induction word0 as [|command word0 IH]; intros s last Older Run.
    - cbn [run] in Run. now injection Run as <-.
    - cbn [run] in Run. destruct (next s command) eqn:Step; try discriminate.
      eapply IH; [eapply command_preserves_older_parents; eassumption|exact Run]. }
  intro Run. eapply Preserved with (s := initial); [intros id f earlier Found; discriminate|exact Run].
Qed.

Lemma initialized_lexical_value_persists s after start slot defining value :
  extends s after ->
  lookup s start slot = Some (defining, Some value) ->
  lookup after start slot = Some (defining, Some value).
Proof.
  intros History Read. unfold lookup in *. remember (S start) as fuel in Read |- *. clear Heqfuel.
  induction fuel as [|fuel IH] in start, Read |- *; cbn [lookup_fuel] in Read |- *; [discriminate|].
  destruct (frames s start) as [f|] eqn:Found; try discriminate.
  destruct (retain_frame _ _ History _ _ Found) as (later & At & [Parent Layout Fixed]).
  rewrite At. unfold declared in *. rewrite Layout.
  destruct (existsb (Nat.eqb slot) (layout f)).
  - destruct (initialized f slot) as [actual|] eqn:Present; try discriminate.
    injection Read as <- <-. now rewrite (Fixed _ _ Present).
  - rewrite Parent. destruct (parent f) as [earlier|]; [now apply IH|discriminate].
Qed.

Corollary accepted_run_keeps_initialized_lexical_capture s word after closure frame_id slot defining value :
  captures s closure = Some frame_id ->
  lookup s frame_id slot = Some (defining, Some value) ->
  run s word = Some after ->
  captures after closure = Some frame_id /\ lookup after frame_id slot = Some (defining, Some value).
Proof.
  intros Captured Read Run. apply accepted_run_retains_lexical_frames in Run.
  split; [eapply retain_capture; eassumption|eapply initialized_lexical_value_persists; eassumption].
Qed.

Corollary initialized_slot_cannot_be_initialized_again s id slot value after :
  (exists f prior, frames s id = Some f /\ initialized f slot = Some prior) ->
  next s (Initialize id slot value) <> Some after.
Proof.
  intros (f & prior & Found & Already) Accepted. cbn [next] in Accepted.
  apply initialize_exact in Accepted as (row & At & Absent & _ & _).
  rewrite Found in At. injection At as <-. congruence.
Qed.

Corollary a_retained_frame_cannot_be_allocated_again s word middle id f p slots after :
  frames s id = Some f -> run s word = Some middle ->
  allocate middle id p slots <> Some after.
Proof.
  intros Present Run Accepted.
  apply accepted_run_retains_lexical_frames in Run.
  destruct (retain_frame _ _ Run _ _ Present) as (later & StillPresent & _).
  apply allocation_exact in Accepted as (_ & Absent & _ & _). congruence.
Qed.

(** A projection claim names an IR subject independently of its original
    source slot. That permits exact aliases to share an immutable lookup.
    The finite program check uses the guard IR's actual syntactic subjects. *)
Record Claim := claim {
  subject : nat;
  source_slot : nat;
  defining_frame : nat;
  expected_value : Value
}.

Definition test_subject test :=
  match test with G.CheckedProbe probe _ => [probe_slot probe] | _ => [] end.

Fixpoint guard_subjects {Atom} (guard : @G.Guard Atom) :=
  match guard with
  | G.Read _ test => test_subject test
  | G.Negate operand => guard_subjects operand
  | G.AndThen lhs rhs | G.OrElse lhs rhs => guard_subjects lhs ++ guard_subjects rhs
  end.

Fixpoint subjects {Atom} (program : @G.Program Atom) :=
  match program with
  | G.Run _ => []
  | G.IfGuard guard yes no => guard_subjects guard ++ subjects yes ++ subjects no
  end.

Definition projection_claim claims key := find (fun row => Nat.eqb key (subject row)) claims.

Definition actual_valuation s id claims : G.Values := fun key =>
  match projection_claim claims key with
  | Some row =>
      match lookup s id (source_slot row) with
      | Some (_, Some value) => guard_value value
      | _ => G.OtherValue
      end
  | None => G.OtherValue
  end.

Definition claimed_valuation claims : G.Values := fun key =>
  match projection_claim claims key with
  | Some row => guard_value (expected_value row)
  | None => G.OtherValue
  end.

Definition check_projection {Atom} s id claims (program : @G.Program Atom) : bool :=
  current s id && unique (map subject claims) &&
  forallb (fun row => value_at s id (source_slot row) (defining_frame row) (expected_value row)) claims &&
  forallb (fun key => match projection_claim claims key with Some _ => true | None => false end)
    (subjects program).

Lemma selected_claim_present claims key row : projection_claim claims key = Some row -> In row claims.
Proof.
  unfold projection_claim. intros Selected. now apply find_some in Selected as [? _].
Qed.

Theorem checked_projection_matches_actual_immutable_slots {Atom} s id claims (program : @G.Program Atom) :
  check_projection s id claims program = true ->
  (forall key, actual_valuation s id claims key = claimed_valuation claims key) /\
  (forall key, In key (subjects program) ->
    exists row, projection_claim claims key = Some row /\
      lexical_lookup (frames s) id (source_slot row) (defining_frame row, Some (expected_value row))).
Proof.
  unfold check_projection. rewrite !andb_true_iff. intros [[[_ _] Claims] Coverage].
  assert (Matches : forall key row, projection_claim claims key = Some row ->
      lookup s id (source_slot row) = Some (defining_frame row, Some (expected_value row))).
  { intros key row Selected. apply value_at_exact.
    rewrite forallb_forall in Claims. apply Claims. eapply selected_claim_present; eassumption. }
  split.
  - intro key. unfold actual_valuation, claimed_valuation.
    destruct (projection_claim claims key) eqn:Selected; [now rewrite (Matches _ _ Selected)|reflexivity].
  - intros key Used. rewrite forallb_forall in Coverage.
    specialize (Coverage _ Used). destruct (projection_claim claims key) eqn:Selected; [|discriminate].
    eexists. split; [reflexivity|]. apply lookup_fuel_sound with (fuel := S id). eapply Matches; eassumption.
Qed.

Definition checked_affine {Phase Atom} s id claims (program : @G.Program Atom) (phase : Phase) env :=
  check_projection s id claims program && G.A.affine_sealed (G.lower program G.no_facts) phase env.

Theorem checked_lexical_guarded_affine {Phase Atom} s id claims (program : @G.Program Atom)
    (phase : Phase) env exit events :
  checked_affine s id claims program phase env = true ->
  G.executes phase env (actual_valuation s id claims) program exit events ->
  G.A.cost G.A.uses events <= 1 /\ G.A.cost G.A.escapes events = 0 /\ exit <> G.A.ReturningBorrow.
Proof.
  unfold checked_affine. rewrite andb_true_iff. intros [_ Sealed] Run.
  now apply G.checked_guarded_affine_is_sound with
    (program := program) (phase := phase) (env := env) (values := actual_valuation s id claims).
Qed.

Module Examples.
Definition factory_call :=
  [EnterRoot 0 [1]; Initialize 0 1 (Boolean false); Capture 0; Leave 0;
   EnterRoot 1 [1]; Initialize 1 1 (Boolean true); Invoke 0 2 []].

Example returned_closure_sees_original_false :
  match run initial factory_call with
  | Some before => value_at before 2 1 0 (Boolean false)
  | None => false
  end = true.
Proof. reflexivity. Qed.

Example returning_caller_cannot_substitute_its_shadow :
  match run initial factory_call with
  | Some before => next before (ReadValue 2 1 1 (Boolean true))
  | None => Some initial
  end = None.
Proof. reflexivity. Qed.

Example repeated_closure_invocation_keeps_read_identity :
  match run initial (factory_call ++
    [ReadValue 2 1 0 (Boolean false); Leave 2; ReadValue 1 1 1 (Boolean true); Invoke 0 3 []]) with
  | Some before => value_at before 3 1 0 (Boolean false)
  | None => false
  end = true.
Proof. reflexivity. Qed.

Definition delayed_initialization :=
  [EnterRoot 0 [1]; Initialize 0 1 (Boolean true); EnterBlock 1 [1];
   Capture 0; Invoke 0 2 []].

Example tdz_shadows_initialized_ancestor :
  match run initial delayed_initialization with
  | Some before => lookup before 2 1
  | None => None
  end = Some (1, None).
Proof. reflexivity. Qed.

Example captured_binding_can_initialize_after_capture :
  match run initial (delayed_initialization ++
    [ReadTDZ 2 1 1; Leave 2; Initialize 1 1 (Boolean false); Leave 1; Invoke 0 3 []]) with
  | Some before => lookup before 3 1
  | None => None
  end = Some (1, Some (Boolean false)).
Proof. reflexivity. Qed.

Definition guard_program : @G.Program unit :=
  G.IfGuard (G.Read G.A.Skip (G.CheckedProbe (G.IsNumber 4) false))
    (G.Run (G.A.Use 0)) (G.Run G.A.Skip).

Example guarded_summary_requires_all_actual_slots :
  match run initial factory_call with
  | Some before =>
      let authority slot := Nat.eqb slot 0 in
      checked_affine before 2 [claim 4 1 0 (Boolean false)] guard_program tt authority = true /\
      check_projection before 2 [] guard_program = false /\
      check_projection before 2 [claim 4 1 1 (Boolean true)] guard_program = false
  | None => False
  end.
Proof. now repeat split. Qed.
End Examples.

End LexicalFrames.

Print Assumptions LexicalFrames.lookup_reflects_lexical_resolution.
Print Assumptions LexicalFrames.accepted_value_read_uses_defining_frame.
Print Assumptions LexicalFrames.accepted_tdz_read_stops_at_uninitialized_declaration.
Print Assumptions LexicalFrames.accepted_probe_uses_immutable_value.
Print Assumptions LexicalFrames.accepted_invoke_has_captured_lexical_parent.
Print Assumptions LexicalFrames.reachable_frames_have_earlier_lexical_parents.
Print Assumptions LexicalFrames.accepted_run_keeps_initialized_lexical_capture.
Print Assumptions LexicalFrames.a_retained_frame_cannot_be_allocated_again.
Print Assumptions LexicalFrames.initialized_slot_cannot_be_initialized_again.
Print Assumptions LexicalFrames.checked_projection_matches_actual_immutable_slots.
Print Assumptions LexicalFrames.checked_lexical_guarded_affine.
