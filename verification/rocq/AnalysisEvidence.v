(** The semantic interface for two-sided obligation analysis. Complete source
    semantics and feasible witnesses are externally justified. A shared
    midpoint carries both provenance and completion facts. *)
From Stdlib Require Import List Bool PeanoNat String.
Import ListNotations.

Section Bounds.
Context {State Event : Type}.
Definition Transition := State -> list Event -> State -> Prop.
(* A finalizer runs after any finite protected completion. Saved return or
   throw values survive a normal finalizer. An abrupt finalizer overrides. *)
Inductive Completion (Value : Type) :=
| Normal
| Returned (value : Value)
| Thrown (value : Value).
Arguments Normal {Value}.
Arguments Returned {Value} _.
Arguments Thrown {Value} _.

Definition finish_finally {Value} (pending finalizer : Completion Value) :=
  match finalizer with
  | Normal => pending
  | _ => finalizer
  end.

Lemma finally_normal {Value} (pending : Completion Value) :
  finish_finally pending Normal = pending.
Proof. reflexivity. Qed.

Lemma finally_abrupt {Value} (pending finalizer : Completion Value) :
  finalizer <> Normal -> finish_finally pending finalizer = finalizer.
Proof. destruct finalizer; cbn; congruence. Qed.

Definition entails (low high : Transition) :=
  forall start events finish, low start events finish -> high start events finish.
Definition covers_guard (low high : State -> Prop) := forall point, low point -> high point.

Record brackets (lower exact upper : Transition) := {
  feasible : entails lower exact;
  complete : entails exact upper
}.

Definition serial (resume : State -> Prop) (first second : Transition) : Transition :=
  fun start events finish =>
    exists middle prefix remainder,
      events = prefix ++ remainder /\ first start prefix middle /\
      resume middle /\ second middle remainder finish.

Definition alternative (left right : Transition) : Transition :=
  fun start events finish => left start events finish \/ right start events finish.

Lemma serial_monotone lowerGuard upperGuard first first' second second' :
  covers_guard lowerGuard upperGuard ->
  entails first first' -> entails second second' ->
  entails (serial lowerGuard first second) (serial upperGuard first' second').
Proof.
  intros G F S start word finish (mid & pre & rest & -> & Left & Resume & Right).
  exists mid, pre, rest. repeat split; auto.
Qed.

Lemma alternative_monotone left left' right right' :
  entails left left' -> entails right right' ->
  entails (alternative left right) (alternative left' right').
Proof.
  intros L R start word finish [Left | Right]; unfold alternative; auto.
Qed.

Theorem serial_brackets lowerGuard exactGuard upperGuard aL aM aU bL bM bU :
  covers_guard lowerGuard exactGuard -> covers_guard exactGuard upperGuard ->
  brackets aL aM aU -> brackets bL bM bU ->
  brackets (serial lowerGuard aL bL) (serial exactGuard aM bM) (serial upperGuard aU bU).
Proof.
  intros GL GU [FA CA] [FB CB]. constructor; now apply serial_monotone.
Qed.

Theorem alternative_brackets aL aM aU bL bM bU :
  brackets aL aM aU -> brackets bL bM bU ->
  brackets (alternative aL bL) (alternative aM bM) (alternative aU bU).
Proof.
  intros [FA CA] [FB CB]. constructor; now apply alternative_monotone.
Qed.

Definition safe (bad steps : Transition) :=
  forall start events finish, steps start events finish -> ~ bad start events finish.
Definition has_witness (bad steps : Transition) :=
  exists start events finish, steps start events finish /\ bad start events finish.

Theorem verdicts_are_sound_and_exclusive bad lower exact upper :
  brackets lower exact upper ->
  (safe bad upper -> safe bad exact) /\
  (has_witness bad lower -> has_witness bad exact) /\
  ~ (safe bad upper /\ has_witness bad lower).
Proof.
  intros [Feasible Complete].
  assert (Positive : safe bad upper -> safe bad exact).
  { intros All start word finish Run. apply All, Complete, Run. }
  assert (Negative : has_witness bad lower -> has_witness bad exact).
  { intros (start & word & finish & Run & Bad).
    exists start, word, finish. auto. }
  repeat split; try assumption.
  intros [Verified Refuted]. apply Negative in Refuted as (start & word & finish & Run & Bad).
  exact (Positive Verified start word finish Run Bad).
Qed.
End Bounds.

Print Assumptions finally_normal.
Print Assumptions finally_abrupt.
Print Assumptions serial_brackets.
Print Assumptions alternative_brackets.
Print Assumptions verdicts_are_sound_and_exclusive.

(** The TypeScript front end authenticates fresh confined own-data literals,
    their allocation identity and their initialized lexical bindings. This
    checker transports the authenticated values. An atom is supplied by a
    client, such as an exact continuation, task or native handle origin. *)
Module CheckedOwnPaths.

Record Slot := slot { frame : nat; binding : nat }.

Definition slot_eq_dec (first second : Slot) : {first = second} + {first <> second}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Section Values.
Context {Atom : Type}.

Inductive LocalValue :=
| LocalAtom (identity : Atom)
| OwnRecord (allocation : nat) (fields : list (string * LocalValue)).

Fixpoint distinct_fields (fields : list (string * LocalValue)) : bool :=
  match fields with
  | [] => true
  | (key, _) :: rest =>
      negb (String.eqb key "__proto__"%string) &&
      negb (existsb (fun row => String.eqb key (fst row)) rest) &&
      distinct_fields rest
  end.

Definition own_field key (fields : list (string * LocalValue)) : option LocalValue :=
  option_map snd (find (fun row => String.eqb key (fst row)) fields).

Inductive OwnPath : LocalValue -> list string -> LocalValue -> Prop :=
| own_self value : OwnPath value [] value
| own_step allocation fields key suffix child value :
    NoDup (map fst fields) ->
    In (key, child) fields ->
    OwnPath child suffix value ->
    OwnPath (OwnRecord allocation fields) (key :: suffix) value.

Fixpoint project_own (value : LocalValue) (keys : list string) : option LocalValue :=
  match keys, value with
  | [], _ => Some value
  | key :: suffix, OwnRecord _ fields =>
      if distinct_fields fields then
        match own_field key fields with
        | Some child => project_own child suffix
        | None => None
        end
      else None
  | _ :: _, LocalAtom _ => None
  end.

Local Lemma checked_fields_are_unique fields :
  distinct_fields fields = true -> NoDup (map fst fields).
Proof.
  induction fields as [|[key child] rest IH]; cbn [distinct_fields map]; [constructor|].
  rewrite !andb_true_iff. intros [[_ Absent] Rest].
  constructor; [|now apply IH].
  apply negb_true_iff in Absent. intros Listed.
  apply in_map_iff in Listed as ([name value] & Same & Member).
  cbn [fst] in Same. subst name.
  assert (Found : existsb (fun row => String.eqb key (fst row)) rest = true).
  { apply existsb_exists. exists (key, value). split; [exact Member|apply String.eqb_refl]. }
  congruence.
Qed.

Local Lemma own_field_is_exact key fields child :
  own_field key fields = Some child -> In (key, child) fields.
Proof.
  unfold own_field.
  destruct (find (fun row => String.eqb key (fst row)) fields) as [[name value]|] eqn:Found;
    cbn [option_map]; [|discriminate].
  intros [= <-]. apply find_some in Found as [InField Same].
  apply String.eqb_eq in Same. cbn [fst] in Same. now subst name.
Qed.

Theorem checked_own_projection_follows_exact_fields root keys leaf :
  project_own root keys = Some leaf -> OwnPath root keys leaf.
Proof.
  revert root. induction keys as [|key suffix IH]; intros root.
  - destruct root; cbn [project_own]; intros [= <-]; constructor.
  - destruct root as [identity|allocation fields]; cbn [project_own]; [discriminate|].
    destruct (distinct_fields fields) eqn:Unique; [|discriminate].
    destruct (own_field key fields) as [child|] eqn:Field; [|discriminate].
    intros Leaf. apply own_step with (child := child);
      [now apply checked_fields_are_unique|now apply own_field_is_exact|now apply IH].
Qed.

Local Lemma project_own_app root prefix suffix :
  project_own root (prefix ++ suffix) =
    match project_own root prefix with
    | Some intermediate => project_own intermediate suffix
    | None => None
    end.
Proof.
  revert root. induction prefix as [|key prefix IH]; intros root.
  - destruct root; reflexivity.
  - destruct root as [identity|allocation fields]; cbn [app project_own]; [reflexivity|].
    destruct (distinct_fields fields), (own_field key fields); try reflexivity. apply IH.
Qed.

Definition Locals := Slot -> option LocalValue.

Definition read_own_path (locals : Locals) root keys :=
  match locals root with Some value => project_own value keys | None => None end.

Definition set_local (locals : Locals) target value : Locals :=
  fun query => if slot_eq_dec query target then Some value else locals query.

Definition bind_alias locals target source keys : option Locals :=
  match locals target, read_own_path locals source keys with
  | None, Some value => Some (set_local locals target value)
  | _, _ => None
  end.

(** A read through the alias has exactly the original projected value, not
    just the same shape. Unrelated slots, including a different frame with
    the same binding number, retain their previous data. *)
Theorem checked_alias_transports_own_path locals target source keys after :
  bind_alias locals target source keys = Some after ->
  locals target = None /\
  (forall suffix,
    read_own_path after target suffix = read_own_path locals source (keys ++ suffix)) /\
  (forall other suffix, other <> target ->
    read_own_path after other suffix = read_own_path locals other suffix).
Proof.
  unfold bind_alias.
  destruct (locals target) as [existing|] eqn:Absent; [discriminate|].
  unfold read_own_path at 1. destruct (locals source) as [root|] eqn:Root; [|discriminate].
  destruct (project_own root keys) as [value|] eqn:Projected; [|discriminate].
  intros [= <-]. split; [reflexivity|]. split.
  - intros suffix. unfold read_own_path, set_local. rewrite Root, project_own_app, Projected.
    now destruct (slot_eq_dec target target).
  - intros other suffix Different. unfold read_own_path, set_local.
    now destruct (slot_eq_dec other target).
Qed.

(** Resolve all the requested fields against a single input before a client
    installs any of the destination bindings. *)
Fixpoint own_field_bindings (value : LocalValue) (members : list (string * Slot))
    : option (list (Slot * LocalValue)) :=
  match members with
  | [] => Some []
  | (key, destination) :: rest =>
      match project_own value [key], own_field_bindings value rest with
      | Some field, Some bindings => Some ((destination, field) :: bindings)
      | _, _ => None
      end
  end.

Theorem checked_destructure_reads_one_base_in_order value members bindings :
  own_field_bindings value members = Some bindings ->
  Forall2 (fun member result =>
    fst result = snd member /\ OwnPath value [fst member] (snd result)) members bindings.
Proof.
  revert bindings. induction members as [|[key destination] rest IH]; intros bindings;
    cbn [own_field_bindings].
  - intros [= <-]. constructor.
  - destruct (project_own value [key]) as [leaf|] eqn:Field; [|discriminate].
    destruct (own_field_bindings value rest) as [remaining|]; [|discriminate].
    intros [= <-]. constructor; [|now apply IH].
    cbn [fst snd]. split; [reflexivity|now apply checked_own_projection_follows_exact_fields].
Qed.
End Values.

Section Examples.
Local Open Scope string_scope.

Definition example_slots : Locals (Atom := nat) :=
  fun id =>
    match frame id, binding id with
    | 0, 1 => Some (OwnRecord 0 [("inner", OwnRecord 1 [("job", LocalAtom 7)])])
    | 1, 1 => Some (OwnRecord 2 [("job", LocalAtom 8)])
    | _, _ => None
    end.

Example a_nested_alias_keeps_its_original_atom_across_a_shadowed_binding :
  match bind_alias example_slots (slot 1 2) (slot 0 1) ["inner"] with
  | Some after =>
      read_own_path after (slot 1 2) ["job"] = Some (LocalAtom 7) /\
      read_own_path after (slot 1 1) ["job"] = Some (LocalAtom 8)
  | None => False
  end.
Proof. now vm_compute. Qed.

Example a_duplicate_own_field_cannot_supply_binding_evidence :
  own_field_bindings (OwnRecord 0 [("job", LocalAtom 7); ("job", LocalAtom 8)]) [("job", slot 1 1)]
    = None.
Proof. reflexivity. Qed.

Example a_missing_field_refuses_the_whole_flat_destructure :
  own_field_bindings (OwnRecord 0 [("job", LocalAtom 7)])
    [("job", slot 1 1); ("missing", slot 1 2)] = None.
Proof. reflexivity. Qed.
End Examples.

End CheckedOwnPaths.

Print Assumptions CheckedOwnPaths.checked_own_projection_follows_exact_fields.
Print Assumptions CheckedOwnPaths.checked_alias_transports_own_path.
Print Assumptions CheckedOwnPaths.checked_destructure_reads_one_base_in_order.
