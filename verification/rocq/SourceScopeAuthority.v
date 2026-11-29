(** A certificate for a straight-line source path to an invocation's
    withScope method. The source frontend supplies lexical slots, including
    helper arguments. Slot zero is the actual invocation facade. *)
From Stdlib Require Import List PeanoNat Bool.
Import ListNotations.

Module ScopeWord.

Inductive Authority :=
| Scope (parent : nat)
| WithScope (parent : nat).

Inductive Binding :=
| Alias (target source : nat)
| Project (target source : nat).

Definition Environment := list (nat * Authority).

Fixpoint lookup (environment : Environment) slot : option Authority :=
  match environment with
  | [] => None
  | (key, authority) :: rest =>
      if Nat.eqb slot key then Some authority else lookup rest slot
  end.

Definition initial parent : Environment := [(0, Scope parent)].

Definition transfer (environment : Environment) (binding : Binding) : option Environment :=
  let '(target, source) :=
    match binding with Alias target source | Project target source => (target, source) end in
  match lookup environment target, lookup environment source with
  | None, Some authority =>
      match binding, authority with
      | Alias _ _, _ => Some ((target, authority) :: environment)
      | Project _ _, Scope parent => Some ((target, WithScope parent) :: environment)
      | Project _ _, WithScope _ => None
      end
  | _, _ => None
  end.

Fixpoint run (environment : Environment) word : option Environment :=
  match word with
  | [] => Some environment
  | binding :: rest =>
      match transfer environment binding with
      | Some next => run next rest
      | None => None
      end
  end.

Definition certifies parent word receiver : bool :=
  match run (initial parent) word with
  | Some final =>
      match lookup final receiver with
      | Some (WithScope owner) => Nat.eqb owner parent
      | _ => false
      end
  | None => false
  end.

Inductive binding_step : Environment -> Binding -> Environment -> Prop :=
| Copy environment target source authority :
    lookup environment target = None ->
    lookup environment source = Some authority ->
    binding_step environment (Alias target source) ((target, authority) :: environment)
| ReadMethod environment target source parent :
    lookup environment target = None ->
    lookup environment source = Some (Scope parent) ->
    binding_step environment (Project target source) ((target, WithScope parent) :: environment).

Inductive source_path : Environment -> list Binding -> Environment -> Prop :=
| Empty environment : source_path environment [] environment
| Extend environment binding next rest final :
    binding_step environment binding next ->
    source_path next rest final ->
    source_path environment (binding :: rest) final.

Lemma transfer_spec environment binding next :
  transfer environment binding = Some next <-> binding_step environment binding next.
Proof.
  split.
  - destruct binding as [target source|target source]; cbn [transfer];
      destruct (lookup environment target) eqn:Fresh; [discriminate| |discriminate|];
      destruct (lookup environment source) as [authority|] eqn:At; try discriminate.
    + injection 1 as <-. econstructor; eassumption.
    + destruct authority; [|discriminate].
      injection 1 as <-. now constructor.
  - destruct 1; cbn [transfer]; now rewrite H, H0.
Qed.

Lemma run_spec environment word final :
  run environment word = Some final <-> source_path environment word final.
Proof.
  split.
  - revert environment.
    induction word as [|binding rest IH]; intros environment Accepted; cbn [run] in Accepted.
    + injection Accepted as <-. constructor.
    + destruct (transfer environment binding) as [next|] eqn:Step; [|discriminate].
      econstructor; [apply transfer_spec; exact Step|now apply IH].
  - induction 1 as [environment|environment binding next rest final Step _ IH];
      cbn [run]; [reflexivity|].
    apply transfer_spec in Step. now rewrite Step.
Qed.

Theorem certifies_exact_source_path parent word receiver :
  certifies parent word receiver = true <->
  exists final, source_path (initial parent) word final /\
    lookup final receiver = Some (WithScope parent).
Proof.
  unfold certifies. split.
  - destruct (run (initial parent) word) as [final|] eqn:Executed; [|discriminate].
    destruct (lookup final receiver) as [[owner|owner]|] eqn:At; try discriminate.
    intros Same. apply Nat.eqb_eq in Same as ->.
    exists final. split; [now apply run_spec|exact At].
  - intros (final & Path & At). apply run_spec in Path.
    rewrite Path, At. apply Nat.eqb_refl.
Qed.

Example copied_scope_and_method_accept :
  certifies 17 [Alias 1 0; Project 2 1; Alias 3 2] 3 = true.
Proof. reflexivity. Qed.

Example overwritten_slot_refuses :
  certifies 17 [Project 1 0; Alias 1 0] 1 = false.
Proof. reflexivity. Qed.

Example scope_is_not_a_method :
  certifies 17 [Alias 1 0] 1 = false.
Proof. reflexivity. Qed.

End ScopeWord.

Print Assumptions ScopeWord.certifies_exact_source_path.
