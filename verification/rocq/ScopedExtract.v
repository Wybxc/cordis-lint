(** A direct executable instance of the original upstream hygienic-key
    transition relation, with the same immutable contribution service. *)
From Stdlib Require Import Bool List PeanoNat.
From Cordis Require Import Service Calculus.
From CordisKeys Require Import Scoped.
Require Import Extract.
Import ListNotations.

Definition RKComponent := @Scoped.XComponent nat reference_service nat.
Definition RKInst := Scoped.XC (N := nat) (C := nat).
Definition RKKey := Scoped.Key (N := nat).
Definition RKState := @State RKKey reference_service RKInst.
Definition RKScope := list (nat * nat * option nat).
Definition RKObservedKey := (RKScope * nat)%type.

Definition rkinit : RKState := @init RKKey reference_service RKInst.
Definition rkstep (table : nat -> RKComponent) (s : RKState) (label : RLabel) :=
  Scoped.kstep Nat.eq_dec reference_service table s label.
Definition rkcomponent (deps : list (nat * bool)) privs (exports : list (nat * nat))
    handlers (body : RProg) (instance : nat) : RKComponent :=
  @Scoped.mkX nat reference_service nat
    (map (fun (dep : nat * bool) => if snd dep then @Global nat (fst dep) else @Local nat (fst dep)) deps)
    privs (map fst exports)
    (fun name => match find (fun entry => Nat.eqb name (fst entry)) exports with
                 | Some (_, priority) => priority
                 | None => 0
                 end)
    body handlers instance.

(** The finite replay table. Component identifiers are row numbers. All
    identifiers beyond the table denote an inert component in the proof. *)
Record RKDeclaration := rkdeclaration {
  rkdeps : list (nat * bool);
  rkprivate : list nat;
  rkpublic : list (nat * nat);
  rkhandlers : list nat;
  rkeffects : list RecordedEffect;
  rkinstance : nat
}.

Definition rkempty := rkdeclaration [] [] [] [] [] 0.
Definition rkrow (rows : list RKDeclaration) (component : nat) := nth component rows rkempty.
Definition rkprovisions (row : RKDeclaration) := rkprivate row ++ map fst (rkpublic row).
Definition rkcompile row :=
  rkcomponent (rkdeps row) (rkprivate row) (rkpublic row) (rkhandlers row)
    (compile_effects (rkeffects row)) (rkinstance row).
Definition rktable rows c := rkcompile (rkrow rows c).
Lemma rk_insert_core {Σ : Service} (table : nat -> @Scoped.XComponent nat Σ nat)
    (state successor : @State RKKey Σ RKInst) component :
  kstep Nat.eq_dec Σ table state (OInsert component) = Some successor ->
  step (key_eq_dec Nat.eq_dec) Σ (prog' Nat.eq_dec Σ table) state
    (klab Σ table state (OInsert component)) = Some successor.
Proof.
  cbn [kstep]; destruct (taken Σ state (xinst Σ (table component)));
    [discriminate|auto].
Qed.

Definition rkrank (ranks : list nat) c := nth c ranks 0.
Definition rkcertify bound row :=
  certify_effect_depth bound (map fst (rkdeps row)) (rkprovisions row) (rkeffects row).

Definition rkspawns row :=
  flat_map (fun effect => match effect with RecordSpawn c => [c] | _ => [] end)
    (rkeffects row).
Definition rkglobal_names (row : RKDeclaration) : list nat :=
  map fst (filter snd (rkdeps row)).

Definition rk_child_globals_inherited rows :=
  forallb (fun parent =>
    forallb (fun child =>
      forallb (fun key => key_in key (rkglobal_names parent))
        (rkglobal_names (rkrow rows child)))
      (rkspawns parent ++ rkhandlers parent)) rows.

Definition rkname_edge parent child :=
  existsb (fun key => key_in key (map fst (rkdeps child))) (rkprovisions parent).

Definition rkcertificate rows ranks bound rank_bound :=
  let universe := seq 0 (length rows) in
  (length ranks =? length rows) &&
  forallb (fun c =>
    let row := rkrow rows c in
    let rank := rkrank ranks c in
    rkcertify bound row && (rank <=? rank_bound) &&
    forallb (fun child => (child <? length rows) && (rank <? rkrank ranks child))
      (rkspawns row ++ rkhandlers row) &&
    forallb (fun child =>
      if rkname_edge row (rkrow rows child) then rank <? rkrank ranks child else true)
      universe) universe.

Definition rknospawn rows := forallb (fun row =>
  match rkspawns row with [] => true | _ => false end) rows.

Definition rkscope (scope : Scope) : RKScope :=
  map (fun s => match s with
                | Rt id => (0, id, None)
                | Sp id => (1, id, None)
                | Re index tick => (2, index, Some tick)
                end) scope.
Definition rkkey (key : RKKey) : RKObservedKey :=
  (rkscope (fst key), snd key).

Definition rkundo {Σ : Service} (u : @Undo RKKey Σ) :
    nat * RKObservedKey * nat * nat :=
  match u with
  | UOp _ k p t _ => (0, rkkey k, p, t)
  | UProv _ k p => (1, rkkey k, p, 0)
  | USpawn _ child => (2, ([], 0), child, 0)
  end.

Section ScopedObservation.
  Context {Σ : Service}.
  Local Notation Table := (nat -> @Scoped.XComponent nat Σ nat).
  Local Notation ScopedState := (@State RKKey Σ RKInst).

  Definition rkenabled (table : Table) (s : ScopedState) : list RLabel :=
    filter (fun l => match Scoped.kstep Nat.eq_dec Σ table s l with
                     | Some _ => true | None => false end)
      (flat_map (@lifecycle_labels nat) (names Σ s)).

  Definition rkfibers (s : ScopedState) :
      list (nat * nat * option nat * nat * bool * nat * RKScope *
            list (RKObservedKey * nat) * list (nat * RKObservedKey * nat * nat)) :=
    flat_map (fun n =>
      match fibers Σ s n with
      | Some f =>
          let inst := comp Σ f in
          let l := life Σ f in
          let view := map (fun '(key, id) => (rkkey key, id)) (view_of Σ l) in
          [(n, base inst, parent Σ f, rlife l, disposed Σ f, rerr l,
            rkscope (scope inst), view, map rkundo (acc_of Σ l))]
      | None => []
      end) (names Σ s).

  Definition rkscope_metadata (s : ScopedState) :=
    flat_map (fun n =>
      match fibers Σ s n with
      | Some f =>
          let inst := comp Σ f in
          let observe := map (fun '(name, scope) => (name, rkscope scope)) in
          [(n, observe (env inst), observe (sel inst), tick inst)]
      | None => []
      end) (names Σ s).

  Definition rkbindings (entries : St Σ -> list Entries) (table : Table) (s : ScopedState) :
      list (RKObservedKey * nat * nat * bool * list Entries * list (nat * nat * nat)) :=
    flat_map (fun n =>
      match fibers Σ s n with
      | Some f =>
          let inst := comp Σ f in
          flat_map (fun name =>
            let key := (scope inst, name) in
            match binds Σ s key with
            | Some b =>
                let data := entries (bst Σ b) in
                let slots := nodup Nat.eq_dec (map (fun e => snd (fst e)) data) in
                [(rkkey key, owner Σ b, pid Σ b,
                  match visible Σ s key with Some _ => true | _ => false end,
                  data, map (rresolve data) slots)]
            | None => []
            end) (Scoped.xprovs Σ table (base inst))
      | None => []
      end) (names Σ s).

  Definition rkexports (table : Table) (s : ScopedState) (exports : list nat) :
      list (nat * option RKScope * bool * list (RKScope * nat)) :=
    map (fun name =>
      (name, option_map rkscope (Scoped.select Nat.eq_dec Σ table s name),
       Scoped.tied Nat.eq_dec Σ table s name,
       map (fun '(scope, priority) => (rkscope scope, priority))
         (Scoped.candidates Nat.eq_dec Σ table s name))) exports.
End ScopedObservation.
