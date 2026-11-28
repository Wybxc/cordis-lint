(** A direct executable instance of the original upstream hygienic-key
    transition relation, with the same immutable contribution service. *)
From Stdlib Require Import Bool List PeanoNat.
From Cordis Require Import Calculus.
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
Definition rkenabled (table : nat -> RKComponent) (s : RKState) : list RLabel :=
  filter (fun l => match rkstep table s l with Some _ => true | None => false end)
    (flat_map (@lifecycle_labels nat) (names reference_service s)).

Definition rkcomponent (deps : list (nat * bool)) privs (exports : list (nat * nat))
    handlers (body : RProg) : RKComponent :=
  @Scoped.mkX nat reference_service nat
    (map (fun (dep : nat * bool) => if snd dep then @Global nat (fst dep) else @Local nat (fst dep)) deps)
    privs (map fst exports)
    (fun name => match find (fun entry => Nat.eqb name (fst entry)) exports with
                 | Some (_, priority) => priority
                 | None => 0
                 end)
    body handlers.

(** The finite replay table. Component identifiers are row numbers. All
    identifiers beyond the table denote an inert component in the proof. *)
Record RKDeclaration := rkdeclaration {
  rkdeps : list (nat * bool);
  rkprivate : list nat;
  rkpublic : list (nat * nat);
  rkhandlers : list nat;
  rkeffects : list RecordedEffect
}.

Definition rkempty := rkdeclaration [] [] [] [] [].
Definition rkrow (rows : list RKDeclaration) (component : nat) := nth component rows rkempty.
Definition rkprovisions (row : RKDeclaration) := rkprivate row ++ map fst (rkpublic row).
Definition rkcompile row :=
  rkcomponent (rkdeps row) (rkprivate row) (rkpublic row) (rkhandlers row)
    (compile_effects (rkeffects row)).
Definition rktable rows c := rkcompile (rkrow rows c).
Definition rkrank (ranks : list nat) c := nth c ranks 0.
Definition rkcertify bound row :=
  certify_effects bound (map fst (rkdeps row)) (rkprovisions row) (rkeffects row).

Definition rkspawns row :=
  flat_map (fun effect => match effect with RecordSpawn c => [c] | _ => [] end)
    (rkeffects row).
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

Definition rkundo (u : @Undo RKKey reference_service) :
    nat * RKObservedKey * nat * nat :=
  match u with
  | UOp _ k p t _ => (0, rkkey k, p, t)
  | UProv _ k p => (1, rkkey k, p, 0)
  | USpawn _ child => (2, ([], 0), child, 0)
  end.

Definition rkfibers (s : RKState) :
    list (nat * nat * option nat * nat * bool * nat * RKScope *
          list (RKObservedKey * nat) * list (nat * RKObservedKey * nat * nat)) :=
  flat_map (fun n =>
    match fibers reference_service s n with
    | Some f =>
        let inst := comp reference_service f in
        let l := life reference_service f in
        let view := map (fun '(key, pid) => (rkkey key, pid)) (view_of reference_service l) in
        [(n, base inst, parent reference_service f, rlife l, disposed reference_service f, rerr l,
          rkscope (scope inst), view, map rkundo (acc_of reference_service l))]
    | None => []
    end) (names reference_service s).

Definition rkbindings (table : nat -> RKComponent) (s : RKState) :
    list (RKObservedKey * nat * nat * bool * list Entries * list (nat * nat * nat)) :=
  flat_map (fun n =>
    match fibers reference_service s n with
    | Some f =>
        let inst := comp reference_service f in
        flat_map (fun name =>
          let key := (scope inst, name) in
          match binds reference_service s key with
          | Some b =>
              let data := bst reference_service b in
              let slots := nodup Nat.eq_dec (map (fun e => snd (fst e)) data) in
              [(rkkey key, owner reference_service b, pid reference_service b,
                match visible reference_service s key with Some _ => true | _ => false end,
                data, map (rresolve data) slots)]
          | None => []
          end) (Scoped.xprovs reference_service table (base inst))
    | None => []
    end) (names reference_service s).

Definition rkexports (table : nat -> RKComponent) (s : RKState) (exports : list nat) :
    list (nat * option RKScope * bool * list (RKScope * nat)) :=
  map (fun name =>
    (name, option_map rkscope (Scoped.select Nat.eq_dec reference_service table s name),
     Scoped.tied Nat.eq_dec reference_service table s name,
     map (fun '(s, priority) => (rkscope s, priority))
       (Scoped.candidates Nat.eq_dec reference_service table s name))) exports.

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "scoped_reference.ml"
  rkinit rkstep rkenabled rkcomponent rkfibers rkbindings rkexports
  rktable rkcertificate rknospawn next.
