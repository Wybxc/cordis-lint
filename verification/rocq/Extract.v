(** Executable instance of the pinned cordis-rocq transition relation.
    The TypeScript fixture encoder interns names and immutable JSON values.
    Tag zero marks an initial value. The successor of a calculus token
    identifies each dynamic contribution, including duplicates. *)
From Stdlib Require Import List PeanoNat Bool Permutation.
From Cordis Require Import Prelude Service Calculus Recovery Progress Termination Confluence Listeners Contrib Compose Summary ContribConf Ext.Optional Ext.Intersect.
From CordisErr Require Import Superseded ViewFail Resource.
From CordisErr Require Async.
Import ListNotations.

Definition PriorityValue := (nat * nat)%type.
Definition value_eq : forall x y : PriorityValue, {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition Entries := Entry nat nat PriorityValue.
Definition contrib_service : Service :=
  Contrib nat nat PriorityValue Nat.eq_dec Nat.eq_dec value_eq (fun _ => true) fst.
(** The first field classifies an acquire in the ghost operation log.
    Both kinds of contribution have the same managed operation. *)
Definition Put := (bool * (nat * PriorityValue))%type.
Definition is_acquire (a : Put) : bool := fst a.
Definition put_slot (a : Put) : nat := fst (snd a).
Definition put_data (a : Put) : PriorityValue := snd (snd a).
Definition tagged (a : Put) (t : Tok) : Op contrib_service :=
  Contribute ((S t, put_slot a), put_data a).

(** Use the calculus token to keep two equal values separately withdrawable.
    This service has the same state and equivalence as [Contrib], but the
    tag comes from the interpreted token, not from the program. *)
Definition reference_service : Service := {|
  St := St contrib_service;
  st_eq := @st_eq contrib_service;
  st_eq_equiv := st_eq_equiv contrib_service;
  Op := Put;
  Out := Out contrib_service;
  run := fun a t => crun nat nat PriorityValue Nat.eq_dec Nat.eq_dec value_eq
    (fun _ => true) fst (tagged a t) t
|}.

Lemma reference_well_behaved (a : Put) (t : Tok) :
    WellBehaved (Σ := reference_service) a t.
Proof.
  pose proof (contrib_well_behaved nat nat PriorityValue Nat.eq_dec Nat.eq_dec value_eq
    (fun _ => true) fst (tagged a t) t) as H.
  destruct H as [Hw Hr Hi]; constructor; assumption.
Qed.

Lemma reference_indep (a b : Put) (ta tb : Tok) :
    ta <> tb -> RevertIndep (Σ := reference_service) a ta b tb.
Proof.
  intros Ht.
  assert (Hneq : ((S ta, put_slot a), put_data a) <> ((S tb, put_slot b), put_data b)).
  { intros H; congruence. }
  pose proof (contrib_revert_indep nat nat PriorityValue Nat.eq_dec Nat.eq_dec value_eq
    (fun _ => true) fst (tagged a ta) (tagged b tb) ta tb Hneq) as H.
  exact H.
Qed.

Theorem reference_revertible : Revertible reference_service (fun _ _ => True).
Proof.
  split; [exact reference_well_behaved | intros a b ta tb _ Ht; exact (reference_indep a b ta tb Ht)].
Qed.

(** Confluence observes initial values and the bag of dynamic puts, while
    token-revertibility can distinguish concrete insertion identities. *)
Definition erase_entry (e : Entries) : Entries :=
  match e with ((tag, slot), value) => ((if Nat.eqb tag 0 then 0 else 1, slot), value) end.
Definition erase (s : list Entries) : list Entries := map erase_entry s.
Definition entry_eq := entry_eq_dec nat nat PriorityValue Nat.eq_dec Nat.eq_dec value_eq.

Lemma erase_put (a : Put) (t : Tok) s :
  erase (((S t, put_slot a), put_data a) :: s) = ((1, put_slot a), put_data a) :: erase s.
Proof. reflexivity. Qed.

Lemma erase_remove_live e s :
    In e s ->
    Permutation (erase (remove_first Entries entry_eq e s))
                (remove_first Entries entry_eq (erase_entry e) (erase s)).
Proof.
  intros Hin; unfold erase.
  apply Permutation_cons_inv with (a := erase_entry e).
  transitivity (map erase_entry s).
  - symmetry; exact (Permutation_map erase_entry (rf_perm Entries entry_eq e s Hin)).
  - apply rf_perm, in_map, Hin.
Qed.

Theorem erased_contrib_hyps :
    ConfHyps contrib_service
      (contrib_meet nat nat PriorityValue Nat.eq_dec Nat.eq_dec value_eq (fun _ => true) fst).
Proof. apply contrib_hyps. Qed.

Definition erased_op (a : Put) : Op contrib_service := Contribute ((1, put_slot a), put_data a).

Lemma put_sets_actual_entry (a : Put) t s :
  @run reference_service a t s =
  Some (((S t, put_slot a), put_data a) :: s, remove_first Entries entry_eq ((S t, put_slot a), put_data a), None).
Proof. reflexivity. Qed.

Lemma put_sets_observed_entry (a : Put) t s :
  @run contrib_service (erased_op a) t (erase s) =
  Some (erase (((S t, put_slot a), put_data a) :: s),
        remove_first Entries entry_eq ((1, put_slot a), put_data a), None).
Proof. reflexivity. Qed.

Definition is_initial (e : Entries) : bool := Nat.eqb (fst (fst e)) 0.
Definition lookup_entries :=
  resolve nat nat PriorityValue Nat.eq_dec Nat.eq_dec value_eq (fun _ => true) fst.
Definition observe_slot s slot :=
  let observation := erase s in
  match lookup_entries (filter (fun e => negb (is_initial e)) observation) 1 slot with
  | RAbsent => lookup_entries (filter is_initial observation) 0 slot
  | result => result
  end.

Lemma observe_slot_permutation s s' slot :
    Permutation s s' -> observe_slot s slot = observe_slot s' slot.
Proof.
  intros H; unfold observe_slot.
  assert (E : Permutation (erase s) (erase s')) by (apply Permutation_map; exact H).
  assert (D : lookup_entries (filter (fun e => negb (is_initial e)) (erase s)) 1 slot =
              lookup_entries (filter (fun e => negb (is_initial e)) (erase s')) 1 slot)
    by (apply resolve_perm, filter_perm, E).
  rewrite D.
  destruct (lookup_entries (filter (fun e => negb (is_initial e)) (erase s')) 1 slot); try reflexivity.
  apply resolve_perm, filter_perm, E.
Qed.

Definition RProg := @Prog nat reference_service nat.
Definition RComponent := @Component nat reference_service nat.
Definition RLabel := @Label nat.
Definition RState := @State nat reference_service nat.

Definition rinit : RState := @init nat reference_service nat.
Definition rstep (component : nat -> RComponent) (s : RState) (l : RLabel) :=
  step Nat.eq_dec reference_service component s l.
Definition rlabels (s : RState) : list RLabel :=
  flat_map (@lifecycle_labels nat) (names reference_service s).
Definition renabled (component : nat -> RComponent) (s : RState) : list RLabel :=
  filter (fun l => match rstep component s l with Some _ => true | None => false end)
         (rlabels s).

Definition rdone : RProg := PDone.
Definition rfail : RProg := PFail.
Definition rspawn c (p : RProg) : RProg := PSpawn c p.
Definition r_contribute acquire k slot priority value (p : RProg) : RProg :=
  POp (Σ := reference_service) k (acquire, (slot, (priority, value))) (fun _ => p).
Definition rput := r_contribute false.
Definition racquire := r_contribute true.
Definition initial_entries (initial : list (nat * nat)) : list Entries :=
  map (fun '(slot, value) => ((0, slot), (0, value))) initial.
Definition rprovide k initial (p : RProg) : RProg :=
  PProvide (Σ := reference_service) k (initial_entries initial) p.
Definition rcomponent (requires provides reactions : list nat) (p : RProg) : RComponent :=
  mkComponent requires provides p reactions.

(** One completed recording after names and values have been interned.
    Acquisition is a managed contribution with its resource accounting tag. *)
Inductive RecordedEffect : Type :=
| RecordProvide : nat -> list (nat * nat) -> RecordedEffect
| RecordContribute : nat -> Put -> RecordedEffect
| RecordSpawn : nat -> RecordedEffect
| RecordFail : RecordedEffect.

Fixpoint compile_effects (effects : list RecordedEffect) : RProg :=
  match effects with
  | [] => rdone
  | RecordProvide k initial :: tail => rprovide k initial (compile_effects tail)
  | RecordContribute k op :: tail =>
      let more := compile_effects tail in POp (Σ := reference_service) k op (fun _ => more)
  | RecordSpawn child :: tail => rspawn child (compile_effects tail)
  | RecordFail :: _ => rfail
  end.

Definition key_in (key : nat) (keys : list nat) : bool := existsb (Nat.eqb key) keys.

(** [available] contains required and present optional keys plus keys
    provided earlier. [remaining] is the set of unconsumed declarations. *)
Fixpoint check_effects (available remaining : list nat) (effects : list RecordedEffect) : bool :=
  match effects with
  | [] => match remaining with [] => true | _ :: _ => false end
  | RecordProvide k _ :: tail =>
      key_in k remaining && check_effects (k :: available) (remove Nat.eq_dec k remaining) tail
  | RecordContribute k _ :: tail => key_in k available && check_effects available remaining tail
  | RecordSpawn _ :: tail => check_effects available remaining tail
  | RecordFail :: tail => match tail with [] => true | _ :: _ => false end
  end.

Definition certify_effects (limit : nat) (available remaining : list nat)
    (effects : list RecordedEffect) : bool :=
  Nat.leb (length effects) limit && check_effects available remaining effects.

(** The startup calculus counts operations, provisions, and spawns.
    A terminal failure has the same depth as [PDone]. *)
Fixpoint recorded_effect_depth (effects : list RecordedEffect) : nat :=
  match effects with
  | [] | RecordFail :: _ => 0
  | _ :: tail => S (recorded_effect_depth tail)
  end.

Definition certify_effect_depth (bound : nat) (available remaining : list nat)
    (effects : list RecordedEffect) : bool :=
  Nat.leb (recorded_effect_depth effects) bound && check_effects available remaining effects.

Definition compile_checked_effects limit available remaining effects : option RProg :=
  if certify_effects limit available remaining effects
  then Some (compile_effects effects)
  else None.

Definition recovery_meet : Op reference_service -> Op reference_service -> Prop :=
  fun _ _ => True.

Lemma reference_covers (p : nat -> RComponent) : Covers reference_service p recovery_meet.
Proof. intros k a b H; exact I. Qed.

Fixpoint abstract_program (p : RProg) : @Prog nat contrib_service nat :=
  match p with
  | PDone => PDone
  | PFail => PFail
  | PProvide k s tail => PProvide (Σ := contrib_service) k (erase s) (abstract_program tail)
  | PSpawn c tail => PSpawn c (abstract_program tail)
  | POp k a more => POp k (erased_op a) (fun _ => abstract_program (more None))
  end.

Definition abstract_component (c : RComponent) : @Component nat contrib_service nat :=
  mkComponent (deps reference_service c) (provs reference_service c)
    (abstract_program (body reference_service c)) (reacts reference_service c).

Lemma abstract_program_no_read (p : RProg) k tag slot :
  ~ OpAt contrib_service k (Read tag slot) (abstract_program p).
Proof.
  induction p as [| | key a more IH | key s tail IH | c tail IH]; cbn; intros H;
    inversion H; subst; eauto.
  exact (IH None H1).
Qed.

Lemma abstract_covers (p : nat -> RComponent) :
  Covers contrib_service (fun c => abstract_component (p c))
    (contrib_meet nat nat PriorityValue Nat.eq_dec Nat.eq_dec value_eq (fun _ => true) fst).
Proof. apply covers_no_read; intros; apply abstract_program_no_read. Qed.

Lemma abstract_bounded bound (p : RProg) :
    Bounded reference_service bound p ->
    Bounded contrib_service bound (abstract_program p).
Proof. intros H; induction H; cbn; constructor; auto. Qed.

Lemma abstract_total k (p : RProg) :
    AllDoneProv reference_service k p ->
    AllDoneProv contrib_service k (abstract_program p).
Proof. intros H; induction H; cbn; constructor; auto. Qed.

Lemma abstract_spawn c (p : RProg) :
    SpawnIn contrib_service c (abstract_program p) ->
    SpawnIn reference_service c p.
Proof.
  induction p as [| | k a more IH | k s tail IH | child tail IH]; cbn; intros H;
    inversion H; subst.
  - eapply spi_op with (o := None); eapply IH; eassumption.
  - apply spi_prov, IH; assumption.
  - apply spi_here.
  - apply spi_spawn, IH; assumption.
Qed.

Lemma abstract_obligations (p : nat -> RComponent) bound rank rank_bound :
    Obligations reference_service p bound rank rank_bound ->
    Obligations contrib_service (fun c => abstract_component (p c)) bound rank rank_bound.
Proof.
  intros (B & R & L); repeat split.
  - intros c; apply abstract_bounded, B.
  - intros c c' H; apply R.
    unfold Above, Spawns in *; cbn [abstract_component] in H.
    destruct H as [Provided | [Child | Handler]]; [left | right; left | right; right]; try assumption.
    apply abstract_spawn, Child.
  - exact L.
Qed.

Lemma abstract_total_provisions (p : nat -> RComponent) :
    TotalProv reference_service p ->
    TotalProv contrib_service (fun c => abstract_component (p c)).
Proof. intros H c k Present; apply abstract_total, H, Present. Qed.

Definition rlife {K C Σ} (l : @Life K Σ C) : nat :=
  match l with Inactive _ None => 0 | Inactive _ (Some _) => 1 | Loading _ _ _ _ => 2
               | Active _ _ _ => 3 | Unloading _ _ _ _ => 4 end.
Definition rerr {K C Σ} (l : @Life K Σ C) : nat :=
  let error := match l with Inactive _ z | Unloading _ _ _ z => z | _ => None end in
  match error with None => 0 | Some EUser => 1 | Some EOp => 2
                 | Some EUnresolved => 3 | Some EConflict => 4 end.
Definition rundo (u : @Undo nat reference_service) : nat * nat * nat * nat :=
  match u with UOp _ k p t _ => (0, k, p, t)
             | UProv _ k p => (1, k, p, 0)
             | USpawn _ m => (2, m, 0, 0)
  end.
Definition projected_fibers {C}
    (project : C -> nat * list nat) (history : nat -> option (@View nat))
    (s : @State nat reference_service C) :
    list (nat * nat * option nat * nat * bool * nat * list (nat * nat) *
          list (nat * nat * nat * nat) * list nat * option (@View nat)) :=
  flat_map (fun n =>
    match fibers reference_service s n with
    | Some f =>
      let l := life reference_service f in
      let '(component, optional) := project (comp reference_service f) in
      [(n, component, parent reference_service f, rlife l, disposed reference_service f,
        rerr l, view_of reference_service l, map rundo (acc_of reference_service l), optional, history n)]
    | None => []
    end) (names reference_service s).
Definition rfibers (s : RState) := projected_fibers (fun c => (c, [])) (fun _ => None) s.
Definition rresolve (s : list Entries) (slot : nat) : nat * nat * nat :=
  match observe_slot s slot with
  | RAbsent => (slot, 0, 0)
  | ROne _ (_, value) => (slot, 1, value)
  | RConflict => (slot, 2, 0)
  end.
Definition rbindings {C} (keys : list nat) (s : @State nat reference_service C) :
    list (nat * nat * nat * bool * list Entries * list (nat * nat * nat)) :=
  flat_map (fun k =>
    match binds reference_service s k with
    | Some b => let data := bst reference_service b in
                let slots := nodup Nat.eq_dec (map (fun e => snd (fst e)) data) in
                [(k, owner reference_service b, pid reference_service b,
                  match visible reference_service s k with Some _ => true | _ => false end,
                  data, map (rresolve data) slots)]
    | None => []
    end) keys.

(** The optional oracle selects the variant exactly as the declared
    finite presence table does; its transitions come from [Ext.Optional]. *)
Definition RXComponent := @XComponent nat reference_service nat.
Definition RXState := @State nat reference_service (@C' nat nat).
Definition rxinit : RXState := @init nat reference_service (@C' nat nat).
Definition rxstep (component : nat -> RXComponent) (s : RXState) (l : RLabel) :=
  xstep Nat.eq_dec reference_service component s l.
Definition rxenabled (component : nat -> RXComponent) (s : RXState) : list RLabel :=
  filter (fun l => match rxstep component s l with Some _ => true | None => false end)
    (flat_map (@lifecycle_labels nat) (names reference_service s)).
Definition rxfibers (s : RXState) := projected_fibers (fun c => c) (fun _ => None) s.
Definition rxcomponent (requires optional provides reactions : list nat)
    (default : RProg) (variants : list (list nat * RProg)) : RXComponent :=
  let program := fun has_key =>
    let presence := filter has_key optional in
    match find (fun '(keys, _) => if list_eq_dec Nat.eq_dec keys presence then true else false) variants with
    | Some (_, body) => body
    | None => default
    end in
  mkX reference_service requires optional provides program reactions.

(** The implementation admits only finite payload families.  [istep]
    still interprets every admitted action; the finite lookup only rejects
    events or payloads outside the declaration. *)
Definition RPayload := option nat.
Definition RFamily := list (RPayload * nat).
Definition RIComponent := (@IComponent nat reference_service nat RPayload * list RFamily)%type.

Definition payload_eq (a b : RPayload) : bool :=
  match a, b with
  | None, None => true
  | Some x, Some y => Nat.eqb x y
  | _, _ => false
  end.
Definition payload_component (payload : RPayload) (family : RFamily) : option nat :=
  option_map snd (find (fun pair => payload_eq payload (fst pair)) family).
Definition ricomponent (requires provides : list nat) (body : RProg) (families : list RFamily) :
    RIComponent :=
  let select family payload := match payload_component payload family with
                                | Some c => c | None => 0 end in
  (mkI reference_service requires provides body (map select families), families).
Definition ristep (component : nat -> RIComponent) (s : RState) (label : RLabel) :=
  istep Nat.eq_dec reference_service (fun c => fst (component c)) s (ICore label).
Definition rireact (component : nat -> RIComponent) (s : RState) (n i : nat) (payload : RPayload) :=
  let valid :=
    match fibers reference_service s n with
    | Some f =>
        match nth_error (snd (component (comp reference_service f))) i with
        | Some family =>
            match payload_component payload family with Some _ => true | None => false end
        | None => false
        end
    | None => false
    end in
  if valid then istep Nat.eq_dec reference_service (fun c => fst (component c)) s (IReact n i payload)
  else None.
Definition rienabled (component : nat -> RIComponent) (s : RState) : list RLabel :=
  filter (fun l => match ristep component s l with Some _ => true | None => false end) (rlabels s).

Definition rsstep (component : nat -> RComponent) (s : RState) (l : RLabel) :=
  sstep Nat.eq_dec reference_service component s l.
Definition rsenabled (component : nat -> RComponent) (s : RState) : list RLabel :=
  filter (fun l => match rsstep component s l with Some _ => true | None => false end) (rlabels s).

Definition RVState := @VState nat reference_service nat.
Definition rvinit : RVState := vinit reference_service.
Definition rvcore (s : RVState) : RState := vcore reference_service s.
Definition rvstep (component : nat -> RComponent) (s : RVState) (l : RLabel) :=
  vstep Nat.eq_dec reference_service component s (VCore l).
Definition rvclear (component : nat -> RComponent) (s : RVState) n :=
  vstep Nat.eq_dec reference_service component s (VClear n).
Definition rvclears (component : nat -> RComponent) (s : RVState) : list nat :=
  filter (fun n => match rvclear component s n with Some _ => true | None => false end)
    (names reference_service (rvcore s)).
Definition rvfibers (s : RVState) :=
  projected_fibers (fun c => (c, [])) (fview reference_service s) (rvcore s).

(** The native resource mode applies the upstream accounting transition.
    Driver callbacks determine whether its undo label is [RCore] or [RFail]. *)
Definition RRState := @Resource.RState nat reference_service nat.
Definition rrinit : RRState := Resource.rinit reference_service.
Definition rrcore (s : RRState) : RState := Resource.rcore reference_service s.
Definition rrstep (component : nat -> RComponent) (s : RRState) (label : RLabel) :=
  Resource.rstep Nat.eq_dec reference_service component is_acquire s (Resource.RCore label).
Definition rrrelease_failed (component : nat -> RComponent) (s : RRState) fiber :=
  Resource.rstep Nat.eq_dec reference_service component is_acquire s (Resource.RFail fiber).
Definition rrenabled (component : nat -> RComponent) (s : RRState) : list RLabel :=
  filter (fun l => match rrstep component s l with Some _ => true | None => false end)
    (rlabels (rrcore s)).
Definition rrreleased (s : RRState) := Resource.released reference_service s.
Definition rrleaked (s : RRState) := Resource.leaked reference_service s.

Definition rrheld (rs : RRState) : list nat :=
  let s := rrcore rs in
  let own n :=
    match fibers reference_service s n with
    | Some f => flat_map (fun item =>
         match item with
         | UOp _ _ _ t _ =>
             match oplog reference_service s t with
             | Some a => if is_acquire a then [t] else []
             | None => []
             end
         | _ => []
         end) (acc_of reference_service (life reference_service f))
    | None => []
    end in
  let active := flat_map own (names reference_service s) in
  filter (fun t => existsb (Nat.eqb t) active) (rev (names reference_service s)).

Theorem rraccounted_at_unload (component : nat -> RComponent) (s : RRState) ls :
  Resource.rrun_labels Nat.eq_dec reference_service component is_acquire rrinit ls = Some s ->
  (forall n f, fibers reference_service (rrcore s) n = Some f ->
    is_installed reference_service (life reference_service f) = false) ->
  forall t a, oplog reference_service (rrcore s) t = Some a -> is_acquire a = true ->
    In t (rrreleased s) \/ In t (rrleaked s).
Proof. apply Resource.all_unloaded. Qed.

(** Source-level fixed worlds use the original [EExt] and [unfold].
    The source continuation is constructed before the world is supplied. *)
Definition RAProg := @Async.EProg nat reference_service nat nat nat.
Definition radone : RAProg := @Async.EDone nat reference_service nat nat nat.
Definition rafail : RAProg := @Async.EFail nat reference_service nat nat nat.
Definition raprovide k initial (p : RAProg) : RAProg :=
  @Async.EProvide nat reference_service nat nat nat k (initial_entries initial) p.
Definition raput k slot priority value (p : RAProg) : RAProg :=
  @Async.EOp nat reference_service nat nat nat k (false, (slot, (priority, value))) (fun _ => p).
Definition raspawn c (p : RAProg) : RAProg := @Async.ESpawn nat reference_service nat nat nat c p.
Definition raread request (more : nat -> RAProg) : RAProg :=
  @Async.EExt nat reference_service nat nat nat request more.

Definition raworld (answers : list (nat * option nat)) request : option nat :=
  match find (fun answer => Nat.eqb request (fst answer)) answers with
  | Some (_, response) => response
  | None => None
  end.
Definition raunfold answers (p : RAProg) : RProg :=
  @Async.unfold nat reference_service nat nat nat (raworld answers) p.

Lemma raunfold_read_value answers request more value :
  raworld answers request = Some value ->
  raunfold answers (raread request more) = raunfold answers (more value).
Proof. intros H; unfold raunfold; cbn [raread Async.unfold]; rewrite H; reflexivity. Qed.

Lemma raunfold_read_refused answers request more :
  raworld answers request = None ->
  raunfold answers (raread request more) = rfail.
Proof. intros H; unfold raunfold; cbn [raread Async.unfold]; rewrite H; reflexivity. Qed.

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Extraction Inline Resource.rinit Resource.rstep.
Set Extraction Output Directory ".".
Extraction "reference.ml"
  rinit rstep renabled rdone rfail rspawn rput rprovide rcomponent rfibers rbindings next
  compile_checked_effects
  rxinit rxstep rxenabled rxfibers rxcomponent
  rsstep rsenabled rvinit rvcore rvstep rvclear rvclears rvfibers
  ricomponent ristep rireact rienabled
  racquire rrinit rrcore rrstep rrrelease_failed rrenabled rrheld rrreleased rrleaked
  radone rafail raprovide raput raspawn raread raunfold.
