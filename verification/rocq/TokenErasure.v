(** The executable contribution service allocates a distinct removal tag for
    each put. The algebraic service forgets those tags and compares bags up to
    permutation. The relation below includes lifecycle states and rollback stacks. *)
From Stdlib Require Import Bool List PeanoNat Permutation.
From Cordis Require Import Prelude Service Calculus Listeners Contrib.
Require Import Extract.
Import ListNotations.
Set Implicit Arguments.
Local Arguments mkFiber {K Σ C} comp parent disposed life.
Local Arguments UOp {K Σ} k pid tok g.
Local Arguments UProv {K Σ} k pid.
Local Arguments USpawn {K Σ} m.
Local Arguments Inactive {K Σ C} z.
Local Arguments Loading {K Σ C} P acc w.
Local Arguments Active {K Σ C} acc w.
Local Arguments Unloading {K Σ C} acc w z.
Local Arguments pid {Σ} b.
Local Arguments owner {Σ} b.
Local Arguments bst {Σ} b.
Local Arguments with_fibers {K Σ C} γ F.
Local Arguments with_binds {K Σ C} γ B.
Local Arguments fupd {K Σ C} F n o m.
Local Arguments bupd {K} K_eq_dec {Σ} B k o k'.
Local Arguments bump {K Σ C} γ.
Local Arguments log_op {K Σ C} γ t a.
Local Arguments log_ini {K Σ C} γ p s.
Local Arguments set_fiber {K Σ C} γ n f.
Local Arguments set_life {K Σ C} γ n f l.
Local Arguments is_active {K Σ C} l.
Local Arguments is_installed {K Σ C} l.
Local Arguments view_of {K Σ C} l.
Local Arguments acc_of {K Σ C} l.
Local Arguments visible {K Σ C} γ k.
Local Arguments resolves {K Σ C} γ m p.
Local Arguments relied {K Σ C} γ n p.

Definition live_entry (a : Put) (t : nat) : Entries :=
  ((S t, put_slot a), put_data a).

Definition actual_inverse (a : Put) (t : nat) : list Entries -> list Entries :=
  remove_first Entries entry_eq (live_entry a t).

Definition erased_inverse (a : Put) : list Entries -> list Entries :=
  remove_first Entries entry_eq (erase_entry (live_entry a 0)).

Lemma erase_live_inverse a t concrete abstract :
  In (live_entry a t) concrete ->
  Permutation (erase concrete) abstract ->
  Permutation (erase (actual_inverse a t concrete)) (erased_inverse a abstract).
Proof.
  intros Live Match; unfold actual_inverse, erased_inverse.
  transitivity (remove_first Entries entry_eq (erase_entry (live_entry a t)) (erase concrete)).
  - now apply erase_remove_live.
  - change (erase_entry (live_entry a t)) with (erase_entry (live_entry a 0)).
    now apply rf_respects.
Qed.

Lemma erase_twice s : erase (erase s) = erase s.
Proof.
  induction s as [|[[tag slot] value] tail IH]; [reflexivity |].
  change (erase_entry (erase_entry ((tag, slot), value)) :: erase (erase tail) =
          erase_entry ((tag, slot), value) :: erase tail).
  rewrite IH; destruct tag; reflexivity.
Qed.

Lemma erase_observe_slot concrete abstract slot :
  Permutation (erase concrete) abstract ->
  observe_slot concrete slot = observe_slot abstract slot.
Proof.
  intros Match; transitivity (observe_slot (erase concrete) slot).
  - unfold observe_slot; now rewrite erase_twice.
  - now apply observe_slot_permutation.
Qed.

Fixpoint abstract_core_program {K C} (p : @Prog K reference_service C) :
    @Prog K contrib_service C :=
  match p with
  | PDone => PDone
  | PFail => PFail
  | POp k a more => POp k (erased_op a) (fun _ => abstract_core_program (more None))
  | PProvide k initial more => PProvide (Σ := contrib_service) k (erase initial) (abstract_core_program more)
  | PSpawn child more => PSpawn child (abstract_core_program more)
  end.

Definition abstract_core_component {K C} (c : @Component K reference_service C) :
    @Component K contrib_service C :=
  mkComponent (deps reference_service c) (provs reference_service c)
    (abstract_core_program (body reference_service c)) (reacts reference_service c).

Lemma abstract_core_program_nat (p : RProg) :
  abstract_core_program p = abstract_program p.
Proof.
  induction p as [| |k a more IH|k initial more IH|c more IH]; cbn; try reflexivity;
    now rewrite IH.
Qed.

Definition option_erases {A B} (R : A -> B -> Prop) (a : option A) (b : option B) : Prop :=
  match a, b with
  | None, None => True
  | Some x, Some y => R x y
  | _, _ => False
  end.

Section Core.
  Context {K C : Type}.

  Local Notation RState := (@State K reference_service C).
  Local Notation AState := (@State K contrib_service C).
  Local Notation RFiber := (@Fiber K reference_service C).
  Local Notation AFiber := (@Fiber K contrib_service C).
  Local Notation RUndo := (@Undo K reference_service).
  Local Notation AUndo := (@Undo K contrib_service).
  Local Notation RLife := (@Life K reference_service C).
  Local Notation ALife := (@Life K contrib_service C).

  Inductive UndoErases : RUndo -> AUndo -> Prop :=
  | erase_op k p t a :
      UndoErases (@UOp K reference_service k p t (actual_inverse a t))
                 (@UOp K contrib_service k p t (erased_inverse a))
  | erase_provision k p : UndoErases (UProv k p) (UProv k p)
  | erase_spawn m : UndoErases (USpawn m) (USpawn m).

  Inductive LifeErases : RLife -> ALife -> Prop :=
  | erase_inactive z : LifeErases (Inactive z) (Inactive z)
  | erase_loading P acc acc' w : Forall2 UndoErases acc acc' ->
      LifeErases (Loading P acc w) (Loading (abstract_core_program P) acc' w)
  | erase_active acc acc' w : Forall2 UndoErases acc acc' ->
      LifeErases (Active acc w) (Active acc' w)
  | erase_unloading acc acc' w z : Forall2 UndoErases acc acc' ->
      LifeErases (Unloading acc w z) (Unloading acc' w z).

  Record FiberErases (f : RFiber) (f' : AFiber) : Prop := {
    erase_comp : comp reference_service f = comp contrib_service f';
    erase_parent : parent reference_service f = parent contrib_service f';
    erase_disposed : disposed reference_service f = disposed contrib_service f';
    erase_life : LifeErases (life reference_service f) (life contrib_service f')
  }.

  Record BindingErases (b : @Binding reference_service) (b' : @Binding contrib_service) : Prop := {
    erase_pid : pid b = pid b';
    erase_owner : owner b = owner b';
    erase_entries : Permutation (erase (bst b)) (bst b')
  }.

  Record StateErases (γ : RState) (δ : AState) : Prop := {
    erase_next : next reference_service γ = next contrib_service δ;
    erase_fibers : forall n, option_erases FiberErases (fibers reference_service γ n) (fibers contrib_service δ n);
    erase_binds : forall k, option_erases BindingErases (binds reference_service γ k) (binds contrib_service δ k);
    erase_oplog : forall t, oplog contrib_service δ t = option_map erased_op (oplog reference_service γ t);
    erase_inilog : forall p, inilog contrib_service δ p = option_map erase (inilog reference_service γ p)
  }.

  Definition LiveUndo (γ : RState) (u : RUndo) : Prop :=
    match u with
    | UOp k p t g =>
        forall a b, g = actual_inverse a t -> binds reference_service γ k = Some b ->
          pid b = p -> In (live_entry a t) (bst b)
    | _ => True
    end.

  Definition LiveTokens (γ : RState) : Prop :=
    forall n f, fibers reference_service γ n = Some f ->
      Forall (LiveUndo γ) (acc_of (life reference_service f)).

  Lemma erase_init : StateErases (@init K reference_service C) (@init K contrib_service C).
  Proof. constructor; reflexivity. Qed.

  Lemma erase_binding_observes b b' slot :
    BindingErases b b' -> observe_slot (bst b) slot = observe_slot (bst b') slot.
  Proof. intros E; apply erase_observe_slot, (erase_entries E). Qed.

  Lemma erase_with_fibers γ δ F F' :
    StateErases γ δ ->
    (forall m, option_erases FiberErases (F m) (F' m)) ->
    StateErases (with_fibers γ F) (with_fibers δ F').
  Proof. intros [En Ef Eb Eo Ei] E; constructor; exact En || exact E || exact Eb || exact Eo || exact Ei. Qed.

  Lemma erase_with_binds γ δ B B' :
    StateErases γ δ ->
    (forall k, option_erases BindingErases (B k) (B' k)) ->
    StateErases (with_binds γ B) (with_binds δ B').
  Proof. intros [En Ef Eb Eo Ei] E; constructor; exact En || exact Ef || exact E || exact Eo || exact Ei. Qed.

  Lemma erase_bump γ δ :
    StateErases γ δ -> StateErases (bump γ) (bump δ).
  Proof. intros [En Ef Eb Eo Ei]; constructor; cbn; auto. Qed.

  Lemma erase_log_op γ δ t a :
    StateErases γ δ -> StateErases (log_op γ t a) (log_op δ t (erased_op a)).
  Proof.
    intros [En Ef Eb Eo Ei]; constructor; cbn; auto.
    intros x; destruct (Nat.eqb x t); cbn; auto.
  Qed.

  Lemma erase_log_ini γ δ p s :
    StateErases γ δ -> StateErases (log_ini γ p s) (log_ini δ p (erase s)).
  Proof.
    intros [En Ef Eb Eo Ei]; constructor; cbn; auto.
    intros x; destruct (Nat.eqb x p); cbn; auto.
  Qed.

  Lemma erase_update_fiber γ δ n f f' :
    StateErases γ δ -> option_erases FiberErases f f' ->
    StateErases
      (with_fibers γ (fupd (fibers reference_service γ) n f))
      (with_fibers δ (fupd (fibers contrib_service δ) n f')).
  Proof.
    intros E Pair; apply erase_with_fibers; [exact E |].
    intros x; unfold fupd; destruct (Nat.eqb x n); [exact Pair | apply (erase_fibers E)].
  Qed.

  Lemma erase_set_fiber γ δ n f f' :
    StateErases γ δ -> FiberErases f f' ->
    StateErases (set_fiber γ n f) (set_fiber δ n f').
  Proof. intros E Pair; apply erase_update_fiber; assumption. Qed.

  Lemma erase_set_life γ δ n f f' l l' :
    StateErases γ δ -> FiberErases f f' -> LifeErases l l' ->
    StateErases (set_life γ n f l) (set_life δ n f' l').
  Proof. intros E [Ec Ep Ed El] L; apply erase_set_fiber; [exact E | constructor; assumption]. Qed.

  Context (key_eq : forall a b : K, {a = b} + {a <> b}).

  Lemma erase_update_binding γ δ k b b' :
    StateErases γ δ -> option_erases BindingErases b b' ->
    StateErases
      (with_binds γ (bupd key_eq (binds reference_service γ) k b))
      (with_binds δ (bupd key_eq (binds contrib_service δ) k b')).
  Proof.
    intros E Pair; apply erase_with_binds; [exact E |].
    intros j; unfold bupd; destruct (keqb key_eq j k); [exact Pair | apply (erase_binds E)].
  Qed.

  Lemma erase_life_active l l' :
    LifeErases l l' -> is_active l = is_active l'.
  Proof. destruct 1; reflexivity. Qed.

  Lemma erase_life_installed l l' :
    LifeErases l l' -> is_installed l = is_installed l'.
  Proof. destruct 1; reflexivity. Qed.

  Lemma erase_life_view l l' :
    LifeErases l l' -> view_of l = view_of l'.
  Proof. destruct 1; reflexivity. Qed.

  Lemma erase_visible γ δ k :
    StateErases γ δ -> visible γ k = visible δ k.
  Proof.
    intros E; pose proof (erase_binds E k) as B; unfold visible.
    destruct (binds reference_service γ k) as [b |], (binds contrib_service δ k) as [b' |];
      cbn in B; try contradiction; [|reflexivity].
    destruct B as [Pid Owner Entries]; rewrite Owner, Pid.
    pose proof (erase_fibers E (owner b')) as F.
    destruct (fibers reference_service γ (owner b')) as [f |],
      (fibers contrib_service δ (owner b')) as [f' |]; cbn in F; try contradiction; [|reflexivity].
    now rewrite (erase_life_active (erase_life F)).
  Qed.

  Theorem erase_binding_observation γ δ k b b' slot :
    StateErases γ δ ->
    binds reference_service γ k = Some b ->
    binds contrib_service δ k = Some b' ->
    observe_slot (bst b) slot = observe_slot (bst b') slot.
  Proof.
    intros E B B'; apply erase_binding_observes.
    pose proof (erase_binds E k) as R; now rewrite B, B' in R.
  Qed.

  Lemma erase_resolves γ δ n p :
    StateErases γ δ -> resolves γ n p = resolves δ n p.
  Proof.
    intros E; pose proof (erase_fibers E n) as F; unfold resolves.
    destruct (fibers reference_service γ n) as [f |], (fibers contrib_service δ n) as [f' |];
      cbn in F; try contradiction; [|reflexivity].
    now rewrite (erase_life_installed (erase_life F)), (erase_life_view (erase_life F)).
  Qed.

  Lemma erase_relied γ δ n p :
    StateErases γ δ -> relied γ n p = relied δ n p.
  Proof.
    intros E; unfold relied, names; rewrite (erase_next E).
    generalize (seq 0 (next contrib_service δ)) as domain.
    intros domain; induction domain as [|m domain IH]; cbn; [reflexivity|].
    now rewrite (erase_resolves m p E), IH.
  Qed.

  Lemma erase_has_child γ δ n :
    StateErases γ δ ->
    has_child reference_service γ n = has_child contrib_service δ n.
  Proof.
    intros E; unfold has_child, names; rewrite (erase_next E).
    generalize (seq 0 (next contrib_service δ)) as domain.
    intros domain; induction domain as [|m domain IH]; cbn; [reflexivity|].
    pose proof (erase_fibers E m) as F.
    destruct (fibers reference_service γ m) as [f|],
      (fibers contrib_service δ m) as [f'|]; cbn in F; try contradiction.
    - now rewrite (erase_parent F), IH.
    - exact IH.
  Qed.

  Lemma erase_held γ δ n acc acc' :
    StateErases γ δ ->
    Forall2 UndoErases acc acc' ->
    held reference_service γ n acc = held contrib_service δ n acc'.
  Proof.
    intros E H; induction H as [|u u' acc acc' U Tail IH]; [reflexivity|].
    unfold held in IH.
    destruct U as [k p t a|k p|m]; cbn [held existsb].
    - now rewrite IH.
    - now rewrite (erase_relied n p E), IH.
    - now rewrite IH.
  Qed.

  Theorem erase_undo_step γ δ n f f' u u' acc acc' w z :
    StateErases γ δ -> FiberErases f f' ->
    UndoErases u u' -> Forall2 UndoErases acc acc' -> LiveUndo γ u ->
    option_erases StateErases
      (undo_step key_eq reference_service γ n f u acc w z)
      (undo_step key_eq contrib_service δ n f' u' acc' w z).
  Proof.
    intros E F U Acc Live.
    assert (Continue : forall γ' δ', StateErases γ' δ' ->
      option_erases StateErases
        (Some (set_life γ' n f (Unloading acc w z)))
        (Some (set_life δ' n f' (Unloading acc' w z)))).
    { intros γ' δ' E'; cbn; apply erase_set_life; auto; now constructor. }
    destruct U as [k p t a|k p|m]; cbn [undo_step LiveUndo] in *.
    - pose proof (erase_binds E k) as B.
      destruct (binds reference_service γ k) as [b|] eqn:At,
        (binds contrib_service δ k) as [b'|]; cbn in B; try contradiction.
      + rewrite (erase_pid B).
        destruct (Nat.eqb (pid b') p) eqn:Current; apply Continue; [|exact E].
        apply erase_update_binding; [exact E|].
        constructor; cbn; [reflexivity|apply (erase_owner B)|].
        apply erase_live_inverse; [|apply (erase_entries B)].
        apply Nat.eqb_eq in Current.
        eapply Live; [reflexivity|reflexivity|now rewrite (erase_pid B)].
      + now apply Continue.
    - rewrite (erase_relied n p E).
      destruct (relied δ n p); [exact I|].
      pose proof (erase_binds E k) as B.
      destruct (binds reference_service γ k) as [b|], (binds contrib_service δ k) as [b'|];
        cbn in B; try contradiction.
      + rewrite (erase_pid B).
        destruct (Nat.eqb (pid b') p); apply Continue; [|exact E].
        now apply erase_update_binding.
      + now apply Continue.
    - pose proof (erase_fibers E m) as Child.
      destruct (fibers reference_service γ m), (fibers contrib_service δ m);
        cbn in Child; try contradiction; [exact I | now apply Continue].
  Qed.

  Context (table : C -> @Component K reference_service C).
  Local Definition abstract_table c := abstract_core_component (table c).

  Lemma erase_conflict γ δ c :
    StateErases γ δ ->
    conflict key_eq reference_service table γ c =
    conflict key_eq contrib_service abstract_table δ c.
  Proof.
    intros E; unfold conflict, names; rewrite (erase_next E).
    generalize (seq 0 (next contrib_service δ)) as domain.
    intros domain; induction domain as [|m domain IH]; cbn; [reflexivity|].
    pose proof (erase_fibers E m) as F.
    destruct (fibers reference_service γ m) as [f|],
      (fibers contrib_service δ m) as [f'|]; cbn in F; try contradiction.
    - now rewrite (erase_comp F), IH.
    - exact IH.
  Qed.

  Lemma erase_resolve γ δ ks :
    StateErases γ δ -> Calculus.resolve reference_service γ ks = Calculus.resolve contrib_service δ ks.
  Proof.
    intros E; induction ks as [|k ks IH]; cbn [Calculus.resolve]; [reflexivity|].
    now rewrite (erase_visible k E), IH.
  Qed.

  Lemma erase_target γ δ n :
    StateErases γ δ ->
    target reference_service table γ n = target contrib_service abstract_table δ n.
  Proof.
    intros E; unfold target; pose proof (erase_fibers E n) as F.
    destruct (fibers reference_service γ n) as [f|],
      (fibers contrib_service δ n) as [f'|]; cbn in F; try contradiction; [|reflexivity].
    rewrite (erase_disposed F), (erase_comp F).
    destruct (disposed contrib_service f'); [reflexivity|apply erase_resolve, E].
  Qed.

  Lemma erase_target_is γ δ n w :
    StateErases γ δ ->
    target_is key_eq reference_service table γ n w =
    target_is key_eq contrib_service abstract_table δ n w.
  Proof. intros E; unfold target_is; now rewrite (erase_target n E). Qed.

  Lemma erase_may_step γ δ n P w :
    StateErases γ δ ->
    may_step key_eq reference_service table γ n P w =
    may_step key_eq contrib_service abstract_table δ n (abstract_core_program P) w.
  Proof. intros E; destruct P; cbn [may_step abstract_core_program]; auto using erase_target_is. Qed.

  Lemma erase_empty_fiber c p d z :
    FiberErases (@mkFiber K reference_service C c p d (Inactive z))
                (@mkFiber K contrib_service C c p d (Inactive z)).
  Proof. constructor; try reflexivity; constructor. Qed.

  Lemma erase_insert_fiber γ δ c p d z :
    StateErases γ δ ->
    StateErases
      (bump (set_fiber γ (next reference_service γ) (mkFiber c p d (Inactive z))))
      (bump (set_fiber δ (next contrib_service δ) (mkFiber c p d (Inactive z)))).
  Proof. intros E; rewrite (erase_next E); apply erase_bump, erase_set_fiber; auto using erase_empty_fiber. Qed.

  Theorem erase_load_step γ δ n f f' P acc acc' w :
    StateErases γ δ -> FiberErases f f' -> Forall2 UndoErases acc acc' ->
    StateErases
      (load_step key_eq reference_service table γ n f P acc w)
      (load_step key_eq contrib_service abstract_table δ n f'
        (abstract_core_program P) acc' w).
  Proof.
    intros E F Acc.
    assert (Fail : forall z, StateErases
      (set_life γ n f (Unloading acc w (Some z)))
      (set_life δ n f' (Unloading acc' w (Some z)))).
    { intro z; apply erase_set_life; auto; now constructor. }
    destruct P as [| |k a more|k s more|c more]; cbn [load_step abstract_core_program].
    - apply erase_set_life; auto; now constructor.
    - apply Fail.
    - change (deps contrib_service (abstract_table (comp contrib_service f')))
        with (deps reference_service (table (comp contrib_service f'))).
      rewrite <- (erase_comp F).
      pose proof (erase_binds E k) as B.
      destruct (binds reference_service γ k) as [b|], (binds contrib_service δ k) as [b'|];
        cbn in B; try contradiction; [|destruct (kmem key_eq k _); [destruct (lookup_view key_eq k w)|]; apply Fail].
      destruct B as [Pid Owner Entries].
      rewrite <- Pid, <- Owner, <- (erase_next E).
      destruct (if kmem key_eq k (deps reference_service (table (comp reference_service f))) then
                  lookup_view key_eq k w else if Nat.eqb (owner b) n then Some (pid b) else None) as [p|];
        [|apply Fail].
      destruct (Nat.eqb (pid b) p); [|apply Fail].
      rewrite put_sets_actual_entry.
      cbn [reference_service contrib_service run crun erased_op erase_entry live_entry].
      apply erase_set_life; [|exact F|].
      + apply erase_bump, erase_log_op, erase_update_binding; [exact E|].
        constructor; cbn; try assumption; now constructor.
      + constructor; constructor; [apply erase_op|exact Acc].
    - change (provs contrib_service (abstract_table (comp contrib_service f')))
        with (provs reference_service (table (comp contrib_service f'))).
      rewrite <- (erase_comp F).
      destruct (kmem key_eq k (provs reference_service (table (comp reference_service f)))); [|apply Fail].
      pose proof (erase_binds E k) as B.
      destruct (binds reference_service γ k), (binds contrib_service δ k);
        cbn in B; try contradiction; [apply Fail|].
      rewrite <- (erase_next E).
      apply erase_set_life; [|exact F|].
      + apply erase_bump, erase_log_ini, erase_update_binding; [exact E|constructor; reflexivity].
      + constructor; constructor; [apply erase_provision|exact Acc].
    - rewrite (erase_conflict c E).
      destruct (conflict key_eq contrib_service abstract_table δ c); [apply Fail|].
      change (StateErases
        (set_life (bump (set_fiber γ (next reference_service γ)
          (mkFiber c (Some n) false (Inactive None)))) n f
          (Loading more (USpawn (next reference_service γ) :: acc) w))
        (set_life (bump (set_fiber δ (next contrib_service δ)
          (mkFiber c (Some n) false (Inactive None)))) n f'
          (Loading (abstract_core_program more) (USpawn (next contrib_service δ) :: acc') w))).
      apply erase_set_life; [now apply erase_insert_fiber|exact F|].
      constructor; rewrite (erase_next E); constructor; [apply erase_spawn|exact Acc].
  Qed.

  Lemma erase_dispose_fiber f f' :
    FiberErases f f' ->
    FiberErases
      (mkFiber (comp reference_service f) (parent reference_service f) true (life reference_service f))
      (mkFiber (comp contrib_service f') (parent contrib_service f') true (life contrib_service f')).
  Proof. destruct 1; constructor; cbn; auto. Qed.

  Local Ltac paired_fibers E γ δ n f f' F At :=
    pose proof (erase_fibers E n) as F;
    destruct (fibers reference_service γ n) as [f|] eqn:At,
      (fibers contrib_service δ n) as [f'|]; cbn in F; try contradiction; try exact I.

  Local Ltac paired_lives f f' F Lif Concrete :=
    pose proof (erase_life F) as Lif;
    let lr := fresh "concrete_life" in let la := fresh "abstract_life" in
    remember (life reference_service f) as lr eqn:Concrete;
    remember (life contrib_service f') as la.

  Theorem erase_step γ δ label :
    StateErases γ δ -> LiveTokens γ ->
    option_erases StateErases
      (step key_eq reference_service table γ label)
      (step key_eq contrib_service abstract_table δ label).
  Proof.
    intros E Live.
    destruct label as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [step].
    - rewrite (erase_conflict c E).
      destruct (conflict key_eq contrib_service abstract_table δ c);
        [exact I|now apply erase_insert_fiber].
    - paired_fibers E γ δ n f f' F At.
      apply erase_set_fiber; [exact E|now apply erase_dispose_fiber].
    - paired_fibers E γ δ n f f' F At.
      paired_lives f f' F Lif Concrete.
      destruct Lif as [[z|]|P acc acc' w Stack|acc acc' w Stack|acc acc' w z Stack];
        try exact I.
      apply erase_set_life; auto using erase_inactive.
    - paired_fibers E γ δ n f f' F At.
      rewrite (erase_target n E).
      paired_lives f f' F Lif Concrete.
      destruct Lif as [[z|]|P acc acc' w Stack|acc acc' w Stack|acc acc' w z Stack];
        try exact I.
      destruct (target contrib_service abstract_table δ n) as [w|]; [|exact I].
      apply erase_set_life; [exact E|exact F|].
      change (body contrib_service (abstract_table (comp contrib_service f')))
        with (abstract_core_program (body reference_service (table (comp contrib_service f')))).
      rewrite <- (erase_comp F); constructor; constructor.
    - paired_fibers E γ δ n f f' F At.
      paired_lives f f' F Lif Concrete.
      destruct Lif as [z|P acc acc' w Stack|acc acc' w Stack|acc acc' w z Stack];
        try exact I.
      rewrite (erase_may_step n P w E).
      destruct (may_step key_eq contrib_service abstract_table δ n (abstract_core_program P) w);
        [apply erase_load_step; assumption|exact I].
    - paired_fibers E γ δ n f f' F At.
      paired_lives f f' F Lif Concrete.
      destruct Lif as [z|P acc acc' w Stack|acc acc' w Stack|acc acc' w z Stack];
        try exact I.
      rewrite (erase_target_is n w E).
      destruct (target_is key_eq contrib_service abstract_table δ n w); [exact I|].
      apply erase_set_life; auto using erase_unloading.
    - paired_fibers E γ δ n f f' F At.
      paired_lives f f' F Lif Concrete.
      destruct Lif as [z|P acc acc' w Stack|acc acc' w Stack|acc acc' w z Stack];
        try exact I.
      rewrite (erase_target_is n w E).
      destruct (target_is key_eq contrib_service abstract_table δ n w); [exact I|].
      apply erase_set_life; auto using erase_unloading.
    - paired_fibers E γ δ n f f' F At.
      paired_lives f f' F Lif Concrete.
      destruct Lif as [z|P acc acc' w Stack|acc acc' w Stack|acc acc' w z Stack];
        try exact I.
      destruct Stack as [|u u' acc acc' U Tail]; [exact I|].
      rewrite (erase_held n E (Forall2_cons _ _ U Tail)).
      destruct (held contrib_service δ n (u' :: acc')); [exact I|].
      pose proof (Live n f At) as L.
      rewrite <- Concrete in L; cbn [acc_of] in L.
      inversion L; eapply erase_undo_step; eassumption.
    - paired_fibers E γ δ n f f' F At.
      paired_lives f f' F Lif Concrete.
      destruct Lif as [z|P acc acc' w Stack|acc acc' w Stack|acc acc' w z Stack];
        try exact I.
      destruct Stack as [|u u' acc acc' U Tail]; [exact I|].
      destruct U as [k p t a|k p|child]; try exact I.
      paired_fibers E γ δ child child_f child_f' Child AtChild.
      rewrite (erase_held n E (Forall2_cons _ _ (erase_spawn child) Tail)), (erase_disposed Child).
      destruct (held contrib_service δ n (USpawn child :: acc') || disposed contrib_service child_f');
        [exact I|].
      apply erase_set_fiber; [exact E|now apply erase_dispose_fiber].
    - paired_fibers E γ δ n f f' F At.
      paired_lives f f' F Lif Concrete.
      destruct Lif as [z|P acc acc' w Stack|acc acc' w Stack|acc acc' w z Stack];
        try exact I.
      destruct Stack; [apply erase_set_life; auto using erase_inactive|exact I].
    - paired_fibers E γ δ n f f' F At.
      paired_lives f f' F Lif Concrete.
      destruct Lif as [z|P acc acc' w Stack|acc acc' w Stack|acc acc' w z Stack];
        try exact I.
      rewrite (erase_disposed F), (erase_has_child n E).
      destruct (disposed contrib_service f' && negb (has_child contrib_service δ n)); [|exact I].
      apply erase_update_fiber; [exact E|exact I].
    - paired_fibers E γ δ n f f' F At.
      paired_lives f f' F Lif Concrete.
      destruct Lif as [z|P acc acc' w Stack|acc acc' w Stack|acc acc' w z Stack];
        try exact I.
      change (reacts contrib_service (abstract_table (comp contrib_service f')))
        with (reacts reference_service (table (comp contrib_service f'))).
      rewrite <- (erase_comp F).
      destruct (nth_error (reacts reference_service (table (comp reference_service f))) i) as [c|];
        [|exact I].
      rewrite (erase_disposed F), (erase_conflict c E).
      destruct (disposed contrib_service f' || conflict key_eq contrib_service abstract_table δ c);
        [exact I|].
      apply erase_set_life; [now apply erase_insert_fiber|exact F|].
      constructor; rewrite (erase_next E); constructor; [apply erase_spawn|exact Stack].
    - paired_fibers E γ δ n f f' F At.
      rewrite (erase_disposed F).
      destruct (disposed contrib_service f'); [exact I|].
      paired_lives f f' F Lif Concrete.
      destruct Lif as [z|P acc acc' w Stack|acc acc' w Stack|acc acc' w z Stack];
        try exact I;
        apply erase_set_life; auto using erase_unloading.
  Qed.
End Core.
