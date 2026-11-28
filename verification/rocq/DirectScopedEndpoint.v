(** Finite checks for quiet Scoped endpoints and their surviving root identities. *)
From Stdlib Require Import List Bool PeanoNat Lia.
From Cordis Require Import Service Calculus Preservation Confluence SpawnConf.
From CordisKeys Require Import Scoped ScopedProgress ScopedSafety ScopedSpawn.
Require Import Extract ScopedSelection.
Require DirectScopedBegin DirectScopedPremises.
Import ListNotations.

Module ScopedEndpoint.
Module B := DirectScopedBegin.DirectScopedBegin.
Module D := B.D.
Module P := DirectScopedPremises.DirectScopedPremises.

Section QuietCheck.
  Context {Name Component : Type}.
  Variable eq_name : forall x y : Name, {x = y} + {x <> y}.
  Variable service : Service.
  Variable manifest : Component -> @XComponent Name service Component.

  Local Abbreviation Shadow := (@State (@Key Name) service (@XC Name Component)).
  Local Abbreviation step := (Scoped.kstep eq_name service manifest).

  Lemma scoped_lifecycle_absent (s : Shadow) n label :
    fibers service s n = None ->
    In label (@lifecycle_labels Component n) -> step s label = None.
  Proof.
    intros Absent At. cbn in At.
    repeat (destruct At as [<-|At];
      [cbn [Scoped.kstep Scoped.klab Calculus.step]; now rewrite Absent|]).
    contradiction.
  Qed.

  Definition step_disabled (s : Shadow) label :=
    match step s label with None => true | Some _ => false end.

  Definition quiet_check (s : Shadow) :=
    forallb (fun n => forallb (step_disabled s) (@lifecycle_labels Component n))
      (names service s).

  Definition failure_free_at (s : Shadow) n :=
    match fibers service s n with
    | Some f => match life service f with Inactive _ (Some _) => false | _ => true end
    | None => true
    end.

  Definition failure_free_check (s : Shadow) :=
    forallb (failure_free_at s) (names service s).

  Lemma fiber_list_bound (s : Shadow) n f :
    Scoped.KReachable eq_name service manifest s ->
    fibers service s n = Some f -> In n (names service s).
  Proof.
    intros Reachable Present.
    pose proof (Scoped.kwf_reachable eq_name service manifest s Reachable) as WellFormed.
    apply in_seq. split; [lia|].
    eapply wf_names; eassumption.
  Qed.

  Theorem quiet_check_reflects_reachable s :
    Scoped.KReachable eq_name service manifest s ->
    quiet_check s = true <-> ScopedProgress.kquiet eq_name service manifest s.
  Proof.
    intros Reachable. split.
    - intros Checked n label At.
      destruct (fibers service s n) as [f|] eqn:Present;
        [|now apply (scoped_lifecycle_absent s n label Present At)].
      apply (fiber_list_bound s n f Reachable) in Present.
      apply forallb_forall with (x := n) in Checked; [|exact Present].
      apply forallb_forall with (x := label) in Checked; [|exact At].
      unfold step_disabled in Checked. destruct (step s label); [discriminate|reflexivity].
    - intros Quiet. unfold quiet_check. apply forallb_forall.
      intros n _. apply forallb_forall. intros label At.
      unfold step_disabled. now rewrite (Quiet n label At).
  Qed.

  Theorem failure_free_check_reflects_reachable s :
    Scoped.KReachable eq_name service manifest s ->
    failure_free_check s = true <-> NoFailed service s.
  Proof.
    intros Reachable. split.
    - intros Checked n f error Present Failed.
      pose proof (fiber_list_bound s n f Reachable Present) as Listed.
      apply forallb_forall with (x := n) in Checked; [|exact Listed].
      unfold failure_free_at in Checked. rewrite Present, Failed in Checked. discriminate.
    - intros NoFailure. apply forallb_forall.
      intros n _. unfold failure_free_at.
      destruct (fibers service s n) as [f|] eqn:Present; [|reflexivity].
      destruct (life service f) as [[error|]| | |] eqn:Life; try reflexivity.
      exfalso. exact (NoFailure n f error Present Life).
  Qed.
End QuietCheck.

Section FiniteSpawn.
  Context {K C : Type} (Sigma : Service).
  Local Abbreviation StateType := (@State K Sigma C).
  Local Abbreviation FiberType := (@Fiber K Sigma C).
  Local Abbreviation LifeType := (@Life K Sigma C).

  Definition child_liveb (state : StateType) name :=
    match fibers Sigma state name with
    | Some child => negb (disposed Sigma child)
    | None => false
    end.

  Definition unloading_headb (life : LifeType) name :=
    match life with
    | Unloading _ (USpawn _ child :: _) _ _ => Nat.eqb child name
    | _ => false
    end.

  Definition fiber_slb (state : StateType) name (fiber : FiberType) :=
    let children := spawns Sigma (acc_of Sigma (life Sigma fiber)) in
    forallb (fun child => unloading_headb (life Sigma fiber) child || child_liveb state child) children &&
    D.unique_ids children &&
    match parent Sigma fiber with Some owner => owner <? name | None => true end.

  Definition sl_invb (state : StateType) :=
    forallb (fun name => match fibers Sigma state name with
      | Some fiber => fiber_slb state name fiber
      | None => true
      end) (names Sigma state).

  Lemma child_liveb_spec state name :
    child_liveb state name = true <-> Live Sigma state name.
  Proof.
    unfold child_liveb, Live. destruct (fibers Sigma state name) as [child|].
    - rewrite negb_true_iff. split.
      + intros Alive. exists child; auto.
      + intros [found [Equal Alive]]. injection Equal as <-. exact Alive.
    - split; [discriminate|]. intros [found [Empty _]]. discriminate.
  Qed.

  Lemma unloading_headb_spec l name :
    unloading_headb l name = true <-> HeadSpawn Sigma l name.
  Proof.
    unfold unloading_headb, HeadSpawn.
    destruct l as [failure | program acc view | acc view | acc view error];
      try solve [split; [discriminate | intros (? & ? & ? & Impossible); discriminate]].
    destruct acc as [|undo rest];
      [split; [discriminate | intros (? & ? & ? & Impossible); discriminate]|].
    destruct undo as [key pid tok inverse|key pid|child];
      try solve [split; [discriminate | intros (? & ? & ? & Impossible); discriminate]].
    rewrite Nat.eqb_eq. split.
    - intros ->. exists rest, view, error; reflexivity.
    - intros (? & ? & ? & Equal). congruence.
  Qed.

  Lemma parent_orderb_spec (fiber : FiberType) name :
    (match parent Sigma fiber with Some owner => owner <? name | None => true end) = true <->
    forall owner, parent Sigma fiber = Some owner -> owner < name.
  Proof.
    destruct (parent Sigma fiber) as [owner|]; [rewrite Nat.ltb_lt |].
    - split; [intros Earlier q Same; now injection Same as <-|intros Earlier; apply Earlier; reflexivity].
    - split; [intros _ q Impossible; discriminate|reflexivity].
  Qed.

  Lemma fiber_slb_spec state name fiber :
    fiber_slb state name fiber = true <->
    (forall child, In child (spawns Sigma (acc_of Sigma (life Sigma fiber))) ->
      HeadSpawn Sigma (life Sigma fiber) child \/ Live Sigma state child) /\
    NoDup (spawns Sigma (acc_of Sigma (life Sigma fiber))) /\
    (forall owner, parent Sigma fiber = Some owner -> owner < name).
  Proof.
    unfold fiber_slb. rewrite !andb_true_iff, D.unique_ids_spec, parent_orderb_spec, forallb_forall.
    set (children := spawns Sigma (acc_of Sigma (life Sigma fiber))).
    split.
    - intros [[LiveChildren Unique] Earlier]. repeat split; try assumption.
      intros child Exists. specialize (LiveChildren child Exists).
      now rewrite orb_true_iff, unloading_headb_spec, child_liveb_spec in LiveChildren.
    - intros (LiveChildren & Unique & Earlier). repeat split; try assumption.
      intros child Exists. specialize (LiveChildren child Exists).
      now rewrite orb_true_iff, unloading_headb_spec, child_liveb_spec.
  Qed.

  Theorem sl_invb_spec (state : StateType) :
    (forall name fiber, fibers Sigma state name = Some fiber -> In name (names Sigma state)) ->
    (sl_invb state = true <-> SLInv Sigma state).
  Proof.
    intros Names. unfold sl_invb; rewrite forallb_forall.
    split.
    - intros Checked. constructor.
      + intros n f child At Member. specialize (Checked n (Names n f At)).
        rewrite At in Checked. apply fiber_slb_spec in Checked as [Exists _]; now apply Exists.
      + intros n f At. specialize (Checked n (Names n f At)).
        rewrite At in Checked. apply fiber_slb_spec in Checked as (_ & Unique & _); exact Unique.
      + intros n f owner At Parent. specialize (Checked n (Names n f At)).
        rewrite At in Checked. apply fiber_slb_spec in Checked as (_ & _ & Earlier); now apply Earlier.
    - intros Invariant name _. destruct (fibers Sigma state name) as [f|] eqn:At; [|reflexivity].
      apply fiber_slb_spec. repeat split.
      + intros child Bound. eapply sl_live; eassumption.
      + eapply sl_nodup; eassumption.
      + intros owner Above. eapply sl_par; eassumption.
  Qed.

  Corollary well_formed_sl_invb_spec keys (program : C -> @Component K Sigma C) state :
    WF keys Sigma program state ->
    (sl_invb state = true <-> SLInv Sigma state).
  Proof. intros Good. apply sl_invb_spec. intros n f At. eapply in_names; eassumption. Qed.
End FiniteSpawn.

Local Abbreviation Sigma := contrib_service.
Local Abbreviation Key := (Scoped.Key (N := nat)).
Local Abbreviation Shadow := (@Calculus.State Key Sigma (@Scoped.XC nat B.Alias)).
Local Abbreviation Fiber := (@Calculus.Fiber Key Sigma (@Scoped.XC nat B.Alias)).

Definition endpoint_names s :=
  nodup Nat.eq_dec (flat_map (fun '(_, r) => B.public_keys (B.declaration r)) (B.manifest s)).

Definition drained_calls s :=
  match D.routing_complete s, D.calls s with Some _, [] => true | _, _ => false end.

Definition endpoint_certified (s : B.State) :=
  P.manifest_required_only (B.manifest s) &&
  drained_calls (B.direct s) && quiet_check Nat.eq_dec Sigma (B.table (B.manifest s)) (B.shadow s) &&
  failure_free_check Sigma (B.shadow s) &&
  sl_invb Sigma (B.shadow s) &&
  forallb (B.agrees_on_export s) (endpoint_names s).

Lemma certified_endpoint_required_only s :
  endpoint_certified s = true -> P.manifest_required_only (B.manifest s) = true.
Proof.
  unfold endpoint_certified; rewrite !andb_true_iff. now intros [[[[[Required _] _] _] _] _].
Qed.

Theorem certified_endpoint_preserves_declared_dependencies s component :
  endpoint_certified s = true ->
  B.required_deps (B.declaration (B.row_at (B.manifest s) component)) =
  D.requirements (B.declaration (B.row_at (B.manifest s) component)).
Proof.
  intros Certified. apply P.certified_manifest_preserves_declared_dependencies.
  now apply certified_endpoint_required_only.
Qed.

Theorem certified_endpoint_premises rows commands s :
  B.run_checked (B.initial rows) commands = Some s ->
  endpoint_certified s = true ->
  ScopedProgress.kquiet Nat.eq_dec Sigma (B.table rows) (B.shadow s) /\
  NoFailed Sigma (B.shadow s) /\ SLInv Sigma (B.shadow s).
Proof.
  intros Run Certificate.
  pose proof (B.checked_prefix_projects_actual_scoped_run _ _ _ Run) as [Rows _].
  pose proof (B.checked_prefix_reaches_upstream_scoped _ _ _ Run) as Reachable.
  pose proof (B.accepted_scoped_prefix_is_well_formed_and_hygienic _ _ _ Run) as [WF _].
  change (B.manifest s = rows) in Rows.
  unfold endpoint_certified in Certificate.
  repeat rewrite andb_true_iff in Certificate.
  destruct Certificate as [[[[[_ Drained] Quiet] FailureFree] Spawn] _].
  rewrite Rows in Quiet.
  split.
  - eapply quiet_check_reflects_reachable; eassumption.
  - split.
    + eapply failure_free_check_reflects_reachable; eassumption.
    + eapply well_formed_sl_invb_spec; eassumption.
Qed.

Lemma certified_endpoint_drained s :
  endpoint_certified s = true -> D.calls (B.direct s) = [] /\
    exists finished, D.next (B.direct s) D.RoutingComplete = Some finished.
Proof.
  unfold endpoint_certified; rewrite !andb_true_iff. intros [[[[[_ Drained] _] _] _] _].
  unfold drained_calls in Drained.
  destruct (D.routing_complete (B.direct s)) as [finished|] eqn:Complete; [|discriminate].
  destruct (D.calls (B.direct s)) eqn:Calls; [|discriminate].
  split; [reflexivity|].
  exists finished. cbn [D.next D.ordinary_next].
  unfold D.routing_complete in *.
  destruct (D.active_batch (D.routing_state (B.direct s))); [discriminate|exact Complete].
Qed.

Theorem certified_endpoint_export_agrees s name :
  endpoint_certified s = true -> In name (endpoint_names s) ->
  Scoped.select Nat.eq_dec Sigma (B.table (B.manifest s)) (B.shadow s) name =
    option_map (B.as_scope s) (D.select_export (B.direct s) name) /\
  Scoped.tied Nat.eq_dec Sigma (B.table (B.manifest s)) (B.shadow s) name =
    ScopedSelection.tie (ScopedSelection.top (D.candidates (B.direct s) name)).
Proof.
  unfold endpoint_certified. intros Check Present.
  apply andb_true_iff in Check as [_ Exports].
  apply forallb_forall with (x := name) in Exports; [|exact Present].
  split; [now apply B.checked_candidates_derive_upstream_selection|].
  unfold B.agrees_on_export in Exports. apply B.same_candidates_sound in Exports.
  apply ScopedSelection.select_tie_permutation in Exports as [_ Tie].
  change (ScopedSelection.tie (ScopedSelection.top (Scoped.candidates Nat.eq_dec Sigma
    (B.table (B.manifest s)) (B.shadow s) name)) =
    ScopedSelection.tie (ScopedSelection.top (D.candidates (B.direct s) name))).
  rewrite <- Tie. unfold B.relabeled. rewrite B.relabel_top.
  unfold ScopedSelection.tie. now rewrite length_map.
Qed.

Definition root_row (f : Fiber) : option (nat * nat) :=
  let x := comp Sigma f in
  match Scoped.base x, Scoped.scope x, Scoped.env x, Scoped.tick x with
  | B.RootAlias component slot, [Scoped.Rt location], [], 0 =>
      if Nat.eqb slot location then Some (slot, component) else None
  | _, _, _, _ => None
  end.

Lemma root_row_shape f slot component :
  root_row f = Some (slot, component) ->
  Scoped.base (comp Sigma f) = B.RootAlias component slot /\
  Scoped.scope (comp Sigma f) = [Scoped.Rt slot] /\
  Scoped.env (comp Sigma f) = [] /\ Scoped.tick (comp Sigma f) = 0.
Proof.
  unfold root_row.
  destruct (Scoped.base (comp Sigma f)) as [declared|declared expected] eqn:Base; [discriminate|].
  destruct (Scoped.scope (comp Sigma f)) as [|segment tail] eqn:Scope; [discriminate|].
  destruct segment as [actual| | ]; try discriminate.
  destruct tail; [|discriminate].
  destruct (Scoped.env (comp Sigma f)) as [|entry env] eqn:Env; [|discriminate].
  destruct (Scoped.tick (comp Sigma f)) as [|tick] eqn:Tick; [|discriminate].
  destruct (Nat.eqb expected actual) eqn:Slot; [|discriminate].
  apply Nat.eqb_eq in Slot. intros Equal; inversion Equal; subst. auto.
Qed.

Fixpoint scan_roots (k : Shadow) ids : option (list (nat * nat)) :=
  match ids with
  | [] => Some []
  | id :: rest =>
      match scan_roots k rest with
      | None => None
      | Some tail =>
          match fibers Sigma k id with
          | Some f =>
              match parent Sigma f with
              | Some _ => Some tail
              | None => option_map (fun row => row :: tail) (root_row f)
              end
          | None => Some tail
          end
      end
  end.

Definition root_signature k := scan_roots k (names Sigma k).

Definition endpoint_roots (s : B.State) :=
  root_signature (ScopedSpawn.norm Nat.eq_dec Sigma (B.table (B.manifest s)) (B.shadow s)).

Definition root_slot_label (k : Shadow) id :=
  match fibers Sigma k id with
  | Some f => match root_row f with Some (slot, _) => slot | None => 0 end
  | None => 0
  end.

Lemma root_scan_exact k ids rows :
  scan_roots k ids = Some rows ->
  (forall id f, In id ids -> fibers Sigma k id = Some f -> parent Sigma f = None ->
      exists row, root_row f = Some row /\ In row rows) /\
  (forall row, In row rows ->
      exists id f, In id ids /\ fibers Sigma k id = Some f /\ parent Sigma f = None /\
        root_row f = Some row).
Proof.
  revert rows. induction ids as [|id ids IH]; intros rows; cbn [scan_roots].
  - intros Equal; inversion Equal; subst. split; intros; contradiction.
  - destruct (scan_roots k ids) as [tail|] eqn:Scanned; [|discriminate].
    destruct (IH _ eq_refl) as [Complete Sound].
    destruct (fibers Sigma k id) as [actor|] eqn:Actor.
    + destruct (parent Sigma actor) as [ancestor|] eqn:Parent.
      * intros Equal; inversion Equal; subst. split.
        -- intros m f [<-|Present] At Root.
           ++ rewrite Actor in At. injection At as <-. congruence.
           ++ now apply (Complete m f Present At Root).
        -- intros row InTail. destruct (Sound row InTail) as (n & f & Hin & Hf & Hp & Hr).
           exists n, f. repeat split; try assumption. now right.
      * destruct (root_row actor) as [entry|] eqn:Entry; [|discriminate].
        intros Equal; inversion Equal; subst. split.
        -- intros m f [<-|Present] At Root.
           ++ rewrite Actor in At. injection At as <-. exists entry. split; [exact Entry|now left].
           ++ destruct (Complete m f Present At Root) as [row [Hr InTail]]. exists row. split; [exact Hr|now right].
        -- intros row [<-|InTail].
           ++ exists id, actor. repeat split; try assumption. now left.
           ++ destruct (Sound row InTail) as (n & f & Hin & Hf & Hp & Hr). exists n, f. repeat split; try assumption. now right.
    + intros Equal; inversion Equal; subst. split.
      * intros m f [<-|Present] At Root; [congruence|now apply (Complete m f Present At Root)].
      * intros row InTail. destruct (Sound row InTail) as (n & f & Hin & Hf & Hp & Hr).
        exists n, f. repeat split; try assumption. now right.
Qed.

Definition root_present (entry : nat * nat) (rows : list (nat * nat)) :=
  existsb (fun other => if D.view_pair_eq entry other then true else false) rows.

Lemma root_present_exact entry rows : root_present entry rows = true <-> In entry rows.
Proof.
  unfold root_present. rewrite existsb_exists. split.
  - intros (other & At & Equal). destruct (D.view_pair_eq entry other); congruence.
  - intros At. exists entry; split; [exact At|].
    now destruct (D.view_pair_eq entry entry).
Qed.

Definition matching_root_signatures left right :=
  match root_signature left, root_signature right with
  | Some xs, Some ys => forallb (fun x => root_present x ys) xs &&
      forallb (fun y => root_present y xs) ys
  | _, _ => false
  end.

Local Notation WF rows :=
  (Preservation.WF (Scoped.key_eq_dec Nat.eq_dec) Sigma (Scoped.prog' Nat.eq_dec Sigma (B.table rows))).
Local Notation SI rows := (ScopedSafety.SI Nat.eq_dec Sigma (B.table rows)).

Lemma root_signature_exact rows k entries :
  WF rows k -> root_signature k = Some entries ->
  (forall id f, fibers Sigma k id = Some f -> parent Sigma f = None ->
     exists entry, root_row f = Some entry /\ In entry entries) /\
  (forall entry, In entry entries ->
     exists id f, fibers Sigma k id = Some f /\ parent Sigma f = None /\ root_row f = Some entry).
Proof.
  intros WellFormed Signature.
  apply root_scan_exact in Signature as [Complete Sound]. split.
  - intros id f At Root. eapply Complete; [|exact At|exact Root].
    eapply in_names; eassumption.
  - intros entry InSignature.
    destruct (Sound entry InSignature) as (id & f & _ & At & Root & Row).
    exists id, f. auto.
Qed.

Lemma certified_root_labels_injective rows k entries :
  WF rows k -> SI rows k -> root_signature k = Some entries -> RootInj Sigma (root_slot_label k) k.
Proof.
  intros WellFormed Hygienic Signature.
  pose proof (root_signature_exact _ _ _ WellFormed Signature) as [Complete _].
  intros n n' f f' At Root At' Root' Same.
  destruct (Complete n f At Root) as ([slot component] & Entry & _).
  destruct (Complete n' f' At' Root') as ([slot' component'] & Entry' & _).
  unfold root_slot_label in Same. rewrite At, At', Entry, Entry' in Same. subst slot'.
  apply root_row_shape in Entry as (_ & Scope & _).
  apply root_row_shape in Entry' as (_ & Scope' & _).
  eapply ScopedSafety.si_uniq; [exact Hygienic|exact At|exact At'|congruence].
Qed.

Lemma matching_root_rows_match rows left right xs ys :
  WF rows left -> WF rows right ->
  root_signature left = Some xs -> root_signature right = Some ys ->
  (forall row, In row xs -> In row ys) ->
  RootsMatchX Sigma (root_slot_label left) (root_slot_label right) left right.
Proof.
  intros Left Right LeftSig RightSig Subset n f At Root.
  pose proof (root_signature_exact _ _ _ Left LeftSig) as [Complete _].
  pose proof (root_signature_exact _ _ _ Right RightSig) as [_ Sound].
  destruct (Complete n f At Root) as ([slot component] & Row & Present).
  destruct (Sound _ (Subset _ Present)) as (n' & f' & At' & Root' & Row').
  exists n', f'. split; [exact At'|]. split; [exact Root'|]. split.
  - unfold root_slot_label. now rewrite At, At', Row, Row'.
  - apply root_row_shape in Row as (Alias & Scope & Env & Tick).
    apply root_row_shape in Row' as (Alias' & Scope' & Env' & Tick').
    repeat split; congruence.
Qed.

Theorem matching_root_signatures_imply_agreement_premises rows left right :
  WF rows left -> WF rows right -> SI rows left -> SI rows right ->
  matching_root_signatures left right = true ->
  RootInj Sigma (root_slot_label left) left /\ RootInj Sigma (root_slot_label right) right /\
  RootsMatchX Sigma (root_slot_label left) (root_slot_label right) left right /\
  RootsMatchX Sigma (root_slot_label right) (root_slot_label left) right left.
Proof.
  intros Left Right HygienicLeft HygienicRight.
  unfold matching_root_signatures.
  destruct (root_signature left) as [xs|] eqn:LeftSig; [|discriminate].
  destruct (root_signature right) as [ys|] eqn:RightSig; [|discriminate].
  rewrite andb_true_iff. intros [LR RL].
  rewrite forallb_forall in LR, RL. repeat split.
  - eapply certified_root_labels_injective; eassumption.
  - eapply certified_root_labels_injective; eassumption.
  - eapply matching_root_rows_match; try eassumption.
    intros row Present. apply root_present_exact.
    exact (LR row Present).
  - eapply matching_root_rows_match; try eassumption.
    intros row Present. apply root_present_exact.
    exact (RL row Present).
Qed.

End ScopedEndpoint.
