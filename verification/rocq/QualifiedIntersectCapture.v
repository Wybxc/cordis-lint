(** Physical keys for explicitly selected reaction subjects.

    A direct service lane can have more than one published provider. Native
    Intersect uses a single binding per key. Use the pair of lane and direct
    provider generation as that key, and keep its native provision ID distinct
    from both coordinates. This is a frozen capture bridge for one reaction
    allocation and begin. Other direct lifecycle transitions and arbitrary
    component bodies are outside this correspondence. *)

From Stdlib Require Import List Bool PeanoNat Lia.
From Cordis Require Import Service Calculus Preservation Recovery Runtime Ext.Intersect.
Require DirectLifecycle JointLifecycle IntersectSubjectCapture ReactionReplay.
Import ListNotations.

Module QualifiedIntersect.
Module RC := ReactionReplay.ReactionCheck.
Module J := JointLifecycle.JointReplay.
Module D := DirectLifecycle.DirectReplay.

Definition Key := (nat * nat)%type.

Definition key_eq (a b : Key) : {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Record Provision := provision {
  physical_key : Key;
  native_owner : nat;
  native_pid : nat
}.

Definition unique_provisions (ledger : list Provision) : Prop :=
  NoDup (map physical_key ledger) /\ NoDup (map native_pid ledger).

Definition lookup (ledger : list Provision) (key : Key) : option Provision :=
  find (fun row => if key_eq key (physical_key row) then true else false) ledger.

Lemma lookup_provision ledger key row :
  lookup ledger key = Some row -> In row ledger /\ physical_key row = key.
Proof.
  unfold lookup. intro Found. apply find_some in Found as [Member KeyMatch].
  destruct (key_eq key (physical_key row)); [auto|discriminate].
Qed.

Lemma distinct_keys_have_distinct_native_pids ledger key other a b :
  unique_provisions ledger ->
  lookup ledger key = Some a -> lookup ledger other = Some b ->
  key <> other -> native_pid a <> native_pid b.
Proof.
  intros [_ NoRepeating] First Second Different PID.
  apply lookup_provision in First as [InA KeyA].
  apply lookup_provision in Second as [InB KeyB].
  cut (a = b); [congruence|].
  revert NoRepeating InA InB. induction ledger as [|head tail IH]; cbn.
  - contradiction.
  - intros Ordered [<-|InA] [<-|InB]; inversion Ordered as [|? ? NotHere NoDupTail].
    + reflexivity.
    + exfalso. apply NotHere. rewrite PID. now apply in_map.
    + exfalso. apply NotHere. rewrite <- PID. now apply in_map.
    + now apply IH.
Qed.

Fixpoint encode_view (ledger : list Provision) (direct : D.View) : option (@View Key) :=
  match direct with
  | [] => Some []
  | key :: rest =>
      match lookup ledger key, encode_view ledger rest with
      | Some row, Some tail => Some ((key, native_pid row) :: tail)
      | _, _ => None
      end
  end.

Lemma encode_view_membership ledger direct native key pid :
  encode_view ledger direct = Some native ->
  (In (key, pid) native <-> exists row, In key direct /\ lookup ledger key = Some row /\ native_pid row = pid).
Proof.
  revert native. induction direct as [|first rest IH]; intros native Encoded; cbn [encode_view] in Encoded.
  - injection Encoded as <-. split; [contradiction|intros (? & [] & _)].
  - destruct (lookup ledger first) as [r|] eqn:Found; [|discriminate].
    destruct (encode_view ledger rest) as [tail|] eqn:Tail; [|discriminate].
    injection Encoded as <-. cbn. rewrite (IH tail eq_refl). split.
    + intros [Head | (row & Member & Entry & PID)].
      * inversion Head; subst first. exists r. auto.
      * exists row. auto.
    + intros (row & [<-|Member] & Entry & PID).
      * left. rewrite Found in Entry. injection Entry as <-. now rewrite PID.
      * right. exists row. auto.
Qed.

Fixpoint distinctb {A} (eq : forall a b : A, {a = b} + {a <> b}) (values : list A) : bool :=
  match values with
  | [] => true
  | x :: rest => if in_dec eq x rest then false else distinctb eq rest
  end.

Lemma distinctb_spec {A} eq (values : list A) :
  distinctb eq values = true <-> NoDup values.
Proof.
  induction values as [|x rest IH]; [cbn; split; constructor|].
  cbn [distinctb]. destruct (in_dec eq x rest) as [Repeats|Fresh].
  - split; [discriminate|intro All; inversion All; contradiction].
  - rewrite IH. split; [now constructor|intro All; now inversion All].
Qed.

Definition generation_owner_coherence (ledger : list Provision) :=
  forall a b, In a ledger -> In b ledger ->
    (snd (physical_key a) = snd (physical_key b) <-> native_owner a = native_owner b).

Definition generation_owners_match (ledger : list Provision) : bool :=
  forallb (fun a => forallb (fun b =>
    Bool.eqb (Nat.eqb (snd (physical_key a)) (snd (physical_key b)))
      (Nat.eqb (native_owner a) (native_owner b))) ledger) ledger.

Lemma generation_owners_match_spec ledger :
  generation_owners_match ledger = true <-> generation_owner_coherence ledger.
Proof.
  unfold generation_owners_match, generation_owner_coherence.
  split.
  - intros Valid a b InA InB.
    rewrite forallb_forall in Valid. specialize (Valid a InA).
    rewrite forallb_forall in Valid. specialize (Valid b InB).
    apply (proj1 (Bool.eqb_true_iff _ _)) in Valid. now rewrite <- !Nat.eqb_eq, Valid.
  - intros Coherence. apply forallb_forall. intros a InA.
    apply forallb_forall. intros b InB. specialize (Coherence a b InA InB).
    apply Bool.eqb_true_iff. destruct (Nat.eqb_spec (snd (physical_key a)) (snd (physical_key b)));
      destruct (Nat.eqb_spec (native_owner a) (native_owner b)); intuition congruence.
Qed.

Section Native.
  Context (sigma : Service) {C E : Type} (table : C -> @IComponent Key sigma C E).
  Local Abbreviation St := (@Calculus.State Key sigma C).
  Local Abbreviation Table := (progE sigma table None).

  (** The anchor uses actual physical bindings and active providers. It
      neither supplies the result of native resolve nor the begun child. *)
  Definition provision_at (before : St) (row : Provision) :=
    exists b f, binds sigma before (physical_key row) = Some b /\
      owner sigma b = native_owner row /\ pid sigma b = native_pid row /\
      fibers sigma before (native_owner row) = Some f /\
      is_active sigma (life sigma f) = true.

  Definition ledger_at (before : St) (ledger : list Provision) :=
    unique_provisions ledger /\ Forall (provision_at before) ledger /\ generation_owner_coherence ledger.

  Definition provision_atb (before : St) (row : Provision) :=
    match binds sigma before (physical_key row) with
    | Some b => Nat.eqb (owner sigma b) (native_owner row) &&
        Nat.eqb (pid sigma b) (native_pid row) &&
        match fibers sigma before (native_owner row) with
        | Some f => is_active sigma (life sigma f)
        | None => false
        end
    | None => false
    end.

  Lemma provision_atb_spec before row :
    provision_atb before row = true <-> provision_at before row.
  Proof.
    unfold provision_atb, provision_at.
    destruct (binds sigma before (physical_key row)) as [b|] eqn:Binding;
      [|split; [discriminate|intros (? & ? & Impossible & _); discriminate]].
    destruct (fibers sigma before (native_owner row)) as [f|] eqn:At.
    - rewrite !andb_true_iff, !Nat.eqb_eq. split.
      + intros [[Owner PID] Active]. now exists b, f.
      + intros (b' & f' & Owner & PID & Tags & At' & Active).
        injection Owner as <-. injection At' as <-. auto.
    - split.
      + intros Check. rewrite andb_false_r in Check. discriminate.
      + intros (? & ? & _ & _ & _ & Impossible & _). discriminate.
  Qed.

  Definition ledger_atb before ledger :=
    distinctb key_eq (map physical_key ledger) &&
    distinctb Nat.eq_dec (map native_pid ledger) &&
    forallb (provision_atb before) ledger && generation_owners_match ledger.

  Lemma ledger_atb_spec before ledger :
    ledger_atb before ledger = true <-> ledger_at before ledger.
  Proof.
    unfold ledger_atb, ledger_at, unique_provisions.
    rewrite !andb_true_iff, !distinctb_spec, generation_owners_match_spec, forallb_forall, Forall_forall.
    setoid_rewrite provision_atb_spec. tauto.
  Qed.

  (** The verifier runs actual upstream labels and checks the physical capture
      against the finite qualified ledger. Its result can be extracted. *)
  Definition check_frozen_reaction (before : St) ledger parent index event direct selected
      : option (St * @View Key) :=
    if ledger_atb before ledger && (if in_dec key_eq selected direct then true else false)
    then
      D.then_check (fibers sigma before parent) (fun f =>
      D.then_check (nth_error (ireacts sigma (table (Calculus.comp sigma f))) index) (fun h =>
      if list_eq_dec key_eq (ideps sigma (table (h event))) direct then
        D.then_check (encode_view ledger direct) (fun encoded =>
        D.then_check (istep key_eq sigma table before (IReact parent index event)) (fun staged =>
        D.then_check (istep key_eq sigma table staged (ICore (LBegin (next sigma before)))) (fun begun =>
        D.then_check (fibers sigma begun (next sigma before)) (fun child =>
          if view_eq_dec key_eq (view_of sigma (life sigma child)) encoded
          then Some (begun, encoded) else None))))
      else None))
    else None.

  Theorem checked_frozen_reaction_sound before ledger parent index event direct selected begun encoded :
    check_frozen_reaction before ledger parent index event direct selected = Some (begun, encoded) ->
    ledger_at before ledger /\
    irun key_eq sigma table before [IReact parent index event; ICore (LBegin (next sigma before))] = Some begun /\
    exists row child,
      lookup ledger selected = Some row /\
      fibers sigma begun (next sigma before) = Some child /\
      view_of sigma (life sigma child) = encoded /\
      In (selected, native_pid row) encoded.
  Proof.
    unfold check_frozen_reaction.
    destruct (ledger_atb before ledger) eqn:Ledger;
      destruct (in_dec key_eq selected direct) as [Here|]; try discriminate.
    cbn [andb].
    destruct (fibers sigma before parent) as [f|]; cbn [D.then_check]; [|discriminate].
    destruct (nth_error (ireacts sigma (table (Calculus.comp sigma f))) index) as [h|];
      cbn [D.then_check]; [|discriminate].
    destruct (list_eq_dec key_eq (ideps sigma (table (h event))) direct);
      [|discriminate].
    destruct (encode_view ledger direct) as [v|] eqn:Encode; cbn [D.then_check]; [|discriminate].
    destruct (istep key_eq sigma table before (IReact parent index event)) as [staged|] eqn:React;
      cbn [D.then_check]; [|discriminate].
    destruct (istep key_eq sigma table staged (ICore (LBegin (next sigma before)))) as [b|] eqn:Begin;
      cbn [D.then_check]; [|discriminate].
    destruct (fibers sigma b (next sigma before)) as [child|] eqn:Child;
      cbn [D.then_check]; [|discriminate].
    destruct (view_eq_dec key_eq (view_of sigma (life sigma child)) v) as [Same|];
      [|discriminate].
    intros [= <- <-]. apply ledger_atb_spec in Ledger. split; [exact Ledger|].
    split; [cbn [irun]; now rewrite React, Begin|].
    assert (Keys : map fst v = direct).
    { clear -Encode. revert v Encode. induction direct as [|k tail IH]; intros w Encode; cbn [encode_view] in Encode.
      - now injection Encode as <-.
      - destruct (lookup ledger k); [|discriminate].
        destruct (encode_view ledger tail) as [rest|]; [|discriminate].
        injection Encode as <-. cbn. now rewrite (IH _ eq_refl). }
    rewrite <- Keys in Here. apply in_map_iff in Here as ([k p] & <- & InView).
    pose proof (proj1 (encode_view_membership _ _ _ _ _ Encode) InView) as (row & _ & Row & PID).
    exists row, child. repeat split; try assumption.
    now rewrite PID.
  Qed.

  Lemma ledger_visibility before ledger key row :
    ledger_at before ledger -> lookup ledger key = Some row ->
    visible sigma before key = Some (native_pid row).
  Proof.
    intros [_ [Anchor _]] Found. apply lookup_provision in Found as [Member KeyMatch].
    apply Forall_forall with (x := row) in Anchor; [|exact Member].
    destruct Anchor as (b & f & Bound & Owner & PID & At & Active).
    unfold visible. now rewrite <- KeyMatch, Bound, Owner, At, Active, PID.
  Qed.

  Lemma encoded_view_is_the_native_resolve before ledger direct native :
    ledger_at before ledger -> encode_view ledger direct = Some native ->
    resolve sigma before direct = Some native.
  Proof.
    intros Ledger. revert native. induction direct as [|key rest IH]; intros native Encoded;
      cbn [encode_view] in Encoded; [exact Encoded|].
    destruct (lookup ledger key) as [r|] eqn:Found; [|discriminate].
    destruct (encode_view ledger rest) as [tail|] eqn:Tail; [|discriminate].
    injection Encoded as <-. cbn [resolve].
    now rewrite (ledger_visibility before ledger key r Ledger Found), (IH tail eq_refl).
  Qed.

  (** The handler choice freezes the qualified dependency list at allocation.
      Its component body and legal native provide set are table inputs. *)
  Theorem native_frozen_reaction_begin before ledger parent index event chosen f acc capture native :
    WF key_eq sigma Table before ->
    ledger_at before ledger ->
    fibers sigma before parent = Some f ->
    life sigma f = Active sigma acc capture ->
    disposed sigma f = false ->
    nth_error (ireacts sigma (table (Calculus.comp sigma f))) index = Some chosen ->
    conflict key_eq sigma (progE sigma table (Some event)) before (chosen event) = false ->
    encode_view ledger (ideps sigma (table (chosen event))) = Some native ->
    exists staged after,
      istep key_eq sigma table before (IReact parent index event) = Some staged /\
      istep key_eq sigma table staged (ICore (LBegin (next sigma before))) = Some after /\
      fibers sigma after (next sigma before) =
        Some (mkFiber sigma (chosen event) (Some parent) false
          (Loading sigma (ibody sigma (table (chosen event))) [] native)).
  Proof.
    intros WF Ledger Parent Life NotDisposed Handler Conflict Encoded.
    set (child := next sigma before).
    set (initial_child := @mkFiber Key sigma C (chosen event) (Some parent) false (Inactive sigma None)).
    set (staged :=
      set_life sigma
        (bump sigma (with_fibers sigma before
          (fupd sigma (fibers sigma before) child (Some initial_child))))
        parent f (Active sigma (USpawn sigma child :: acc) capture)).
    assert (React : istep key_eq sigma table before (IReact parent index event) = Some staged).
    { cbn [istep Calculus.step]. rewrite Parent, Life.
      replace (reacts sigma (progE sigma table (Some event) (Calculus.comp sigma f)))
        with (map (fun h => h event) (ireacts sigma (table (Calculus.comp sigma f)))) by reflexivity.
      rewrite nth_error_map, Handler, NotDisposed. cbn [option_map orb]. now rewrite Conflict. }
    pose proof (IntersectSubjectCapture.accepted_react_freshens_child_without_changing_visibility key_eq sigma table
      _ _ _ _ _ WF React) as (_ & Visibility).
    assert (Fresh : fibers sigma staged child = Some initial_child).
    { assert (Separate : Nat.eqb child parent = false).
      { apply Nat.eqb_neq. unfold child.
        pose proof (wf_names key_eq sigma Table before WF _ _ Parent). lia. }
      unfold staged. rewrite fibers_set_life, Separate.
      cbn [fibers bump with_fibers]. unfold fupd. now rewrite Nat.eqb_refl. }
    assert (Stable : forall ks, resolve sigma staged ks = resolve sigma before ks).
    { induction ks as [|k rest IH]; [reflexivity|].
      cbn [resolve]. now rewrite IH, Visibility. }
    pose proof (encoded_view_is_the_native_resolve before ledger _ _ Ledger Encoded) as Resolved.
    exists staged, (set_life sigma staged child initial_child
      (Loading sigma (ibody sigma (table (chosen event))) [] native)).
    split; [exact React|]. split.
    - fold child.
      cbn [istep Calculus.step]. rewrite Fresh. unfold target. rewrite Fresh.
      cbn [life disposed comp progE deps body initial_child]. now rewrite Stable, Resolved.
    - rewrite fibers_set_life, Nat.eqb_refl. reflexivity.
  Qed.
End Native.

Lemma resolve_requires_subject d parent lane subject dependencies report dep :
  In dep dependencies -> D.service dep = lane -> D.optional dep = false ->
  RC.resolve_view d parent (Some (lane, subject)) dependencies = Some report ->
  In (lane, subject) report.
Proof.
  revert report. induction dependencies as [|head rest IH]; intros report Member Service Required Resolved;
    [contradiction|].
  cbn [RC.resolve_view] in Resolved.
  destruct Member as [<-|Later].
  - unfold RC.resolve_one in Resolved. rewrite Service, Nat.eqb_refl in Resolved.
    destruct (RC.exported_binding d subject lane); [|rewrite Required in Resolved; discriminate].
    destruct (RC.resolve_view d parent (Some (lane, subject)) rest); [|discriminate].
    injection Resolved as <-. now left.
  - destruct (RC.resolve_one d parent (Some (lane, subject)) head).
    + destruct (RC.resolve_view d parent (Some (lane, subject)) rest) as [tail|] eqn:Tail;
        [|discriminate].
      injection Resolved as <-. right. eapply IH; try eassumption; reflexivity.
    + destruct (D.optional head); [eapply IH; eassumption|discriminate].
Qed.

Lemma exact_required_subject_dep row lane :
  RC.exact_required_subject row lane = true ->
  exists dep, In dep (D.requirements row) /\ D.service dep = lane /\ D.optional dep = false.
Proof.
  unfold RC.exact_required_subject. intro Required.
  apply existsb_exists in Required as (dep & Member & Has).
  apply andb_true_iff in Has as [Lane NotOptional].
  apply andb_true_iff in Lane as [Lane _].
  apply Nat.eqb_eq in Lane. apply negb_true_iff in NotOptional.
  now exists dep.
Qed.

Lemma edge_requires_subject s parent child lane index edge :
  RC.exact_edge s parent child lane index = Some edge ->
  exists row, D.get (D.declarations (RC.direct s)) child = Some row /\
    RC.exact_required_subject row lane = true.
Proof.
  unfold RC.exact_edge.
  destruct (D.instance_of (RC.direct s) parent) as [owner|]; cbn [D.then_check]; [|discriminate].
  destruct (D.get (RC.reaction_edges s) (D.component owner)) as [edges|]; cbn [D.then_check]; [|discriminate].
  destruct (nth_error edges index) as [selected|]; cbn [D.then_check]; [|discriminate].
  destruct (D.get (D.declarations (RC.direct s)) child) as [row|] eqn:Found; cbn [D.then_check];
    [|discriminate].
  intro Accepted. apply D.guarded_accept in Accepted as [Check _].
  rewrite !andb_true_iff in Check. exists row. split; [reflexivity|tauto].
Qed.

Lemma attach_preserves_declarations s owner subject lane index child instance after :
  RC.next s (RC.AttachReaction owner subject lane index child instance) = Some after ->
  D.declarations (RC.direct after) = D.declarations (RC.direct s).
Proof.
  cbn [RC.next]. unfold RC.admit_attachment.
  destruct (J.outside_admission_batch (RC.joined s)); cbn [D.then_check]; [|discriminate].
  destruct (D.episode_at (RC.direct s) owner) as [p|]; cbn [D.then_check]; [|discriminate].
  destruct (D.episode_at (RC.direct s) subject); cbn [D.then_check]; [|discriminate].
  destruct (RC.exact_edge s p child lane index); cbn [D.then_check]; [|discriminate].
  destruct (RC.compute_view (RC.direct s) (D.new_instance child (D.AtSpawn owner instance)) (Some (lane, subject)));
    cbn [D.then_check]; [|discriminate].
  intro Accepted. apply D.guarded_accept in Accepted as [_ ->]. reflexivity.
Qed.

Theorem checked_begin_captures_required_subject s instance generation reported after a x row :
  RC.attached_instance s instance = Some a ->
  D.get (D.instances (RC.direct s)) instance = Some x ->
  D.definition_of (RC.direct s) x = Some row ->
  RC.exact_required_subject row (RC.attached_service a) = true ->
  RC.next s (RC.Ordinary (J.Lifecycle (D.Begin instance generation reported))) = Some after ->
  In (RC.attached_service a, RC.subject_generation a) reported.
Proof.
  intros Attached Instance DefinitionAt Required Accepted.
  assert (Nonempty : D.nonempty (RC.attachments s) = true).
  { unfold RC.attached_instance in Attached. now destruct (RC.attachments s). }
  cbn [RC.next RC.ordinary] in Accepted. rewrite Nonempty in Accepted.
  apply RC.checked_custom_projects_direct in Accepted.
  unfold RC.begin_generation in Accepted. rewrite Instance in Accepted.
  cbn [D.then_check] in Accepted. rewrite DefinitionAt in Accepted.
  unfold RC.recorded_subject in Accepted. rewrite Attached in Accepted.
  cbn [D.then_check option_map] in Accepted.
  destruct (RC.compute_view (RC.direct s) x (Some (RC.attached_service a, RC.subject_generation a)))
    as [capture|] eqn:Computed; cbn [D.then_check] in Accepted; [|discriminate].
  apply D.guarded_accept in Accepted as [Check _].
  rewrite !andb_true_iff in Check. destruct Check as [[[[_ _] Same] _] _].
  apply D.eq_view_spec in Same as ->.
  unfold RC.compute_view in Computed. rewrite DefinitionAt in Computed. cbn [D.then_check] in Computed.
  destruct (match D.parent_generation x with Some g => D.active_id (RC.direct s) g | None => true end);
    [|discriminate].
  apply exact_required_subject_dep in Required as (dep & Member & Lane & NotOptional).
  eapply resolve_requires_subject; eassumption.
Qed.

Theorem checked_attachment_then_begin_contains_subject s owner subject lane index child instance
    attached generation reported after :
  RC.next s (RC.AttachReaction owner subject lane index child instance) = Some attached ->
  RC.next attached (RC.Ordinary (J.Lifecycle (D.Begin instance generation reported))) = Some after ->
  In (lane, subject) reported.
Proof.
  intros Attach Begin.
  destruct (RC.accepted_attachment_records_exact_subject_and_owner _ _ _ _ _ _ _ _ Attach)
    as (Ready & parent & target & edge & view & Recorded & Parent & Subject & Edge & _).
  destruct (edge_requires_subject _ _ _ _ _ _ Edge) as (row & DefinitionAt & Requires).
  assert (StableRow : D.definition_of (RC.direct attached) (D.new_instance child (D.AtSpawn owner instance)) =
      Some row).
  { unfold D.definition_of. cbn [D.new_instance D.component].
    now rewrite (attach_preserves_declarations _ _ _ _ _ _ _ _ Attach). }
  exact (checked_begin_captures_required_subject _ _ _ _ _ _ _ _ Recorded Ready StableRow Requires Begin).
Qed.

Section Capture.
  Context (sigma : Service) {C E : Type} (table : C -> @IComponent Key sigma C E).

  (** A consecutive accepted direct attachment and Begin supplies the required
      subject. The native side independently runs the checked handler and
      captures every qualified binding listed in the frozen specialization.
      [ledger_at] is a snapshot relation, not a claim that all direct effects
      produce related native states. *)
  Theorem checked_direct_attachment_has_native_subject_capture s owner subject lane index child instance
      attached generation reported after native_before ledger native_parent parent_f parent_acc parent_view
      event chosen encoded row :
    RC.next s (RC.AttachReaction owner subject lane index child instance) = Some attached ->
    RC.next attached (RC.Ordinary (J.Lifecycle (D.Begin instance generation reported))) = Some after ->
    WF key_eq sigma (progE sigma table None) native_before ->
    ledger_at sigma native_before ledger ->
    fibers sigma native_before native_parent = Some parent_f ->
    life sigma parent_f = Active sigma parent_acc parent_view ->
    disposed sigma parent_f = false ->
    nth_error (ireacts sigma (table (Calculus.comp sigma parent_f))) index = Some chosen ->
    conflict key_eq sigma (progE sigma table (Some event)) native_before (chosen event) = false ->
    ideps sigma (table (chosen event)) = reported ->
    encode_view ledger reported = Some encoded ->
    lookup ledger (lane, subject) = Some row ->
    exists staged begun,
      istep key_eq sigma table native_before (IReact native_parent index event) = Some staged /\
      istep key_eq sigma table staged (ICore (LBegin (next sigma native_before))) = Some begun /\
      fibers sigma begun (next sigma native_before) =
        Some (mkFiber sigma (chosen event) (Some native_parent) false
          (Loading sigma (ibody sigma (table (chosen event))) [] encoded)) /\
      In ((lane, subject), native_pid row) encoded.
  Proof.
    intros Attach Begin WF Ledger Owner Life NotDisposed Handler Conflict Deps Encoded Subject.
    pose proof (checked_attachment_then_begin_contains_subject _ _ _ _ _ _ _ _ _ _ _ Attach Begin)
      as Required.
    assert (Found : In ((lane, subject), native_pid row) encoded).
    { apply (proj2 (encode_view_membership _ _ _ _ _ Encoded)).
      now exists row. }
    destruct (native_frozen_reaction_begin sigma table native_before ledger native_parent index event
      chosen parent_f parent_acc parent_view encoded WF Ledger Owner Life NotDisposed Handler Conflict
      ltac:(rewrite Deps; exact Encoded)) as (staged & begun & React & Begins & Physical).
    exists staged, begun. auto.
  Qed.
End Capture.
End QualifiedIntersect.

Print Assumptions QualifiedIntersect.distinct_keys_have_distinct_native_pids.
Print Assumptions QualifiedIntersect.native_frozen_reaction_begin.
Print Assumptions QualifiedIntersect.checked_attachment_then_begin_contains_subject.
Print Assumptions QualifiedIntersect.checked_direct_attachment_has_native_subject_capture.
Print Assumptions QualifiedIntersect.checked_frozen_reaction_sound.
