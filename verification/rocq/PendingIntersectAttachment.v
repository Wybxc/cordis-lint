(** Explicit endpoint holds for an Intersect reaction, from allocation until
    physical child removal. The ledger never substitutes another binding
    for the captured key or PID. Every accepted action projects to one
    actual upstream step. *)

From Stdlib Require Import List Bool PeanoNat.
From Cordis Require Import Service Calculus Preservation Ext.Intersect.
Import ListNotations.

Module PendingIntersect.
Section Replay.
  Context {K C E : Type} (key_eq : forall a b : K, {a = b} + {a <> b}).
  Context (sigma : Service) (table : C -> @IComponent K sigma C E).
  Local Abbreviation NativeState := (@Calculus.State K sigma C).
  Local Abbreviation IStep := (istep key_eq sigma table).

  Record Edge := edge {
    owner_fiber : nat;
    subject_key : K;
    subject_fiber : nat;
    subject_pid : nat;
    child_fiber : nat
  }.
  Record State := state {
    native : NativeState;
    edges : list Edge;
    begun : list nat
  }.
  Definition initial := state (@init K sigma C) [] [].

  Inductive Command :=
  | Native (label : @ILabel C E)
  | Attach (owner index : nat) (event : E) (key : K) (subject pid : nat)
  | Begin (child : nat)
  | Cancel (child : nat)
  | Remove (child : nat).

  Definition project command :=
    match command with
    | Native l => l
    | Attach owner index event _ _ _ => IReact owner index event
    | Begin child => ICore (LBegin child)
    | Cancel child => ICore (ODispose child)
    | Remove child => ICore (LRemove child)
    end.

  Definition edge_at s child :=
    find (fun row => Nat.eqb child (child_fiber row)) (edges s).

  Lemma found_edge s child row :
    edge_at s child = Some row -> In row (edges s) /\ child_fiber row = child.
  Proof.
    unfold edge_at. intro Found. apply find_some in Found as [Member Name].
    apply Nat.eqb_eq in Name. auto.
  Qed.

  Definition has_child_edge s child :=
    match edge_at s child with Some _ => true | None => false end.
  Definition protects s actor :=
    existsb (fun row => Nat.eqb actor (owner_fiber row) || Nat.eqb actor (subject_fiber row))
      (edges s).

  Definition installed_at (g : NativeState) actor :=
    match fibers sigma g actor with Some f => is_installed sigma (life sigma f) | None => false end.
  Definition accepting_at (g : NativeState) actor :=
    match fibers sigma g actor with
    | Some f => is_active sigma (life sigma f) && negb (disposed sigma f)
    | None => false
    end.
  Definition absent_at (g : NativeState) actor :=
    match fibers sigma g actor with Some _ => false | None => true end.

  Definition binding_at (g : NativeState) row :=
    match binds sigma g (subject_key row) with
    | Some b => Nat.eqb (owner sigma b) (subject_fiber row) && Nat.eqb (pid sigma b) (subject_pid row)
    | None => false
    end.
  Definition has_capture (g : NativeState) row :=
    match fibers sigma g (child_fiber row) with
    | Some child => existsb (fun kp =>
        (if key_eq (fst kp) (subject_key row) then true else false) &&
        Nat.eqb (snd kp) (subject_pid row)) (view_of sigma (life sigma child))
    | None => false
    end.
  Definition real_child (g : NativeState) row :=
    match fibers sigma g (child_fiber row) with
    | Some f => match parent sigma f with
      | Some owner => Nat.eqb owner (owner_fiber row)
      | None => false
      end
    | None => false
    end.
  Definition unbegun_child (g : NativeState) row :=
    match fibers sigma g (child_fiber row) with
    | Some f => match life sigma f with Inactive _ None => true | _ => false end
    | None => false
    end.

  Definition endpoints_accept (g : NativeState) row :=
    accepting_at g (owner_fiber row) && accepting_at g (subject_fiber row) && binding_at g row.
  Definition member child xs := existsb (Nat.eqb child) xs.

  Definition edge_valid s row :=
    let g := native s in
    installed_at g (owner_fiber row) && installed_at g (subject_fiber row) &&
    binding_at g row && real_child g row &&
    if member (child_fiber row) (begun s)
    then if installed_at g (child_fiber row) then has_capture g row else true
    else unbegun_child g row.
  Definition valid s := forallb (edge_valid s) (edges s).

  Definition with_ledger s continued := state continued (edges s) (begun s).
  Definition note_begin s continued child :=
    state continued (edges s) (if member child (begun s) then begun s else child :: begun s).
  Definition without_child s continued child :=
    state continued (filter (fun row => negb (Nat.eqb child (child_fiber row))) (edges s))
      (filter (fun n => negb (Nat.eqb child n)) (begun s)).

  Definition raw_allowed s (label : @ILabel C E) :=
    match label with
    | ICore (LBegin child) => negb (has_child_edge s child)
    | ICore (LRemove actor) => negb (has_child_edge s actor) && negb (protects s actor)
    | ICore (LUndo actor | LUnloaded actor) => negb (protects s actor)
    | _ => true
    end.

  Definition guard {A} (b : bool) (value : A) : option A := if b then Some value else None.
  Definition and_then {A B} (input : option A) (f : A -> option B) :=
    match input with Some value => f value | None => None end.

  Definition check_receipt s command continued :=
    match command with
    | Native label => guard (raw_allowed s label) (with_ledger s continued)
    | Attach owner index event key subject pid =>
        let child := Calculus.next sigma (native s) in
        let row := edge owner key subject pid child in
        and_then (fibers sigma continued child) (fun f =>
          guard (absent_at (native s) child && negb (has_child_edge s child) &&
            negb (member child (begun s)) &&
            endpoints_accept (native s) row &&
            (if in_dec key_eq key (ideps sigma (table (comp sigma f))) then true else false))
            (state continued (row :: edges s) (begun s)))
    | Begin child => and_then (edge_at s child) (fun row =>
        guard (endpoints_accept (native s) row && has_capture continued row)
          (note_begin s continued child))
    | Cancel child => guard (has_child_edge s child) (with_ledger s continued)
    | Remove child =>
        guard (has_child_edge s child && negb (protects s child) && absent_at continued child)
          (without_child s continued child)
    end.

  Definition step s command :=
    and_then (IStep (native s) (project command)) (fun continued =>
    and_then (check_receipt s command continued) (fun candidate =>
      guard (valid candidate) candidate)).

  Definition next := step.

  Fixpoint run s word :=
    match word with
    | [] => Some s
    | command :: rest => and_then (step s command) (fun middle => run middle rest)
    end.

  Lemma accepted_guard {A} check (value after : A) :
    guard check value = Some after -> check = true /\ after = value.
  Proof. destruct check; [intros [= <-]; auto|discriminate]. Qed.

  Lemma checked_receipt_native s command continued after :
    check_receipt s command continued = Some after -> native after = continued.
  Proof.
    destruct command; cbn [check_receipt].
    - intro Check. apply accepted_guard in Check as [_ ->]. reflexivity.
    - destruct (fibers sigma continued (Calculus.next sigma (native s)));
        cbn [and_then]; [|discriminate].
      intro Check. apply accepted_guard in Check as [_ ->]. reflexivity.
    - destruct (edge_at s child); cbn [and_then]; [|discriminate].
      intro Check. apply accepted_guard in Check as [_ ->]. reflexivity.
    - intro Check. apply accepted_guard in Check as [_ ->]. reflexivity.
    - intro Check. apply accepted_guard in Check as [_ ->]. reflexivity.
  Qed.

  Theorem step_projects_and_validates s command after :
    step s command = Some after ->
    IStep (native s) (project command) = Some (native after) /\ valid after = true.
  Proof.
    unfold step. destruct (IStep (native s) (project command)) as [continued|] eqn:Move;
      cbn [and_then]; [|discriminate].
    destruct (check_receipt s command continued) as [candidate|] eqn:Check;
      cbn [and_then]; [|discriminate].
    intro Accepted. apply accepted_guard in Accepted as [Valid ->]. split; [|exact Valid].
    now rewrite (checked_receipt_native _ _ _ _ Check).
  Qed.

  Theorem run_projects s word after :
    run s word = Some after ->
    irun key_eq sigma table (native s) (map project word) = Some (native after).
  Proof.
    revert s. induction word as [|command rest IH]; intros s Accepted; cbn [run] in Accepted.
    - now injection Accepted as <-.
    - destruct (step s command) as [middle|] eqn:Move; cbn [and_then] in Accepted; [|discriminate].
      pose proof (proj1 (step_projects_and_validates s command middle Move)) as NativeMove.
      cbn [map irun]. now rewrite NativeMove, (IH _ Accepted).
  Qed.

  Lemma step_checks_receipt s command after :
    step s command = Some after ->
    check_receipt s command (native after) = Some after.
  Proof.
    unfold step. destruct (IStep (native s) (project command)) as [continued|];
      cbn [and_then]; [|discriminate].
    destruct (check_receipt s command continued) as [candidate|] eqn:Check;
      cbn [and_then]; [|discriminate].
    intro Accepted. apply accepted_guard in Accepted as [_ ->].
    now rewrite (checked_receipt_native _ _ _ _ Check).
  Qed.

  Lemma valid_binding_exact s row :
    valid s = true -> In row (edges s) ->
    exists b, binds sigma (native s) (subject_key row) = Some b /\
      owner sigma b = subject_fiber row /\ pid sigma b = subject_pid row.
  Proof.
    unfold valid. intros Valid Member.
    apply forallb_forall with (x := row) in Valid; [|exact Member].
    unfold edge_valid in Valid. rewrite !andb_true_iff in Valid.
    destruct Valid as [[[[_ _] Binding] _] _].
    unfold binding_at in Binding.
    destruct (binds sigma (native s) (subject_key row)) as [b|]; [|discriminate].
    rewrite andb_true_iff, !Nat.eqb_eq in Binding. exists b. tauto.
  Qed.

  Lemma valid_child_has_owner s row :
    valid s = true -> In row (edges s) ->
    exists f, fibers sigma (native s) (child_fiber row) = Some f /\
      parent sigma f = Some (owner_fiber row).
  Proof.
    unfold valid. intros Valid Member.
    apply forallb_forall with (x := row) in Valid; [|exact Member].
    unfold edge_valid in Valid. rewrite !andb_true_iff in Valid.
    destruct Valid as [[[[_ _] _] Child] _].
    unfold real_child in Child.
    destruct (fibers sigma (native s) (child_fiber row)) as [f|]; [|discriminate].
    destruct (parent sigma f) as [actor|] eqn:Parent; [|discriminate].
    apply Nat.eqb_eq in Child as ->. now exists f.
  Qed.

  Lemma captured_binding_exact g row :
    has_capture g row = true ->
    exists child, fibers sigma g (child_fiber row) = Some child /\
      In (subject_key row, subject_pid row) (view_of sigma (life sigma child)).
  Proof.
    unfold has_capture. destruct (fibers sigma g (child_fiber row)) as [f|]; [|discriminate].
    intros Found. apply existsb_exists in Found as ([k p] & Here & Match).
    cbn [fst snd] in Match. apply andb_true_iff in Match as [Same PID].
    apply Nat.eqb_eq in PID as ->. destruct (key_eq k (subject_key row)) as [->|]; [|discriminate].
    now exists f.
  Qed.

  Theorem accepted_attach_records_exact_edge s owner index event key subject pid after :
    step s (Attach owner index event key subject pid) = Some after ->
    let row := edge owner key subject pid (Calculus.next sigma (native s)) in
    edges after = row :: edges s /\
    begun after = begun s /\
    member (child_fiber row) (begun after) = false /\
    absent_at (native s) (child_fiber row) = true /\
    endpoints_accept (native s) row = true /\
    unbegun_child (native after) row = true.
  Proof.
    intro Accepted. pose proof (step_checks_receipt _ _ _ Accepted) as Frame.
    pose proof (proj2 (step_projects_and_validates _ _ _ Accepted)) as Valid.
    cbn [check_receipt] in Frame.
    set (child := Calculus.next sigma (native s)) in *.
    set (row := edge owner key subject pid child) in *.
    destruct (fibers sigma (native after) child); cbn [and_then] in Frame; [|discriminate].
    apply accepted_guard in Frame as [Checked Form]. cbn [child_fiber].
    assert (Rows := f_equal edges Form). assert (Begun := f_equal begun Form).
    cbn [edges begun] in Rows, Begun.
    rewrite !andb_true_iff in Checked. destruct Checked as [[[[Absent _] NotStarted] Open] _].
    apply negb_true_iff in NotStarted. rewrite <- Begun in NotStarted.
    unfold valid in Valid. rewrite Rows in Valid.
    apply andb_true_iff in Valid as [First _].
    unfold edge_valid in First. fold row in First. cbn [child_fiber row] in First. rewrite NotStarted in First.
    rewrite !andb_true_iff in First.
    destruct First as [_ Fresh].
    repeat split; assumption.
  Qed.

  Theorem accepted_begin_captures_exact_pid s child after :
    step s (Begin child) = Some after ->
    exists row f,
      edge_at s child = Some row /\
      edges after = edges s /\
      member child (begun after) = true /\
      endpoints_accept (native s) row = true /\
      fibers sigma (native after) (child_fiber row) = Some f /\
      In (subject_key row, subject_pid row) (view_of sigma (life sigma f)).
  Proof.
    intro Accepted. pose proof (step_checks_receipt _ _ _ Accepted) as Frame.
    cbn [check_receipt] in Frame.
    destruct (edge_at s child) as [row|] eqn:Tracked; cbn [and_then] in Frame; [|discriminate].
    apply accepted_guard in Frame as [Checks Shape].
    apply andb_true_iff in Checks as [Open Capture].
    destruct (captured_binding_exact _ _ Capture) as (f & At & InView).
    exists row, f. repeat split; try assumption.
    - now rewrite Shape.
    - rewrite Shape. cbn [note_begin begun].
      destruct (member child (begun s)) eqn:Earlier; [exact Earlier|].
      unfold member. cbn [existsb]. now rewrite Nat.eqb_refl.
  Qed.

  Theorem accepted_begin_establishes_native_hold s child after :
    WF key_eq sigma (progE sigma table None) (native s) ->
    step s (Begin child) = Some after ->
    exists row subject,
      edge_at s child = Some row /\
      fibers sigma (native after) (subject_fiber row) = Some subject /\
      held sigma (native after) (subject_fiber row) (acc_of sigma (life sigma subject)) = true.
  Proof.
    intros WellFormed BeginStep.
    destruct (accepted_begin_captures_exact_pid _ _ _ BeginStep)
      as (row & f & Attached & Retained & _ & _ & Child & Captured).
    destruct (step_projects_and_validates _ _ _ BeginStep) as [Move Valid].
    pose proof (ipreservation key_eq sigma table _ _ _ WellFormed Move) as WF.
    assert (Row : In row (edges after)).
    { rewrite Retained. exact (proj1 (found_edge _ _ _ Attached)). }
    destruct (valid_binding_exact _ _ Valid Row) as (b & Binding & Owner & PID).
    destruct (wf_view key_eq sigma (progE sigma table None) (native after) WF _ _ _ _ Child Captured)
      as (b' & SameBinding & _ & Different).
    rewrite Binding in SameBinding. injection SameBinding as <-.
    destruct (wf_bind key_eq sigma (progE sigma table None) (native after) WF _ _ Binding)
      as (sf & Subject & _ & _ & Undo).
    rewrite Owner in Subject.
    exists row, sf. split; [exact Attached|]. split; [exact Subject|].
    unfold held. apply existsb_exists. exists (UProv sigma (subject_key row) (pid sigma b)).
    split; [exact Undo|]. cbn.
    unfold relied. apply existsb_exists. exists (child_fiber row).
    split; [exact (in_names key_eq sigma (progE sigma table None) (native after) _ _ WF Child)|].
    apply andb_true_iff. split.
    - apply negb_true_iff, Nat.eqb_neq. now rewrite <- Owner.
    - unfold resolves. rewrite Child. apply andb_true_iff. split.
      + exact (view_installed sigma (life sigma f) _ _ Captured).
      + apply existsb_exists. exists (subject_key row, subject_pid row).
        split; [exact Captured|]. cbn [snd]. now rewrite PID, Nat.eqb_refl.
  Qed.

  Theorem accepted_remove_releases_only_physically_removed_child s child after :
    step s (Remove child) = Some after ->
    fibers sigma (native after) child = None /\
    edges after = filter (fun row => negb (Nat.eqb child (child_fiber row))) (edges s).
  Proof.
    intro Accepted. pose proof (step_checks_receipt _ _ _ Accepted) as Frame.
    cbn [check_receipt] in Frame.
    apply accepted_guard in Frame as [Checks Shape].
    apply andb_true_iff in Checks as [_ Absent].
    split; [|now rewrite Shape]. unfold absent_at in Absent.
    now destruct (fibers sigma (native after) child).
  Qed.

  Theorem accepted_step_preserves_immutable_edge s command after row :
    In row (edges s) -> command <> Remove (child_fiber row) ->
    step s command = Some after -> In row (edges after).
  Proof.
    intros Present NotRemoved Accepted.
    pose proof (step_checks_receipt _ _ _ Accepted) as Frame.
    destruct command; cbn [check_receipt] in Frame.
    - apply accepted_guard in Frame as [_ ->]. exact Present.
    - destruct (fibers sigma (native after) (Calculus.next sigma (native s))); cbn [and_then] in Frame;
        [|discriminate].
      apply accepted_guard in Frame as [_ ->]. now right.
    - destruct (edge_at s child); cbn [and_then] in Frame; [|discriminate].
      apply accepted_guard in Frame as [_ ->]. exact Present.
    - apply accepted_guard in Frame as [_ ->]. exact Present.
    - rewrite (proj2 (accepted_remove_releases_only_physically_removed_child _ _ _ Accepted)).
      apply filter_In. split; [exact Present|]. apply negb_true_iff, Nat.eqb_neq. congruence.
  Qed.

  Lemma recorded_edge_protects_endpoints s row :
    In row (edges s) ->
    protects s (owner_fiber row) = true /\ protects s (subject_fiber row) = true.
  Proof.
    intro Present. unfold protects. split; apply existsb_exists; exists row; split; [exact Present| |exact Present|].
    - now rewrite Nat.eqb_refl.
    - now rewrite Nat.eqb_refl, orb_true_r.
  Qed.

  Definition tears_down actor command :=
    match project command with
    | ICore (LUndo target | LUnloaded target | LRemove target) => target = actor
    | _ => False
    end.

  Theorem protected_endpoint_refuses_teardown s actor command :
    protects s actor = true -> tears_down actor command -> step s command = None.
  Proof.
    intros Protected Teardown.
    unfold step. destruct (IStep (native s) (project command)) as [continued|];
      cbn [and_then]; [|reflexivity].
    destruct command as [label| | | |child]; cbn [tears_down project] in Teardown;
      try contradiction; cbn [check_receipt].
    - destruct label as [label|]; [|contradiction].
      destruct label; cbn in Teardown; try contradiction; subst actor; cbn [raw_allowed]; rewrite Protected;
        now try rewrite andb_false_r.
    - subst actor. now rewrite Protected, andb_false_r.
  Qed.

  Lemma accepted_run_valid s word after :
    valid s = true -> run s word = Some after -> valid after = true.
  Proof.
    revert s. induction word as [|command rest IH]; intros s Valid Accepted; cbn [run] in Accepted.
    - now injection Accepted as <-.
    - destruct (step s command) as [middle|] eqn:Move; cbn [and_then] in Accepted; [|discriminate].
      eapply IH; [exact (proj2 (step_projects_and_validates _ _ _ Move))|exact Accepted].
  Qed.

  Theorem accepted_prefix_keeps_exact_hold s word after row :
    valid s = true -> In row (edges s) ->
    run s word = Some after ->
    ~ In (Remove (child_fiber row)) word ->
    In row (edges after) /\
    (exists b, binds sigma (native after) (subject_key row) = Some b /\
      owner sigma b = subject_fiber row /\ pid sigma b = subject_pid row) /\
    Forall (fun command => ~ tears_down (owner_fiber row) command /\
      ~ tears_down (subject_fiber row) command) word.
  Proof.
    revert s. induction word as [|command rest IH]; intros s Valid Present Accepted NoRemove;
      cbn [run] in Accepted.
    - injection Accepted as <-. split; [exact Present|]. split; [now apply valid_binding_exact|constructor].
    - destruct (step s command) as [middle|] eqn:Move; cbn [and_then] in Accepted; [|discriminate].
      assert (Still : In row (edges middle)).
      { eapply accepted_step_preserves_immutable_edge; [exact Present| |exact Move].
        intro Same. apply NoRemove. left. now symmetry. }
      destruct (IH middle (proj2 (step_projects_and_validates _ _ _ Move)) Still Accepted
        ltac:(intro Removed; apply NoRemove; now right)) as (Last & Binding & Safe).
      split; [exact Last|]. split; [exact Binding|]. constructor; [|exact Safe].
      destruct (recorded_edge_protects_endpoints _ _ Present) as [Owner Subject].
      split; intro Teardown.
      + rewrite (protected_endpoint_refuses_teardown _ _ _ Owner Teardown) in Move. discriminate.
      + rewrite (protected_endpoint_refuses_teardown _ _ _ Subject Teardown) in Move. discriminate.
  Qed.

  Corollary endpoint_teardown_requires_prior_physical_removal s prefix ready command after row :
    valid s = true -> In row (edges s) -> run s prefix = Some ready ->
    (tears_down (owner_fiber row) command \/ tears_down (subject_fiber row) command) ->
    step ready command = Some after ->
    In (Remove (child_fiber row)) prefix.
  Proof.
    intros Valid Attached Run Teardown Accepted.
    assert (Dec : forall command, {command = Remove (child_fiber row)} +
        {command <> Remove (child_fiber row)}).
    { intros query. destruct query as [label|owner index event key subject pid|child|child|child]; try (right; discriminate).
      destruct (Nat.eq_dec child (child_fiber row)) as [->|]; [now left|right; congruence]. }
    assert (RemovalDec : {In (Remove (child_fiber row)) prefix} +
        {~ In (Remove (child_fiber row)) prefix}).
    { clear -Dec. induction prefix as [|first rest IH]; [right; intros []|].
      destruct (Dec first) as [->|Different]; [left; now left|].
      destruct IH as [Member|Missing]; [left; now right|right].
      intros [Same|Later]; [congruence|contradiction]. }
    destruct RemovalDec as [Already|NoRemove]; [exact Already|exfalso].
    destruct (accepted_prefix_keeps_exact_hold _ _ _ _ Valid Attached Run NoRemove) as [Present _].
    destruct (recorded_edge_protects_endpoints _ _ Present) as [Owner Subject].
    destruct Teardown as [Teardown|Teardown].
    - rewrite (protected_endpoint_refuses_teardown _ _ _ Owner Teardown) in Accepted. discriminate.
    - rewrite (protected_endpoint_refuses_teardown _ _ _ Subject Teardown) in Accepted. discriminate.
  Qed.
End Replay.
End PendingIntersect.

Print Assumptions PendingIntersect.run_projects.
Print Assumptions PendingIntersect.accepted_attach_records_exact_edge.
Print Assumptions PendingIntersect.accepted_begin_captures_exact_pid.
Print Assumptions PendingIntersect.accepted_begin_establishes_native_hold.
Print Assumptions PendingIntersect.accepted_remove_releases_only_physically_removed_child.
Print Assumptions PendingIntersect.accepted_prefix_keeps_exact_hold.
Print Assumptions PendingIntersect.endpoint_teardown_requires_prior_physical_removal.
