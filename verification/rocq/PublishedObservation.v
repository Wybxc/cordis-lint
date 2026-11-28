(** Replay for immutable data sealed by a provider before publication. A
    startup read checks the exact captured generation and obtains the value
    from the seal; the read's reported UTF-16 word is only a comparison. *)
From Stdlib Require Import List Bool PeanoNat.
Require DirectLifecycle CapabilityProjection.
Import ListNotations.

Module SealedReads.
Module D := DirectLifecycle.DirectReplay.
Module A := CapabilityProjection.CapabilityProjection.

Local Notation "'let?' x ':=' value 'in' body" :=
  (D.then_check value (fun x => body))
  (at level 10, x name, value at level 100, body at level 200).

Definition Value := list nat.
Definition Schema := D.Map (list nat).
Definition Cells := D.Map (D.Map (D.Map Value)).
Record Ledger := ledger { schemas : Schema; cells : Cells }.
Definition empty := ledger [] [].

Definition value_eq_dec := list_eq_dec Nat.eq_dec.
Definition utf16b (value : Value) := D.nonempty value && forallb (fun unit => unit <? Nat.pow 2 16) value.

Definition shape_of (schema : Schema) service :=
  match D.get schema service with Some fields => fields | None => [] end.

Fixpoint install_schema (known reported : Schema) (provisions : D.Map (option nat)) : option Schema :=
  match provisions with
  | [] => Some known
  | (service, _) :: remaining =>
      let fields := shape_of reported service in
      match D.get known service with
      | Some expected =>
          if D.equal_set fields expected then install_schema known reported remaining else None
      | None => install_schema (D.put known service fields) reported remaining
      end
  end.

Definition declare l (row : D.Declaration) (reported : Schema) :=
  let required := D.unique_ids (map fst reported) &&
    forallb (fun '(service, fields) =>
      D.has (D.provisions row) service && D.nonempty fields && D.unique_ids fields) reported in
  if required then
    let? updated := (install_schema (schemas l) reported (D.provisions row)) in
    Some (ledger updated (cells l))
  else None.

Definition fields_at l g service : D.Map Value :=
  match D.get (cells l) g with
  | None => []
  | Some generation => match D.get generation service with Some record => record | None => [] end
  end.
Definition sealed_value l g service member := D.get (fields_at l g service) member.
Definition write_cell l g service member value :=
  let all := match D.get (cells l) g with Some current => current | None => [] end in
  ledger (schemas l) (D.put (cells l) g
    (D.put all service (D.put (fields_at l g service) member value))).

Definition in_sealing_phase d e :=
  (D.activating e && D.fault_free d e) || (D.current_startup d e && D.job_running (D.startup_jobs e)).

Definition seal l d g service member value :=
  let? e := (D.episode_at d g) in
  let? row := (D.episode_definition d e) in
  D.guarded (in_sealing_phase d e && D.has (D.provisions row) service && D.member service (D.staged e) &&
    D.member member (shape_of (schemas l) service) && negb (D.has (fields_at l g service) member) && utf16b value)
    (write_cell l g service member value).

Definition all_members_sealed l g (service : nat) :=
  forallb (D.has (fields_at l g service)) (shape_of (schemas l) service).
Definition complete l d g :=
  let? e := (D.episode_at d g) in
  let? row := (D.episode_definition d e) in
  D.guarded (forallb (fun provision => all_members_sealed l g (fst provision)) (D.provisions row)) l.

Definition committed_value l d provider service member :=
  if D.active_id d provider then sealed_value l provider service member else None.

Definition startup_authority grants d consumer service member authority :=
  match authority with
  | None => A.direct_allowed grants d consumer service
  | Some (alias, reported_member) =>
      if Nat.eqb reported_member member then A.projected_allowed grants d consumer A.Startup (A.stamp alias member) service
      else None
  end.

Definition read l grants d consumer job provider service member value authority :=
  let? e := (D.episode_at d consumer) in
  let? scoped := (D.current_job e job) in
  let? captured := (D.get (D.view e) service) in
  let? committed := (committed_value l d provider service member) in
  let? _ := (startup_authority grants d consumer service member authority) in
  D.guarded (D.current_startup d e && scoped && Nat.eqb captured provider &&
    (if value_eq_dec committed value then true else false)) l.

Lemma get_put_other {A} (rows : D.Map A) key value query :
  query <> key -> D.get (D.put rows key value) query = D.get rows query.
Proof.
  intros Different. unfold D.get, D.put. cbn [find fst].
  rewrite (proj2 (Nat.eqb_neq _ _) Different).
  unfold D.drop. induction rows as [|[id entry] rest IH]; [reflexivity|].
  cbn [filter fst]. destruct (Nat.eqb key id) eqn:Key; cbn [negb find fst].
  - apply Nat.eqb_eq in Key as <-. rewrite (proj2 (Nat.eqb_neq _ _) Different). exact IH.
  - destruct (Nat.eqb query id); [reflexivity | exact IH].
Qed.

Lemma write_cell_exact l g service member value :
  sealed_value (write_cell l g service member value) g service member = Some value.
Proof.
  unfold sealed_value, fields_at, write_cell. cbn [cells]. rewrite !D.get_put_same. reflexivity.
Qed.

Lemma write_cell_other l g service member value owner name field :
  owner <> g \/ name <> service \/ field <> member ->
  sealed_value (write_cell l g service member value) owner name field = sealed_value l owner name field.
Proof.
  intros Different. unfold sealed_value, fields_at, write_cell. cbn [cells].
  destruct (Nat.eq_dec owner g) as [->|Owner]; [|now rewrite get_put_other by assumption].
  rewrite D.get_put_same. destruct (Nat.eq_dec name service) as [->|Service].
  - rewrite D.get_put_same. assert (Field : field <> member) by intuition.
    now rewrite get_put_other by assumption.
  - rewrite get_put_other by assumption. now destruct (D.get (cells l) g).
Qed.

Theorem seal_records_exact_unoccupied_member l l' d g service member value :
  seal l d g service member value = Some l' ->
  exists e row,
    D.episode_at d g = Some e /\ D.episode_definition d e = Some row /\ in_sealing_phase d e = true /\
    D.has (D.provisions row) service = true /\ In service (D.staged e) /\
    In member (shape_of (schemas l) service) /\ sealed_value l g service member = None /\
    sealed_value l' g service member = Some value.
Proof.
  unfold seal. destruct (D.episode_at d g) as [e|] eqn:Episode; [|discriminate].
  cbn [D.then_check]. destruct (D.episode_definition d e) as [row|] eqn:Row; [|discriminate].
  cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [Guard ->].
  repeat rewrite andb_true_iff in Guard.
  destruct Guard as (((((Phase & Provided) & Staged) & Fields) & Fresh) & Valid).
  apply D.member_spec in Staged, Fields. apply negb_true_iff in Fresh.
  unfold D.has in Fresh. destruct (D.get _ _) eqn:Absent in Fresh; [discriminate|].
  exists e, row. repeat split; try assumption; try reflexivity.
  apply write_cell_exact.
Qed.

Theorem sealing_preserves_every_existing_value l l' d g service member value owner name field old :
  seal l d g service member value = Some l' ->
  sealed_value l owner name field = Some old -> sealed_value l' owner name field = Some old.
Proof.
  intros Sealed Before.
  pose proof (seal_records_exact_unoccupied_member _ _ _ _ _ _ _ Sealed) as (_ & _ & _ & _ & _ & _ & _ & _ & Fresh & _).
  assert (Different : owner <> g \/ name <> service \/ field <> member).
  { destruct (Nat.eq_dec owner g) as [->|], (Nat.eq_dec name service) as [->|],
      (Nat.eq_dec field member) as [->|]; intuition congruence. }
  unfold seal in Sealed. destruct (D.episode_at d g) as [e|]; [|discriminate].
  cbn [D.then_check] in Sealed. destruct (D.episode_definition d e); [|discriminate].
  cbn [D.then_check] in Sealed. apply D.guarded_accept in Sealed as [_ ->].
  rewrite write_cell_other by exact Different. exact Before.
Qed.

Lemma declaring_preserves_seal_cells l l' row schema :
  declare l row schema = Some l' -> cells l' = cells l.
Proof.
  unfold declare. destruct (_ && _); [|discriminate].
  destruct (install_schema _ _ _); [|discriminate].
  cbn [D.then_check]. intros [= <-]. reflexivity.
Qed.

Lemma completes_without_mutating_seals l l' d generation :
  complete l d generation = Some l' -> l' = l.
Proof.
  unfold complete. destruct (D.episode_at d generation) as [e|]; [|discriminate].
  cbn [D.then_check]. destruct (D.episode_definition d e); [|discriminate].
  cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [_ ->]. reflexivity.
Qed.

Theorem publish_requires_all_declared_seals l l' d g e row :
  complete l d g = Some l' -> D.episode_at d g = Some e -> D.episode_definition d e = Some row ->
  forall service priority member,
    In (service, priority) (D.provisions row) -> In member (shape_of (schemas l) service) ->
    exists value, sealed_value l g service member = Some value.
Proof.
  unfold complete. intros Accepted Episode Row service priority member Provided Field.
  rewrite Episode in Accepted. cbn [D.then_check] in Accepted.
  rewrite Row in Accepted. cbn [D.then_check] in Accepted.
  apply D.guarded_accept in Accepted as [Ready _]. apply forallb_forall with (x := (service, priority)) in Ready;
    [|exact Provided]. cbn [fst] in Ready. unfold all_members_sealed in Ready.
  apply forallb_forall with (x := member) in Ready; [|exact Field].
  unfold D.has in Ready. destruct (D.get _ _) as [value|] eqn:Stored in Ready; [now exists value|discriminate].
Qed.

Theorem read_checks_current_scope_and_exact_committed_value l l' grants d consumer job provider service member value authority :
  read l grants d consumer job provider service member value authority = Some l' ->
  l' = l /\ exists e,
    D.episode_at d consumer = Some e /\ D.current_startup d e = true /\ D.current_job e job = Some true /\
    D.get (D.view e) service = Some provider /\ D.active_id d provider = true /\
    sealed_value l provider service member = Some value /\
    startup_authority grants d consumer service member authority = Some tt.
Proof.
  unfold read. destruct (D.episode_at d consumer) as [e|] eqn:Episode; [|discriminate].
  cbn [D.then_check]. destruct (D.current_job e job) as [scoped|] eqn:Job; [|discriminate].
  cbn [D.then_check]. destruct (D.get (D.view e) service) as [captured|] eqn:Capture; [|discriminate].
  cbn [D.then_check]. unfold committed_value. destruct (D.active_id d provider) eqn:Active; [|discriminate].
  destruct (sealed_value l provider service member) as [expected|] eqn:Stored; [|discriminate].
  cbn [D.then_check]. destruct (startup_authority _ _ _ _ _ _) as [[]|] eqn:Access; [|discriminate].
  cbn [D.then_check]. intros Accepted. apply D.guarded_accept in Accepted as [Guard ->].
  repeat rewrite andb_true_iff in Guard. destruct Guard as (((Current & Scoped) & Physical) & Equal).
  destruct (value_eq_dec expected value) as [->|]; [|discriminate].
  apply Nat.eqb_eq in Physical as ->. subst scoped.
  split; [reflexivity|]. exists e. tauto.
Qed.

Theorem projected_startup_read_checks_exact_phase_and_member grants d consumer service member alias claimed :
  startup_authority grants d consumer service member (Some (alias, claimed)) = Some tt ->
  claimed = member /\ exists owner grant p,
    A.generation_component d consumer = Some owner /\ D.get (A.component_grants grants) owner = Some grant /\
    D.get (A.known_aliases grants) alias = Some p /\ In alias (A.granted_projections grant) /\
    A.allowed (A.rights p) A.Startup member = true /\ A.base_service p = service.
Proof.
  cbn [startup_authority]. destruct (Nat.eqb claimed member) eqn:Same; [|discriminate].
  intros Allowed. apply Nat.eqb_eq in Same. split; [exact Same|].
  now apply A.checked_projected_use_has_exact_owner_member_and_base in Allowed.
Qed.

End SealedReads.
