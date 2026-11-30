(** Explicit intersections carry a second retirement edge and select an exact
    physical subject. This profile reuses the joined checker for ordinary
    effects, startup outside attachments, invocation and linear cleanup. *)
From Stdlib Require Import List Bool PeanoNat.
Require JointLifecycle.
Import ListNotations JointLifecycle.
Import JointReplay.

Module ReactionCheck.
Local Notation "'let?' x ':=' a 'in' b" :=
  (D.then_check a (fun x => b)) (at level 10, x name, a at level 100, b at level 200).

Record ReactionEdge := make_edge {
  effect_component : nat;
  subject_service : nat;
  subject_projection : option nat
}.
Record Attachment := attachment {
  owner_generation : nat;
  subject_generation : nat;
  attached_service : nat;
  handler_index : nat;
  attached_projection : option nat
}.
Record State := state {
  joined : CombinedState;
  reaction_edges : D.Map (list ReactionEdge);
  attachments : D.Map Attachment
}.
Definition initial := state JointReplay.initial [] [].
Definition direct s := JointReplay.direct (joined s).
Definition with_joined s next := state next (reaction_edges s) (attachments s).

Inductive Command :=
| Ordinary (command : JointReplay.Command)
| DeclareReactions (declaration : JointReplay.Command) (edges : list ReactionEdge)
| AttachReaction (owner subject service edge component instance : nat).

Definition declaration_subject command :=
  match command with
  | Declare component _ _ | DeclareProjected component _ _ _ _ | DeclarePublished component _ _ _ _ => Some component
  | _ => None
  end.

Definition declare_reactions s command edges :=
  let? c := (declaration_subject command) in
  let? after := (JointReplay.next (joined s) command) in
  D.guarded (negb (D.has (reaction_edges s) c) && D.unique_ids (map effect_component edges))
    (state after (D.put (reaction_edges s) c edges) (attachments s)).

(** The lexical coordinates stay in the ordinary direct state. The separate
    immutable attachment row distinguishes a reaction from a debited spawn
    and records the extra exact provider edge. *)
Definition attached_instance s i := D.get (attachments s) i.
Definition attached_episode s e := attached_instance s (D.owner_instance e).
Definition recorded_subject s i :=
  option_map (fun a => (attached_service a, subject_generation a)) (attached_instance s i).
Definition exported_binding d generation service :=
  match D.episode_at d generation with
  | None => false
  | Some e => D.active e && D.member service (D.staged e) &&
      match D.episode_definition d e with
      | Some decl => match D.get (D.provisions decl) service with Some (Some _) => true | _ => false end
      | None => false
      end
  end.

Definition resolve_one d parent subject dep :=
  match subject with
  | Some (lane, generation) =>
      if Nat.eqb lane (D.service dep) then
        if exported_binding d generation lane then Some generation else None
      else D.find_requirement d parent dep
  | None => D.find_requirement d parent dep
  end.

Fixpoint resolve_view d parent subject dependencies : option D.View :=
  match dependencies with
  | [] => Some []
  | dep :: rest =>
      match resolve_one d parent subject dep with
      | Some provider => option_map (cons (D.service dep, provider)) (resolve_view d parent subject rest)
      | None => if D.optional dep then resolve_view d parent subject rest else None
      end
  end.

Definition compute_view d instance subject :=
  let? decl := (D.definition_of d instance) in
  let parent := D.parent_generation instance in
  if match parent with Some g => D.active_id d g | None => true end then
    resolve_view d parent subject (D.requirements decl)
  else None.

Definition current s e :=
  let d := direct s in
  match attached_episode s e with
  | None => D.current d e
  | Some a =>
      match D.instance_of d e with
      | None => false
      | Some x => D.is_wanted x && negb (D.retire e) &&
          match compute_view d x (Some (attached_service a, subject_generation a)) with
          | Some expected => D.eq_view (D.view e) expected
          | None => false
          end
      end
  end.

Definition live_lineage d generation :=
  forallb (D.active_id d) (D.lineage d (S (length (D.instances d))) generation).

Definition exact_required_subject row service :=
  existsb (fun dep => Nat.eqb (D.service dep) service && negb (D.local dep) && negb (D.optional dep))
    (D.requirements row).

Definition subject_grant book c lane chosen :=
  match D.get (A.component_grants book) c with
  | None => match chosen with None => true | Some _ => false end
  | Some grant =>
      let bare := D.member lane (A.granted_bases grant) in
      let aliases := filter (fun id => match D.get (A.known_aliases book) id with
        | Some alias => Nat.eqb (A.base_service alias) lane | None => false end)
        (A.granted_projections grant) in
      match chosen, aliases with
      | None, [] => bare
      | Some expected, [only] => negb bare && Nat.eqb only expected
      | _, _ => false
      end
  end.

(** Invocation snapshots merge owned provisions with captured bindings. A
    protected subject must keep its exact captured generation in that merge. *)
Definition unshadowed_subject_grant s child lane chosen :=
  match D.get (D.declarations (direct s)) child with
  | Some row => negb (D.has (D.provisions row) lane) &&
      subject_grant (projection_book (joined s)) child lane chosen
  | None => false
  end.

Definition same_lexical_realm book owner child :=
  match D.get (R.placements book) owner, D.get (R.placements book) child with
  | None, None => true
  | Some a, Some b => Nat.eqb (R.placement_realm a) (R.placement_realm b)
  | _, _ => false
  end.

Definition ranked_table s := map (fun '(component, row) =>
  let reactions := match D.get (reaction_edges s) component with
    | Some edges => map effect_component edges | None => [] end in
  (component, D.declaration (D.max_effects row) (D.requirements row) (D.provisions row)
    (D.children row ++ reactions))) (D.declarations (direct s)).
Definition ranked s :=
  match R.fixed_catalog_order (ranked_table s) with Some _ => true | None => false end.

Definition exact_edge s parent child lane index :=
  let? owner_row := (D.instance_of (direct s) parent) in
  let component := D.component owner_row in
  let? edges := (D.get (reaction_edges s) component) in
  let? edge := (nth_error edges index) in
  let? decl := (D.get (D.declarations (direct s)) child) in
  D.guarded (Nat.eqb child (effect_component edge) && Nat.eqb lane (subject_service edge) &&
    same_lexical_realm (realm_book (joined s)) component child && exact_required_subject decl lane &&
    unshadowed_subject_grant s child lane (subject_projection edge)) edge.

Definition replace_direct prior d :=
  combined (with_base (lifecycle prior) d) (startup_ledger prior) (reservation_tokens prior)
    (pending_ordered prior) (projection_book prior) (snapshots prior) (realm_book prior).

Definition admit_attachment s owner subject lane index child instance :=
  let d := direct s in
  let? _ := (outside_admission_batch (joined s)) in
  let? parent := (D.episode_at d owner) in
  let? target := (D.episode_at d subject) in
  let? edge := (exact_edge s parent child lane index) in
  let x := D.new_instance child (D.AtSpawn owner instance) in
  let? _ := (compute_view d x (Some (lane, subject))) in
  D.guarded (D.active parent && D.active target && current s parent && current s target &&
    live_lineage d owner && live_lineage d subject && exported_binding d subject lane &&
    negb (D.member instance (D.used_instances d)) && negb (D.has (attachments s) instance) && ranked s)
    (state (replace_direct (joined s) (D.add_instance d instance x)) (reaction_edges s)
       (D.put (attachments s) instance (attachment owner subject lane index (subject_projection edge)))).

Fixpoint nearest_subject s lane inherited ancestors : option Attachment :=
  match ancestors with
  | [] => None
  | g :: rest =>
      match D.episode_at (direct s) g with
      | Some e =>
          match D.get (D.view e) lane with
          | Some captured =>
              if Nat.eqb captured inherited then
                match attached_episode s e with
                | Some a => if Nat.eqb lane (attached_service a) && Nat.eqb inherited (subject_generation a)
                    then Some a else nearest_subject s lane inherited rest
                | None => nearest_subject s lane inherited rest
                end
              else None
          | None => None
          end
      | None => None
      end
  end.

Lemma nearest_subject_requires_retained_capture s lane inherited holder rest a :
  nearest_subject s lane inherited (holder :: rest) = Some a ->
  exists e, D.episode_at (direct s) holder = Some e /\ D.get (D.view e) lane = Some inherited.
Proof.
  cbn [nearest_subject].
  destruct (D.episode_at (direct s) holder) as [e|]; [|discriminate].
  destruct (D.get (D.view e) lane) as [captured|] eqn:Capture; [|discriminate].
  destruct (Nat.eqb captured inherited) eqn:Same; [|discriminate].
  apply Nat.eqb_eq in Same. intros _. exists e. split; [reflexivity|now rewrite <- Same].
Qed.

Definition inherited_subject s parent lane inherited :=
  let d := direct s in
  nearest_subject s lane inherited (D.lineage d (S (length (D.instances d))) parent).

Definition own_subject s instance lane :=
  let? a := (attached_instance s instance) in
  D.guarded (Nat.eqb (attached_service a) lane) a.

Definition inherited_dependency_allowed s instance child parent e dep :=
  let d := direct s in
  let lane := D.service dep in
  let permitted a := unshadowed_subject_grant s child lane (attached_projection a) in
  if D.local dep then true
  else match own_subject s instance lane with
  | Some a => permitted a
  | None => match D.get (D.view e) lane with
    | Some inherited =>
        match inherited_subject s parent lane inherited with
        | Some a => D.active_id d inherited && permitted a
        | None => D.inherited_export_current d lane inherited
        end
    | None => D.optional dep
    end
  end.

Definition inherited_globals_fresh s instance x decl :=
  match D.parent_generation x with
  | None => true
  | Some parent =>
      match D.episode_at (direct s) parent with
      | None => false
      | Some e => forallb (inherited_dependency_allowed s instance (D.component x) parent e) (D.requirements decl)
      end
  end.

Definition attachment_ready s instance :=
  match attached_instance s instance with
  | None => true
  | Some a =>
      let d := direct s in
      let owner := owner_generation a in
      let subject := subject_generation a in
      match D.episode_at d owner, D.episode_at d subject with
      | Some p, Some q => live_lineage d owner && current s p &&
          live_lineage d subject && current s q
      | _, _ => false
      end
  end.

Definition begin_generation s instance generation reported :=
  let d := direct s in
  let? x := (D.get (D.instances d) instance) in
  let? decl := (D.definition_of d x) in
  let? expected := (compute_view d x (recorded_subject s instance)) in
  D.guarded (negb (D.member generation (D.used_generations d)) && D.new_attempt x expected &&
      D.eq_view reported expected && inherited_globals_fresh s instance x decl && attachment_ready s instance)
    (D.add_episode d instance generation (D.instance_update x true (Some generation) None)
      (D.new_episode instance expected (D.max_effects decl))).

Definition attached_to s generation instance :=
  match attached_instance s instance with
  | Some a => Nat.eqb generation (owner_generation a) || Nat.eqb generation (subject_generation a)
  | None => false
  end.
Definition has_attachment s generation :=
  existsb (fun row => attached_to s generation (fst row)) (attachments s).
Definition closes_child s generation (row : nat * D.Instance) :=
  match D.parent_generation (snd row) with
  | Some parent => Nat.eqb parent generation || attached_to s generation (fst row)
  | None => attached_to s generation (fst row)
  end.
Definition children_of s generation :=
  flat_map (fun row => if closes_child s generation row then
    match D.current_generation (snd row) with Some g => [g] | None => [] end else []) (D.instances (direct s)).

Fixpoint close_generations s fuel pending seen : option (list nat) :=
  match pending with
  | [] => Some seen
  | g :: rest => match fuel with
      | 0 => None
      | S remaining =>
          if D.member g seen then close_generations s remaining rest seen else
          match D.episode_at (direct s) g with
          | Some e => if D.open_phase e then close_generations s remaining (rest ++ children_of s g) (g :: seen)
              else close_generations s remaining rest seen
          | None => close_generations s remaining rest seen
          end
      end
  end.

Definition mark_batch s generations :=
  let d := D.close_batch (direct s) generations in
  D.with_instances d (map (fun '(id, x) =>
    (id, if existsb (fun g => attached_to s g id) generations then D.mark_unwanted x else x)) (D.instances d)).

Definition close_generation s generation reported :=
  let d := direct s in
  let? e := (D.episode_at d generation) in
  let? exact := (close_generations s (S (length (D.episodes d)) * S (length (D.instances d))) [generation] []) in
  D.guarded (D.open_phase e && (D.retire e || negb (D.fault_free d e) || negb (current s e)) &&
    D.equal_set reported exact) (mark_batch s exact).

Definition request_attachment s instance x request :=
  let d := direct s in
  if D.is_wanted x then match request with
  | D.Dispose => Some (D.set_instance d instance (D.mark_unwanted x))
  | D.Restart =>
      let cleared := D.set_instance d instance (D.instance_update x true (D.current_generation x) None) in
      match D.current_generation x with
      | None => Some cleared
      | Some g => let? e := (D.episode_at d g) in
          Some (if D.open_phase e then D.set_episode cleared g (D.request_retire e) else cleared)
      end
  end else None.

Definition publish_attachment s generation e :=
  let d := direct s in
  D.guarded (D.publish_phase e && current s e && D.fault_free d e && D.completed_provisions d e &&
    D.frames_empty e && negb (D.effect_failed e) && negb (D.startup_pending e))
    (D.set_episode d generation (D.set_phase e D.Active (D.startup_pending e))).

Inductive Custom := CustomBegin | CustomRequest | CustomPublish (generation : nat) | CustomClose (members : list nat).
Definition custom_lifecycle prior d kind :=
  let original := lifecycle prior in
  match kind with
  | CustomBegin | CustomRequest => Some (with_base original d)
  | CustomPublish generation =>
      let? invocation := (checked (JointReplay.direct prior) (invocation original) (I.PublishGeneration generation)) in
      Some (with_invocation original d invocation)
  | CustomClose members =>
      let? invocation := (close_published (JointReplay.direct prior) members (invocation original)) in
      Some (with_invocation original d invocation)
  end.

(** These four direct steps only differ in their lifecycle result. All
    secondary joined checks run exactly as for the old receipt path. *)
Definition checked_custom s command kind candidate :=
  let prior := joined s in
  let? _ := (outside_admission_batch prior) in
  let? d := candidate in
  let? lifecycle := (custom_lifecycle prior d kind) in
  let? ordered := (ordered_plan (JointReplay.lifecycle prior) (pending_ordered prior) (plain_command command)) in
  let? grants := (projection_plan prior command) in
  let? observations := (observation_plan prior command) in
  let? realms := (realm_plan prior command) in
  let? plan := (startup_plan prior command) in
  let '(tokens, actions) := plan in
  let? ledger := (execute_startup (startup_ledger prior) actions) in
  Some (with_joined s (combined lifecycle ledger tokens ordered grants observations realms)).

Definition plain s command := option_map (with_joined s) (JointReplay.next (joined s) command).
Definition is_attachment_generation s generation :=
  match D.episode_at (direct s) generation with
  | Some e => D.has (attachments s) (D.owner_instance e)
  | None => false
  end.

Definition ordinary s command :=
  let d := direct s in
  match command with
  | Lifecycle (D.Begin instance generation reported) =>
      if D.nonempty (attachments s) then checked_custom s command CustomBegin
        (begin_generation s instance generation reported) else plain s command
  | Lifecycle (D.Request instance request) =>
      if D.has (attachments s) instance then
        let? x := (D.get (D.instances d) instance) in
        checked_custom s command CustomRequest (request_attachment s instance x request)
      else plain s command
  | Lifecycle (D.Publish generation) =>
      if is_attachment_generation s generation then
        let? e := (D.episode_at d generation) in
        checked_custom s command (CustomPublish generation) (publish_attachment s generation e)
      else plain s command
  | Lifecycle (D.Close generation reported) =>
      if D.nonempty (attachments s) then checked_custom s command (CustomClose reported)
        (close_generation s generation reported) else plain s command
  | Lifecycle (D.Clean generation | D.Finish generation) =>
      if has_attachment s generation then None else plain s command
  | Lifecycle (D.Remove instance) =>
      let? after := (JointReplay.next (joined s) command) in
      Some (state after (reaction_edges s) (D.drop (attachments s) instance))
  | JointComplete => if D.nonempty (attachments s) then None else plain s command
  | Lifecycle (D.StartingEvent generation | D.StartupJob generation _ _ | D.StartupJobStart generation _ |
        D.StartupLease generation _ _ _ | D.StartupProvide generation _ _ | D.StartupJobEnd generation _ _ |
        D.StartupDone generation | D.Provide generation _ true)
    | StartupEvent generation _ _ | SnapshotRead generation _ _ _ _ _ _ =>
      if is_attachment_generation s generation then None else plain s command
  | _ => plain s command
  end.

Definition next s command := match command with
  | Ordinary command => ordinary s command
  | DeclareReactions command edges => declare_reactions s command edges
  | AttachReaction owner subject service edge component instance =>
      admit_attachment s owner subject service edge component instance
  end.
Definition replay_one s command := match next s command with
  | Some after => (true, after)
  | None => (false, s)
  end.

Lemma resolved_subject_is_exact d parent lane subject deps view :
  resolve_view d parent (Some (lane, subject)) deps = Some view ->
  forall provider, In (lane, provider) view -> provider = subject.
Proof.
  revert view. induction deps as [|dep rest IH]; intros view Resolved provider Here;
    cbn [resolve_view] in Resolved.
  - injection Resolved as <-. contradiction.
  - destruct (resolve_one d parent (Some (lane, subject)) dep) as [g|] eqn:One.
    + destruct (resolve_view d parent (Some (lane, subject)) rest) as [tail|]; [|discriminate].
      injection Resolved as <-. destruct Here as [Head|Later]; [|now eapply IH].
      injection Head as Same ->. unfold resolve_one in One. rewrite Same, Nat.eqb_refl in One.
      destruct (exported_binding d subject lane); congruence.
    + destruct (D.optional dep); [eapply IH; eassumption|discriminate].
Qed.

Theorem accepted_attachment_records_exact_subject_and_owner
    s owner subject lane index child instance after :
  next s (AttachReaction owner subject lane index child instance) = Some after ->
  D.get (D.instances (direct after)) instance = Some (D.new_instance child (D.AtSpawn owner instance)) /\
  exists parent target edge view,
    attached_instance after instance = Some (attachment owner subject lane index (subject_projection edge)) /\
    D.episode_at (direct s) owner = Some parent /\ D.episode_at (direct s) subject = Some target /\
    exact_edge s parent child lane index = Some edge /\
    compute_view (direct s) (D.new_instance child (D.AtSpawn owner instance)) (Some (lane, subject)) = Some view /\
    D.active parent = true /\ D.active target = true /\ current s parent = true /\ current s target = true /\
    exported_binding (direct s) subject lane = true.
Proof.
  cbn [next]. unfold admit_attachment.
  destruct (outside_admission_batch (joined s)); cbn [D.then_check]; [|discriminate].
  destruct (D.episode_at (direct s) owner) as [p|] eqn:Parent; cbn [D.then_check]; [|discriminate].
  destruct (D.episode_at (direct s) subject) as [q|] eqn:Subject; cbn [D.then_check]; [|discriminate].
  destruct (exact_edge s p child lane index) as [edge|] eqn:Edge; cbn [D.then_check]; [|discriminate].
  destruct (compute_view (direct s) (D.new_instance child (D.AtSpawn owner instance)) (Some (lane, subject)))
    as [view|] eqn:View; cbn [D.then_check]; [|discriminate].
  intro Accepted. apply D.guarded_accept in Accepted as [Check ->].
  rewrite !andb_true_iff in Check.
  split; [apply D.get_put_same|]. exists p, q, edge, view.
  split; [apply D.get_put_same|]. repeat split; try assumption; tauto.
Qed.

Lemma custom_lifecycle_has_direct_successor prior candidate kind after :
  custom_lifecycle prior candidate kind = Some after -> JointReplay.base after = candidate.
Proof.
  destruct kind as [| |gid|gids]; cbn [custom_lifecycle]; try (now intros [= <-]).
  - destruct (checked (JointReplay.direct prior) (invocation (lifecycle prior)) (I.PublishGeneration gid));
      cbn [D.then_check]; [now intros [= <-]|discriminate].
  - destruct (close_published (JointReplay.direct prior) gids (invocation (lifecycle prior)));
      cbn [D.then_check]; [now intros [= <-]|discriminate].
Qed.

Lemma checked_custom_projects_direct s command kind candidate after :
  checked_custom s command kind candidate = Some after -> candidate = Some (direct after).
Proof.
  unfold checked_custom. destruct (outside_admission_batch (joined s)); cbn [D.then_check]; [|discriminate].
  destruct candidate as [d|]; cbn [D.then_check]; [|discriminate].
  destruct (custom_lifecycle (joined s) d kind) as [intermediate|] eqn:Custom; cbn [D.then_check]; [|discriminate].
  destruct (ordered_plan _ _ _), (projection_plan _ _), (observation_plan _ _), (realm_plan _ _),
    (startup_plan _ _) as [[tokens actions]|]; cbn [D.then_check]; try discriminate.
  destruct (execute_startup (startup_ledger (joined s)) actions); cbn [D.then_check]; [|discriminate].
  intros [= <-]. apply custom_lifecycle_has_direct_successor in Custom.
  change (Some d = Some (JointReplay.base intermediate)). now rewrite Custom.
Qed.

Lemma compiled_begin_uses_exact_subject s instance generation reported after a :
  attached_instance s instance = Some a ->
  begin_generation s instance generation reported = Some after ->
  exists episode, D.episode_at after generation = Some episode /\ D.view episode = reported /\
    forall provider, In (attached_service a, provider) reported -> provider = subject_generation a.
Proof.
  intros Attached. unfold begin_generation.
  destruct (D.get (D.instances (direct s)) instance) as [x|]; cbn [D.then_check]; [|discriminate].
  destruct (D.definition_of (direct s) x) as [row|] eqn:Row; cbn [D.then_check]; [|discriminate].
  unfold recorded_subject. rewrite Attached. cbn [option_map].
  destruct (compute_view (direct s) x (Some (attached_service a, subject_generation a))) as [view|] eqn:View;
    cbn [D.then_check]; [|discriminate].
  intros Accepted. apply D.guarded_accept in Accepted as [Checks ->].
  rewrite !andb_true_iff in Checks. destruct Checks as [[[[_ _] Report] _] _].
  apply D.eq_view_spec in Report. subst reported.
  exists (D.new_episode instance view (D.max_effects row)). split; [apply D.get_put_same|]. split; [reflexivity|].
  unfold compute_view in View. rewrite Row in View. cbn [D.then_check] in View.
  destruct (match D.parent_generation x with Some g => D.active_id (direct s) g | None => true end);
    [|discriminate]. eapply resolved_subject_is_exact. exact View.
Qed.

Theorem accepted_reaction_begin_uses_exact_subject s instance generation reported after a :
  attached_instance s instance = Some a ->
  next s (Ordinary (Lifecycle (D.Begin instance generation reported))) = Some after ->
  exists episode, D.episode_at (direct after) generation = Some episode /\ D.view episode = reported /\
    forall provider, In (attached_service a, provider) reported -> provider = subject_generation a.
Proof.
  intros Attached. cbn [next ordinary].
  assert (D.nonempty (attachments s) = true) as Occupied.
  { unfold attached_instance in Attached. now destruct (attachments s). }
  rewrite Occupied. intro Accepted. apply checked_custom_projects_direct in Accepted.
  eapply compiled_begin_uses_exact_subject; eassumption.
Qed.

Theorem accepted_reaction_begin_requires_current_endpoints s instance generation reported after a :
  attached_instance s instance = Some a ->
  next s (Ordinary (Lifecycle (D.Begin instance generation reported))) = Some after ->
  exists owner subject,
    D.episode_at (direct s) (owner_generation a) = Some owner /\
    D.episode_at (direct s) (subject_generation a) = Some subject /\
    live_lineage (direct s) (owner_generation a) = true /\ current s owner = true /\
    live_lineage (direct s) (subject_generation a) = true /\ current s subject = true.
Proof.
  intros Attached. cbn [next ordinary].
  assert (D.nonempty (attachments s) = true) as Occupied.
  { unfold attached_instance in Attached. now destruct (attachments s). }
  rewrite Occupied. intro Accepted. apply checked_custom_projects_direct in Accepted.
  unfold begin_generation in Accepted.
  destruct (D.get (D.instances (direct s)) instance) as [x|]; cbn [D.then_check] in Accepted;
    [|discriminate].
  destruct (D.definition_of (direct s) x) as [row|]; cbn [D.then_check] in Accepted;
    [|discriminate].
  destruct (compute_view (direct s) x (recorded_subject s instance)) as [view|];
    cbn [D.then_check] in Accepted; [|discriminate].
  apply D.guarded_accept in Accepted as [Checks _].
  apply andb_true_iff in Checks as [_ Ready].
  unfold attachment_ready in Ready. rewrite Attached in Ready.
  destruct (D.episode_at (direct s) (owner_generation a)) as [owner|] eqn:Owner; [|discriminate].
  destruct (D.episode_at (direct s) (subject_generation a)) as [subject|] eqn:Subject; [|discriminate].
  rewrite !andb_true_iff in Ready. exists owner, subject. tauto.
Qed.

(** The inherited capability test is independent of optionality whenever
    that very subject is actually captured. *)
Lemma active_inherited_subject_uses_exact_projection s instance child parent e dep inherited a :
  D.local dep = false -> own_subject s instance (D.service dep) = None ->
  D.get (D.view e) (D.service dep) = Some inherited -> D.active_id (direct s) inherited = true ->
  inherited_subject s parent (D.service dep) inherited = Some a ->
  inherited_dependency_allowed s instance child parent e dep =
    unshadowed_subject_grant s child (D.service dep) (attached_projection a).
Proof.
  unfold inherited_dependency_allowed. intros Local Own Captured Active Nearest.
  now rewrite Local, Own, Captured, Nearest, Active.
Qed.

Lemma captured_inherited_subject_needs_exact_projection s instance child parent e dep inherited a :
  D.local dep = false -> own_subject s instance (D.service dep) = None ->
  D.get (D.view e) (D.service dep) = Some inherited -> D.active_id (direct s) inherited = true ->
  inherited_subject s parent (D.service dep) inherited = Some a ->
  inherited_dependency_allowed s instance child parent e dep = true ->
  exists row, D.get (D.declarations (direct s)) child = Some row /\
    D.has (D.provisions row) (D.service dep) = false /\
    subject_grant (projection_book (joined s)) child (D.service dep) (attached_projection a) = true.
Proof.
  intros Local Own Captured Active Nearest.
  rewrite (active_inherited_subject_uses_exact_projection s instance child parent e dep inherited a
    Local Own Captured Active Nearest). unfold unshadowed_subject_grant.
  destruct (D.get (D.declarations (direct s)) child) as [row|]; [|discriminate].
  intros Accepted. apply andb_true_iff in Accepted as [Unshadowed Grant].
  apply negb_true_iff in Unshadowed. now exists row.
Qed.

Lemma ordinary_reaction_capture_uses_direct_freshness s instance child parent e dep :
  D.local dep = false -> own_subject s instance (D.service dep) = None ->
  (forall inherited, D.get (D.view e) (D.service dep) = Some inherited ->
    inherited_subject s parent (D.service dep) inherited = None) ->
  inherited_dependency_allowed s instance child parent e dep =
    D.ordinary_inherited_allowed (direct s) (D.view e) dep.
Proof.
  unfold inherited_dependency_allowed, D.ordinary_inherited_allowed.
  intros Local Own NoSubject. rewrite Local, Own.
  destruct (D.get (D.view e) (D.service dep)) as [inherited|]; [|reflexivity].
  now rewrite (NoSubject inherited eq_refl).
Qed.

Lemma recorded_attachment_holds_both_endpoints s instance a :
  attached_instance s instance = Some a ->
  has_attachment s (owner_generation a) = true /\ has_attachment s (subject_generation a) = true.
Proof.
  intro Attached. pose proof (D.get_recorded _ _ _ Attached) as Present.
  split; unfold has_attachment; apply existsb_exists; exists (instance, a); split; try exact Present.
  - change (attached_to s (owner_generation a) instance = true).
    unfold attached_to. now rewrite Attached, Nat.eqb_refl.
  - change (attached_to s (subject_generation a) instance = true).
    unfold attached_to. now rewrite Attached, Nat.eqb_refl, orb_true_r.
Qed.

Theorem recorded_attachment_refuses_endpoint_cleanup_and_finish s instance a :
  attached_instance s instance = Some a ->
  (next s (Ordinary (Lifecycle (D.Clean (owner_generation a)))) = None /\
   next s (Ordinary (Lifecycle (D.Finish (owner_generation a)))) = None) /\
  (next s (Ordinary (Lifecycle (D.Clean (subject_generation a)))) = None /\
   next s (Ordinary (Lifecycle (D.Finish (subject_generation a)))) = None).
Proof.
  intro Attached. destruct (recorded_attachment_holds_both_endpoints _ _ _ Attached) as [Owner Subject].
  cbn [next ordinary]. now rewrite Owner, Subject.
Qed.

Lemma get_through_row_edit {A : Type} (edit : nat -> A -> A) rows id :
  D.get (map (fun '(key, value) => (key, edit key value)) rows) id =
    option_map (edit id) (D.get rows id).
Proof.
  induction rows as [|[key value] rows IH]; [reflexivity|]. cbn [map].
  unfold D.get in *. cbn [find fst].
  destruct (Nat.eqb id key) eqn:Here; [now apply Nat.eqb_eq in Here as ->|exact IH].
Qed.

Lemma endpoint_close_marks_attachment_unwanted s generations instance g a x :
  attached_instance s instance = Some a ->
  (g = owner_generation a \/ g = subject_generation a) -> In g generations ->
  D.get (D.instances (direct s)) instance = Some x ->
  exists marked, D.get (D.instances (mark_batch s generations)) instance = Some marked /\ D.is_wanted marked = false.
Proof.
  intros Attached Endpoint Closed Instance.
  assert (existsb (fun target => attached_to s target instance) generations = true) as Owned.
  { apply existsb_exists. exists g. split; [exact Closed|]. unfold attached_to. rewrite Attached.
    destruct Endpoint as [-> | ->]; rewrite Nat.eqb_refl; [reflexivity|apply orb_true_r]. }
  unfold mark_batch. cbn [D.with_instances D.instances]. rewrite get_through_row_edit, Owned.
  unfold D.close_batch. cbn [D.with_instances D.instances D.with_episodes].
  rewrite get_through_row_edit, Instance. eexists. split; reflexivity.
Qed.

Theorem accepted_close_marks_attachment_unwanted s actor reported after instance g a x :
  next s (Ordinary (Lifecycle (D.Close actor reported))) = Some after ->
  attached_instance s instance = Some a ->
  (g = owner_generation a \/ g = subject_generation a) -> In g reported ->
  D.get (D.instances (direct s)) instance = Some x ->
  exists marked, D.get (D.instances (direct after)) instance = Some marked /\ D.is_wanted marked = false.
Proof.
  cbn [next ordinary]. intros Accepted Attached Endpoint Closed Instance.
  assert (D.nonempty (attachments s) = true) as Occupied.
  { unfold attached_instance in Attached. now destruct (attachments s). }
  rewrite Occupied in Accepted. apply checked_custom_projects_direct in Accepted.
  unfold close_generation in Accepted.
  destruct (D.episode_at (direct s) actor) as [active|]; cbn [D.then_check] in Accepted; [|discriminate].
  destruct (close_generations s _ [actor] []) as [computed|]; cbn [D.then_check] in Accepted; [|discriminate].
  apply D.guarded_accept in Accepted as [Guard Updated]. rewrite andb_true_iff in Guard.
  destruct Guard as [_ Computed]. apply D.equal_set_spec in Computed as (_ & _ & Members).
  rewrite Updated. eapply endpoint_close_marks_attachment_unwanted; try eassumption.
  eapply Permutation.Permutation_in; eassumption.
Qed.
End ReactionCheck.

Print Assumptions ReactionCheck.accepted_attachment_records_exact_subject_and_owner.
Print Assumptions ReactionCheck.accepted_reaction_begin_uses_exact_subject.
Print Assumptions ReactionCheck.captured_inherited_subject_needs_exact_projection.
Print Assumptions ReactionCheck.active_inherited_subject_uses_exact_projection.
Print Assumptions ReactionCheck.ordinary_reaction_capture_uses_direct_freshness.
Print Assumptions ReactionCheck.nearest_subject_requires_retained_capture.
Print Assumptions ReactionCheck.recorded_attachment_refuses_endpoint_cleanup_and_finish.
Print Assumptions ReactionCheck.accepted_close_marks_attachment_unwanted.
Print Assumptions ReactionCheck.accepted_reaction_begin_requires_current_endpoints.
