(** Reuse the actual joined startup checker with the reaction's exact subject
    resolution. This lens is used only for one attached actor's startup receipt,
    and the physical parent row is restored before the joined result commits. *)
From Stdlib Require Import List Bool PeanoNat.
Require ReactionReplay JointLifecycle DirectGenerationBudget PublishedObservation.
Import ListNotations ReactionReplay JointLifecycle JointReplay DirectGenerationBudget PublishedObservation.

Module ReactionStartup.
Local Notation "'let?' x ':=' a 'in' b" :=
  (D.then_check a (fun x => b)) (at level 10, x name, a at level 100, b at level 200).
Local Abbreviation S := ReactionCheck.State.
Local Abbreviation direct s := (ReactionCheck.direct s).

Definition episode_with_view (episode : D.Episode) view :=
  D.episode (D.owner_instance episode) view (D.phase episode)
    (D.remaining episode) (D.effect_frames episode) (D.effect_failed episode)
    (D.staged episode) (D.spawn_slot episode) (D.journal episode) (D.claimed episode)
    (D.retire episode) (D.startup_pending episode) (D.startup_jobs episode).

Definition edit_episode d id (edit : D.Episode -> D.Episode) :=
  D.with_episodes d (map (fun '(g, episode) =>
    (g, if Nat.eqb id g then edit episode else episode)) (D.episodes d)).
Definition subject_view d w lane subject :=
  if ReactionCheck.exported_binding d subject lane
  then D.put w lane subject else D.drop w lane.
Definition checking_direct d parent lane subject :=
  edit_episode d parent (fun episode => episode_with_view episode
    (subject_view d (D.view episode) lane subject)).

Record Frame := frame {
  parent_id : nat;
  physical_parent : D.Episode;
  checked_lane : nat;
  checked_subject : nat
}.

Definition global_on lane dep := negb (Nat.eqb lane (D.service dep)) || negb (D.local dep).
Definition prepare s generation :=
  let d := direct s in
  let? episode := (D.episode_at d generation) in
  let? instance := (D.instance_of d episode) in
  let? declared := (D.definition_of d instance) in
  let? a := (ReactionCheck.attached_episode s episode) in
  let? parent := (D.parent_generation instance) in
  let? physical := (D.episode_at d parent) in
  D.guarded (Nat.eqb parent (ReactionCheck.owner_generation a) && negb (Nat.eqb generation parent) &&
    forallb (global_on (ReactionCheck.attached_service a)) (D.requirements declared) &&
    ReactionCheck.exact_required_subject declared (ReactionCheck.attached_service a))
    (frame parent physical (ReactionCheck.attached_service a) (ReactionCheck.subject_generation a)).

Definition check_startup s generation raw :=
  let? prepared := (prepare s generation) in
  let lens := checking_direct (direct s) (parent_id prepared) (checked_lane prepared) (checked_subject prepared) in
  let? accepted := (JointReplay.next (ReactionCheck.replace_direct (ReactionCheck.joined s) lens) raw) in
  let? _ := (D.episode_at (JointReplay.direct accepted) (parent_id prepared)) in
  let restored := edit_episode (JointReplay.direct accepted) (parent_id prepared) (fun _ => physical_parent prepared) in
  Some (ReactionCheck.with_joined s (ReactionCheck.replace_direct accepted restored)).

(** Only these receipts inspect current startup state. Allocating a job,
    acknowledging worker completion, and late ticket outcomes reuse the
    original physical state without any checking lens. *)
Definition startup_actor raw :=
  match raw with
  | Lifecycle (D.StartingEvent g | D.StartupJobStart g _ | D.StartupLease g _ _ _
      | D.StartupProvide g _ _ | D.StartupJobEnd g _ _ | D.Fault g)
  | StartupEvent g _ (TicketStarted | TicketPrepared)
  | SnapshotSeal g _ _ _ | SnapshotRead g _ _ _ _ _ _ => Some (g, true)
  | Lifecycle (D.StartupJob g _ _ | D.StartupDone g | D.Provide g _ true)
  | StartupEvent g _ (TicketAcquired | TicketRefused | TicketClaimed | TicketReleased | TicketLeaked) =>
      Some (g, false)
  | _ => None
  end.

Definition next s command :=
  match command with
  | ReactionCheck.Ordinary raw =>
      match startup_actor raw with
      | Some (g, needs_current) =>
          if ReactionCheck.is_attachment_generation s g then
            if needs_current then check_startup s g raw else ReactionCheck.plain s raw
          else ReactionCheck.next s command
      | None => ReactionCheck.next s command
      end
  | _ => ReactionCheck.next s command
  end.

Definition replay_one s command := match next s command with
  | Some after => (true, after)
  | None => (false, s)
  end.

Lemma edit_episode_lookup d id edit query :
  D.episode_at (edit_episode d id edit) query =
  option_map (fun e => if Nat.eqb id query then edit e else e) (D.episode_at d query).
Proof.
  unfold D.episode_at, edit_episode. cbn [D.with_episodes D.episodes].
  apply ReactionCheck.get_through_row_edit.
Qed.

Lemma checking_lookup d parent lane subject query :
  D.episode_at (checking_direct d parent lane subject) query =
  option_map (fun e => if Nat.eqb parent query then episode_with_view e
    (subject_view d (D.view e) lane subject) else e) (D.episode_at d query).
Proof. apply edit_episode_lookup. Qed.

Lemma checking_preserves_active_id d parent lane subject query :
  D.active_id (checking_direct d parent lane subject) query = D.active_id d query.
Proof.
  unfold D.active_id. rewrite checking_lookup.
  destruct (D.episode_at d query); [|reflexivity].
  now destruct (Nat.eqb parent query).
Qed.

Lemma checking_preserves_active_option d parent lane subject choice :
  D.active_option (checking_direct d parent lane subject) choice = D.active_option d choice.
Proof. destruct choice; cbn [D.active_option]; [now rewrite checking_preserves_active_id|reflexivity]. Qed.

Lemma checking_preserves_private_search d parent lane subject fuel origin name :
  D.nearest_private (checking_direct d parent lane subject) fuel origin name =
  D.nearest_private d fuel origin name.
Proof.
  revert origin. induction fuel as [|n IH]; intros [g|]; cbn [D.nearest_private]; try reflexivity.
  rewrite checking_lookup. destruct (D.episode_at d g) as [e|]; cbn [option_map D.then_check]; [|reflexivity].
  destruct (Nat.eqb parent g); cbn beta;
    change ((if D.private_here d e name then Some g
             else D.nearest_private (checking_direct d parent lane subject) n (D.episode_parent d e) name) =
            (if D.private_here d e name then Some g else D.nearest_private d n (D.episode_parent d e) name));
    now rewrite IH.
Qed.

Lemma exported_subject_is_active d subject lane :
  ReactionCheck.exported_binding d subject lane = true -> D.active_id d subject = true.
Proof.
  unfold ReactionCheck.exported_binding, D.active_id.
  destruct (D.episode_at d subject); [|discriminate].
  rewrite !andb_true_iff. tauto.
Qed.

Lemma checking_subject_requirement_exact d parent actual lane subject dep :
  D.episode_at d parent = Some actual -> global_on lane dep = true ->
  D.find_requirement (checking_direct d parent lane subject) (Some parent) dep =
    ReactionCheck.resolve_one d (Some parent) (Some (lane, subject)) dep.
Proof.
  intros Located Kind. unfold ReactionCheck.resolve_one, D.find_requirement.
  rewrite checking_preserves_active_option.
  destruct (Nat.eqb lane (D.service dep)) eqn:Matching.
  - unfold global_on in Kind. rewrite Matching in Kind. cbn [negb orb] in Kind.
    apply negb_true_iff in Kind as Global. rewrite Global, checking_lookup, Located, Nat.eqb_refl.
    cbn [D.then_check option_map episode_with_view D.view].
    apply Nat.eqb_eq in Matching as <-. unfold subject_view.
    destruct (ReactionCheck.exported_binding d subject lane) eqn:Available.
    + rewrite D.get_put_same. cbn [D.active_option]. now rewrite (exported_subject_is_active _ _ _ Available).
    + now rewrite D.get_drop_same.
  - destruct (D.local dep).
    + now rewrite checking_preserves_private_search.
    + rewrite checking_lookup, Located, Nat.eqb_refl. cbn [D.then_check option_map episode_with_view D.view].
      unfold subject_view. apply Nat.eqb_neq in Matching.
      destruct (ReactionCheck.exported_binding d subject lane).
      * rewrite SealedReads.get_put_other; congruence.
      * now rewrite DirectBudget.looked_up_drop_preserves_other.
Qed.

Lemma checking_subject_resolution_exact d parent actual lane subject deps :
  D.episode_at d parent = Some actual -> forallb (global_on lane) deps = true ->
  D.resolve_requirements (checking_direct d parent lane subject) (Some parent) deps =
    ReactionCheck.resolve_view d (Some parent) (Some (lane, subject)) deps.
Proof.
  intro At. induction deps as [|dep rest IH]; cbn [forallb D.resolve_requirements ReactionCheck.resolve_view].
  - reflexivity.
  - intros Allowed. apply andb_true_iff in Allowed as [Here There].
    rewrite (checking_subject_requirement_exact _ _ _ _ _ _ At Here).
    now rewrite (IH There).
Qed.

Lemma checking_compute_view_exact d x row parent actual lane subject :
  D.parent_generation x = Some parent -> D.definition_of d x = Some row ->
  D.episode_at d parent = Some actual -> forallb (global_on lane) (D.requirements row) = true ->
  D.compute_view (checking_direct d parent lane subject) x =
    ReactionCheck.compute_view d x (Some (lane, subject)).
Proof.
  intros Parent Row At Globals.
  unfold D.compute_view, ReactionCheck.compute_view.
  change (D.definition_of (checking_direct d parent lane subject) x = Some row) in Row.
  rewrite Row. change (D.definition_of d x = Some row) in Row. try rewrite Row.
  cbn [D.then_check]. rewrite Parent, checking_preserves_active_id.
  destruct (D.active_id d parent); [eapply checking_subject_resolution_exact; eassumption|reflexivity].
Qed.

Lemma prepare_checks_exact_rows s generation f :
  prepare s generation = Some f ->
  exists actor x row attachment,
    D.episode_at (direct s) generation = Some actor /\
    D.instance_of (direct s) actor = Some x /\
    D.definition_of (direct s) x = Some row /\
    ReactionCheck.attached_episode s actor = Some attachment /\
    D.parent_generation x = Some (parent_id f) /\
    D.episode_at (direct s) (parent_id f) = Some (physical_parent f) /\
    parent_id f = ReactionCheck.owner_generation attachment /\
    parent_id f <> generation /\
    checked_lane f = ReactionCheck.attached_service attachment /\
    checked_subject f = ReactionCheck.subject_generation attachment /\
    forallb (global_on (checked_lane f)) (D.requirements row) = true /\
    ReactionCheck.exact_required_subject row (checked_lane f) = true.
Proof.
  unfold prepare.
  destruct (D.episode_at (direct s) generation) as [actor|] eqn:Actor; cbn [D.then_check]; [|discriminate].
  destruct (D.instance_of (direct s) actor) as [x|] eqn:Instance; cbn [D.then_check]; [|discriminate].
  destruct (D.definition_of (direct s) x) as [row|] eqn:Decl; cbn [D.then_check]; [|discriminate].
  destruct (ReactionCheck.attached_episode s actor) as [attachment|] eqn:Attached; cbn [D.then_check]; [|discriminate].
  destruct (D.parent_generation x) as [parent|] eqn:Parent; cbn [D.then_check]; [|discriminate].
  destruct (D.episode_at (direct s) parent) as [physical|] eqn:Physical; cbn [D.then_check]; [|discriminate].
  intro Accepted. apply D.guarded_accept in Accepted as [Check ->].
  rewrite !andb_true_iff, negb_true_iff, Nat.eqb_eq, Nat.eqb_neq in Check.
  exists actor, x, row, attachment. cbn [parent_id physical_parent checked_lane checked_subject].
  destruct Check as [[[Known Distinct] Globals] SubjectRequired].
  repeat split; try reflexivity; try assumption; congruence.
Qed.

Definition framing d f := checking_direct d (parent_id f) (checked_lane f) (checked_subject f).

Theorem prepared_startup_preserves_actor_and_uses_reaction_current s generation f actor :
  prepare s generation = Some f ->
  D.episode_at (direct s) generation = Some actor ->
  D.episode_at (framing (direct s) f) generation = Some actor /\
  D.current (framing (direct s) f) actor = ReactionCheck.current s actor.
Proof.
  intros Ready Actor. apply prepare_checks_exact_rows in Ready.
  destruct Ready as (old & x & row & attachment & Eq & Instance & Decl & Edge & Parent & Physical &
    Provider & Different & Lane & Subject & Required & RequiredSubject).
  assert (old = actor) by congruence. subst old.
  split.
  - unfold framing. rewrite checking_lookup, Actor, (proj2 (Nat.eqb_neq _ _) Different). reflexivity.
  - unfold D.current, ReactionCheck.current. rewrite Edge.
    assert (D.instance_of (framing (direct s) f) actor = Some x) as SameInstance by exact Instance.
    rewrite SameInstance, Instance. unfold D.same_target, framing.
    pose proof (checking_compute_view_exact (direct s) x row (parent_id f) (physical_parent f)
      (checked_lane f) (checked_subject f) Parent Decl Physical Required) as Expected.
    rewrite Expected, Lane, Subject.
    destruct (ReactionCheck.compute_view (direct s) x
      (Some (ReactionCheck.attached_service attachment, ReactionCheck.subject_generation attachment))) as [view|];
      destruct (D.is_wanted x), (D.retire actor); try reflexivity;
      now destruct (D.eq_view (D.view actor) view).
Qed.

Lemma missing_required_subject_prevents_resolution d parent lane subject deps :
  existsb (fun dep => Nat.eqb (D.service dep) lane && negb (D.local dep) && negb (D.optional dep)) deps = true ->
  ReactionCheck.exported_binding d subject lane = false ->
  ReactionCheck.resolve_view d parent (Some (lane, subject)) deps = None.
Proof.
  induction deps as [|dep rest IH]; cbn [existsb ReactionCheck.resolve_view]; [discriminate|].
  intros Wanted Missing. apply orb_true_iff in Wanted as [Here|Later].
  - rewrite !andb_true_iff, Nat.eqb_eq, !negb_true_iff in Here. destruct Here as [[Lane _] Required].
    unfold ReactionCheck.resolve_one. now rewrite Lane, Nat.eqb_refl, Missing, Required.
  - specialize (IH Later Missing). rewrite IH.
    now destruct (ReactionCheck.resolve_one d parent (Some (lane, subject)) dep), (D.optional dep).
Qed.

Corollary a_current_startup_still_has_its_exact_live_subject s generation f actor :
  prepare s generation = Some f ->
  D.episode_at (direct s) generation = Some actor ->
  D.current (framing (direct s) f) actor = true ->
  ReactionCheck.exported_binding (direct s) (checked_subject f) (checked_lane f) = true.
Proof.
  intros Ready Actor Current.
  destruct (prepared_startup_preserves_actor_and_uses_reaction_current _ _ _ _ Ready Actor) as [_ Same].
  rewrite Same in Current. apply prepare_checks_exact_rows in Ready.
  destruct Ready as (old & x & row & attachment & At & Instance & Decl & Edge & Parent & Physical &
    Owner & Different & Lane & Subject & Globals & RequiredSubject).
  assert (old = actor) by congruence. subst old.
  destruct (ReactionCheck.exported_binding (direct s) (checked_subject f) (checked_lane f))
    eqn:Available; [reflexivity|].
  unfold ReactionCheck.current in Current. rewrite Edge, Instance in Current.
  rewrite <- Lane, <- Subject in Current.
  unfold ReactionCheck.compute_view in Current. rewrite Decl, Parent in Current.
  cbn [D.then_check] in Current.
  pose proof (missing_required_subject_prevents_resolution (direct s) (Some (parent_id f))
    (checked_lane f) (checked_subject f) (D.requirements row) RequiredSubject Available) as Missing.
  rewrite Missing in Current. destruct (D.active_id (direct s) (parent_id f));
    rewrite !andb_true_iff in Current; intuition discriminate.
Qed.

(** The checked Joined step may advance only its actual startup receipt.
    The output uses the same actor episode lookup, and restores the full
    original lexical parent row rather than exposing the temporary view. *)
Theorem accepted_startup_check_projects_joint_and_restores_parent s generation raw f after :
  prepare s generation = Some f ->
  check_startup s generation raw = Some after ->
  exists accepted,
    JointReplay.next (ReactionCheck.replace_direct (ReactionCheck.joined s) (framing (direct s) f)) raw = Some accepted /\
    D.episode_at (direct after) (parent_id f) = Some (physical_parent f) /\
    (forall query, query <> parent_id f -> D.episode_at (direct after) query = D.episode_at (JointReplay.direct accepted) query) /\
    startup_ledger (ReactionCheck.joined after) = startup_ledger accepted /\
    reservation_tokens (ReactionCheck.joined after) = reservation_tokens accepted /\
    snapshots (ReactionCheck.joined after) = snapshots accepted /\
    ReactionCheck.attachments after = ReactionCheck.attachments s.
Proof.
  intros Ready. unfold check_startup. rewrite Ready. cbn [D.then_check].
  fold (framing (direct s) f).
  destruct (JointReplay.next (ReactionCheck.replace_direct (ReactionCheck.joined s) (framing (direct s) f)) raw)
    as [accepted|] eqn:Checked; cbn [D.then_check]; [|discriminate].
  destruct (D.episode_at (JointReplay.direct accepted) (parent_id f)) as [checking|] eqn:At;
    cbn [D.then_check]; [|discriminate]. intros [= <-].
  exists accepted. split; [reflexivity|]. split.
  - change (D.episode_at (edit_episode (JointReplay.direct accepted) (parent_id f)
      (fun _ => physical_parent f)) (parent_id f) = Some (physical_parent f)).
    now rewrite edit_episode_lookup, At, Nat.eqb_refl.
  - split; [|repeat split; reflexivity]. intros query Other.
    change (D.episode_at (edit_episode (JointReplay.direct accepted) (parent_id f)
      (fun _ => physical_parent f)) query = D.episode_at (JointReplay.direct accepted) query).
    rewrite edit_episode_lookup. assert (Nat.eqb (parent_id f) query = false) by (apply Nat.eqb_neq; congruence).
    destruct (D.episode_at (JointReplay.direct accepted) query); cbn [option_map]; [now rewrite H|reflexivity].
Qed.
End ReactionStartup.

Print Assumptions ReactionStartup.checking_compute_view_exact.
Print Assumptions ReactionStartup.prepared_startup_preserves_actor_and_uses_reaction_current.
Print Assumptions ReactionStartup.a_current_startup_still_has_its_exact_live_subject.
Print Assumptions ReactionStartup.accepted_startup_check_projects_joint_and_restores_parent.
