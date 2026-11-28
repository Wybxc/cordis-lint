(** Checks trusted direct lifecycle observations. Declaration identity, host
    faults, callback choice, and startup completion enter as observations. *)
From Stdlib Require Import List Bool PeanoNat Permutation Lia.
Require Import ScopedSelection.
Import ListNotations.

Module DirectReplay.

Definition Map (A : Type) := list (nat * A).
Definition get {A} (table : Map A) id :=
  option_map snd (find (fun row => Nat.eqb id (fst row)) table).
Definition drop {A} (table : Map A) id :=
  filter (fun row => negb (Nat.eqb id (fst row))) table.
Definition put {A} (table : Map A) id value := (id, value) :: drop table id.
Definition has {A} (table : Map A) id :=
  match get table id with Some _ => true | None => false end.
Definition member id ids := existsb (Nat.eqb id) ids.
Definition unique_ids ids := Nat.eqb (length ids) (length (nodup Nat.eq_dec ids)).
Definition nonempty {A} (values : list A) :=
  match values with [] => false | _ :: _ => true end.
Definition equal_set a b := unique_ids a && unique_ids b && forallb (fun id => member id b) a
  && forallb (fun id => member id a) b.

Definition then_check {A B} (value : option A) (continue : A -> option B) :=
  match value with Some a => continue a | None => None end.
Definition guarded {A} (test : bool) (result : A) := if test then Some result else None.
Notation "'let?' x ':=' a 'in' b" :=
  (then_check a (fun x => b)) (at level 10, x name, a at level 100, b at level 200).
Notation "'guard' p 'return' q" :=
  (guarded p q) (at level 10, p at level 99, q at level 200).

Record Dependency := dependency { service : nat; local : bool; optional : bool }.
Record Declaration := declaration {
  max_effects : nat;
  requirements : list Dependency;
  provisions : Map (option nat);
  children : list nat
}.
Definition declaration_well_formed d :=
  unique_ids (map service (requirements d)) && unique_ids (map fst (provisions d)) && unique_ids (children d).

Definition View := Map nat.
Definition view_pair_eq (a b : nat * nat) : {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition view_eq_dec := list_eq_dec view_pair_eq.
Definition eq_view (actual expected : View) := if view_eq_dec actual expected then true else false.

Inductive Phase := Activating | Starting | Active | Draining | Cleaning.
Inductive EffectFrame := Fresh | ProvidedForStartup | Spent.
Inductive OwnedKind := Registry | Data | Synchronous | Startup.
Inductive RequestKind := Restart | Dispose.
Record Owned := owned { kind : OwnedKind; binding : option (nat * nat) }.

Record Instance := instance {
  component : nat;
  root_scope : option nat;
  parent_generation : option nat;
  is_wanted : bool;
  current_generation : option nat;
  failed_view : option View
}.
Record Episode := episode {
  owner_instance : nat;
  view : View;
  phase : Phase;
  remaining : nat;
  effect_frames : list EffectFrame;
  effect_failed : bool;
  staged : list nat;
  spawn_slot : nat;
  journal : Map Owned;
  claimed : option nat;
  retire : bool;
  startup_pending : bool
}.
Record Call := call {
  handler_owner : nat;
  registry_generation : nat;
  registration_token : nat;
  pins : list nat
}.
Record State := state {
  declarations : Map Declaration;
  instances : Map Instance;
  episodes : Map Episode;
  calls : Map Call;
  used_instances : list nat;
  used_generations : list nat;
  used_tokens : list nat;
  used_calls : list nat
}.
Definition initial := state [] [] [] [] [] [] [] [].

Definition with_instances s all := state (declarations s) all (episodes s) (calls s)
  (used_instances s) (used_generations s) (used_tokens s) (used_calls s).
Definition with_episodes s all := state (declarations s) (instances s) all (calls s)
  (used_instances s) (used_generations s) (used_tokens s) (used_calls s).
Definition with_calls s all := state (declarations s) (instances s) (episodes s) all
  (used_instances s) (used_generations s) (used_tokens s) (used_calls s).
Definition set_instance s i x := with_instances s (put (instances s) i x).
Definition set_episode s g e := with_episodes s (put (episodes s) g e).

Definition add_instance s i x :=
  state (declarations s) (put (instances s) i x) (episodes s) (calls s)
    (i :: used_instances s) (used_generations s) (used_tokens s) (used_calls s).
Definition add_episode s i g x e :=
  state (declarations s) (put (instances s) i x) (put (episodes s) g e) (calls s)
    (used_instances s) (g :: used_generations s) (used_tokens s) (used_calls s).
Definition add_token s g e t :=
  state (declarations s) (instances s) (put (episodes s) g e) (calls s)
    (used_instances s) (used_generations s) (t :: used_tokens s) (used_calls s).
Definition add_call s i invocation :=
  state (declarations s) (instances s) (episodes s) (put (calls s) i invocation)
    (used_instances s) (used_generations s) (used_tokens s) (i :: used_calls s).

Definition new_instance c root parent := instance c root parent true None None.
Definition instance_update x wanted generation failure :=
  instance (component x) (root_scope x) (parent_generation x) wanted generation failure.
Definition mark_unwanted x := instance_update x false (current_generation x) (failed_view x).

Definition new_episode i v budget := episode i v Activating budget [] false [] 0 [] None false false.
Definition set_phase e p pending := episode (owner_instance e) (view e) p (remaining e)
  (effect_frames e) (effect_failed e) (staged e) (spawn_slot e) (journal e) (claimed e) (retire e) pending.
Definition request_retire e := episode (owner_instance e) (view e) (phase e) (remaining e)
  (effect_frames e) (effect_failed e) (staged e) (spawn_slot e) (journal e) (claimed e) true (startup_pending e).
Definition debit e := episode (owner_instance e) (view e) (phase e) (pred (remaining e))
  (Fresh :: effect_frames e) (effect_failed e) (staged e) (spawn_slot e)
  (journal e) (claimed e) (retire e) (startup_pending e).
Definition finish_frame e rest successful := episode (owner_instance e) (view e) (phase e) (remaining e)
  rest (effect_failed e || negb successful) (staged e) (spawn_slot e)
  (journal e) (claimed e) (retire e) (startup_pending e).

(** A commit only changes the current frame. An inner call cannot spend its
    caller's authorization, even if it throws after beginning an effect. *)
Definition replace_frame e frame := frame :: tl (effect_frames e).
Definition provide e s (async : bool) := episode (owner_instance e) (view e) (phase e) (remaining e)
  (replace_frame e (if async then ProvidedForStartup else Spent)) (effect_failed e)
  (s :: staged e) (spawn_slot e) (journal e) (claimed e) (retire e) (startup_pending e).
Definition allocate_child e := episode (owner_instance e) (view e) (phase e) (remaining e)
  (replace_frame e Spent) (effect_failed e) (staged e) (S (spawn_slot e))
  (journal e) (claimed e) (retire e) (startup_pending e).
Definition push_owned e t item := episode (owner_instance e) (view e) (phase e) (remaining e)
  (replace_frame e Spent) (effect_failed e) (staged e) (spawn_slot e)
  ((t, item) :: journal e) (claimed e) (retire e) (startup_pending e).
Definition set_journal e items in_flight := episode (owner_instance e) (view e) (phase e)
  (remaining e) (effect_frames e) (effect_failed e) (staged e) (spawn_slot e)
  items in_flight (retire e) (startup_pending e).

Definition activating e := match phase e with Activating => true | _ => false end.
Definition starting e := match phase e with Starting => true | _ => false end.
Definition active e := match phase e with Active => true | _ => false end.
Definition open_phase e := match phase e with Draining | Cleaning => false | _ => true end.
Definition draining e := match phase e with Draining => true | _ => false end.
Definition cleaning e := match phase e with Cleaning => true | _ => false end.
Definition debited e := match effect_frames e with Fresh :: _ => true | _ => false end.
Definition frames_empty e := match effect_frames e with [] => true | _ => false end.
Definition spent frame := match frame with Spent => true | _ => false end.
Definition startup_kind item := match kind item with Startup => true | _ => false end.
Definition startup_owned e := existsb (fun row => startup_kind (snd row)) (journal e).
Definition can_own e item :=
  match effect_frames e with
  | Fresh :: _ => true
  | ProvidedForStartup :: _ => startup_kind item
  | _ => false
  end.
Definition no_claim e := match claimed e with None => true | Some _ => false end.

Definition definition_of s x := get (declarations s) (component x).
Definition episode_definition s e :=
  let? x := (get (instances s) (owner_instance e)) in definition_of s x.
Definition episode_at s g := get (episodes s) g.
Definition active_id s g :=
  match episode_at s g with Some e => active e | None => false end.
Definition active_option s bound :=
  match bound with Some g => if active_id s g then Some g else None | None => None end.

Definition candidate s name (row : nat * Episode) :=
  let '(g, e) := row in
  if active e && member name (staged e) then
    let? d := (episode_definition s e) in
    let? prio := (get (provisions d) name) in
    option_map (fun rank => (g, rank)) prio
  else None.
Definition candidates s name := flat_map (fun row =>
  match candidate s name row with Some contribution => [contribution] | None => [] end) (episodes s).
Definition select_export s name := ScopedSelection.unique (ScopedSelection.top (candidates s name)).

Definition instance_of s e := get (instances s) (owner_instance e).
Definition episode_parent s e :=
  let? x := (instance_of s e) in parent_generation x.
Definition private_here s e name :=
  member name (staged e) &&
  match episode_definition s e with
  | Some d => match get (provisions d) name with Some None => true | _ => false end
  | None => false
  end.

Fixpoint nearest_private s remaining_steps parent name :=
  match remaining_steps, parent with
  | S past, Some g =>
      let? e := (episode_at s g) in
      if private_here s e name then Some g else
      nearest_private s past (episode_parent s e) name
  | _, _ => None
  end.

Definition find_requirement s parent d :=
  active_option s
    (if local d then nearest_private s (length (instances s)) parent (service d)
     else match parent with
          | None => select_export s (service d)
          | Some g => let? e := (episode_at s g) in get (view e) (service d)
          end).

Fixpoint resolve_requirements s parent deps : option View :=
  match deps with
  | [] => Some []
  | d :: rest =>
      match find_requirement s parent d with
      | Some provider => option_map (cons (service d, provider)) (resolve_requirements s parent rest)
      | None => if optional d then resolve_requirements s parent rest else None
      end
  end.

Definition compute_view s x :=
  let? row := (definition_of s x) in
  let parent := parent_generation x in
  if match parent with Some g => active_id s g | None => true end then
    resolve_requirements s parent (requirements row)
  else None.

Definition same_target s x e :=
  is_wanted x &&
  match compute_view s x with Some expected => eq_view (view e) expected | None => false end.
Definition current s e :=
  match instance_of s e with
  | Some x => same_target s x e && negb (retire e)
  | None => false
  end.
Definition no_fault x := match failed_view x with Some _ => false | None => true end.
Definition new_attempt x target :=
  is_wanted x &&
  match current_generation x, failed_view x with
  | None, None => true
  | None, Some failed => negb (eq_view failed target)
  | Some _, _ => false
  end.
Definition fault_free s e :=
  match instance_of s e with Some x => no_fault x | None => false end.
Definition may_effect s e := activating e && fault_free s e.
Definition completed_provisions s e :=
  match episode_definition s e with
  | Some d => forallb (fun row => member (fst row) (staged e)) (provisions d)
  | None => false
  end.
Definition valid_finish_stage s e :=
  current s e && fault_free s e && completed_provisions s e &&
  (frames_empty e && negb (effect_failed e)).

Definition owns_root s slot :=
  existsb (fun row =>
    match root_scope (snd row) with Some root => Nat.eqb slot root | None => false end)
    (instances s).

Definition child_instances s generation :=
  filter (fun row =>
    match parent_generation (snd row) with Some parent => Nat.eqb generation parent | None => false end)
    (instances s).
Definition child_episodes s generation :=
  flat_map (fun row =>
    match current_generation (snd row) with Some g => [g] | None => [] end)
    (child_instances s generation).

Fixpoint closing_tree s fuel g :=
  match fuel with
  | 0 => []
  | S smaller =>
      match episode_at s g with
      | Some e =>
          if open_phase e then
            g :: flat_map (fun child => closing_tree s smaller child) (child_episodes s g)
          else []
      | None => []
      end
  end.

Definition reason_to_close s e :=
  retire e || negb (fault_free s e) || negb (current s e).

Definition close_batch s generations :=
  let updated_episodes := map (fun '(g, e) =>
    (g, if member g generations then set_phase e Draining (startup_pending e) else e)) (episodes s) in
  let updated_instances := map (fun '(i, x) =>
    (i, match parent_generation x with
        | Some g => if member g generations then mark_unwanted x else x
        | None => x
        end)) (instances s) in
  with_instances (with_episodes s updated_episodes) updated_instances.

Definition bound_write e actor target :=
  let '(name, provider) := target in
  (Nat.eqb provider actor && member name (staged e)) ||
  match get (view e) name with Some g => Nat.eqb provider g | None => false end.
Definition valid_owned e actor item :=
  match kind item, binding item with
  | Registry, Some target | Data, Some target => bound_write e actor target
  | Synchronous, None | Startup, None => true
  | _, _ => false
  end.

Definition bound_registration e token provider :=
  match get (journal e) token with
  | Some item => match kind item, binding item with
                 | Registry, Some (_, g) => Nat.eqb provider g
                 | _, _ => false
                 end
  | None => false
  end.

Fixpoint lineage s fuel g :=
  match fuel with
  | 0 => []
  | S smaller =>
      g :: match episode_at s g with
           | Some e => match episode_parent s e with
                       | Some parent => lineage s smaller parent
                       | None => []
                       end
           | None => []
           end
  end.

Definition call_pins s owner provider e :=
  let inherited := filter (fun row => negb (member (fst row) (staged e))) (view e) in
  nodup Nat.eq_dec
    (flat_map (fun g => lineage s (S (length (instances s))) g) (owner :: provider :: map snd inherited)).

Definition dependent_held s g :=
  existsb (fun row => member g (map snd (view (snd row)))) (episodes s).
Definition invocation_held s g :=
  existsb (fun row => member g (pins (snd row))) (calls s).
Definition clean_ready s g e :=
  draining e && negb (startup_pending e) && no_claim e &&
  negb (dependent_held s g) && negb (invocation_held s g) &&
  negb (nonempty (child_instances s g)).
Definition journal_empty e := negb (nonempty (journal e)) && no_claim e.
Definition both_empty e := journal_empty e && negb (startup_pending e).

Inductive Command :=
| Declare (component : nat) (row : Declaration)
| Root (instance component root : nat)
| Request (instance : nat) (request : RequestKind)
| Begin (instance generation : nat) (captured : View)
| Effect (generation : nat)
| EffectEnd (generation : nat) (successful : bool)
| Provide (generation service : nat) (async : bool)
| Spawn (generation instance component slot : nat)
| Own (generation token : nat) (item : Owned)
| Fault (generation : nat)
| StartingEvent (generation : nat)
| StartupDone (generation : nat)
| Publish (generation : nat)
| Close (generation : nat) (newly_closed : list nat)
| CallEvent (invocation owner registry registration : nat) (captured : list nat)
| Ack (invocation : nat)
| Clean (generation : nat)
| Claim (generation token : nat)
| Undo (generation token : nat)
| Finish (generation : nat)
| Remove (instance : nat).

Definition declare s c d :=
  guard (negb (has (declarations s) c) && declaration_well_formed d) return
  state (put (declarations s) c d) (instances s) (episodes s) (calls s)
    (used_instances s) (used_generations s) (used_tokens s) (used_calls s).

Definition install s i c slot :=
  guard (has (declarations s) c && negb (member i (used_instances s)) && negb (owns_root s slot))
    return add_instance s i (new_instance c (Some slot) None).

Definition request s i which :=
  let? x := (get (instances s) i) in
  let? root := (root_scope x) in
  if is_wanted x then
    match which with
    | Dispose => Some (set_instance s i (mark_unwanted x))
    | Restart =>
        let cleared := set_instance s i (instance_update x true (current_generation x) None) in
        match current_generation x with
        | None => Some cleared
        | Some g =>
            let? e := (episode_at s g) in
            Some (if open_phase e then set_episode cleared g (request_retire e) else cleared)
        end
    end
  else None.

Definition begin_generation s i g captured :=
  let? x := (get (instances s) i) in
  let? d := (definition_of s x) in
  let? expected := (compute_view s x) in
  guard (negb (member g (used_generations s)) && new_attempt x expected && eq_view captured expected)
    return add_episode s i g (instance_update x true (Some g) None) (new_episode i expected (max_effects d)).

Definition charge_effect s g e :=
  guard (may_effect s e && (0 <? remaining e) && negb (effect_failed e))
    return set_episode s g (debit e).

Definition end_effect s g e successful :=
  match effect_frames e with
  | [] => None
  | frame :: rest =>
      guard (may_effect s e && (negb successful || spent frame))
        return set_episode s g (finish_frame e rest successful)
  end.

Definition stage_provision s g e name async :=
  let? d := (episode_definition s e) in
  guard (may_effect s e && debited e && has (provisions d) name && negb (member name (staged e)))
    return set_episode s g (provide e name async).

Definition spawn_child s g e i c slot :=
  let? d := (episode_definition s e) in
  guard (may_effect s e && debited e && member c (children d) && has (declarations s) c &&
    negb (member i (used_instances s)) && Nat.eqb slot (spawn_slot e)) return
    add_instance (set_episode s g (allocate_child e)) i (new_instance c None (Some g)).

Definition own_entry s g e token item :=
  guard (may_effect s e && can_own e item && negb (member token (used_tokens s)) && valid_owned e g item)
    return add_token s g (push_owned e token item) token.

Definition note_fault s e :=
  let? x := (instance_of s e) in
  guard ((activating e || (starting e && current s e)) && no_fault x && frames_empty e)
    return set_instance s (owner_instance e)
      (instance_update x (is_wanted x) (current_generation x) (Some (view e))).

Definition mark_starting s g e :=
  guard (activating e && valid_finish_stage s e && startup_owned e)
    return set_episode s g (set_phase e Starting true).

Definition mark_startup_done s g e :=
  guard (startup_pending e && negb (cleaning e))
    return set_episode s g (set_phase e (phase e) false).

Definition publish_generation s g e :=
  guard ((starting e || (activating e && negb (startup_owned e))) && valid_finish_stage s e && negb (startup_pending e))
    return set_episode s g (set_phase e Active (startup_pending e)).

Definition close_generation s g e reported :=
  let expected := closing_tree s (S (length (instances s))) g in
  guard (open_phase e && reason_to_close s e && equal_set reported expected)
    return close_batch s expected.

Definition admit_call s i owner provider token reported :=
  let? e := (episode_at s owner) in
  let expected := call_pins s owner provider e in
  guard (negb (member i (used_calls s)) && bound_registration e token provider &&
    forallb (active_id s) expected && equal_set reported expected)
    return add_call s i (call owner provider token expected).

Definition cleanup s g e := guard (clean_ready s g e) return set_episode s g (set_phase e Cleaning false).

Definition claim_entry s g e token :=
  match journal e with
  | (head, _) :: rest =>
      guard (cleaning e && no_claim e && Nat.eqb token head)
        return set_episode s g (set_journal e rest (Some token))
  | [] => None
  end.

Definition complete_undo s g e token :=
  let? head := (claimed e) in
  guard (cleaning e && Nat.eqb token head) return set_episode s g (set_journal e (journal e) None).

Definition finish s g e :=
  let? x := (instance_of s e) in
  guard (cleaning e && both_empty e && negb (dependent_held s g) &&
    negb (invocation_held s g) && negb (nonempty (child_instances s g))) return
  set_instance (with_episodes s (drop (episodes s) g)) (owner_instance e)
    (instance_update x (is_wanted x) None (failed_view x)).

Definition remove s i :=
  let? x := (get (instances s) i) in
  guard (negb (is_wanted x) && match current_generation x with None => true | Some _ => false end)
    return with_instances s (drop (instances s) i).

Definition next s command :=
  match command with
  | Declare c d => declare s c d
  | Root i c root => install s i c root
  | Request i which => request s i which
  | Begin i g captured => begin_generation s i g captured
  | Effect g => let? e := (episode_at s g) in charge_effect s g e
  | EffectEnd g successful => let? e := (episode_at s g) in end_effect s g e successful
  | Provide g name async => let? e := (episode_at s g) in stage_provision s g e name async
  | Spawn g i c slot => let? e := (episode_at s g) in spawn_child s g e i c slot
  | Own g token item => let? e := (episode_at s g) in own_entry s g e token item
  | Fault g => let? e := (episode_at s g) in note_fault s e
  | StartingEvent g => let? e := (episode_at s g) in mark_starting s g e
  | StartupDone g => let? e := (episode_at s g) in mark_startup_done s g e
  | Publish g => let? e := (episode_at s g) in publish_generation s g e
  | Close g reported => let? e := (episode_at s g) in close_generation s g e reported
  | CallEvent i owner provider token reported => admit_call s i owner provider token reported
  | Ack i => guard (has (calls s) i) return with_calls s (drop (calls s) i)
  | Clean g => let? e := (episode_at s g) in cleanup s g e
  | Claim g token => let? e := (episode_at s g) in claim_entry s g e token
  | Undo g token => let? e := (episode_at s g) in complete_undo s g e token
  | Finish g => let? e := (episode_at s g) in finish s g e
  | Remove i => remove s i
  end.

Definition replay_one s command :=
  match next s command with
  | Some after => (true, after)
  | None => (false, s)
  end.

Lemma guarded_accept {A} test (result after : A) :
  guarded test result = Some after -> test = true /\ after = result.
Proof. unfold guarded. destruct test; intuition congruence. Qed.

Lemma get_put_same {A} (rows : Map A) i value : get (put rows i value) i = Some value.
Proof. unfold get, put. cbn [find fst]. now rewrite Nat.eqb_refl. Qed.

Lemma member_spec id ids : member id ids = true <-> In id ids.
Proof.
  unfold member; rewrite existsb_exists. split.
  - intros (n & InList & Equal). now apply Nat.eqb_eq in Equal as ->.
  - intros InList. exists id; rewrite Nat.eqb_refl; auto.
Qed.

Lemma member_false_spec id ids : member id ids = false <-> ~ In id ids.
Proof.
  destruct (member id ids) eqn:Test.
  - apply member_spec in Test. intuition discriminate.
  - split; [|reflexivity]. intros _ InList. apply member_spec in InList; congruence.
Qed.

Lemma eq_view_spec v expected : eq_view v expected = true <-> v = expected.
Proof. unfold eq_view. destruct (view_eq_dec v expected); intuition discriminate. Qed.

Lemma nodup_length_bound (xs : list nat) : length (nodup Nat.eq_dec xs) <= length xs.
Proof.
  induction xs as [|x rest IH]; cbn [nodup]; [lia|].
  destruct (in_dec Nat.eq_dec x rest); cbn; lia.
Qed.

Lemma unique_ids_spec xs : unique_ids xs = true <-> NoDup xs.
Proof.
  unfold unique_ids. rewrite Nat.eqb_eq.
  induction xs as [|x rest IH]; cbn [nodup length]; [split; constructor|].
  destruct (in_dec Nat.eq_dec x rest) as [Duplicate|New].
  - split; [pose proof (nodup_length_bound rest); lia|].
    intros NoDupList. inversion NoDupList; contradiction.
  - split.
    + intros Same; injection Same as Same. constructor; [exact New|now apply IH].
    + intros NoDupList; inversion NoDupList; cbn [length]; f_equal; now apply (proj2 IH).
Qed.

Lemma equal_set_spec left right :
  equal_set left right = true <-> NoDup left /\ NoDup right /\ Permutation left right.
Proof.
  unfold equal_set. rewrite !andb_true_iff, !unique_ids_spec, !forallb_forall.
  split.
  - intros [[[Left Right] LR] RL]. repeat split; try assumption.
    apply NoDup_Permutation; try assumption.
    intros x; split; intros InList.
    + now apply (proj1 (member_spec _ _)), LR.
    + now apply (proj1 (member_spec _ _)), RL.
  - intros (Left & Right & Order). repeat split; try assumption.
    + intros x InLeft; apply member_spec; exact (Permutation_in x Order InLeft).
    + intros x InRight; apply member_spec; exact (Permutation_in x (Permutation_sym Order) InRight).
Qed.

Theorem selected_export_is_upstream_top_policy s service :
  select_export s service = ScopedSelection.unique (snd (ScopedSelection.one_pass (candidates s service))).
Proof. unfold select_export; rewrite ScopedSelection.one_pass_agrees_with_fold_filter. reflexivity. Qed.

Theorem begin_uses_recomputed_view s after instance_id g captured :
  next s (Begin instance_id g captured) = Some after ->
  exists x d, get (instances s) instance_id = Some x /\ definition_of s x = Some d /\
    compute_view s x = Some captured /\ ~ In g (used_generations s) /\
    get (episodes after) g = Some (new_episode instance_id captured (max_effects d)).
Proof.
  cbn [next]. unfold begin_generation.
  destruct (get (instances s) instance_id) as [x|] eqn:At; cbn [then_check]; [|discriminate].
  destruct (definition_of s x) as [row|] eqn:Declared; cbn [then_check]; [|discriminate].
  destruct (compute_view s x) as [expected|] eqn:Resolved; cbn [then_check]; [|discriminate].
  intros Checked. apply guarded_accept in Checked as [Guard ->].
  rewrite !andb_true_iff, negb_true_iff, member_false_spec, eq_view_spec in Guard.
  destruct Guard as [[Fresh _] ->].
  exists x, row. repeat split; try assumption.
  cbn [add_episode episodes]. apply get_put_same.
Qed.

Theorem publish_requires_complete_current_view s g after :
  next s (Publish g) = Some after ->
  exists e x d, episode_at s g = Some e /\ instance_of s e = Some x /\ definition_of s x = Some d /\
    compute_view s x = Some (view e) /\ is_wanted x = true /\ startup_pending e = false /\
    (forall key priority, In (key, priority) (provisions d) -> In key (staged e)).
Proof.
  cbn [next]. destruct (episode_at s g) as [e|] eqn:At; cbn [then_check]; [|discriminate].
  unfold publish_generation. intros Published. apply guarded_accept in Published as [Guard _].
  rewrite !andb_true_iff, negb_true_iff in Guard. destruct Guard as [[_ Valid] Done].
  unfold valid_finish_stage in Valid.
  rewrite !andb_true_iff in Valid. destruct Valid as [[[Current _] Provided] _].
  unfold current in Current.
  destruct (instance_of s e) as [x|] eqn:Found; [|discriminate].
  unfold same_target in Current.
  rewrite !andb_true_iff in Current. destruct Current as [[Wanted Resolved] _].
  destruct (compute_view s x) as [expected|] eqn:ResolvedView; [|discriminate].
  apply eq_view_spec in Resolved; subst expected.
  unfold completed_provisions, episode_definition in Provided.
  unfold instance_of in Found. rewrite Found in Provided. cbn [then_check] in Provided.
  destruct (definition_of s x) as [d|] eqn:Declared; [|discriminate].
  exists e, x, d. repeat split; try assumption.
  rewrite forallb_forall in Provided. intros key priority HasKey.
  apply member_spec. exact (Provided (key, priority) HasKey).
Qed.

Theorem atomic_close_checks_exact_tree s after g reported :
  next s (Close g reported) = Some after ->
  Permutation reported (closing_tree s (S (length (instances s))) g) /\
  after = close_batch s (closing_tree s (S (length (instances s))) g).
Proof.
  cbn [next]. destruct (episode_at s g) as [e|]; cbn [then_check]; [|discriminate].
  unfold close_generation. intros Closed.
  apply guarded_accept in Closed as [Guard ->].
  rewrite !andb_true_iff in Guard. destruct Guard as [_ Domain].
  apply equal_set_spec in Domain. tauto.
Qed.

Theorem registered_call_has_exact_live_pins s after id owner provider token captured :
  next s (CallEvent id owner provider token captured) = Some after ->
  exists e, episode_at s owner = Some e /\ bound_registration e token provider = true /\
    Permutation captured (call_pins s owner provider e) /\
    (forall g, In g captured -> active_id s g = true) /\
    get (calls after) id = Some (call owner provider token (call_pins s owner provider e)).
Proof.
  cbn [next]. unfold admit_call.
  destruct (episode_at s owner) as [e|] eqn:At; cbn [then_check]; [|discriminate].
  intros Accepted. apply guarded_accept in Accepted as [Guard ->].
  rewrite !andb_true_iff in Guard. destruct Guard as [[[_ Registration] Active] Exact].
  apply equal_set_spec in Exact as (_ & _ & Pins).
  rewrite forallb_forall in Active.
  exists e. repeat split; try assumption.
  - intros g Pinned. apply Active. exact (Permutation_in g Pins Pinned).
  - cbn [add_call calls]. apply get_put_same.
Qed.

Definition direct_dependent s g :=
  exists id e, In (id, e) (episodes s) /\ In g (map snd (view e)).
Definition direct_invocation_holder s g :=
  exists id invocation, In (id, invocation) (calls s) /\ In g (pins invocation).

Lemma dependent_spec s g : dependent_held s g = true <-> direct_dependent s g.
Proof.
  unfold direct_dependent, dependent_held; rewrite existsb_exists.
  split.
  - intros ([id e] & Row & Found). apply member_spec in Found. eauto.
  - intros (id & e & Row & HasGeneration). exists (id, e).
    split; [assumption|now apply member_spec].
Qed.

Lemma invocation_spec s g : invocation_held s g = true <-> direct_invocation_holder s g.
Proof.
  unfold direct_invocation_holder, invocation_held; rewrite existsb_exists.
  split.
  - intros ([id invocation] & Row & Found). apply member_spec in Found. eauto.
  - intros (id & invocation & Row & HasGeneration). exists (id, invocation).
    split; [assumption|now apply member_spec].
Qed.

Theorem clean_requires_quiescent_holders s after g :
  next s (Clean g) = Some after ->
  exists e, episode_at s g = Some e /\ phase e = Draining /\ startup_pending e = false /\
    ~ direct_dependent s g /\ ~ direct_invocation_holder s g /\ child_instances s g = [].
Proof.
  cbn [next]. destruct (episode_at s g) as [e|] eqn:At; cbn [then_check]; [|discriminate].
  unfold cleanup, clean_ready. intros Accepted. apply guarded_accept in Accepted as [Guard _].
  rewrite !andb_true_iff, !negb_true_iff in Guard.
  destruct Guard as [[[[[DrainingPhase Pending] _] Dependents] Invocations] Children].
  exists e. repeat split; try assumption.
  - unfold draining in DrainingPhase. destruct (phase e); congruence.
  - intros Held; apply dependent_spec in Held; congruence.
  - intros Held; apply invocation_spec in Held; congruence.
  - unfold nonempty in Children; now destruct (child_instances s g).
Qed.

Theorem cleanup_claims_exact_journal_head s after g token :
  next s (Claim g token) = Some after ->
  exists before item rest, episode_at s g = Some before /\ phase before = Cleaning /\
    claimed before = None /\ journal before = (token, item) :: rest /\
    episode_at after g = Some (set_journal before rest (Some token)).
Proof.
  cbn [next]. destruct (episode_at s g) as [e|] eqn:At; cbn [then_check]; [|discriminate].
  unfold claim_entry. destruct (journal e) as [|[head item] rest] eqn:Head; [discriminate|].
  intros Accepted. apply guarded_accept in Accepted as [Guard ->].
  rewrite !andb_true_iff, Nat.eqb_eq in Guard. destruct Guard as [[CleaningPhase Free] ->].
  exists e, item, rest. repeat split; try assumption.
  - unfold cleaning in CleaningPhase. destruct (phase e); congruence.
  - unfold no_claim in Free. now destruct (claimed e).
  - unfold episode_at, set_episode; cbn [with_episodes episodes]. apply get_put_same.
Qed.

Theorem undo_completes_exact_claim s after g token :
  next s (Undo g token) = Some after ->
  exists e, episode_at s g = Some e /\ phase e = Cleaning /\ claimed e = Some token /\
    episode_at after g = Some (set_journal e (journal e) None).
Proof.
  cbn [next]. destruct (episode_at s g) as [e|] eqn:At; cbn [then_check]; [|discriminate].
  unfold complete_undo. destruct (claimed e) as [head|] eqn:Claimed; cbn [then_check]; [|discriminate].
  intros Accepted. apply guarded_accept in Accepted as [Guard ->].
  rewrite andb_true_iff, Nat.eqb_eq in Guard. destruct Guard as [CleaningPhase ->].
  exists e. repeat split; try assumption.
  - unfold cleaning in CleaningPhase. destruct (phase e); congruence.
  - unfold episode_at, set_episode; cbn [with_episodes episodes]. apply get_put_same.
Qed.

Definition owns_exact_binding e actor item : Prop :=
  match kind item, binding item with
  | Registry, Some (name, provider) | Data, Some (name, provider) =>
      (provider = actor /\ In name (staged e)) \/ get (view e) name = Some provider
  | Synchronous, None | Startup, None => True
  | _, _ => False
  end.

Lemma exact_binding_spec e actor item :
  valid_owned e actor item = true <-> owns_exact_binding e actor item.
Proof.
  destruct item as [which [[name provider]|]]; destruct which;
    cbn [valid_owned owns_exact_binding kind binding]; try solve [intuition discriminate].
  all: unfold bound_write; rewrite orb_true_iff, andb_true_iff, Nat.eqb_eq, member_spec.
  all: destruct (get (view e) name); try rewrite Nat.eqb_eq; intuition congruence.
Qed.

Theorem own_records_exact_binding_and_fresh_token s after g token item :
  next s (Own g token item) = Some after ->
  exists before, episode_at s g = Some before /\ ~ In token (used_tokens s) /\
    owns_exact_binding before g item /\
    episode_at after g = Some (push_owned before token item).
Proof.
  cbn [next]. destruct (episode_at s g) as [e|] eqn:At; cbn [then_check]; [|discriminate].
  unfold own_entry. intros Accepted.
  apply guarded_accept in Accepted as [Guard ->].
  rewrite !andb_true_iff, negb_true_iff, member_false_spec, exact_binding_spec in Guard.
  destruct Guard as [[[_ _] Fresh] Bound].
  exists e. repeat split; try assumption.
  unfold episode_at; cbn [add_token episodes]. apply get_put_same.
Qed.

Lemma get_drop_same {A} (rows : Map A) g : get (drop rows g) g = None.
Proof.
  unfold get, drop. induction rows as [|[n value] tail IH]; cbn [filter fst]; [reflexivity|].
  destruct (Nat.eqb g n) eqn:Key; cbn [negb find fst]; [exact IH|].
  now rewrite Key.
Qed.

Theorem finish_removes_only_unheld_empty_generation s after g :
  next s (Finish g) = Some after ->
  exists e, episode_at s g = Some e /\ phase e = Cleaning /\
    journal e = [] /\ claimed e = None /\ startup_pending e = false /\
    ~ direct_dependent s g /\ ~ direct_invocation_holder s g /\
    child_instances s g = [] /\ episode_at after g = None.
Proof.
  cbn [next]. destruct (episode_at s g) as [e|] eqn:At; cbn [then_check]; [|discriminate].
  unfold finish. destruct (instance_of s e) as [x|]; cbn [then_check]; [|discriminate].
  intros Accepted. apply guarded_accept in Accepted as [Guard ->].
  unfold both_empty, journal_empty in Guard.
  rewrite !andb_true_iff, !negb_true_iff in Guard.
  destruct Guard as [[[[Clean [[Items Claim] Pending]] Dependent] Invocation] Children].
  exists e. repeat split; try assumption.
  - unfold cleaning in Clean. destruct (phase e); congruence.
  - unfold nonempty in Items. now destruct (journal e).
  - unfold no_claim in Claim. now destruct (claimed e).
  - intros Held. apply dependent_spec in Held. congruence.
  - intros Held. apply invocation_spec in Held. congruence.
  - unfold nonempty in Children. now destruct (child_instances s g).
  - unfold episode_at, set_instance. cbn [with_instances with_episodes episodes]. apply get_drop_same.
Qed.

Theorem effect_pushes_fresh_frame s after g :
  next s (Effect g) = Some after ->
  exists before current, episode_at s g = Some before /\ episode_at after g = Some current /\
    0 < remaining before /\ effect_failed before = false /\
    remaining current = pred (remaining before) /\
    effect_frames current = Fresh :: effect_frames before.
Proof.
  cbn [next]. destruct (episode_at s g) as [before|] eqn:At; cbn [then_check]; [|discriminate].
  unfold charge_effect. intros Accepted.
  apply guarded_accept in Accepted as [Guard ->].
  rewrite !andb_true_iff, Nat.ltb_lt, negb_true_iff in Guard.
  destruct Guard as [[_ Budget] Healthy].
  exists before, (debit before). repeat split; try assumption.
  unfold episode_at, set_episode. cbn [with_episodes episodes]. apply get_put_same.
Qed.

Theorem effect_end_restores_parent_frame s after g successful :
  next s (EffectEnd g successful) = Some after ->
  exists before current frame rest,
    episode_at s g = Some before /\ episode_at after g = Some current /\
    effect_frames before = frame :: rest /\ effect_frames current = rest /\
    (successful = true -> frame = Spent) /\
    (successful = false -> effect_failed current = true).
Proof.
  cbn [next]. destruct (episode_at s g) as [before|] eqn:At; cbn [then_check]; [|discriminate].
  unfold end_effect. destruct (effect_frames before) as [|frame rest] eqn:Stack; [discriminate|].
  intros Accepted. apply guarded_accept in Accepted as [Guard ->].
  rewrite andb_true_iff in Guard. destruct Guard as [_ Finished].
  exists before, (finish_frame before rest successful), frame, rest.
  repeat split; try assumption.
  - unfold episode_at, set_episode. cbn [with_episodes episodes]. apply get_put_same.
  - intros ->. cbn [negb orb] in Finished.
    unfold spent in Finished. destruct frame; congruence.
  - intros ->. cbn [finish_frame effect_failed negb]. apply orb_true_r.
Qed.

Corollary owned_commit_changes_only_innermost_frame s after g token item :
  next s (Own g token item) = Some after ->
  exists before current, episode_at s g = Some before /\ episode_at after g = Some current /\
    effect_frames current = Spent :: tl (effect_frames before).
Proof.
  intros Accepted. apply own_records_exact_binding_and_fresh_token in Accepted as (before & At & _ & _ & After).
  exists before, (push_owned before token item). auto.
Qed.

Theorem publication_requires_successful_unwind s after g :
  next s (Publish g) = Some after ->
  exists before, episode_at s g = Some before /\ effect_frames before = [] /\ effect_failed before = false.
Proof.
  cbn [next]. destruct (episode_at s g) as [before|] eqn:At; cbn [then_check]; [|discriminate].
  unfold publish_generation, valid_finish_stage. intros Accepted.
  apply guarded_accept in Accepted as [Guard _].
  rewrite !andb_true_iff, !negb_true_iff in Guard.
  destruct Guard as [[_ [_ [Empty Healthy]]] _].
  exists before. split; [reflexivity|]. split; [|assumption].
  unfold frames_empty in Empty. now destruct (effect_frames before).
Qed.

End DirectReplay.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "direct_reference.ml" DirectReplay.initial DirectReplay.replay_one.
