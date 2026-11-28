(** Typed atoms model normalized primitive identities and issued opaque
    references. A key is either one atom or an ordered finite array of keys. *)
From Stdlib Require Import List PeanoNat Bool Lia Permutation.
From Cordis Require Import Service Listeners Contrib ContribConf.
Import ListNotations.

Module StructuralKey.

Inductive Atom :=
| StringAtom (text : nat)
| NumberAtom (normalized_number : nat)
| BooleanAtom (value : bool)
| BigIntAtom (integer : nat)
| NullAtom
| IdentityAtom (identity : nat).

#[local] Set Warnings "-register-all".
Inductive Key := Primitive (atom : Atom) | ArrayKey (children : list Key).
Inductive Token := AtomToken (atom : Atom) | OpenArray | CloseArray.

Fixpoint encode (key : Key) : list Token :=
  match key with
  | Primitive atom => [AtomToken atom]
  | ArrayKey children => OpenArray :: flat_map (fun child => encode child) children ++ [CloseArray]
  end.

Definition children_encoding := flat_map encode.

Lemma encode_nonempty key : 0 < length (encode key).
Proof. destruct key; cbn; lia. Qed.

Fixpoint decode (fuel : nat) (tokens : list Token) {struct fuel} :
    option (Key * list Token) :=
  match fuel with
  | 0 => None
  | S smaller =>
      match tokens with
      | AtomToken atom :: rest => Some (Primitive atom, rest)
      | OpenArray :: rest =>
          option_map (fun '(children, tail) => (ArrayKey children, tail))
            (decode_children smaller rest)
      | _ => None
      end
  end
with decode_children (fuel : nat) (tokens : list Token) {struct fuel} :
    option (list Key * list Token) :=
  match fuel with
  | 0 => None
  | S smaller =>
      match decode smaller tokens with
      | Some (child, rest) =>
          option_map (fun '(children, tail) => (child :: children, tail))
            (decode_children smaller rest)
      | None =>
          match tokens with CloseArray :: tail => Some ([], tail) | _ => None end
      end
  end.

Lemma decode_close fuel tail : decode fuel (CloseArray :: tail) = None.
Proof. now destruct fuel. Qed.

Lemma decode_prefix fuel :
  (forall key tail, length (encode key) <= fuel ->
    decode fuel (encode key ++ tail) = Some (key, tail)) /\
  (forall children tail, S (length (children_encoding children)) <= fuel ->
    decode_children fuel (children_encoding children ++ CloseArray :: tail) = Some (children, tail)).
Proof.
  induction fuel as [|fuel [KeyIH ArrayIH]].
  - split.
    + intros key tail Size. pose proof (encode_nonempty key). lia.
    + intros children tail Size. lia.
  - split.
    + intros [atom|children] tail Size; [reflexivity|].
      change (S (length (children_encoding children ++ [CloseArray])) <= S fuel) in Size.
      rewrite length_app in Size. simpl length in Size.
      change (option_map (fun '(children, rest) => (ArrayKey children, rest))
        (decode_children fuel ((children_encoding children ++ [CloseArray]) ++ tail))
        = Some (ArrayKey children, tail)).
      rewrite <- app_assoc. cbn [app].
      rewrite (ArrayIH children tail) by lia. reflexivity.
    + intros [|child children] tail Size.
      * change (decode_children (S fuel) (CloseArray :: tail) = Some ([], tail)).
        cbn [decode_children]. now rewrite decode_close.
      * change (S (length (encode child ++ children_encoding children)) <= S fuel) in Size.
        rewrite length_app in Size.
        pose proof (encode_nonempty child) as Nonempty.
        change (decode_children (S fuel) ((encode child ++ children_encoding children) ++ CloseArray :: tail)
          = Some (child :: children, tail)).
        rewrite <- app_assoc.
        cbn [decode_children].
        rewrite (KeyIH child (children_encoding children ++ CloseArray :: tail)) by lia.
        rewrite (ArrayIH children tail) by lia. reflexivity.
Qed.

Theorem encoding_injective left right :
  encode left = encode right -> left = right.
Proof.
  intros Same. set (fuel := length (encode right)).
  pose proof (proj1 (decode_prefix fuel) left [] ltac:(unfold fuel; rewrite Same; reflexivity)) as Left.
  pose proof (proj1 (decode_prefix fuel) right [] (le_n _)) as Right.
  rewrite Same, Right in Left. congruence.
Qed.

Theorem encoding_preserves_equality left right :
  encode left = encode right <-> left = right.
Proof. split; [apply encoding_injective|now intros ->]. Qed.

Definition method_path identity key := encode (ArrayKey [Primitive (IdentityAtom identity); key]).
Definition multicast_path identity := encode (Primitive (IdentityAtom identity)).

Theorem method_path_equality left_method right_method left_key right_key :
  method_path left_method left_key = method_path right_method right_key <->
  left_method = right_method /\ left_key = right_key.
Proof.
  split.
  - unfold method_path. intros Same. apply encoding_injective in Same.
    now injection Same as -> ->.
  - now intros [-> ->].
Qed.

Theorem distinct_boxed_namespaces_are_disjoint left right left_key right_key :
  left <> right -> method_path left left_key <> method_path right right_key.
Proof. intros Distinct Equal. apply method_path_equality in Equal as [Equal _]. contradiction. Qed.

Theorem method_path_disjoint_from_multicast method key multicast :
  method_path method key <> multicast_path multicast.
Proof. discriminate. Qed.

Inductive MemberNamespace := SelectedMember (identity : nat) | MulticastMember (identity : nat) | OtherPath.

(** This classifier keeps boxed namespaces and bare multicast atoms
    in separate coordinates. A legacy registry can use a reserved boxed
    identity distinct from every selected member. *)
Definition member_namespace path :=
  match path with
  | OpenArray :: AtomToken (IdentityAtom identity) :: _ => SelectedMember identity
  | [AtomToken (IdentityAtom identity)] => MulticastMember identity
  | _ => OtherPath
  end.

Lemma method_path_has_exact_namespace identity key :
  member_namespace (method_path identity key) = SelectedMember identity.
Proof. reflexivity. Qed.

Lemma multicast_path_has_exact_namespace identity :
  member_namespace (multicast_path identity) = MulticastMember identity.
Proof. reflexivity. Qed.

Definition atom_eq_dec (left right : Atom) : {left = right} + {left <> right}.
Proof. decide equality; first [apply Nat.eq_dec | apply bool_dec]. Defined.

Definition token_eq_dec (left right : Token) : {left = right} + {left <> right}.
Proof. decide equality; apply atom_eq_dec. Defined.

Definition path_eq_dec := list_eq_dec token_eq_dec.
Definition KeyPath := list Token.

Section OwnedEntries.
  Context (Handler : Type).
  Context (handler_eq : forall a b : Handler, {a = b} + {a <> b}).

  Definition HandlerValue := (nat * Handler)%type.
  Definition handler_value_eq (left right : HandlerValue) : {left = right} + {left <> right}.
  Proof. decide equality; first [apply Nat.eq_dec | apply handler_eq]. Defined.

  Definition owned_callbacks :=
    Contrib nat KeyPath HandlerValue Nat.eq_dec path_eq_dec handler_value_eq (fun _ => true) fst.

  Definition CallbackEntry := Entry nat KeyPath HandlerValue.
  Definition callback_entry_eq :=
    entry_eq_dec nat KeyPath HandlerValue Nat.eq_dec path_eq_dec handler_value_eq.
  Definition callback_entry token path priority handler : CallbackEntry :=
    ((token, path), (priority, handler)).
  Definition register token path priority handler : Op owned_callbacks :=
    Contribute (callback_entry token path priority handler).

  Definition visible_at := visible_to nat KeyPath HandlerValue Nat.eq_dec path_eq_dec (fun _ => true).

  Theorem structural_lookup_matches_exact_key token caller key sought priority handler :
    visible_at caller (encode sought) (callback_entry token (encode key) priority handler) = true
    <-> key = sought.
  Proof.
    unfold visible_at, visible_to, neqb, callback_entry. cbn [ename fst snd orb].
    destruct (path_eq_dec (encode key) (encode sought)) as [Same|Different].
    - apply encoding_injective in Same. intuition.
    - split; [discriminate|]. now intros ->.
  Qed.

  Theorem same_key_lookup_observes_registration token reader caller key priority handler :
    ~ Commute (Σ := owned_callbacks)
      (register token (encode key) priority handler) token (Read caller (encode key)) reader.
  Proof.
    unfold register.
    apply contribute_read_not_commute.
    change (visible_at caller (encode key) (callback_entry token (encode key) priority handler) = true).
    now apply structural_lookup_matches_exact_key.
  Qed.

  Theorem registrations_commute
      left_token right_token left_path right_path left_rank right_rank left_handler right_handler :
    Commute (Σ := owned_callbacks)
      (register left_token left_path left_rank left_handler) left_token
      (register right_token right_path right_rank right_handler) right_token.
  Proof. apply contribute_commute. Qed.

  Theorem registration_has_exact_inverse token path priority handler before :
    let entry := callback_entry token path priority handler in
    let inverse := remove_first CallbackEntry callback_entry_eq entry in
    @run owned_callbacks (register token path priority handler) token before =
      Some (entry :: before, inverse, None) /\ inverse (entry :: before) = before.
  Proof. cbn zeta. split; [reflexivity|apply rf_head]. Qed.

  Theorem registrations_are_revert_independent
      left_token right_token left_path right_path left_rank right_rank left_handler right_handler :
    left_token <> right_token ->
    RevertIndep (Σ := owned_callbacks)
      (register left_token left_path left_rank left_handler) left_token
      (register right_token right_path right_rank right_handler) right_token.
  Proof.
    intros Distinct. apply contrib_revert_indep.
    cbn [contrib_rev register]. intros Equal. unfold callback_entry in Equal. congruence.
  Qed.

  Theorem callback_withdrawals_commute left right state :
    let remove := remove_first CallbackEntry callback_entry_eq in
    remove left (remove right state) = remove right (remove left state).
  Proof. apply rf_comm. Qed.

  Corollary equal_key_registrations_are_revert_independent
      left_token right_token left right left_rank right_rank left_handler right_handler :
    left = right -> left_token <> right_token ->
    RevertIndep (Σ := owned_callbacks)
      (register left_token (encode left) left_rank left_handler) left_token
      (register right_token (encode right) right_rank right_handler) right_token.
  Proof. intros ->. apply registrations_are_revert_independent. Qed.

  Theorem withdrawal_preserves_other_registration
      owner_token path priority handler other before :
    fst (fst other) <> owner_token ->
    In other (remove_first CallbackEntry callback_entry_eq
      (callback_entry owner_token path priority handler) before) <->
    In other before.
  Proof.
    set (owned := callback_entry owner_token path priority handler).
    intros Distinct. induction before as [|first tail IH]; [reflexivity|].
    cbn [remove_first].
    destruct (callback_entry_eq first owned) as [->|Other]; cbn [In].
    - split; [now right|]. intros [Same|Member]; [|exact Member].
      subst other; contradict Distinct. reflexivity.
    - now rewrite IH.
  Qed.
  (** A callback-state product can be stored in one bag of tagged paths.
      Projection has no access to a business method's implementation. *)
  Section Product.
    Context (Member : Type).
    Context (member_eq : forall a b : Member, {a = b} + {a <> b}).
    Context (member_of_path : KeyPath -> Member).

    Definition entry_member (entry : CallbackEntry) := member_of_path (snd (fst entry)).
    Definition in_member member entry :=
      if member_eq (entry_member entry) member then true else false.
    Definition project_callbacks member := filter (in_member member).

    Lemma in_own_member entry : in_member (entry_member entry) entry = true.
    Proof. unfold in_member; destruct (member_eq _ _); congruence. Qed.

    Lemma not_in_other_member member entry :
      entry_member entry <> member -> in_member member entry = false.
    Proof. unfold in_member; destruct (member_eq _ _); congruence. Qed.

    Theorem insert_preserves_other_member member entry state :
      entry_member entry <> member ->
      project_callbacks member (entry :: state) = project_callbacks member state.
    Proof. intros Different; unfold project_callbacks at 1. cbn [filter].
      now rewrite (not_in_other_member member entry Different).
    Qed.

    Theorem withdraw_preserves_other_member member entry state :
      entry_member entry <> member ->
      project_callbacks member (remove_first CallbackEntry callback_entry_eq entry state) =
      project_callbacks member state.
    Proof.
      intros Different; induction state as [|first rest IH]; [reflexivity|].
      cbn [remove_first]. destruct (callback_entry_eq first entry) as [->|Distinct].
      - symmetry; now apply insert_preserves_other_member.
      - unfold project_callbacks in *. cbn [filter].
        now rewrite IH.
    Qed.

    Lemma count_projection e state :
      count_occ callback_entry_eq (project_callbacks (entry_member e) state) e =
      count_occ callback_entry_eq state e.
    Proof.
      induction state as [|first rest IH]; [reflexivity|].
      unfold project_callbacks in *. cbn [filter].
      destruct (callback_entry_eq first e) as [->|Different].
      - rewrite in_own_member, !count_occ_cons_eq by reflexivity. exact (f_equal S IH).
      - destruct (in_member (entry_member e) first).
        + now rewrite !count_occ_cons_neq by exact Different.
        + now rewrite count_occ_cons_neq by exact Different.
    Qed.

    Theorem product_equivalence_is_pointwise left right :
      Permutation left right <->
      forall member, Permutation (project_callbacks member left) (project_callbacks member right).
    Proof.
      split.
      - intros Permuted member. apply filter_perm, Permuted.
      - intros Pointwise. apply (proj2 (@Permutation_count_occ CallbackEntry callback_entry_eq _ _)).
        intros entry.
        refine (eq_trans (eq_sym (count_projection entry left)) (eq_trans _ (count_projection entry right))).
        exact (proj1 (@Permutation_count_occ CallbackEntry callback_entry_eq _ _)
          (Pointwise (entry_member entry)) entry).
    Qed.
  End Product.

  Definition namespace_eq_dec (left right : MemberNamespace) : {left = right} + {left <> right}.
  Proof. decide equality; apply Nat.eq_dec. Defined.

  Definition project_method :=
    project_callbacks MemberNamespace namespace_eq_dec member_namespace.

  Corollary method_insert_preserves_other_method identity other token key priority handler state :
    identity <> other ->
    project_method (SelectedMember other) (callback_entry token (method_path identity key) priority handler :: state) =
    project_method (SelectedMember other) state.
  Proof.
    intros Distinct. unfold project_method. apply insert_preserves_other_member.
    change (member_namespace (method_path identity key) <> SelectedMember other).
    rewrite method_path_has_exact_namespace. congruence.
  Qed.

  Corollary method_withdraw_preserves_other_method identity other token key priority handler state :
    identity <> other ->
    let owned := callback_entry token (method_path identity key) priority handler in
    project_method (SelectedMember other) (remove_first CallbackEntry callback_entry_eq owned state) =
    project_method (SelectedMember other) state.
  Proof.
    intros Distinct. unfold project_method. apply withdraw_preserves_other_member.
    change (member_namespace (method_path identity key) <> SelectedMember other).
    rewrite method_path_has_exact_namespace. congruence.
  Qed.

  Corollary multicast_insert_preserves_selected_member identity other token priority handler state :
    project_method (SelectedMember other) (callback_entry token (multicast_path identity) priority handler :: state) =
    project_method (SelectedMember other) state.
  Proof.
    unfold project_method. apply insert_preserves_other_member.
    change (member_namespace (multicast_path identity) <> SelectedMember other).
    rewrite multicast_path_has_exact_namespace. discriminate.
  Qed.

  Corollary multicast_withdraw_preserves_selected_member identity other token priority handler state :
    let owned := callback_entry token (multicast_path identity) priority handler in
    project_method (SelectedMember other) (remove_first CallbackEntry callback_entry_eq owned state) =
    project_method (SelectedMember other) state.
  Proof.
    unfold project_method. apply withdraw_preserves_other_member.
    change (member_namespace (multicast_path identity) <> SelectedMember other).
    rewrite multicast_path_has_exact_namespace. discriminate.
  Qed.
End OwnedEntries.

End StructuralKey.
