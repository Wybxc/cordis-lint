(** A middleware coordinate is priority and a sequence of UTF-16 code units.
    Order the eligible contribution bag without consulting registration IDs. *)
From Stdlib Require Import List Bool PeanoNat Permutation Lia.
From Cordis Require Import Contrib ContribOrder.
Import ListNotations.

Module OrderedMiddleware.

Definition Coordinate := (nat * list nat)%type.

Fixpoint key_le (l r : list nat) : bool :=
  match l, r with
  | [], _ => true
  | _, [] => false
  | a :: xs, b :: ys => Nat.ltb a b || (Nat.eqb a b && key_le xs ys)
  end.

Lemma key_cons_le a b xs ys : key_le (a :: xs) (b :: ys) = true <->
  a < b \/ (a = b /\ key_le xs ys = true).
Proof. cbn [key_le]; now rewrite orb_true_iff, andb_true_iff, Nat.ltb_lt, Nat.eqb_eq. Qed.

Lemma key_le_total l r : key_le l r = true \/ key_le r l = true.
Proof.
  revert r; induction l as [|a xs IH]; intros [|b ys]; cbn [key_le]; auto.
  change (key_le (a :: xs) (b :: ys) = true \/ key_le (b :: ys) (a :: xs) = true).
  rewrite !key_cons_le.
  destruct (Nat.lt_trichotomy a b) as [Less|[Same|Greater]].
  - left; now left.
  - subst b. destruct (IH ys) as [Before|After]; auto.
  - right; now left.
Qed.

Lemma key_le_trans a b c : key_le a b = true -> key_le b c = true -> key_le a c = true.
Proof.
  revert b c; induction a as [|a xs IH]; intros [|b ys] [|c zs]; cbn [key_le];
    try solve [auto | discriminate].
  change (key_le (a :: xs) (b :: ys) = true -> key_le (b :: ys) (c :: zs) = true ->
    key_le (a :: xs) (c :: zs) = true).
  rewrite !key_cons_le.
  intros [Less|[Same Prefix]] [Later|[Equal Suffix]]; try solve [left; lia].
  right. split; [lia|now apply (IH ys zs)].
Qed.

Lemma key_le_antisym l r : key_le l r = true -> key_le r l = true -> l = r.
Proof.
  revert r; induction l as [|a xs IH]; intros [|b ys]; try solve [auto | discriminate].
  rewrite !key_cons_le. intros A B. assert (a = b) by lia. subst b.
  f_equal. apply IH; [destruct A as [Less|[_ Order]]|destruct B as [Less|[_ Order]]];
    try lia; assumption.
Qed.

Definition tie (x y : Coordinate) :=
  Nat.ltb (fst x) (fst y) || (Nat.eqb (fst x) (fst y) && key_le (snd x) (snd y)).

Lemma tie_true x y : tie x y = true <->
  fst x < fst y \/ (fst x = fst y /\ key_le (snd x) (snd y) = true).
Proof. unfold tie; now rewrite orb_true_iff, andb_true_iff, Nat.ltb_lt, Nat.eqb_eq. Qed.

Lemma tie_total x y : tie x y = true \/ tie y x = true.
Proof.
  rewrite !tie_true.
  destruct (Nat.lt_trichotomy (fst x) (fst y)) as [Less|[Same|Greater]].
  - left; now left.
  - destruct (key_le_total (snd x) (snd y)) as [Before|After]; auto.
  - right; now left.
Qed.

Lemma tie_trans x y z : tie x y = true -> tie y z = true -> tie x z = true.
Proof.
  rewrite !tie_true.
  intros [Less|[Same Prefix]] [Later|[Equal Suffix]]; try solve [left; lia].
  right. split; [lia|now apply (key_le_trans (snd x) (snd y) (snd z))].
Qed.

Lemma tie_antisym x y : tie x y = true -> tie y x = true -> x = y.
Proof.
  rewrite !tie_true. destruct x as [i a], y as [j b]; cbn [fst snd].
  intros A B. assert (i = j) by lia. subst j. f_equal.
  apply key_le_antisym; [destruct A as [Less|[_ Order]]|destruct B as [Less|[_ Order]]];
    try lia; assumption.
Qed.

Definition comes_first := prio_le (@fst nat (list nat)) tie.

Theorem comes_first_spec x y : comes_first x y = true <->
  fst y < fst x \/ (fst x = fst y /\ key_le (snd x) (snd y) = true).
Proof.
  unfold comes_first, prio_le. rewrite orb_true_iff, andb_true_iff, Nat.ltb_lt, Nat.eqb_eq, tie_true.
  intuition lia.
Qed.

Definition coordinate_eq_dec : forall a b : Coordinate, {a = b} + {a <> b}.
Proof. decide equality; [apply list_eq_dec|]; apply Nat.eq_dec. Defined.

Fixpoint distinct (xs : list Coordinate) : bool :=
  match xs with
  | [] => true
  | head :: tail =>
      if in_dec coordinate_eq_dec head tail then false else distinct tail
  end.

Theorem distinct_spec xs : distinct xs = true <-> NoDup xs.
Proof.
  induction xs as [|head tail IH]; cbn [distinct]; [split; constructor|].
  destruct (in_dec coordinate_eq_dec head tail) as [Duplicate|Fresh].
  - split; [discriminate|intros Unique; inversion Unique; contradiction].
  - rewrite IH. split; [constructor; assumption|intros Unique; inversion Unique; assumption].
Qed.

Definition sort {A} (coordinate : A -> Coordinate) :=
  isort (fun a b => comes_first (coordinate a) (coordinate b)).

Lemma coordinate_insertion {A} (coord : A -> Coordinate) a bag :
  map coord (insert (fun x y => comes_first (coord x) (coord y)) a bag) =
  insert comes_first (coord a) (map coord bag).
Proof.
  induction bag as [|head tail IH]; [reflexivity|]. cbn [insert map].
  destruct (comes_first (coord a) (coord head)); cbn [map]; now rewrite ?IH.
Qed.

Lemma coordinate_sort {A} (coord : A -> Coordinate) bag :
  map coord (sort coord bag) = isort comes_first (map coord bag).
Proof.
  induction bag as [|head tail IH]; [reflexivity|].
  cbn [sort isort map]. now rewrite coordinate_insertion, IH.
Qed.

Theorem ordered_receipts_preserve_bag {A} (coord : A -> Coordinate) bag :
  Permutation (sort coord bag) bag.
Proof. apply isort_perm. Qed.

Theorem ordered_coordinates_depend_only_on_contributions {A} (coord : A -> Coordinate) left right :
  Permutation (map coord left) (map coord right) ->
  map coord (sort coord left) = map coord (sort coord right).
Proof.
  rewrite !coordinate_sort.
  destruct (prio_order (@fst nat (list nat)) tie tie_total tie_trans tie_antisym)
    as (Total & Trans & Antisym).
  exact (isort_perm_eq comes_first Total Trans Antisym _ _).
Qed.

Theorem conflict_depends_only_on_contributions left right :
  Permutation left right -> distinct left = distinct right.
Proof.
  intros Same. destruct (distinct left) eqn:L, (distinct right) eqn:R; try reflexivity.
  - apply distinct_spec in L.
    assert (distinct right = true) by (apply distinct_spec; eapply Permutation_NoDup; eassumption).
    congruence.
  - apply distinct_spec in R. apply Permutation_sym in Same.
    assert (distinct left = true) by (apply distinct_spec; eapply Permutation_NoDup; eassumption).
    congruence.
Qed.

Lemma unique_coordinate_receipts {A} (coord : A -> Coordinate) left right :
  Permutation left right -> NoDup (map coord left) ->
  map coord left = map coord right -> left = right.
Proof.
  revert right. induction left as [|a rest IH]; intros [|b tail] Same Unique Ordered;
    try reflexivity; try solve [inversion Ordered].
  cbn [map] in Unique, Ordered.
  injection Ordered as Head Tail.
  inversion Unique as [|? ? Fresh NoDuplicates].
  assert (In b (a :: rest)) as Listed.
  { apply (Permutation_in b (Permutation_sym Same)); now left. }
  destruct Listed as [Equal|Later].
  - subst b. f_equal. apply IH; [now apply Permutation_cons_inv in Same|assumption|assumption].
  - exfalso. apply Fresh. rewrite Head. now apply in_map.
Qed.

Theorem distinct_order_coordinates_fix_exact_receipts {A} (coord : A -> Coordinate) left right :
  Permutation left right -> distinct (map coord left) = true ->
  sort coord left = sort coord right.
Proof.
  intros Same Unique. apply distinct_spec in Unique.
  apply (unique_coordinate_receipts coord).
  - transitivity left; [apply ordered_receipts_preserve_bag|].
    transitivity right; [exact Same|symmetry; apply ordered_receipts_preserve_bag].
  - eapply Permutation_NoDup; [|exact Unique].
    apply Permutation_map. symmetry; apply ordered_receipts_preserve_bag.
  - apply ordered_coordinates_depend_only_on_contributions, Permutation_map, Same.
Qed.

Definition quote (coord : Coordinate) : Entry unit unit Coordinate := (tt, tt, coord).
Definition unit_eq_dec (x y : unit) : {x = y} + {x <> y}.
Proof. decide equality. Defined.

Lemma quote_sort coords :
  map quote (isort comes_first coords) =
  isort (fun a b : Entry unit unit Coordinate => comes_first (snd a) (snd b)) (map quote coords).
Proof.
  assert (Insert : forall head tail,
    map quote (insert comes_first head tail) =
    insert (fun a b : Entry unit unit Coordinate => comes_first (snd a) (snd b))
      (quote head) (map quote tail)).
  { intros head tail. induction tail as [|first rest IH]; [reflexivity|].
    cbn [map insert quote snd]. destruct (comes_first head first); cbn [map]; now rewrite ?IH. }
  induction coords as [|head tail IH]; [reflexivity|].
  cbn [map isort]. now rewrite Insert, IH.
Qed.

Theorem ordered_coordinates_are_upstream_chain {A} (coord : A -> Coordinate) bag :
  map quote (map coord (sort coord bag)) =
  chain unit unit Coordinate unit_eq_dec (fun a b => comes_first (snd a) (snd b))
    (map quote (map coord bag)) tt.
Proof.
  rewrite coordinate_sort, quote_sort. unfold chain.
  assert (At : forall xs, filter
    (fun e : Entry unit unit Coordinate => neqb unit unit_eq_dec (ename unit unit Coordinate e) tt)
    (map quote xs) = map quote xs).
  { induction xs as [|head tail IH]; [reflexivity|]. cbn [map filter]. now rewrite IH. }
  now rewrite At.
Qed.

End OrderedMiddleware.
