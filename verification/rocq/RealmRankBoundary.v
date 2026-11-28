(** The pinned selector looks only at program rows of physically present
    fibers. Its global, prospective rank condition is intentionally stronger
    than lexical parent-provider order. *)
From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Service Calculus Contrib.
From CordisKeys Require Import Scoped ScopedTerm.
Import ListNotations.

Section Extension.
Context {Name Component : Type} (eq_name : forall a b : Name, {a = b} + {a <> b}) (sigma : Service).
Context (old extended : Component -> @Scoped.XComponent Name sigma Component).
Local Notation Shadow := (@State (@Scoped.Key Name) sigma (@Scoped.XC Name Component)).

Variable state : Shadow.
Hypothesis unchanged_live_rows : forall fiber record,
  fibers sigma state fiber = Some record ->
  old (Scoped.base (comp sigma record)) = extended (Scoped.base (comp sigma record)).

Lemma candidate_frame name fiber :
  Scoped.candidate eq_name sigma old state name fiber = Scoped.candidate eq_name sigma extended state name fiber.
Proof.
  unfold Scoped.candidate. destruct (fibers sigma state fiber) as [record|] eqn:At; [|reflexivity].
  rewrite (unchanged_live_rows _ _ At). reflexivity.
Qed.

Lemma physical_names_preserve_candidate_vector name :
  Scoped.candidates eq_name sigma old state name = Scoped.candidates eq_name sigma extended state name.
Proof.
  unfold Scoped.candidates. induction (names sigma state) as [|number tail IH]; [reflexivity|].
  cbn [Scoped.omap]. now rewrite candidate_frame, IH.
Qed.

Theorem unused_catalog_extension_preserves_actual_scoped_winners_and_ties name :
  Scoped.select eq_name sigma old state name = Scoped.select eq_name sigma extended state name /\
  Scoped.tied eq_name sigma old state name = Scoped.tied eq_name sigma extended state name.
Proof. unfold Scoped.select, Scoped.tied. now rewrite physical_names_preserve_candidate_vector. Qed.

Theorem unused_catalog_extension_preserves_capture_selection component :
  old component = extended component ->
  Scoped.choose eq_name sigma old state component = Scoped.choose eq_name sigma extended state component /\
  Scoped.all_selected eq_name sigma old state component = Scoped.all_selected eq_name sigma extended state component.
Proof.
  intros Row. unfold Scoped.choose, Scoped.all_selected, Scoped.globals. rewrite Row. split.
  - apply map_ext. intros name. now rewrite (proj1 (unused_catalog_extension_preserves_actual_scoped_winners_and_ties name)).
  - generalize (Scoped.omap (fun d => match d with Scoped.Local _ => None | Scoped.Global name => Some name end)
      (Scoped.xdeps sigma (extended component))).
    induction l as [|name tail IH]; [reflexivity|]. cbn [forallb].
    rewrite IH. unfold Scoped.selected.
    now rewrite (proj1 (unused_catalog_extension_preserves_actual_scoped_winners_and_ties name)).
Qed.
End Extension.

Module PrivateRankWitness.
Definition Sigma := Contrib nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec (fun _ => true) (fun x => x).
Definition table (c : nat) : @Scoped.XComponent nat Sigma nat :=
  match c with
  | 0 => @Scoped.mkX nat Sigma nat [] [0] [] (fun _ => 0)
      (PProvide (Σ := Sigma) 0 [] (PSpawn 2 PDone)) [] 0
  | 1 => @Scoped.mkX nat Sigma nat [] [1] [] (fun _ => 0)
      (PProvide (Σ := Sigma) 1 [] (PSpawn 3 PDone)) [] 1
  | 2 => @Scoped.mkX nat Sigma nat [Scoped.Local 0] [1] [] (fun _ => 0)
      (PProvide (Σ := Sigma) 1 [] PDone) [] 2
  | 3 => @Scoped.mkX nat Sigma nat [Scoped.Local 1] [0] [] (fun _ => 0)
      (PProvide (Σ := Sigma) 0 [] PDone) [] 3
  | _ => @Scoped.mkX nat Sigma nat [] [] [] (fun _ => 0) PDone [] c
  end.
Definition word := [OInsert 0; LBegin 0; LStep 0; LStep 0; LStep 0;
  LBegin 2; LStep 2; LStep 2;
  OInsert 1; LBegin 4; LStep 4; LStep 4; LStep 4;
  LBegin 6; LStep 6; LStep 6].
Definition executed := @Scoped.krun nat Nat.eq_dec Sigma nat table
  (@init (@Scoped.Key nat) Sigma (@Scoped.XC nat nat)) word.
Definition capture (state : @State (@Scoped.Key nat) Sigma (@Scoped.XC nat nat)) fiber :=
  option_map (fun record => (is_active Sigma (life Sigma record), view_of Sigma (life Sigma record)))
    (fibers Sigma state fiber).

Theorem both_disjoint_lexical_children_load_and_capture_own_ancestor :
  option_map (fun state => (capture state 2, capture state 6)) executed =
  Some (Some (true, [(([Scoped.Rt 0], 0), 1)]), Some (true, [(([Scoped.Rt 1], 1), 5)])).
Proof. vm_compute; reflexivity. Qed.

Definition concrete_private_and_spawn_edge left right :=
  (left = 0 /\ right = 2) \/ (left = 1 /\ right = 3).
Definition lexical_rank (c : nat) := if c <? 2 then 0 else 1.
Example actual_parent_edges_have_a_rank :
  forall left right, concrete_private_and_spawn_edge left right -> lexical_rank left < lexical_rank right.
Proof. intros left right [[-> ->]|[-> ->]]; vm_compute; lia. Qed.

Lemma unrelated_private_rows_have_both_upstream_rank_edges :
  @ScopedTerm.KAbove nat Sigma nat table 2 3 /\ @ScopedTerm.KAbove nat Sigma nat table 3 2.
Proof.
  split; left.
  - exists 1; vm_compute; auto.
  - exists 0; vm_compute; auto.
Qed.

Theorem no_upstream_kabove_rank_exists_for_this_legal_lexical_trace :
  ~ exists rank : nat -> nat, forall left right, @ScopedTerm.KAbove nat Sigma nat table left right -> rank left < rank right.
Proof.
  intros (rank & Ranks). destruct unrelated_private_rows_have_both_upstream_rank_edges as [AB BA].
  pose proof (Ranks 2 3 AB); pose proof (Ranks 3 2 BA); lia.
Qed.
(** Distinguish the two providers of the otherwise identical private names.
    The actual child dependencies still point to their ancestors' names. *)
Definition lexical_split (c : nat) : @Scoped.XComponent nat Sigma nat :=
  match c with
  | 2 => @Scoped.mkX nat Sigma nat [Scoped.Local 0] [2] [] (fun _ => 0)
      (PProvide (Σ := Sigma) 2 [] PDone) [] 2
  | 3 => @Scoped.mkX nat Sigma nat [Scoped.Local 1] [3] [] (fun _ => 0)
      (PProvide (Σ := Sigma) 3 [] PDone) [] 3
  | _ => table c
  end.

Theorem lexical_split_preserves_actual_captures_and_recovers_upstream_rank :
  option_map (fun state => (capture state 2, capture state 6))
    (@Scoped.krun nat Nat.eq_dec Sigma nat lexical_split
      (@init (@Scoped.Key nat) Sigma (@Scoped.XC nat nat)) word) =
    Some (Some (true, [(([Scoped.Rt 0], 0), 1)]), Some (true, [(([Scoped.Rt 1], 1), 5)])) /\
  (forall left right, @ScopedTerm.KAbove nat Sigma nat lexical_split left right -> lexical_rank left < lexical_rank right).
Proof.
  split; [vm_compute; reflexivity|].
  intros left right [[key [Provider Consumer]]|[Spawn|Reaction]].
  - destruct left as [|[|[|[|left]]]], right as [|[|[|[|right]]]];
      vm_compute in Provider, Consumer; intuition (try discriminate); vm_compute; lia.
  - destruct left as [|[|[|[|left]]]]; cbn [lexical_split table Scoped.xbody] in Spawn;
      repeat match goal with H : Progress.SpawnIn _ _ _ |- _ => inversion H; subst; clear H end;
      vm_compute; lia.
  - destruct left as [|[|[|[|left]]]]; inversion Reaction.
Qed.

End PrivateRankWitness.

Print Assumptions unused_catalog_extension_preserves_actual_scoped_winners_and_ties.
Print Assumptions unused_catalog_extension_preserves_capture_selection.
Print Assumptions PrivateRankWitness.both_disjoint_lexical_children_load_and_capture_own_ancestor.
Print Assumptions PrivateRankWitness.no_upstream_kabove_rank_exists_for_this_legal_lexical_trace.
Print Assumptions PrivateRankWitness.lexical_split_preserves_actual_captures_and_recovers_upstream_rank.
