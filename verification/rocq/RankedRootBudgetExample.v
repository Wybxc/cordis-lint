From Stdlib Require Import List Bool.
Require RankedRootBudget RankedRootCatalogBudget.
Import ListNotations.
Import RankedRootBudget.RootBudget.
Import RankedRootCatalogBudget.CatalogBudget.

Definition source := D.declaration 1 [] [(99, Some 0)] [].
Definition consumer := D.declaration 0 [D.dependency 99 false false] [] [].
Definition rank n := if Nat.eqb n 2 then 1 else 0.

Definition cut_serving_two_roots : list D.Command :=
  [D.Declare 1 source; D.Declare 2 consumer;
   D.Root 100 1 1; D.Root 200 2 2; D.Root 300 2 3;
   D.Begin 100 10 [];
   D.Effect 10; D.Provide 10 99 false; D.EffectEnd 10 true; D.Publish 10;
   D.Begin 200 20 [(99, 10)]; D.Publish 20;
   D.Begin 300 30 [(99, 10)]; D.Publish 30;
   D.Request 100 D.Restart; D.Close 10 [10];
   D.Close 20 [20]; D.Clean 20; D.Finish 20;
   D.Close 30 [30]; D.Clean 30; D.Finish 30;
   D.Clean 10; D.Finish 10;
   D.Begin 100 11 [];
   D.Effect 11; D.Provide 11 99 false; D.EffectEnd 11 true; D.Publish 11;
   D.Begin 200 21 [(99, 11)]; D.Publish 21;
   D.Begin 300 31 [(99, 11)]; D.Publish 31].

Example provider_restart_word_is_accepted :
  exists last, D.run_checked D.initial cut_serving_two_roots = Some last.
Proof. eexists; vm_compute; reflexivity. Qed.

Example counts_charge_actual_root_multiplicity :
  (root_total cut_serving_two_roots, restarts cut_serving_two_roots,
    catalog_visibility_charges rank (root_rows cut_serving_two_roots) D.initial cut_serving_two_roots) =
  (6, 1, 6).
Proof. vm_compute; reflexivity. Qed.
