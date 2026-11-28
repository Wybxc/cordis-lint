(** A published generation contributes a sealed initializer and an ordinary
    live contribution bag at one service key. Runs and inverses never rewrite
    the initializer. A startup read is on this coordinate alone. *)
From Stdlib Require Import List PeanoNat Permutation RelationClasses.
From Cordis Require Import Service Listeners Contrib ServiceSeq Compose.
Import ListNotations.

Module PublishedObservation.
Section Service.
Context {Snapshot Question Answer : Type} (observe : Snapshot -> Question -> option Answer).

Definition Entry := Contrib.Entry nat nat nat.
Definition entry_eq := entry_eq_dec nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec.
Definition State := (Snapshot * list Entry)%type.
Definition equivalent (x y : State) := fst x = fst y /\ Permutation (snd x) (snd y).

Local Instance equivalent_equivalence : Equivalence equivalent.
Proof.
  split.
  - intros x; split; reflexivity.
  - intros x y [Same Bag]; split; symmetry; assumption.
  - intros x y z [First FirstBag] [Second SecondBag]; split; [congruence|now transitivity (snd y)].
Qed.

Inductive Action := Add (entry : Entry) | ReadPublished (question : Question).
Definition erase entry (s : State) := (fst s, remove_first Entry entry_eq entry (snd s)).
Definition append entry (s : State) := (fst s, entry :: snd s).
Definition execute action (_ : nat) (s : State) : option (State * (State -> State) * option Answer) :=
  match action with
  | Add entry => Some (append entry s, erase entry, None)
  | ReadPublished question => Some (s, id, observe (fst s) question)
  end.

Definition Sealed : Service := {| St := State; st_eq := equivalent; st_eq_equiv := equivalent_equivalence;
  Op := Action; Out := option Answer; run := execute |}.
Definition Meet (_ _ : Action) : Prop := True.

Lemma erase_respects entry x y : equivalent x y -> equivalent (erase entry x) (erase entry y).
Proof. intros [Init Bag]; split; [exact Init|]; cbn [erase snd]; now apply rf_respects. Qed.

Theorem sealed_initializer_is_framed action token before after inverse output :
  @run Sealed action token before = Some (after, inverse, output) ->
  fst before = fst after /\ forall any, fst (inverse any) = fst any.
Proof. destruct action; cbn [run Sealed execute]; intros [= <- <- <-]; split; reflexivity. Qed.

Theorem startup_read_observes_exact_initializer question token before :
  @run Sealed (ReadPublished question) token before = Some (before, id, observe (fst before) question).
Proof. reflexivity. Qed.

Lemma sealed_wb action t : WellBehaved (Σ := Sealed) action t.
Proof.
  destruct action as [entry|q]; constructor.
  - intros s s' g o. cbn [run Sealed execute]. intros [= <- <- <-].
    split; [reflexivity|]. cbn [erase append fst snd]. now rewrite rf_head.
  - intros x y [Same Bags]. cbn [run Sealed execute res_eq].
    split; [split; [exact Same|cbn [append snd]; now constructor]|].
    split; [intros s; reflexivity|reflexivity].
  - intros x x' g o; cbn [run Sealed execute]; intros [= <- <- <-].
    intros s t' Equivalent. now apply erase_respects.
  - intros s s' g o; cbn [run Sealed execute]; intros [= <- <- <-]. reflexivity.
  - intros x y [Same Bags]. cbn [run Sealed execute res_eq].
    split; [now split|]. split; [intro s; reflexivity|now rewrite Same].
  - intros x x' g o; cbn [run Sealed execute]; intros [= <- <- <-].
    intros v w Good. exact Good.
Qed.

Lemma sealed_ui : UniformInv Sealed.
Proof.
  intros [entry|q] t s1 s2 x y g h oa ob; cbn [run Sealed execute];
    intros [= <- <- <-] [= <- <- <-] state; reflexivity.
Qed.

Lemma sealed_ti : TokIrr Sealed.
Proof. intros [entry|q] t t' state; cbn [run Sealed execute]; split; reflexivity. Qed.

Lemma add_entry_persists_in_forward_context entry t state :
  @After Sealed (Meet (Add entry)) (Add entry) t state -> In entry (snd state).
Proof.
  intros Steps. induction Steps as [before after g o Ran|before action tb after g o _ IH _ _ Ran];
    cbn [run Sealed execute] in Ran.
  - injection Ran as <- <- <-. cbn [append snd]. now left.
  - destruct action; cbn [execute] in Ran; injection Ran as <- <- <-; [cbn [append snd]; now right|exact IH].
Qed.

Lemma sealed_revert : RevAfter Sealed Meet.
Proof.
  intros [entry|q] [other|q'] ta tb g _ _ Yield state After;
    destruct Yield as (s & s' & o & Run); cbn [run Sealed execute] in Run; injection Run as _ <- _;
    cbn [run Sealed execute shifted_ok].
  - split; [|split; [intro x; reflexivity|reflexivity]].
    split; [reflexivity|]. cbn [erase append fst snd]. symmetry.
    apply rf_cons_in, (add_entry_persists_in_forward_context entry ta state After).
  - split; [reflexivity|]. split; [intro x; reflexivity|reflexivity].
  - split; [reflexivity|]. split; [intro x; reflexivity|reflexivity].
  - split; [reflexivity|]. split; [intro x; reflexivity|reflexivity].
Qed.

Theorem startup_reads_commute_with_contributions question entry reader writer :
  Commute (Σ := Sealed) (ReadPublished question) reader (Add entry) writer.
Proof. intro state. cbn [seq2 run Sealed execute]. repeat split; reflexivity. Qed.

Theorem sealed_observation_and_contribution_hypotheses : ConfHyps Sealed Meet.
Proof.
  constructor; try apply sealed_wb; try apply sealed_ui; try apply sealed_ti; try apply sealed_revert.
  intros [entry|q] [other|q'] ta tb _ _ state; cbn [seq2 run Sealed execute].
  - split; [split; [reflexivity|apply perm_swap]|split; reflexivity].
  - repeat split; reflexivity.
  - repeat split; reflexivity.
  - repeat split; reflexivity.
Qed.
End Service.
End PublishedObservation.
Print Assumptions PublishedObservation.sealed_initializer_is_framed.
Print Assumptions PublishedObservation.startup_reads_commute_with_contributions.
Print Assumptions PublishedObservation.sealed_observation_and_contribution_hypotheses.
