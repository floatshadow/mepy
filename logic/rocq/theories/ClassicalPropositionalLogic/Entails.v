(** * Entails: classical propositional logic

    Start reading the classical tutorial here. It builds on the
    intuitionistic one ([IntuitionisticPropositionalLogic]) and reuses its
    formulas, notations and proof system.

    Classical propositional logic (CPL) is intuitionistic propositional
    logic plus _one_ axiom. We take double-negation elimination:

<<
      ---------- DNE
      ¬¬A ⊢c A
>>

    Excluded middle [A ∨ ¬A] or Peirce's law would do just as well:
    the end of this file shows that each of them yields the others
    intuitionistically.

    DNE fits the single-formula calculus best. It is a sequent with one
    formula on each side, and its algebraic counterpart [¬¬x ⊑ x] is the
    law that turns a Heyting algebra into a Boolean algebra
    ([Boolean.v]).

    The files are meant to be read in order:

    - [Entails.v] (this file): the calculus [A ⊢c B] and classical laws;
    - [Boolean.v]: Boolean algebras, and the two-element algebra [bool];
    - [Semantics.v]: soundness and completeness for Boolean algebras,
      through the classical Lindenbaum algebra;
    - [TruthTables.v]: completeness for the single algebra [bool], via
      Kalmár's lemma, and a decision procedure;
    - [Glivenko.v]: [A ⊢c B] holds exactly when [¬¬A ⊢ ¬¬B] holds
      intuitionistically, which relates the two logics. *)

From IntuitionisticPropositionalLogic Require Export Entails.
From IntuitionisticPropositionalLogic Require Kripke.

Local Open Scope ipl_scope.

Reserved Notation "A ⊢c B" (at level 92, no associativity).

(** ** The rules

    The rules of [IntuitionisticPropositionalLogic.Entails], with the
    prefix [c] for "classical", plus [cdne]. *)
Inductive centails : form -> form -> Prop :=
| cax A :           A ⊢c A
| ccut A B C :      A ⊢c B -> B ⊢c C -> A ⊢c C
| ctopI A :         A ⊢c ⊤
| cbotE A :         ⊥ ⊢c A
| candI C A B :     C ⊢c A -> C ⊢c B -> C ⊢c A ∧ B
| candE1 A B :      A ∧ B ⊢c A
| candE2 A B :      A ∧ B ⊢c B
| corI1 A B :       A ⊢c A ∨ B
| corI2 A B :       B ⊢c A ∨ B
| corE A B C :      A ⊢c C -> B ⊢c C -> A ∨ B ⊢c C
| cimpI C A B :     C ∧ A ⊢c B -> C ⊢c A ⟶ B
| cimpE C A B :     C ⊢c A ⟶ B -> C ∧ A ⊢c B
(* the classical axiom *)
| cdne A :          ¬¬A ⊢c A
where "A ⊢c B" := (centails A B).

Notation "A ⊬c B" := (not (A ⊢c B)) (at level 92, no associativity).
Notation "⊢c A" := (⊤ ⊢c A) (at level 92, no associativity).
Notation "⊬c A" := (⊤ ⊬c A) (at level 92, no associativity).

(** ** Every intuitionistic proof is a classical proof

    The classical calculus has every intuitionistic rule, so each
    intuitionistic derivation can be replayed rule by rule. *)
Theorem ipl_to_cpl A B : A ⊢ B -> A ⊢c B.
Proof. induction 1; eauto using centails. Qed.

(** This is how the classical files reuse the intuitionistic ones. To
    prove a classical sequent that already holds intuitionistically,
    apply [ipl_to_cpl] and use the intuitionistic lemma. The tactic
    [chyp] is the classical "assumption" rule. *)
Ltac chyp := apply ipl_to_cpl; hyp.

(** ** [⊢c] is a preorder, and the universal properties

    The structural facts of [Entails.v] hold for [⊢c] by the same short
    proofs. *)
#[export] Instance centails_preorder : PreOrder centails.
Proof. split; [intros A; apply cax | intros A B C; apply ccut]. Qed.

#[export] Instance centails_rewrite : RewriteRelation centails := {}.

Lemma cand_spec C A B : C ⊢c A ∧ B ↔ (C ⊢c A) ∧ (C ⊢c B).
Proof.
  split.
  - intros H. split; etrans; [exact H | apply candE1 | exact H | apply candE2].
  - intros [HA HB]. by apply candI.
Qed.

Lemma cor_spec A B C : A ∨ B ⊢c C ↔ (A ⊢c C) ∧ (B ⊢c C).
Proof.
  split.
  - intros H. split; etrans; [apply corI1 | exact H | apply corI2 | exact H].
  - intros [HA HB]. by apply corE.
Qed.

Lemma cimp_spec C A B : C ∧ A ⊢c B ↔ C ⊢c A ⟶ B.
Proof. split; [apply cimpI | apply cimpE]. Qed.

Lemma cmp C A B : C ⊢c A ⟶ B -> C ⊢c A -> C ⊢c B.
Proof.
  intros H1 H2. etrans; [apply candI; [exact H1 | exact H2] |].
  apply ipl_to_cpl, eval.
Qed.

Lemma cand_mono A A' B B' : A ⊢c A' -> B ⊢c B' -> A ∧ B ⊢c A' ∧ B'.
Proof.
  intros HA HB. apply candI.
  - etrans; [apply candE1 | exact HA].
  - etrans; [apply candE2 | exact HB].
Qed.

Lemma cor_mono A A' B B' : A ⊢c A' -> B ⊢c B' -> A ∨ B ⊢c A' ∨ B'.
Proof.
  intros HA HB. apply corE; etrans; [exact HA | apply corI1 | exact HB | apply corI2].
Qed.

Lemma cimp_mono A A' B B' : A' ⊢c A -> B ⊢c B' -> A ⟶ B ⊢c A' ⟶ B'.
Proof.
  intros HA HB. apply cimpI.
  etrans; [apply cand_mono; [reflexivity | exact HA] |].
  etrans; [apply ipl_to_cpl, eval | exact HB].
Qed.

#[export] Instance FAnd_cproper : Proper (centails ==> centails ==> centails) FAnd.
Proof. intros ??????. by apply cand_mono. Qed.
#[export] Instance FOr_cproper : Proper (centails ==> centails ==> centails) FOr.
Proof. intros ??????. by apply cor_mono. Qed.
#[export] Instance FImp_cproper : Proper (flip centails ==> centails ==> centails) FImp.
Proof. intros ??????. by apply cimp_mono. Qed.

(** Reasoning by cases under a hypothesis, as in [Entails.v]. *)
Lemma ccase_under C A B D : C ∧ A ⊢c D -> C ∧ B ⊢c D -> C ∧ (A ∨ B) ⊢c D.
Proof.
  intros HA HB. etrans; [apply ipl_to_cpl, exchange |].
  apply cimp_spec, corE; apply cimp_spec;
    (etrans; [apply ipl_to_cpl, exchange | done]).
Qed.

Lemma cdeduction A B : A ⊢c B ↔ ⊢c A ⟶ B.
Proof.
  rewrite <- cimp_spec. split; intros H.
  - etrans; [apply candE2 | exact H].
  - etrans; [| exact H]. apply candI; [apply ctopI | reflexivity].
Qed.

(** Classical interderivability. *)
Definition cinterderivable (A B : form) : Prop := (A ⊢c B) ∧ (B ⊢c A).
Notation "A ⊣⊢c B" := (cinterderivable A B) (at level 92, no associativity).

(** ** Classical laws

    Excluded middle follows from DNE and the intuitionistic theorem
    [¬¬(A ∨ ¬A)] ([not_not_excluded_middle]). *)
Lemma lem A : ⊢c A ∨ ¬A.
Proof. etrans; [apply ipl_to_cpl, not_not_excluded_middle | apply cdne]. Qed.

Lemma dne_iff A : ¬¬A ⊣⊢c A.
Proof. split; [apply cdne | apply ipl_to_cpl, dni]. Qed.

(** _Proof by cases on [A]_: the classical reasoning principle. Under any
    hypothesis [C], it is enough to derive [D] once assuming [A] and once
    assuming [¬A]. *)
Lemma by_cases C A D : C ∧ A ⊢c D -> C ∧ ¬A ⊢c D -> C ⊢c D.
Proof.
  intros HA HnA. etrans; [| apply ccase_under; [exact HA | exact HnA]].
  apply candI; [reflexivity |]. etrans; [apply ctopI | apply lem].
Qed.

(** Every principle that [IntuitionisticPropositionalLogic.Kripke]
    refuted is now derivable. Most proofs are case analyses on one
    formula, using [by_cases]. *)
Lemma cpeirce A B : ⊢c peirce A B.
Proof.
  unfold peirce. apply cimpI. apply (by_cases _ A).
  - chyp.
  - apply (cmp _ (A ⟶ B)); [chyp |].
    apply ipl_to_cpl, impI, botE'. apply (mp _ A); hyp.
Qed.

(** Material implication: [A ⟶ B] means "not [A], or [B]". *)
Lemma material_imp A B : A ⟶ B ⊣⊢c ¬A ∨ B.
Proof.
  split.
  - apply (by_cases _ A).
    + etrans; [| apply corI2]. apply ipl_to_cpl. apply (mp _ A); hyp.
    + etrans; [| apply corI1]. chyp.
  - apply ipl_to_cpl, orE.
    + apply impI, botE'. apply (mp _ A); hyp.
    + apply impI. hyp.
Qed.

Lemma cde_morgan_and A B : ¬(A ∧ B) ⊣⊢c ¬A ∨ ¬B.
Proof.
  split; [| apply ipl_to_cpl, de_morgan_and].
  apply (by_cases _ A).
  - etrans; [| apply corI2]. apply ipl_to_cpl, impI.
    apply (mp _ (A ∧ B)); [hyp | apply andI; hyp].
  - etrans; [| apply corI1]. chyp.
Qed.

Lemma contrapose_converse A B : ¬B ⟶ ¬A ⊢c A ⟶ B.
Proof.
  apply cimpI. etrans; [| apply cdne]. apply ipl_to_cpl, impI.
  apply (mp _ A); [| hyp]. apply (mp _ (¬B)); hyp.
Qed.

Lemma cdummett A B : ⊢c dummett A B.
Proof.
  unfold dummett. apply (by_cases _ B).
  - etrans; [| apply corI1]. apply ipl_to_cpl, impI. hyp.
  - etrans; [| apply corI2]. apply ipl_to_cpl, impI, botE'.
    apply (mp _ B); hyp.
Qed.

(** ** Which axiom to add?

    Excluded middle, double-negation elimination and Peirce's law are
    interchangeable as the classical axiom: adding any one of the three
    _schemes_ to IPL gives the others, already _intuitionistically_. The
    instances do not always match, however:

<<
      excluded_middle A      ⊢  double_negation A      (lem_gives_dne)
      peirce A ⊥             ⊢  double_negation A      (peirce_gives_dne)
      double_negation A      ⊢  peirce A B             (dne_gives_peirce)
      double_negation (A∨¬A) ⊢  excluded_middle A      (dne_gives_lem)
>>

    The last line changes the formula, and must:
    [double_negation A ⊬ excluded_middle A] in general
    ([dne_not_gives_lem]). *)

(** Excluded middle for [A] gives DNE for [A]. *)
Lemma lem_gives_dne A : excluded_middle A ⊢ double_negation A.
Proof.
  unfold excluded_middle, double_negation. apply orE; apply impI.
  - hyp.
  - apply botE'. apply (mp _ (¬A)); hyp.
Qed.

(** Peirce's law with [B := ⊥] gives DNE for [A]. *)
Lemma peirce_gives_dne A : peirce A ⊥ ⊢ double_negation A.
Proof.
  unfold peirce, double_negation. apply impI.
  apply (mp _ (¬A ⟶ A)); [hyp |].
  apply impI, botE'. apply (mp _ (¬A)); hyp.
Qed.

(** DNE for [A ∨ ¬A] gives excluded middle for [A], because [¬¬(A ∨ ¬A)]
    is an intuitionistic theorem. *)
Lemma dne_gives_lem A : double_negation (A ∨ ¬A) ⊢ excluded_middle A.
Proof.
  unfold double_negation, excluded_middle.
  apply (mp _ (¬¬(A ∨ ¬A))); [reflexivity |].
  etrans; [apply topI | apply not_not_excluded_middle].
Qed.

(** DNE for [A] gives Peirce's law for [A]: from [(A ⟶ B) ⟶ A], the
    assumption [¬A] yields [A ⟶ B], hence [A], a contradiction. So [¬¬A],
    and DNE concludes [A]. *)
Lemma dne_gives_peirce A B : double_negation A ⊢ peirce A B.
Proof.
  unfold double_negation, peirce. apply impI.
  apply (mp _ (¬¬A)); [hyp |].
  apply impI. apply (mp _ A); [hyp |].
  apply (mp _ (A ⟶ B)); [hyp |].
  apply impI, botE'. apply (mp _ A); hyp.
Qed.

(** The same-formula converse of [dne_gives_lem] fails. In the fork model
    of [Kripke.v], [$0] holds only at [l]. At [root], [¬¬$0] fails (look at
    [r]), so DNE for [$0] holds there; so does it at [l] and [r]. But
    [$0 ∨ ¬$0] fails at [root]. *)
Lemma dne_not_gives_lem : double_negation $0 ⊬ excluded_middle $0.
Proof.
  intros D.
  assert (Hdne : Kripke.forces Kripke.fork_model Kripke.root (double_negation $0)).
  { cbn. intros [] _ Hnn; [exfalso | reflexivity | exfalso];
      apply (Hnn Kripke.r); [by left | | by right |];
      intros w Hw; apply Kripke.fork_leaf_r in Hw; by subst. }
  destruct (Kripke.kripke_soundness _ _ D Kripke.fork_model Kripke.root Hdne)
    as [H | H].
  - discriminate H.
  - exact (H Kripke.l (or_introl eq_refl) eq_refl).
Qed.

(** ** CPL is strictly stronger than IPL

    [⊢c A ∨ ¬A] holds, but [⊢ A ∨ ¬A] does not
    ([IntuitionisticPropositionalLogic.Kripke.not_excluded_middle]). *)
Theorem ipl_strictly_weaker :
  (⊢c excluded_middle $0) ∧ (⊬ excluded_middle $0).
Proof. split; [apply lem | apply Kripke.not_excluded_middle]. Qed.
