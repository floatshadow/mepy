(** * Entails: first-order proofs in context

    The judgement of first-order logic is

<<
      Γ ∣ A ⊢ B        "A implies B, for all values of the variables 0 … Γ-1"
>>

    That reading is the intended one, for formulas whose free variables
    are below [Γ]. The rules do not check it: formulas are raw syntax at
    every [Γ], so [0 ∣ ⊤ ⊢ $17 ≐ $17] is derivable by [≐I]. The index is
    bookkeeping that the quantifier rules shift, and it does not affect
    provability ([ctx_change]).

    The propositional rules are those of [ClassicalPropositionalLogic],
    with a context [Γ] that stays fixed. Quantifiers change the context:
    their premises live in [Γ+1], where the bound variable is the new
    variable [0]. The weakening substitution [↑] carries a formula from
    [Γ] to [Γ+1], making room for that new variable.

<<
     Γ+1 ∣ C.[↑] ⊢ A                            -------------------- ∀E
    ----------------- ∀I                        Γ ∣ ∀' A ⊢ A.[t/]
     Γ ∣ C ⊢ ∀' A

    ------------------- ∃I                       Γ+1 ∣ A ⊢ C.[↑]
    Γ ∣ A.[t/] ⊢ ∃' A                           ----------------- ∃E
                                                 Γ ∣ ∃' A ⊢ C

    ---------------- ≐I       ---------------------------------- ≐E
    Γ ∣ C ⊢ t ≐ t             Γ ∣ s ≐ t ∧ A.[s/] ⊢ A.[t/]
>>

    The side conditions of textbook logic ("[x] is not free in [C]")
    have disappeared. They are replaced by the shape [C.[↑]]: a weakened
    formula does not mention the new variable.

    The rules are the textbook ones, not adjunctions. The adjunctions
    are the first theorems ([ex_adj], [all_adj]):

<<
      Γ ∣ ∃' A ⊢ C   ⟺   Γ+1 ∣ A ⊢ C.[↑]        (∃ ⊣ weakening)
      Γ ∣ C ⊢ ∀' A   ⟺   Γ+1 ∣ C.[↑] ⊢ A        (weakening ⊣ ∀)
>>

    One direction of each is a rule. The other needs _substitution_: a
    derivation stays a derivation when a substitution is applied to it
    ([subst_entails]). That theorem is proved by induction over
    derivations, which is why the inverse directions are not taken as
    primitive rules.

    ** What is the context for?

    No rule ever checks that a formula only uses the variables of [Γ].
    Domains are nonempty, so a context can always be extended or
    shrunk: [ctx_change] shows that provability does not depend on [Γ].
    The context records _which algebra_ a judgement lives in. That makes
    the statements of the adjunctions honest. In logics that allow empty
    domains, the context would also carry logical content. *)

From ClassicalFirstOrderLogic Require Export Syntax.
From ClassicalPropositionalLogic Require TruthTables.

Local Open Scope fol_scope.

Reserved Notation "Γ ∣ A ⊢ B" (at level 92, A at level 91, B at level 91, no associativity).

(** ** The rules *)
Inductive entails : nat -> form -> form -> Prop :=
(* identity and composition *)
| ax Γ A :          Γ ∣ A ⊢ A
| cut Γ A B C :     Γ ∣ A ⊢ B -> Γ ∣ B ⊢ C -> Γ ∣ A ⊢ C
(* the propositional connectives, as in classical propositional logic *)
| topI Γ A :        Γ ∣ A ⊢ ⊤
| botE Γ A :        Γ ∣ ⊥ ⊢ A
| andI Γ C A B :    Γ ∣ C ⊢ A -> Γ ∣ C ⊢ B -> Γ ∣ C ⊢ A ∧ B
| andE1 Γ A B :     Γ ∣ A ∧ B ⊢ A
| andE2 Γ A B :     Γ ∣ A ∧ B ⊢ B
| orI1 Γ A B :      Γ ∣ A ⊢ A ∨ B
| orI2 Γ A B :      Γ ∣ B ⊢ A ∨ B
| orE Γ A B C :     Γ ∣ A ⊢ C -> Γ ∣ B ⊢ C -> Γ ∣ A ∨ B ⊢ C
| impI Γ C A B :    Γ ∣ C ∧ A ⊢ B -> Γ ∣ C ⊢ A ⟶ B
| impE Γ C A B :    Γ ∣ C ⊢ A ⟶ B -> Γ ∣ C ∧ A ⊢ B
| dne Γ A :         Γ ∣ ¬¬A ⊢ A
(* quantifiers *)
| allI Γ C A :      S Γ ∣ C.[↑] ⊢ A -> Γ ∣ C ⊢ ∀' A
| allE Γ A t :      Γ ∣ ∀' A ⊢ A.[t/]
| exI Γ A t :       Γ ∣ A.[t/] ⊢ ∃' A
| exE Γ A C :       S Γ ∣ A ⊢ C.[↑] -> Γ ∣ ∃' A ⊢ C
(* equality *)
| eqI Γ C t :       Γ ∣ C ⊢ t ≐ t
| eqE Γ A s t :     Γ ∣ s ≐ t ∧ A.[s/] ⊢ A.[t/]
where "Γ ∣ A ⊢ B" := (entails Γ A B).

Notation "Γ ∣ A ⊬ B" := (not (Γ ∣ A ⊢ B))
  (at level 92, A at level 91, B at level 91, no associativity).

(** ** The propositional part

    These lemmas are copies of [IntuitionisticPropositionalLogic.Entails],
    in a fixed context. *)
#[export] Instance entails_preorder Γ : PreOrder (entails Γ).
Proof. split; [intros A; apply ax | intros A B C; apply cut]. Qed.

#[export] Instance entails_rewrite Γ : RewriteRelation (entails Γ) := {}.

Lemma and_spec Γ C A B : Γ ∣ C ⊢ A ∧ B ↔ (Γ ∣ C ⊢ A) ∧ (Γ ∣ C ⊢ B).
Proof.
  split.
  - intros H. split; etrans; [exact H | apply andE1 | exact H | apply andE2].
  - intros [HA HB]. by apply andI.
Qed.

Lemma or_spec Γ A B C : Γ ∣ A ∨ B ⊢ C ↔ (Γ ∣ A ⊢ C) ∧ (Γ ∣ B ⊢ C).
Proof.
  split.
  - intros H. split; etrans; [apply orI1 | exact H | apply orI2 | exact H].
  - intros [HA HB]. by apply orE.
Qed.

Lemma imp_spec Γ C A B : Γ ∣ C ∧ A ⊢ B ↔ Γ ∣ C ⊢ A ⟶ B.
Proof. split; [apply impI | apply impE]. Qed.

Lemma eval Γ A B : Γ ∣ (A ⟶ B) ∧ A ⊢ B.
Proof. apply impE, ax. Qed.

Lemma andE1' Γ A B C : Γ ∣ A ⊢ C -> Γ ∣ A ∧ B ⊢ C.
Proof. intros H. etrans; [apply andE1 | exact H]. Qed.

Lemma andE2' Γ A B C : Γ ∣ B ⊢ C -> Γ ∣ A ∧ B ⊢ C.
Proof. intros H. etrans; [apply andE2 | exact H]. Qed.

Lemma mp Γ C A B : Γ ∣ C ⊢ A ⟶ B -> Γ ∣ C ⊢ A -> Γ ∣ C ⊢ B.
Proof. intros H1 H2. etrans; [apply andI; [exact H1 | exact H2] | apply eval]. Qed.

(** The "assumption" tactic: [Γ ∣ C ⊢ A] when [A] is a conjunct of [C]. *)
Ltac hyp :=
  first
    [ apply ax
    | apply topI
    | etrans; [apply andE1 | hyp]
    | etrans; [apply andE2 | hyp] ].

Lemma and_mono Γ A A' B B' : Γ ∣ A ⊢ A' -> Γ ∣ B ⊢ B' -> Γ ∣ A ∧ B ⊢ A' ∧ B'.
Proof. intros HA HB. apply andI; [by apply andE1' | by apply andE2']. Qed.

Lemma or_mono Γ A A' B B' : Γ ∣ A ⊢ A' -> Γ ∣ B ⊢ B' -> Γ ∣ A ∨ B ⊢ A' ∨ B'.
Proof.
  intros HA HB. apply orE; etrans; [exact HA | apply orI1 | exact HB | apply orI2].
Qed.

Lemma imp_mono Γ A A' B B' : Γ ∣ A' ⊢ A -> Γ ∣ B ⊢ B' -> Γ ∣ A ⟶ B ⊢ A' ⟶ B'.
Proof.
  intros HA HB. apply impI.
  etrans; [apply and_mono; [reflexivity | exact HA] |].
  etrans; [apply eval | exact HB].
Qed.

#[export] Instance FAnd_proper Γ : Proper (entails Γ ==> entails Γ ==> entails Γ) FAnd.
Proof. intros ??????. by apply and_mono. Qed.
#[export] Instance FOr_proper Γ : Proper (entails Γ ==> entails Γ ==> entails Γ) FOr.
Proof. intros ??????. by apply or_mono. Qed.
#[export] Instance FImp_proper Γ :
  Proper (flip (entails Γ) ==> entails Γ ==> entails Γ) FImp.
Proof. intros ??????. by apply imp_mono. Qed.

Lemma exchange Γ A B : Γ ∣ A ∧ B ⊢ B ∧ A.
Proof. apply andI; hyp. Qed.

(** ** Every classical tautology is a theorem

    The propositional rules above are those of the calculus [⊢c] of
    [ClassicalPropositionalLogic.Entails]. So every classical
    propositional derivation can be replayed here, after its atoms are
    replaced by first-order formulas. [embed σ] performs that
    replacement: atom [$p] becomes [σ p]. *)
Module PF := IntuitionisticPropositionalLogic.Formula.
Module PE := ClassicalPropositionalLogic.Entails.
Module PT := ClassicalPropositionalLogic.TruthTables.

Fixpoint embed (σ : nat -> form) (A : PF.form) : form :=
  match A with
  | PF.FVar p => σ p
  | PF.FBot => ⊥
  | PF.FTop => ⊤
  | PF.FAnd A B => embed σ A ∧ embed σ B
  | PF.FOr A B => embed σ A ∨ embed σ B
  | PF.FImp A B => embed σ A ⟶ embed σ B
  end.

Theorem cpl_embed Γ σ A B : PE.centails A B -> Γ ∣ embed σ A ⊢ embed σ B.
Proof. induction 1; cbn in *; eauto using entails. Qed.

(** Combined with the truth-table decision procedure of
    [ClassicalPropositionalLogic.TruthTables], this proves propositional
    tautologies by computation. *)
Lemma tautology Γ σ A B : PT.tt_check A B = true -> Γ ∣ embed σ A ⊢ embed σ B.
Proof. intros H. by apply cpl_embed, PT.tt_check_correct. Qed.

(** The tactic [taut] finds the propositional structure of a goal
    [Γ ∣ P ⊢ Q] by itself. Every subformula that is not built from
    [⊥ ⊤ ∧ ∨ ⟶] (atoms, equations, quantified formulas) becomes a
    propositional variable. The truth table is then checked by [vm_compute]. *)
Ltac taut_atoms A l :=
  lazymatch A with
  | FAnd ?A1 ?A2 => let l := taut_atoms A1 l in taut_atoms A2 l
  | FOr ?A1 ?A2 => let l := taut_atoms A1 l in taut_atoms A2 l
  | FImp ?A1 ?A2 => let l := taut_atoms A1 l in taut_atoms A2 l
  | FBot => l
  | FTop => l
  | _ => lazymatch l with
         | context [cons A _] => l
         | _ => constr:(cons A l)
         end
  end.

Ltac taut_index A l :=
  lazymatch l with
  | cons A _ => constr:(0)
  | cons _ ?l => let n := taut_index A l in constr:(S n)
  end.

Ltac taut_reify A l :=
  lazymatch A with
  | FAnd ?A1 ?A2 =>
      let a := taut_reify A1 l in let b := taut_reify A2 l in constr:(PF.FAnd a b)
  | FOr ?A1 ?A2 =>
      let a := taut_reify A1 l in let b := taut_reify A2 l in constr:(PF.FOr a b)
  | FImp ?A1 ?A2 =>
      let a := taut_reify A1 l in let b := taut_reify A2 l in constr:(PF.FImp a b)
  | FBot => constr:(PF.FBot)
  | FTop => constr:(PF.FTop)
  | _ => let n := taut_index A l in constr:(PF.FVar n)
  end.

Ltac taut :=
  lazymatch goal with
  | |- ?Γ ∣ ?P ⊢ ?Q =>
      let l := taut_atoms P (@nil form) in
      let l := taut_atoms Q l in
      let a := taut_reify P l in
      let b := taut_reify Q l in
      change (Γ ∣ embed (λ n, nth n l ⊥) a ⊢ embed (λ n, nth n l ⊥) b);
      apply tautology; vm_compute; reflexivity
  end.

Example taut_demo Γ A B : Γ ∣ ¬(∀' A ∧ ∃' B) ⊢ ¬∀' A ∨ ¬∃' B.
Proof. taut. Qed.

(** ** Substitution preserves derivations

    This is the central structural theorem. A derivation in context [Γ]
    remains a derivation after any substitution [σ], in any context [Δ].
    In categorical terms: substitution is a functor between the algebras
    of the two contexts.

    Under a quantifier, [σ] becomes [⇑σ]. The rules then match because
    of the equations [shift_up] and [inst_subst] of [Syntax.v]. *)
Theorem subst_entails Γ A B :
  Γ ∣ A ⊢ B -> ∀ Δ σ, Δ ∣ A.[σ] ⊢ B.[σ].
Proof.
  induction 1; intros Δ σ; cbn [fsubst]; try (by econstructor; eauto).
  - (* ∀I *) apply allI. rewrite <- shift_up. apply IHentails.
  - (* ∀E *) rewrite inst_subst. apply allE.
  - (* ∃I *) rewrite inst_subst. apply exI.
  - (* ∃E *) apply exE. rewrite <- shift_up. apply IHentails.
  - (* ≐E *) rewrite !inst_subst. apply eqE.
Qed.

(** The context does not affect provability. *)
Corollary ctx_change Γ Δ A B : Γ ∣ A ⊢ B -> Δ ∣ A ⊢ B.
Proof. intros H. rewrite <- (fsubst_id A), <- (fsubst_id B). by apply (subst_entails Γ). Qed.

(** Weakening moves a derivation into a larger context. *)
Corollary weaken Γ A B : Γ ∣ A ⊢ B -> S Γ ∣ A.[↑] ⊢ B.[↑].
Proof. intros H. by apply (subst_entails _ _ _ H). Qed.

(** Instantiation moves a derivation into a smaller one. *)
Corollary instantiate Γ A B t : S Γ ∣ A ⊢ B -> Γ ∣ A.[t/] ⊢ B.[t/].
Proof. intros H. by apply (subst_entails _ _ _ H). Qed.

(** ** The adjunctions

    The unit of [∃ ⊣ wk] and the counit of [wk ⊣ ∀]: in context [Γ+1],
    every [A] implies the weakening of [∃' A], and the weakening of
    [∀' A] implies [A]. Both instantiate the quantifier with the new
    variable [$0]. *)
Lemma ex_unit Γ A : S Γ ∣ A ⊢ (∃' A).[↑].
Proof.
  cbn [fsubst]. pose proof (exI (S Γ) A.[⇑↑] ($0)) as H.
  by rewrite up_shift_inst in H.
Qed.

Lemma all_counit Γ A : S Γ ∣ (∀' A).[↑] ⊢ A.
Proof.
  cbn [fsubst]. pose proof (allE (S Γ) A.[⇑↑] ($0)) as H.
  by rewrite up_shift_inst in H.
Qed.

(** [∃] is left adjoint to weakening. *)
Theorem ex_adj Γ A C : Γ ∣ ∃' A ⊢ C ↔ S Γ ∣ A ⊢ C.[↑].
Proof.
  split; [| apply exE]. intros H.
  etrans; [apply ex_unit | by apply weaken].
Qed.

(** [∀] is right adjoint to weakening. *)
Theorem all_adj Γ C A : Γ ∣ C ⊢ ∀' A ↔ S Γ ∣ C.[↑] ⊢ A.
Proof.
  split; [| apply allI]. intros H.
  etrans; [by apply weaken | apply all_counit].
Qed.

(** Adjoints are monotone. *)
Lemma ex_mono Γ A B : S Γ ∣ A ⊢ B -> Γ ∣ ∃' A ⊢ ∃' B.
Proof. intros H. apply ex_adj. etrans; [exact H | apply ex_unit]. Qed.

Lemma all_mono Γ A B : S Γ ∣ A ⊢ B -> Γ ∣ ∀' A ⊢ ∀' B.
Proof. intros H. apply all_adj. etrans; [apply all_counit | exact H]. Qed.

(** The textbook rules in "rule form", with the cut built in. *)
Lemma exI' Γ C A t : Γ ∣ C ⊢ A.[t/] -> Γ ∣ C ⊢ ∃' A.
Proof. intros H. etrans; [exact H | apply exI]. Qed.

Lemma allE' Γ C A t : Γ ∣ A.[t/] ⊢ C -> Γ ∣ ∀' A ⊢ C.
Proof. intros H. etrans; [apply allE | exact H]. Qed.

(** ** Frobenius reciprocity

    [∃E] has no side context, just like [∨E] in the propositional
    tutorials. Implication again recovers the side context: [∃']
    commutes with conjunction by a formula that does not mention the
    bound variable. *)
Lemma frobenius Γ A C : Γ ∣ ∃' A ∧ C ⊢ ∃' (A ∧ C.[↑]).
Proof.
  apply impE, exE, impI. apply ex_unit.
Qed.

Lemma frobenius_inv Γ A C : Γ ∣ ∃' (A ∧ C.[↑]) ⊢ ∃' A ∧ C.
Proof.
  apply exE, and_mono; [apply ex_unit | done].
Qed.

(** ** The quantifiers are dual

    Classically, [∀] is definable from [∃]: [∀' A ⊣⊢ ¬∃'¬A]. A cylindric
    algebra therefore needs only cylindrifications. *)
Lemma all_ex_dual Γ A : Γ ∣ ∀' A ⊢ ¬∃' ¬A.
Proof.
  apply impI. etrans; [apply exchange |]. etrans; [apply frobenius |].
  apply exE. apply (mp _ _ A); [hyp |].
  apply andE2', all_counit.
Qed.

Lemma ex_all_dual Γ A : Γ ∣ ¬∃' ¬A ⊢ ∀' A.
Proof.
  apply allI. cbn [fsubst]. etrans; [| apply dne]. apply impI.
  apply (mp _ _ (∃' ¬A.[⇑↑])); [hyp |]. apply andE2'.
  pose proof (exI (S Γ) (¬A.[⇑↑]) ($0)) as H. cbn [fsubst] in H.
  by rewrite up_shift_inst in H.
Qed.

(** ** Equality

    [≐E] is Leibniz's law: equal terms satisfy the same formulas. Taking
    for [A] a formula with one occurrence of the new variable [$0] gives
    symmetry and transitivity. *)
Lemma eq_sym Γ s t : Γ ∣ s ≐ t ⊢ t ≐ s.
Proof.
  pose proof (eqE Γ ($0 ≐ s.[↑]ₜ) s t) as H. cbn in H. rewrite !tshift_inst in H.
  etrans; [| exact H]. apply andI; [done | apply eqI].
Qed.

Lemma eq_trans Γ r s t : Γ ∣ r ≐ s ∧ s ≐ t ⊢ r ≐ t.
Proof.
  pose proof (eqE Γ (r.[↑]ₜ ≐ $0) s t) as H. cbn in H. rewrite !tshift_inst in H.
  etrans; [apply exchange | exact H].
Qed.
