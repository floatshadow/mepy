(** * Entails: a proof system with one formula on each side

    Most presentations of IPL use a context of hypotheses: natural
    deduction or Gentzen's LJ derive judgements [A₁, …, Aₙ ⊢ B]. This file
    uses the simplest judgement possible, with _exactly one formula on each
    side_:

<<
        A ⊢ B          "B follows from A"
>>

    One hypothesis is enough, because a list of hypotheses can be packed
    into their conjunction [A₁ ∧ … ∧ Aₙ]. The last section of this file
    makes that precise and recovers the familiar context-based rules.

    Why bother? With one formula on each side, [⊢] behaves like the order
    [≤] of a lattice. Each rule says either that [⊢] is a preorder, or
    characterizes one connective by a _universal property_:

    - [A ∧ B] is the greatest formula below both [A] and [B];
    - [A ∨ B] is the least formula above both [A] and [B];
    - [A ⟶ B] is the greatest [C] with [C ∧ A ⊢ B].

    These are, word for word, the axioms of a Heyting algebra
    ([Heyting.v]). That is why soundness ([Semantics.v]) and completeness
    ([Lindenbaum.v]) for Heyting algebras are almost immediate. *)

From IntuitionisticPropositionalLogic Require Export Formula.

Local Open Scope ipl_scope.

Reserved Notation "A ⊢ B" (at level 92, no associativity).

(** ** The rules

    The rules come in natural-deduction pairs. An _introduction_ rule
    ([…I]) says how to prove a connective, so the connective is on the
    right of [⊢]. An _elimination_ rule ([…E]) says how to use it, so the
    connective is on the left.

<<
   ----- ax       A ⊢ B   B ⊢ C
   A ⊢ A          -------------- cut
                      A ⊢ C

   ----- ⊤I       ----- ⊥E
   A ⊢ ⊤          ⊥ ⊢ A

   C ⊢ A   C ⊢ B        ----------- ∧E₁    ----------- ∧E₂
   -------------- ∧I    A ∧ B ⊢ A          A ∧ B ⊢ B
     C ⊢ A ∧ B

   ----------- ∨I₁    ----------- ∨I₂      A ⊢ C   B ⊢ C
   A ⊢ A ∨ B          B ⊢ A ∨ B            -------------- ∨E
                                             A ∨ B ⊢ C

     C ∧ A ⊢ B               C ⊢ A ⟶ B
   ------------- ⟶I        ------------- ⟶E
    C ⊢ A ⟶ B               C ∧ A ⊢ B
>>

    Four features of this calculus are worth knowing.

    - Every rule is one Heyting algebra law of [Heyting.v], or one
      direction of a law.
    - [⟶I] and [⟶E] are _inverse_ rules. Together they say
      [C ∧ A ⊢ B ↔ C ⊢ A ⟶ B], which is the law [impl_spec] of Heyting
      algebras, [z ⊓ x ⊑ y ↔ z ⊑ x ⇨ y], read in both directions. Taking
      [C := A ⟶ B] in [⟶E] gives the evaluation axiom
      [(A ⟶ B) ∧ A ⊢ B] ([eval] below).
    - The other eliminations are _axioms_, such as [A ∧ B ⊢ A]. To use
      one in a larger context, compose it with [cut]. Rules such as
      [A ⊢ C → A ∧ B ⊢ C] are derivable, see [andE1'] below.
    - [cut] is a primitive rule and cannot be eliminated. For example,
      [A ∧ (A ⟶ B) ⊢ B] needs a [cut]: first swap the conjuncts, then
      apply [eval]. This calculus is therefore a poor fit for proof search
      or for proving that a formula is _not_ derivable. Semantics does the
      second job instead ([Kripke.v]).
    - [∨E] has no side context. Reasoning by cases _under a hypothesis_
      [C], [C ∧ (A ∨ B) ⊢ D], is still derivable, but only through
      implication. [distr] below shows how. *)
Inductive entails : form -> form -> Prop :=
(* identity and composition *)
| ax A :
    A ⊢ A
| cut A B C :
    A ⊢ B ->
    B ⊢ C ->
    A ⊢ C
(* truth and falsity *)
| topI A :
    A ⊢ ⊤
| botE A :
    ⊥ ⊢ A
(* conjunction *)
| andI C A B :
    C ⊢ A ->
    C ⊢ B ->
    C ⊢ A ∧ B
| andE1 A B :
    A ∧ B ⊢ A
| andE2 A B :
    A ∧ B ⊢ B
(* disjunction *)
| orI1 A B :
    A ⊢ A ∨ B
| orI2 A B :
    B ⊢ A ∨ B
| orE A B C :
    A ⊢ C ->
    B ⊢ C ->
    A ∨ B ⊢ C
(* implication *)
| impI C A B :
    C ∧ A ⊢ B ->
    C ⊢ A ⟶ B
| impE C A B :
    C ⊢ A ⟶ B ->
    C ∧ A ⊢ B
where "A ⊢ B" := (entails A B) : ipl_scope.

(** [A ⊬ B] says that [A ⊢ B] is not derivable. A _theorem_ is a formula
    that follows from [⊤], written [⊢ A]; [⊬ A] says that [A] is not a
    theorem. *)
Notation "A ⊬ B" := (not (A ⊢ B)) (at level 92, no associativity) : ipl_scope.
Notation "⊢ A" := (⊤ ⊢ A) (at level 92, no associativity) : ipl_scope.
Notation "⊬ A" := (⊤ ⊬ A) (at level 92, no associativity) : ipl_scope.

(** ** [⊢] is a preorder

    [ax] and [cut] say that [⊢] is reflexive and transitive. Registering
    this with Rocq's setoid library unlocks the [reflexivity], [etrans] and
    [rewrite] tactics for [⊢]. *)
#[export] Instance entails_preorder : PreOrder entails.
Proof. split; [intros A; apply ax | intros A B C; apply cut]. Qed.

#[export] Instance entails_rewrite : RewriteRelation entails := {}.

(** ** The universal properties

    Each connective is determined by an "if and only if". In categorical
    terms, the entailment preorder is a _thin_ category [C]:
    - its objects are the formulas;
    - there is one arrow from [A] to [B] when [A ⊢ B], and none
      otherwise. Identities are [ax] and composition is [cut].

    The derivations themselves are not the arrows: only whether [A ⊢ B]
    holds matters. In this category
    - [⊤] is the terminal object;
    - [⊥] is the initial object;
    - [A ∧ B] is the product of [A] and [B];
    - [A ∨ B] is the coproduct of [A] and [B];
    - [A ⟶ B] is the exponential, with evaluation [(A ⟶ B) ∧ A ⊢ B].

    So [C] is a bicartesian closed preorder. The lemmas below say exactly
    when a product, coproduct or exponential admits an arrow; for
    instance [C ∧ A ⊢ B] iff [C ⊢ A ⟶ B] ([imp_spec]). *)

(** The universal properties of conjunction, product object *)
Lemma and_spec C A B : C ⊢ A ∧ B ↔ (C ⊢ A) ∧ (C ⊢ B).
Proof.
  split.
  - intros H. split; etrans; [exact H | apply andE1 | exact H | apply andE2].
  - intros [HA HB]. by apply andI.
Qed.

(** The universal properties of disjunction, co-product object *)
Lemma or_spec A B C : A ∨ B ⊢ C ↔ (A ⊢ C) ∧ (B ⊢ C).
Proof.
  split.
  - intros H. split; etrans; [apply orI1 | exact H | apply orI2 | exact H].
  - intros [HA HC]. by apply orE.
Qed.

(** The law for implication is the logical form of _currying_: a proof
    of [B] from two hypotheses [C] and [A] is the same as a proof of
    [A ⟶ B] from [C] alone. *)
Lemma imp_spec C A B : C ∧ A ⊢ B ↔ C ⊢ A ⟶ B.
Proof. split; [apply impI | apply impE]. Qed.

(** Evaluation: [⟶E] applied to the identity [A ⟶ B ⊢ A ⟶ B]. *)
Lemma eval A B : (A ⟶ B) ∧ A ⊢ B.
Proof. apply impE, ax. Qed.

(** Elimination rules in "rule form", with the cut built in. *)
Lemma andE1' A B C : A ⊢ C -> A ∧ B ⊢ C.
Proof. intros H. etrans; [apply andE1 | exact H]. Qed.

Lemma andE2' A B C : B ⊢ C -> A ∧ B ⊢ C.
Proof. intros H. etrans; [apply andE2 | exact H]. Qed.

Lemma botE' A B : A ⊢ ⊥ -> A ⊢ B.
Proof. intros H. etrans; [exact H | apply botE]. Qed.

(** Modus ponens under a hypothesis [C]. *)
Lemma mp C A B : C ⊢ A ⟶ B -> C ⊢ A -> C ⊢ B.
Proof. intros H1 H2. etrans; [apply andI; [exact H1 | exact H2] | apply eval]. Qed.

(** ** Using a conjunction as a context

    When a hypothesis is a conjunction [C₁ ∧ (C₂ ∧ …)], its conjuncts act
    like a context of hypotheses. The tactic [hyp] proves [C ⊢ A] when [A]
    is one of the conjuncts of [C], however deeply nested. It is the
    "assumption" rule of this calculus. *)
Ltac hyp :=
  first
    [ apply ax
    | apply topI
    | etrans; [apply andE1 | hyp]
    | etrans; [apply andE2 | hyp] ].

Example hyp_demo A B C : A ∧ (B ∧ C) ⊢ C.
Proof. hyp. Qed.

(** ** Connectives are monotone

    [∧] and [∨] are monotone in both arguments. [⟶] is _antitone_ in its
    first argument: a weaker premise gives a stronger implication. As
    [Proper] instances these facts let [rewrite] replace a formula by a
    stronger or weaker one, in any position where that is sound. *)
Lemma and_mono A A' B B' : A ⊢ A' -> B ⊢ B' -> A ∧ B ⊢ A' ∧ B'.
Proof. intros HA HB. apply andI; [by apply andE1' | by apply andE2']. Qed.

Lemma or_mono A A' B B' : A ⊢ A' -> B ⊢ B' -> A ∨ B ⊢ A' ∨ B'.
Proof.
  intros HA HB. apply orE; etrans; [exact HA | apply orI1 | exact HB | apply orI2].
Qed.

Lemma imp_mono A A' B B' : A' ⊢ A -> B ⊢ B' -> A ⟶ B ⊢ A' ⟶ B'.
Proof.
  intros HA HB. apply impI.
  etrans; [apply and_mono; [reflexivity | exact HA] |].
  etrans; [apply eval | exact HB].
Qed.

#[export] Instance FAnd_proper : Proper (entails ==> entails ==> entails) FAnd.
Proof. intros ??????. by apply and_mono. Qed.
#[export] Instance FOr_proper : Proper (entails ==> entails ==> entails) FOr.
Proof. intros ??????. by apply or_mono. Qed.
#[export] Instance FImp_proper : Proper (flip entails ==> entails ==> entails) FImp.
Proof. intros ??????. by apply imp_mono. Qed.

(** ** Structural rules are theorems

    Calculi with contexts need _structural rules_. Weakening drops a
    hypothesis, contraction duplicates one, and exchange reorders them.
    Here the "context" is a conjunction, so the structural rules are
    ordinary facts about [∧]. *)
Lemma weakening C A : C ∧ A ⊢ C.
Proof. apply andE1. Qed.

Lemma contraction A : A ⊢ A ∧ A.
Proof. by apply andI. Qed.

Lemma exchange A B : A ∧ B ⊢ B ∧ A.
Proof. apply andI; hyp. Qed.

Lemma and_assoc A B C : (A ∧ B) ∧ C ⊢ A ∧ (B ∧ C).
Proof. repeat apply andI; hyp. Qed.

(** The example from the discussion of [cut]: the hypotheses come in the
    "wrong" order for [eval], and [exchange] fixes that. *)
Example cut_needed A B : A ∧ (A ⟶ B) ⊢ B.
Proof. etrans; [apply exchange | apply eval]. Qed.

(** ** Reasoning by cases under a hypothesis

    [∨E] only applies when the disjunction is the whole left-hand side.
    In practice the disjunction often sits next to other hypotheses, as
    in [C ∧ (A ∨ B)]. Implication lets us move [C] to the right, do the
    case analysis there, and move [C] back:

<<
       C ∧ A ⊢ D              C ∧ B ⊢ D
     ----------- ⟶I, ∧ swap   ----------- ⟶I, ∧ swap
     A ⊢ C ⟶ D                B ⊢ C ⟶ D
     ------------------------------------ ∨E
              A ∨ B ⊢ C ⟶ D
     ------------------------------------ imp_spec, ∧ swap
              C ∧ (A ∨ B) ⊢ D
>>

    [case_under] is that argument. Distributivity is the special case
    where [D] is [(C ∧ A) ∨ (C ∧ B)]. Without [⟶], distributivity would
    have to be a separate rule. Its algebraic counterpart is the fact that
    every Heyting algebra is a distributive lattice. *)
Lemma case_under C A B D : C ∧ A ⊢ D -> C ∧ B ⊢ D -> C ∧ (A ∨ B) ⊢ D.
Proof.
  intros HA HB.
  rewrite exchange. apply imp_spec, orE; apply imp_spec; by rewrite exchange.
Qed.

Lemma distr C A B : C ∧ (A ∨ B) ⊢ (C ∧ A) ∨ (C ∧ B).
Proof. apply case_under; [apply orI1 | apply orI2]. Qed.

(** ** Interderivability

    [A ⊣⊢ B] says that [A] and [B] derive each other. It is an
    equivalence relation, and every connective respects it, so [rewrite]
    works with [⊣⊢] in any position. In the Lindenbaum algebra
    ([Lindenbaum.v]) [⊣⊢] plays the role of equality. *)
Definition interderivable (A B : form) : Prop := (A ⊢ B) ∧ (B ⊢ A).
Notation "A ⊣⊢ B" := (interderivable A B) (at level 92, no associativity) : ipl_scope.

#[export] Instance interderivable_equivalence : Equivalence interderivable.
Proof.
  split.
  - intros A. split; reflexivity.
  - intros A B [H1 H2]. by split.
  - intros A B C [H1 H2] [H3 H4]. split; by etrans.
Qed.

#[export] Instance interderivable_rewrite : RewriteRelation interderivable := {}.

#[export] Instance entails_interderivable_proper :
  Proper (interderivable ==> interderivable ==> iff) entails.
Proof.
  intros A A' [HA HA'] B B' [HB HB']. split; intros H.
  - by rewrite HA', <- HB.
  - by rewrite HA, <- HB'.
Qed.

#[export] Instance FAnd_interderivable_proper :
  Proper (interderivable ==> interderivable ==> interderivable) FAnd.
Proof. intros A A' [] B B' []. split; by apply and_mono. Qed.
#[export] Instance FOr_interderivable_proper :
  Proper (interderivable ==> interderivable ==> interderivable) FOr.
Proof. intros A A' [] B B' []. split; by apply or_mono. Qed.
#[export] Instance FImp_interderivable_proper :
  Proper (interderivable ==> interderivable ==> interderivable) FImp.
Proof. intros A A' [] B B' []. split; by apply imp_mono. Qed.

(** ** Examples: negation

    Recall that [¬A] is [A ⟶ ⊥]. Each law below is provable, but the
    converses marked "not provable" are refuted in [Kripke.v]. *)

(** [A ⊢ ¬¬A]: a proof of [A] refutes every refutation of [A].
    (The converse [¬¬A ⊢ A] is not provable.) *)
Lemma dni A : A ⊢ ¬¬A.
Proof. apply impI. apply (mp _ A); hyp. Qed.

(** Triple negation collapses. *)
Lemma triple_neg A : ¬¬¬A ⊣⊢ ¬A.
Proof. split; [apply imp_mono; [apply dni | reflexivity] | apply dni]. Qed.

(** Contraposition. (Its converse [¬B ⟶ ¬A ⊢ A ⟶ B] is not provable:
    with [A := ⊤] it would give double-negation elimination.) *)
Lemma contrapose A B : A ⟶ B ⊢ ¬B ⟶ ¬A.
Proof.
  apply impI, impI.
  apply (mp _ B); [hyp |]. apply (mp _ A); hyp.
Qed.

(** One De Morgan law is an equivalence. Its proof of [¬A ∧ ¬B ⊢ ¬(A ∨ B)]
    is the case analysis under a hypothesis described above. *)
Lemma de_morgan_or A B : ¬(A ∨ B) ⊣⊢ ¬A ∧ ¬B.
Proof.
  split.
  - apply andI; apply imp_mono; [apply orI1 | reflexivity | apply orI2 | reflexivity].
  - apply impI, case_under.
    + apply (mp _ A); hyp.
    + apply (mp _ B); hyp.
Qed.

(** The other De Morgan law only holds in one direction. (Its converse
    [¬(A ∧ B) ⊢ ¬A ∨ ¬B] is not provable.) *)
Lemma de_morgan_and A B : ¬A ∨ ¬B ⊢ ¬(A ∧ B).
Proof.
  apply orE; apply impI.
  - apply (mp _ A); hyp.
  - apply (mp _ B); hyp.
Qed.

(** Excluded middle is not provable, but it cannot be refuted either:
    its double negation is a theorem. The proof is the standard trick.
    Assume [¬(A ∨ ¬A)]. Then [A] would give [A ∨ ¬A], so [¬A]. But [¬A]
    also gives [A ∨ ¬A]. Contradiction. *)
Lemma not_not_excluded_middle A : ⊢ ¬¬ excluded_middle A.
Proof.
  unfold excluded_middle. apply impI.
  assert (HnA : ⊤ ∧ ¬(A ∨ ¬A) ⊢ ¬A).
  { apply impI. apply (mp _ (A ∨ ¬A)); [hyp |].
    etrans; [| apply orI1]. hyp. }
  apply (mp _ (A ∨ ¬A)); [hyp |].
  etrans; [exact HnA | apply orI2].
Qed.

(** [ex falso]: a contradiction proves anything. *)
Lemma non_contradiction A B : A ∧ ¬A ⊢ B.
Proof. apply botE'. apply (mp _ A); hyp. Qed.

(** ** Examples: implication *)
Lemma curry A B C : (A ∧ B ⟶ C) ⊣⊢ (A ⟶ B ⟶ C).
Proof.
  split.
  - apply impI, impI. apply (mp _ (A ∧ B)); [hyp |]. apply andI; hyp.
  - apply impI. apply (mp _ B); [| hyp]. apply (mp _ A); hyp.
Qed.

(** The deduction theorem: [A ⊢ B] holds exactly when [A ⟶ B] is a
    theorem. So the judgement [⊢] can be internalized as the connective
    [⟶]. *)
Lemma deduction A B : A ⊢ B ↔ ⊢ A ⟶ B.
Proof.
  rewrite <- imp_spec. split; intros H.
  - by apply andE2'.
  - etrans; [| exact H]. apply andI; [apply topI | reflexivity].
Qed.

(** ** From one hypothesis to many

    The familiar judgement [A₁, …, Aₙ ⊢ B] is recovered by packing the
    list of hypotheses into a conjunction:
    [⋀[A₁; …; Aₙ] = A₁ ∧ (… ∧ (Aₙ ∧ ⊤))]. *)
Fixpoint big_and (Γ : list form) : form :=
  match Γ with
  | [] => ⊤
  | A :: Γ => A ∧ big_and Γ
  end.

Notation "⋀ Γ" := (big_and Γ) (at level 20, format "⋀ Γ") : ipl_scope.

Definition ctx_entails (Γ : list form) (A : form) : Prop := ⋀Γ ⊢ A.
Notation "Γ ⊢* A" := (ctx_entails Γ A) (at level 92, no associativity) : ipl_scope.

(** One hypothesis is the special case of a one-element list. *)
Lemma ctx_single A B : [A] ⊢* B ↔ A ⊢ B.
Proof.
  unfold ctx_entails; cbn [big_and]. split; intros H.
  - etrans; [| exact H]. apply andI; [reflexivity | apply topI].
  - by apply andE1'.
Qed.

(** The rules of natural deduction with contexts are all derivable. *)
Lemma ctx_hyp Γ A : A ∈ Γ -> Γ ⊢* A.
Proof.
  unfold ctx_entails. induction Γ as [| B Γ IH]; intros HA.
  - by apply elem_of_nil in HA.
  - cbn [big_and]. apply elem_of_cons in HA as [-> | HA].
    + apply andE1.
    + apply andE2'. by apply IH.
Qed.

Lemma ctx_weaken Γ Δ A : Γ ⊆ Δ -> Γ ⊢* A -> Δ ⊢* A.
Proof.
  unfold ctx_entails. intros Hsub H. etrans; [| exact H]. clear H.
  induction Γ as [| B Γ IH]; cbn [big_and]; [apply topI |].
  apply andI.
  - apply ctx_hyp, Hsub. set_solver.
  - apply IH. set_solver.
Qed.

Lemma ctx_cut Γ A B : Γ ⊢* A -> A :: Γ ⊢* B -> Γ ⊢* B.
Proof.
  unfold ctx_entails; cbn [big_and]. intros H1 H2.
  etrans; [| exact H2]. by apply andI.
Qed.

Lemma ctx_impI Γ A B : A :: Γ ⊢* B -> Γ ⊢* A ⟶ B.
Proof.
  unfold ctx_entails; cbn [big_and]. intros H.
  apply impI. by rewrite exchange.
Qed.

Lemma ctx_impE Γ A B : Γ ⊢* A ⟶ B -> Γ ⊢* A -> Γ ⊢* B.
Proof. apply mp. Qed.

Lemma ctx_andI Γ A B : Γ ⊢* A -> Γ ⊢* B -> Γ ⊢* A ∧ B.
Proof. apply andI. Qed.

Lemma ctx_andE1 Γ A B : Γ ⊢* A ∧ B -> Γ ⊢* A.
Proof. unfold ctx_entails. intros H. by rewrite H, andE1. Qed.

Lemma ctx_andE2 Γ A B : Γ ⊢* A ∧ B -> Γ ⊢* B.
Proof. unfold ctx_entails. intros H. by rewrite H, andE2. Qed.

Lemma ctx_orI1 Γ A B : Γ ⊢* A -> Γ ⊢* A ∨ B.
Proof. unfold ctx_entails. intros H. by rewrite H, <- orI1. Qed.

Lemma ctx_orI2 Γ A B : Γ ⊢* B -> Γ ⊢* A ∨ B.
Proof. unfold ctx_entails. intros H. by rewrite H, <- orI2. Qed.

(** Case analysis with a context is [case_under] in disguise. *)
Lemma ctx_orE Γ A B C : Γ ⊢* A ∨ B -> A :: Γ ⊢* C -> B :: Γ ⊢* C -> Γ ⊢* C.
Proof.
  unfold ctx_entails; cbn [big_and]. intros H HA HB.
  etrans; [apply andI; [reflexivity | exact H] |].
  apply case_under; by rewrite exchange.
Qed.

Lemma ctx_botE Γ A : Γ ⊢* ⊥ -> Γ ⊢* A.
Proof. apply botE'. Qed.
