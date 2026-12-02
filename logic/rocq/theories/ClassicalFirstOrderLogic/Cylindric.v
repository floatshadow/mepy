(** * Cylindric: the algebra of first-order logic

    A Boolean algebra is the algebra of classical _propositional_ logic
    ([ClassicalPropositionalLogic.Boolean]). Tarski's _cylindric
    algebras_ are the algebra of first-order logic. A cylindric algebra
    is a Boolean algebra with two more families of operations, indexed by
    the variables [i, j ∈ ℕ]:

<<
      𝖼[i] x       cylindrification     "∃xᵢ. x"
      𝖽[i,j]       diagonal             "xᵢ = xⱼ"
>>

    The name comes from geometry. Picture an element [x] as a set of
    points [ρ] in a space with one axis per variable. Then [𝖼[i] x] is
    the set of points reached from [x] by moving along the [i]-th axis:
    a _cylinder_ over [x] in direction [i]. The diagonal [𝖽[i,j]] is the
    set of points whose [i]-th and [j]-th coordinates agree.

    ** The axioms

    The axioms (Henkin, Monk and Tarski 1971) are short:

<<
      C1   𝖼[i] ⊥ = ⊥
      C2   x ⊑ 𝖼[i] x
      C3   𝖼[i] (x ⊓ 𝖼[i] y) = 𝖼[i] x ⊓ 𝖼[i] y
      C4   𝖼[i] 𝖼[j] x = 𝖼[j] 𝖼[i] x
      C5   𝖽[i,i] = ⊤
      C6   𝖽[i,j] = 𝖼[k] (𝖽[i,k] ⊓ 𝖽[k,j])                  (k ≠ i, j)
      C7   𝖼[i] (𝖽[i,j] ⊓ x) ⊓ 𝖼[i] (𝖽[i,j] ⊓ ∼x) = ⊥         (i ≠ j)
>>

    Read logically, they say:

    - C1: [∃xᵢ] preserves [⊥] (normality);
    - C2: [∃xᵢ] is extensive;
    - C3: Frobenius reciprocity, as in [Entails.frobenius]. With [x := ⊤]
      it gives idempotence, [𝖼[i] 𝖼[i] y = 𝖼[i] ⊤ ⊓ 𝖼[i] y = 𝖼[i] y]
      ([cyl_idem]). So C2, C3 and monotonicity make [∃xᵢ] a closure
      operator. C1 and C2 alone would not: on sets of numbers,
      [X ↦ X ∪ {n + 1 | n ∈ X}] is monotone, extensive and preserves
      [∅], but it is not idempotent;
    - C4: quantifiers commute;
    - C5 and C6: equality is reflexive, and is "transitive through a
      third variable";
    - C7: [𝖼[i] (𝖽[i,j] ⊓ x)] is the substitution "[x] with [xⱼ] for
      [xᵢ]". C7 says that it respects negation. A value cannot both have
      and not have a property.

    No axiom mentions substitution or free variables. That is the point:
    the syntactic machinery of [Syntax.v] is replaced by a few equations.

    As in [IntuitionisticPropositionalLogic.Heyting], the carrier is only
    a preorder and [≃] is mutual inclusion. That is why monotonicity of
    [𝖼[i]] is an axiom here. In an algebra with real equality it would
    follow from C2 and C3: if [x ⊑ y] then [x ⊓ 𝖼[i] y = x], so
    [𝖼[i] x = 𝖼[i] x ⊓ 𝖼[i] y]. *)

From ClassicalPropositionalLogic Require Export Boolean.
From stdpp Require Export functions.
From Stdlib Require Import Classical_Prop.

Local Open Scope heyting_scope.

Class Cyl (H : Type) := cyl : nat -> H -> H.
Class Diag (H : Type) := diag : nat -> nat -> H.

Notation "𝖼[ i ] x" := (cyl i x) (at level 35, right associativity, format "𝖼[ i ]  x").
Notation "𝖽[ i , j ]" := (diag i j) (format "𝖽[ i , j ]").

Class Cylindric (H : Type)
    `{SqSubsetEq H, Top H, Bottom H, Meet H, Join H, HImpl H, Cyl H, Diag H} : Prop := {
  ca_boolean :: BooleanAlgebra H;
  cyl_mono i x y : x ⊑ y -> 𝖼[i] x ⊑ 𝖼[i] y;
  cyl_bot i : 𝖼[i] ⊥ ⊑ ⊥;                                               (* C1 *)
  cyl_ext i x : x ⊑ 𝖼[i] x;                                             (* C2 *)
  cyl_frob i x y : 𝖼[i] (x ⊓ 𝖼[i] y) ≃ 𝖼[i] x ⊓ 𝖼[i] y;                  (* C3 *)
  cyl_comm i j x : 𝖼[i] 𝖼[j] x ⊑ 𝖼[j] 𝖼[i] x;                           (* C4 *)
  diag_refl i : ⊤ ⊑ 𝖽[i,i];                                             (* C5 *)
  diag_cyl i j k : k ≠ i -> k ≠ j -> 𝖽[i,j] ≃ 𝖼[k] (𝖽[i,k] ⊓ 𝖽[k,j]);   (* C6 *)
  diag_subst i j x : i ≠ j ->
    𝖼[i] (𝖽[i,j] ⊓ x) ⊓ 𝖼[i] (𝖽[i,j] ⊓ ∼x) ⊑ ⊥;                        (* C7 *)
}.

(** ** Laws of cylindric algebras *)
Section Laws.
  Context `{Cylindric H}.
  Implicit Types x y z : H.

  #[export] Instance cyl_proper i : Proper ((⊑) ==> (⊑)) (@cyl H _ i).
  Proof. intros x y. apply cyl_mono. Qed.

  #[export] Instance cyl_heq i : Proper (heq ==> heq) (@cyl H _ i).
  Proof. intros x y [Hxy Hyx]. split; by apply cyl_mono. Qed.

  (** [𝖼[i]] is idempotent, by C3 at [x := ⊤]. With monotonicity and C2
      it is a closure operator. *)
  Lemma cyl_idem i x : 𝖼[i] 𝖼[i] x ⊑ 𝖼[i] x.
  Proof.
    etrans; [apply cyl_mono, (meet_glb ⊤ (𝖼[i] x)); [apply top_greatest | done] |].
    etrans; [apply cyl_frob | apply meet_r].
  Qed.

  (** *** Independence and the adjunction

      An element [y] is _independent of [i]_ when [𝖼[i] y ⊑ y]: moving
      along the [i]-th axis does not leave [y]. Logically, the truth value
      of [y] does not depend on coordinate [i]. This is weaker than "[xᵢ]
      does not occur": in the Lindenbaum algebra [xᵢ ≐ xᵢ] mentions [i]
      but is equivalent to [⊤], hence independent of [i]. The independent elements are exactly
      the elements that come from the smaller context, so this is the
      algebraic form of the weakened formulas [C.[↑]] of [Entails.v]. *)
  Definition indep (i : nat) (y : H) : Prop := 𝖼[i] y ⊑ y.

  (** [∃ ⊣ weakening], algebraically. Compare [Entails.ex_adj]. *)
  Theorem cyl_adj i x y : indep i y -> 𝖼[i] x ⊑ y ↔ x ⊑ y.
  Proof.
    intros Hy. split; intros Hxy.
    - etrans; [apply cyl_ext | exact Hxy].
    - etrans; [apply cyl_mono, Hxy | exact Hy].
  Qed.

  (** The independent elements form a Boolean subalgebra. Every
      [𝖼[i] x] is one of them. *)
  Lemma indep_cyl i x : indep i (𝖼[i] x).
  Proof. unfold indep. apply cyl_idem. Qed.

  Lemma indep_top i : indep i ⊤.
  Proof. unfold indep. apply top_greatest. Qed.

  Lemma indep_bot i : indep i ⊥.
  Proof. unfold indep. apply cyl_bot. Qed.

  Lemma indep_meet i y z : indep i y -> indep i z -> indep i (y ⊓ z).
  Proof.
    unfold indep. intros Hy Hz. apply meet_glb.
    - etrans; [apply cyl_mono, meet_l | exact Hy].
    - etrans; [apply cyl_mono, meet_r | exact Hz].
  Qed.

  (** Negation is the interesting case. It uses C3: [𝖼[i] (∼y) ⊓ y] is
      below [𝖼[i] (∼y ⊓ 𝖼[i] y)], which is below [𝖼[i] ⊥]. *)
  Lemma indep_neg i y : indep i y -> indep i (∼y).
  Proof.
    unfold indep. intros Hy. apply impl_intro.
    etrans; [apply meet_mono; [reflexivity | apply (cyl_ext i)] |].
    etrans; [apply cyl_frob |].
    etrans; [apply cyl_mono |]; [| apply cyl_bot].
    etrans; [apply meet_mono; [reflexivity | exact Hy] | apply impl_eval].
  Qed.

  (** Contraposition is an equivalence in a Boolean algebra. *)
  Lemma neg_anti x y : ∼x ⊑ ∼y ↔ y ⊑ x.
  Proof.
    split; intros Hxy.
    - etrans; [apply double_neg_intro |]. etrans; [| apply dne_law].
      by apply impl_mono.
    - by apply impl_mono.
  Qed.

  (** The universal quantifier is the dual of [𝖼[i]]. *)
  Definition ucyl (i : nat) (x : H) : H := ∼ 𝖼[i] ∼x.

  (** [weakening ⊣ ∀], algebraically. Compare [Entails.all_adj]. *)
  Theorem ucyl_adj i x y : indep i y -> y ⊑ ucyl i x ↔ y ⊑ x.
  Proof.
    intros Hy. unfold ucyl. rewrite <- (neg_anti (∼ 𝖼[i] ∼x)).
    split; intros Hxy.
    - rewrite <- neg_anti. etrans; [apply cyl_ext |].
      etrans; [apply double_neg_intro | exact Hxy].
    - etrans; [apply dne_law |]. apply (cyl_adj i); [by apply indep_neg |].
      by apply neg_anti.
  Qed.

  (** *** Diagonals

      Diagonals are independent of every other variable: [xᵢ = xⱼ] does
      not mention [x_k]. *)
  Lemma indep_diag i j k : k ≠ i -> k ≠ j -> indep k 𝖽[i,j].
  Proof.
    intros Hi Hj. unfold indep. rewrite (diag_cyl i j k) at 1 by done.
    etrans; [apply cyl_idem |]. by rewrite <- diag_cyl.
  Qed.

  (** If [xᵢ = xⱼ] and [x] holds after replacing [xᵢ] by [xⱼ], then [x]
      holds. This is C7 put to work, by cases on [x]. *)
  Lemma diag_elim i j x : i ≠ j -> 𝖽[i,j] ⊓ 𝖼[i] (𝖽[i,j] ⊓ x) ⊑ x.
  Proof.
    intros Hij. apply (ba_cases x); [apply meet_r |].
    etrans; [| apply bot_least]. etrans; [| apply (diag_subst i j x Hij)].
    apply meet_glb; [etrans; [apply meet_l | apply meet_r] |].
    etrans; [| apply cyl_ext]. apply meet_glb; [etrans; apply meet_l | apply meet_r].
  Qed.

  (** Equality is symmetric. The proof uses C6 to see that
      [𝖼[i] (𝖽[j,i] ⊓ 𝖽[i,j])] is [𝖽[j,j]], which is [⊤]. *)
  Lemma diag_sym i j : 𝖽[i,j] ⊑ 𝖽[j,i].
  Proof.
    destruct (decide (i = j)) as [-> | Hij]; [done |].
    etrans; [| apply (diag_elim i j); exact Hij].
    apply meet_glb; [done |].
    etrans; [apply top_greatest |]. etrans; [apply diag_refl |].
    rewrite (diag_cyl j j i) by done. apply cyl_mono, meet_comm.
  Qed.
End Laws.

(** ** Cylindric set algebras

    The motivating example. Fix a nonempty set [D] of values. An
    _assignment_ [ρ : ℕ → D] is a point of the space [Dᵚ]. The elements
    of the algebra are sets of assignments.

    A set must not distinguish assignments that agree everywhere. Rocq
    cannot prove that two pointwise-equal functions are equal without an
    axiom, so this condition is part of the definition, much as
    [Kripke.upset] includes up-closure. *)
Record cset (D : Type) : Type := {
  cs_mem : (nat -> D) -> Prop;
  cs_ext ρ ρ' : (∀ x, ρ x = ρ' x) -> cs_mem ρ -> cs_mem ρ';
}.
Arguments cs_mem {D} _ _.
Arguments cs_ext {D} _ _ _ _ _.

#[export] Instance cset_elem_of D : ElemOf (nat -> D) (cset D) := λ ρ X, cs_mem X ρ.

Section SetAlgebra.
  Context {D : Type}.
  Implicit Types (X Y : cset D) (ρ : nat -> D).

  (** Moving along axis [i] updates the [i]-th coordinate: [<[i:=d]> ρ]
      is stdpp's function update. *)
  Lemma insert_ext (ρ ρ' : nat -> D) i d :
    (∀ x, ρ x = ρ' x) -> ∀ x, (<[i:=d]> ρ) x = (<[i:=d]> ρ') x.
  Proof. intros Hρ x. unfold insert, fn_insert. by case_decide. Qed.

  #[export] Instance cset_sqsubseteq : SqSubsetEq (cset D) := λ X Y, ∀ ρ, ρ ∈ X -> ρ ∈ Y.
  #[export] Instance cset_top : Top (cset D) :=
    {| cs_mem _ := True; cs_ext _ _ _ H := H |}.
  #[export] Instance cset_bottom : Bottom (cset D) :=
    {| cs_mem _ := False; cs_ext _ _ _ H := H |}.
  #[export] Instance cset_meet : Meet (cset D) := λ X Y,
    {| cs_mem ρ := ρ ∈ X ∧ ρ ∈ Y;
       cs_ext ρ ρ' Hρ H := conj (cs_ext X ρ ρ' Hρ (proj1 H)) (cs_ext Y ρ ρ' Hρ (proj2 H)) |}.
  #[export] Instance cset_join : Join (cset D) := λ X Y,
    {| cs_mem ρ := ρ ∈ X ∨ ρ ∈ Y;
       cs_ext ρ ρ' Hρ H :=
         match H with
         | or_introl H => or_introl (cs_ext X ρ ρ' Hρ H)
         | or_intror H => or_intror (cs_ext Y ρ ρ' Hρ H)
         end |}.
  #[export] Instance cset_himpl : HImpl (cset D) := λ X Y,
    {| cs_mem ρ := ρ ∈ X -> ρ ∈ Y;
       cs_ext ρ ρ' Hρ H HX :=
         cs_ext Y ρ ρ' Hρ (H (cs_ext X ρ' ρ (λ x, eq_sym (Hρ x)) HX)) |}.

  (** The new operations: the cylinder in direction [i], and the
      diagonal hyperplane [ρ i = ρ j]. *)
  #[export] Instance cset_cyl : Cyl (cset D) := λ i X,
    {| cs_mem ρ := ∃ d, <[i:=d]> ρ ∈ X;
       cs_ext ρ ρ' Hρ H :=
         match H with
         | ex_intro _ d Hd => ex_intro _ d (cs_ext X _ _ (insert_ext ρ ρ' i d Hρ) Hd)
         end |}.
  #[export] Instance cset_diag : Diag (cset D) := λ i j,
    {| cs_mem ρ := ρ i = ρ j;
       cs_ext ρ ρ' Hρ H := eq_trans (eq_sym (Hρ i)) (eq_trans H (Hρ j)) |}.

  Lemma cset_mem_cyl i X ρ : ρ ∈ 𝖼[i] X ↔ ∃ d, <[i:=d]> ρ ∈ X.
  Proof. done. Qed.

  Lemma cset_mem_diag i j ρ : ρ ∈ 𝖽[i,j] ↔ ρ i = ρ j.
  Proof. done. Qed.

  Ltac cset_unfold :=
    unfold sqsubseteq, cset_sqsubseteq, top, cset_top, bottom, cset_bottom,
      meet, cset_meet, join, cset_join, himpl, cset_himpl, cyl, cset_cyl,
      diag, cset_diag, elem_of, cset_elem_of in *; cbn in *.

  (** Updating a coordinate twice, or two coordinates in either order. *)
  Lemma insert_insert_ext (ρ : nat -> D) i d e :
    ∀ x, (<[i:=e]> (<[i:=d]> ρ)) x = (<[i:=e]> ρ) x.
  Proof. intros x. unfold insert, fn_insert. by case_decide. Qed.

  Lemma insert_comm_ext (ρ : nat -> D) i j d e :
    i ≠ j -> ∀ x, (<[i:=d]> (<[j:=e]> ρ)) x = (<[j:=e]> (<[i:=d]> ρ)) x.
  Proof. intros Hij x. unfold insert, fn_insert. repeat case_decide; congruence. Qed.

  Lemma insert_self_ext (ρ : nat -> D) i : ∀ x, (<[i:=ρ i]> ρ) x = ρ x.
  Proof. intros x. unfold insert, fn_insert. case_decide; congruence. Qed.

  #[export] Instance cset_heyting : Heyting (cset D).
  Proof.
    split; cset_unfold; [| naive_solver ..].
    split; [intros X ρ; done | intros X Y Z HXY HYZ ρ ?; auto].
  Qed.

  (** Excluded middle in the algebra needs it in the metalogic: an
      assignment is in [X] or not. This is the only use of [classic]. *)
  #[export] Instance cset_boolean : BooleanAlgebra (cset D).
  Proof.
    split; [apply _ |]. intros X ρ _. cset_unfold. apply classic.
  Qed.

  #[export] Instance cset_cylindric : Cylindric (cset D).
  Proof.
    split; [apply _ | ..].
    - (* monotone *) intros i X Y HXY ρ [d Hd]. exists d. by apply HXY.
    - (* C1 *) by intros i ρ [d Hd].
    - (* C2 *) intros i X ρ Hρ. exists (ρ i).
      apply (cs_ext X ρ); [| done]. intros x. symmetry. apply insert_self_ext.
    - (* C3 *) intros i X Y. split.
      + intros ρ [d [HX [e He]]]. split; [by exists d |]. exists e.
        by apply (cs_ext Y _ _ (insert_insert_ext ρ i d e)).
      + intros ρ [[d HX] [e HY]]. exists d. split; [done |]. exists e.
        apply (cs_ext Y (<[i:=e]> ρ)); [| done].
        intros x. symmetry. apply insert_insert_ext.
    - (* C4 *) intros i j X ρ [d [e He]].
      destruct (decide (i = j)) as [-> | Hij].
      + exists d, e. done.
      + exists e, d. apply (cs_ext X _ _ (insert_comm_ext ρ j i e d (not_eq_sym Hij))).
        exact He.
    - (* C5 *) by intros i ρ _.
    - (* C6 *) intros i j k Hki Hkj. split.
      + intros ρ Hρ. exists (ρ i). cset_unfold. unfold insert, fn_insert.
        repeat case_decide; subst; try congruence; done.
      + intros ρ [d [H1 H2]]. cset_unfold. unfold insert, fn_insert in H1, H2.
        repeat case_decide; subst; congruence.
    - (* C7 *) intros i j X Hij ρ [[d [Hd HX]] [e [He HnX]]].
      cset_unfold. unfold insert, fn_insert in Hd, He.
      (* both witnesses equal [ρ j], so the two updates coincide *)
      repeat case_decide; congruence.
  Qed.
End SetAlgebra.
