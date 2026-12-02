(** * Boolean: Boolean algebras

    A _Boolean algebra_ is a Heyting algebra in which excluded middle
    holds:

<<
      ⊤ ⊑ x ⊔ ∼x          where ∼x := x ⇨ ⊥
>>

    Boolean algebras are usually defined as _complemented distributive
    lattices_. That is the same thing: every Heyting algebra is a
    distributive lattice ([Heyting.distr]), and in a Boolean algebra [∼x]
    is the unique complement of [x] ([complement_unique] below).
    Implication is then no longer a separate operation, since
    [x ⇨ y ≃ ∼x ⊔ y] ([material]).

    The relationship to [IntuitionisticPropositionalLogic.Heyting] is the
    relationship between the logics:

<<
      logic       IPL                    CPL = IPL + ¬¬A ⊢ A
      algebra     Heyting algebras       Boolean algebras = HA + ∼∼x ⊑ x
>>

    The most important Boolean algebra is the two-element algebra
    [bool]. Interpreting formulas in it is the method of truth tables. *)

From IntuitionisticPropositionalLogic Require Export Heyting.

Local Open Scope heyting_scope.

(** ** The interface

    [BooleanAlgebra] extends [Heyting] by one law. The [::] makes every
    Boolean algebra a Heyting algebra for typeclass search, so all the
    laws of [Heyting.v] apply. *)
Class BooleanAlgebra (H : Type)
    `{SqSubsetEq H, Top H, Bottom H, Meet H, Join H, HImpl H} : Prop := {
  ba_heyting :: Heyting H;
  ba_lem (x : H) : ⊤ ⊑ x ⊔ (x ⇨ ⊥);
}.

(** Pseudo-complement. In a Boolean algebra it is the complement. Like
    the other algebraic notations it lives in [heyting_scope]. *)
Notation "∼ x" := (himpl x ⊥) (at level 35, right associativity, format "∼ x") : heyting_scope.

Section HeytingNegation.
  Context `{Heyting H}.
  Implicit Types x y : H.

  (** In any Heyting algebra, [∼∼(x ⊔ ∼x)] is the top element: excluded
      middle can never be refuted. This is the algebraic form of
      [not_not_excluded_middle]. *)
  Lemma not_not_lem x : ⊤ ⊑ ∼∼(x ⊔ ∼x).
  Proof.
    apply impl_intro. rewrite meet_top_l.
    (* ∼(x ⊔ ∼x) is below both ∼x and ∼∼x, so below ⊥ *)
    etrans; [apply (meet_glb (∼∼x) (∼x)) |].
    - apply impl_mono; [apply join_r | reflexivity].
    - apply impl_mono; [apply join_l | reflexivity].
    - apply impl_eval.
  Qed.

  (** A Heyting algebra is Boolean exactly when double negation can be
      eliminated. This is the algebraic form of [lem_gives_dne] and
      [dne_gives_lem] in [Entails.v]. *)
  Lemma boolean_iff_dne : boolean H ↔ ∀ x, ∼∼x ⊑ x.
  Proof.
    split.
    - intros Hlem x.
      (* ∼∼x ⊑ ∼∼x ⊓ (x ⊔ ∼x) ⊑ (∼∼x ⊓ x) ⊔ (∼∼x ⊓ ∼x) ⊑ x ⊔ ⊥ *)
      etrans; [apply (meet_glb (∼∼x) (x ⊔ ∼x)); [reflexivity | etrans; [apply top_greatest | apply Hlem]] |].
      etrans; [apply distr |]. apply join_lub; [apply meet_r |].
      etrans; [apply impl_eval | apply bot_least].
    - intros Hdne x. etrans; [apply not_not_lem | apply Hdne].
  Qed.
End HeytingNegation.

(** ** Laws of Boolean algebras *)
Section Laws.
  Context `{BooleanAlgebra H}.
  Implicit Types x y : H.

  Lemma ba_boolean : boolean H.
  Proof. intros x. apply ba_lem. Qed.

  (** Case analysis on [x]: to show [z ⊑ w], show it under [x] and under
      [∼x]. Every proof below is an instance. *)
  Lemma ba_cases x z w : z ⊓ x ⊑ w -> z ⊓ ∼x ⊑ w -> z ⊑ w.
  Proof.
    intros Hx Hnx.
    etrans; [apply (meet_glb z (x ⊔ ∼x)); [reflexivity | etrans; [apply top_greatest | apply (ba_lem x)]] |].
    etrans; [apply distr | by apply join_lub].
  Qed.

  Lemma dne_law x : ∼∼x ⊑ x.
  Proof. by apply boolean_iff_dne, ba_boolean. Qed.

  Lemma double_negation x : ∼∼x ≃ x.
  Proof. split; [apply dne_law | apply double_neg_intro]. Qed.

  (** Implication is definable from negation and join. *)
  Lemma material x y : x ⇨ y ≃ ∼x ⊔ y.
  Proof.
    split.
    - apply (ba_cases x).
      + etrans; [apply impl_eval | apply join_r].
      + etrans; [apply meet_r | apply join_l].
    - apply join_lub.
      + apply impl_mono; [done | apply bot_least].
      + apply impl_intro, meet_l.
  Qed.

  Lemma de_morgan_meet x y : ∼(x ⊓ y) ≃ ∼x ⊔ ∼y.
  Proof.
    split.
    - apply (ba_cases x).
      + etrans; [| apply join_r]. apply impl_intro.
        etrans; [| apply (impl_eval (x ⊓ y))].
        apply meet_glb; [etrans; [apply meet_l | apply meet_l] |].
        apply meet_glb; [etrans; [apply meet_l | apply meet_r] | apply meet_r].
      + etrans; [apply meet_r | apply join_l].
    - apply join_lub; apply impl_mono; [apply meet_l | done | apply meet_r | done].
  Qed.

  (** Complements are unique. If [y] is disjoint from [x] and together
      they cover everything, then [y] is [∼x]. So the Boolean structure is
      already determined by the lattice. *)
  Lemma complement_unique x y : x ⊓ y ⊑ ⊥ -> ⊤ ⊑ x ⊔ y -> y ≃ ∼x.
  Proof.
    intros Hdisj Hcover. split.
    - apply impl_intro. by rewrite meet_comm.
    - etrans; [apply (meet_glb (∼x) (x ⊔ y)); [reflexivity | etrans; [apply top_greatest | exact Hcover]] |].
      etrans; [apply distr |]. apply join_lub; [| apply meet_r].
      etrans; [apply meet_comm |]. etrans; [apply neg_contra | apply bot_least].
  Qed.
End Laws.

(** ** The two-element algebra [bool]

    [false ⊑ true], with [&&], [||] and [implb] as the operations. *)
#[export] Instance bool_sqsubseteq : SqSubsetEq bool := λ a b, a = true → b = true.
#[export] Instance bool_top : Top bool := true.
#[export] Instance bool_bottom : Bottom bool := false.
#[export] Instance bool_meet : Meet bool := andb.
#[export] Instance bool_join : Join bool := orb.
#[export] Instance bool_himpl : HImpl bool := implb.

Ltac bool_unfold :=
  unfold sqsubseteq, bool_sqsubseteq, top, bool_top, bottom, bool_bottom,
    meet, bool_meet, join, bool_join, himpl, bool_himpl in *.

#[export] Instance bool_heyting : Heyting bool.
Proof.
  split; bool_unfold;
    [| intros; repeat match goal with b : bool |- _ => destruct b end;
       cbn; naive_solver ..].
  split; [intros a; done | intros a b c; auto].
Qed.

#[export] Instance bool_boolean : BooleanAlgebra bool.
Proof. split; [apply _ |]. intros []; done. Qed.
