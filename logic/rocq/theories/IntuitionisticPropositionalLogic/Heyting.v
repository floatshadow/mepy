(** * Heyting: the interface of Heyting algebras

    A _Heyting algebra_ is to intuitionistic logic what a Boolean algebra
    is to classical logic. It is a bounded lattice with one more
    operation, the _relative pseudo-complement_ [x ⇨ y], which models
    implication. Every connective of [Formula.v] has an algebraic
    counterpart:

<<
      formulas     ⊢    ⊤    ⊥    ∧    ∨    ⟶
      algebra      ⊑    ⊤    ⊥    ⊓    ⊔    ⇨
>>

    A Heyting algebra is an _interface_, not one particular structure.
    This file defines the interface and derives its basic laws once and
    for all. Later files provide _instances_:

    - Rocq's [Prop] (this file);
    - the formulas themselves, ordered by [⊢] ([Lindenbaum.v]);
    - up-closed sets of worlds in a Kripke frame ([Kripke.v]).

    ** Two design choices

    _Operations come from stdpp_. stdpp already has classes for the order
    [⊑] ([SqSubsetEq]), meet [⊓], join [⊔], top [⊤] and bottom [⊥], with
    notations. We add one class [HImpl] for [⇨]. The class [Heyting] then
    only states the _laws_ these operations must satisfy. This is the
    "unbundled" style that stdpp uses throughout.

    _The order is a preorder_. Textbooks ask [⊑] to be a partial order,
    so that [x ⊑ y] and [y ⊑ x] imply [x = y]. We only ask for a
    preorder, and treat mutual inclusion [x ≃ y] as the equality of the
    algebra. Rocq has no built-in quotient types, so antisymmetry would
    force the Lindenbaum algebra of [Lindenbaum.v] to be a quotient of
    [form] by [⊣⊢]. With a preorder it is simply [form] ordered by [⊢]. *)

From stdpp Require Export prelude.

(** ** The interface

    [x ⇨ y] binds more loosely than [⊓] and [⊔], so
    [x ⊓ y ⇨ z] means [(x ⊓ y) ⇨ z]. Use [Local Open Scope heyting_scope.]
    or [(x ⇨ y)%heyting] for the algebraic notations [⇨] and [≃]. *)
Class HImpl (H : Type) := himpl : H -> H -> H.
#[global] Hint Mode HImpl ! : typeclass_instances.

Declare Scope heyting_scope.
Delimit Scope heyting_scope with heyting.
Local Open Scope heyting_scope.

(** Inside [%heyting], [⊤] and [⊥] denote the stdpp lattice constants
    even when [ipl_scope] is open. *)
Notation "⊤" := top : heyting_scope.
Notation "⊥" := bottom : heyting_scope.
Infix "⇨" := himpl (at level 55, right associativity) : heyting_scope.

(** Each operation is specified by a universal property, mirroring the
    rules of [Entails.v] one for one:

<<
      law           algebra                          logic (Entails.v)
      top_greatest  x ⊑ ⊤                            ⊤I
      bot_least     ⊥ ⊑ x                            ⊥E
      meet_spec     z ⊑ x ⊓ y  ↔  z ⊑ x ∧ z ⊑ y      ∧I, ∧E₁, ∧E₂
      join_spec     x ⊔ y ⊑ z  ↔  x ⊑ z ∧ y ⊑ z      ∨I₁, ∨I₂, ∨E
      impl_spec     z ⊓ x ⊑ y  ↔  z ⊑ x ⇨ y          ⟶I, ⟶E
>>

    [impl_spec] says that [− ⊓ x] has a right adjoint [x ⇨ −]: a _Galois
    connection_. Bounded lattices with this property are exactly the
    Heyting algebras.

    ** Heyting algebras are cartesian closed

    A preorder is a category with at most one arrow between two objects:
    there is an arrow [z → w] exactly when [z ⊑ w]. In this category every
    law above is a universal property from category theory:

<<
      ⊤        terminal object      every z has an arrow z → ⊤
      ⊥        initial object       every z has an arrow ⊥ → z
      x ⊓ y    product              arrows z → x ⊓ y  =  pairs z → x, z → y
      x ⊔ y    coproduct            arrows x ⊔ y → z  =  pairs x → z, y → z
      x ⇨ y    exponential  yˣ      arrows z ⊓ x → y  =  arrows z → x ⇨ y
>>

    A category with a terminal object, products and exponentials is
    _cartesian closed_. The law [impl_spec] is exactly the exponential:

<<
      for all x, y there is an element x ⇨ y such that
          z ⊑ x ⇨ y   iff   z ⊓ x ⊑ y        for every z.
>>

    The element [x ⇨ y] is _unique_ (up to [≃], see [impl_unique]), as
    every object defined by a universal property is. So a Heyting algebra
    is a bounded lattice that is cartesian closed, or equivalently a
    _bicartesian closed preorder_.

    This is the order-theoretic shadow of the Curry–Howard–Lambek
    correspondence. Proofs of intuitionistic logic are the arrows of a
    cartesian closed category, which is the semantics of the simply typed
    λ-calculus. A Heyting algebra keeps only _whether_ an arrow exists,
    not _which_ one. It is the proof-irrelevant version. *)
Class Heyting (H : Type)
    `{SqSubsetEq H, Top H, Bottom H, Meet H, Join H, HImpl H} : Prop := {
  heyting_preorder :: PreOrder (⊑@{H});
  top_greatest (x : H) : x ⊑ ⊤;
  bot_least (x : H) : ⊥ ⊑ x;
  meet_spec (x y z : H) : z ⊑ x ⊓ y ↔ z ⊑ x ∧ z ⊑ y;
  join_spec (x y z : H) : x ⊔ y ⊑ z ↔ x ⊑ z ∧ y ⊑ z;
  impl_spec (x y z : H) : z ⊓ x ⊑ y ↔ z ⊑ x ⇨ y;
}.

(** A Heyting algebra is _Boolean_ when excluded middle holds in it. In
    a Boolean algebra [x ⇨ ⊥] is the complement of [x]. *)
Definition boolean (H : Type) `{SqSubsetEq H, Top H, Bottom H, Join H, HImpl H}
  : Prop := ∀ x : H, ⊤ ⊑ x ⊔ (x ⇨ ⊥).

(** ** Equality up to the preorder *)
Definition heq {H} `{SqSubsetEq H} (x y : H) : Prop := x ⊑ y ∧ y ⊑ x.
Infix "≃" := heq (at level 70, no associativity) : heyting_scope.

Section Laws.
  Context `{Heyting H}.
  Implicit Types x y z w : H.

  #[export] Instance heq_equivalence : Equivalence (@heq H _).
  Proof.
    split.
    - intros x. split; reflexivity.
    - intros x y [??]. by split.
    - intros x y z [??] [??]. split; by etrans.
  Qed.

  #[export] Instance heq_rewrite : RewriteRelation (@heq H _) := {}.

  #[export] Instance sqsubseteq_heq_proper :
    Proper (heq ==> heq ==> iff) (⊑@{H}).
  Proof.
    intros x x' [Hx Hx'] y y' [Hy Hy']. split; intros Hxy.
    - etrans; [exact Hx' |]. by etrans.
    - etrans; [exact Hx |]. by etrans.
  Qed.

  (** *** Meets and joins

      The two directions of [meet_spec] and [join_spec], in rule form. *)
  Lemma meet_l x y : x ⊓ y ⊑ x.
  Proof. by apply (meet_spec x y (x ⊓ y)). Qed.

  Lemma meet_r x y : x ⊓ y ⊑ y.
  Proof. by apply (meet_spec x y (x ⊓ y)). Qed.

  Lemma meet_glb x y z : z ⊑ x -> z ⊑ y -> z ⊑ x ⊓ y.
  Proof. intros. by apply meet_spec. Qed.

  Lemma join_l x y : x ⊑ x ⊔ y.
  Proof. by apply (join_spec x y (x ⊔ y)). Qed.

  Lemma join_r x y : y ⊑ x ⊔ y.
  Proof. by apply (join_spec x y (x ⊔ y)). Qed.

  Lemma join_lub x y z : x ⊑ z -> y ⊑ z -> x ⊔ y ⊑ z.
  Proof. intros. by apply join_spec. Qed.

  (** *** Implication

      The two directions of [impl_spec], as a pair of inverse rules. They
      are the algebraic forms of [impI] and [impE] in [Entails.v]:
      _currying_ and _uncurrying_. *)
  Lemma impl_intro x y z : z ⊓ x ⊑ y -> z ⊑ x ⇨ y.
  Proof. apply impl_spec. Qed.

  Lemma impl_elim x y z : z ⊑ x ⇨ y -> z ⊓ x ⊑ y.
  Proof. apply impl_spec. Qed.

  (** _Evaluation_ (modus ponens) is [impl_elim] applied to
      [x ⇨ y ⊑ x ⇨ y]. In the cartesian closed reading it is the arrow
      [yˣ × x → y]. It is the algebraic form of [eval] in [Entails.v]. *)
  Lemma impl_eval x y : (x ⇨ y) ⊓ x ⊑ y.
  Proof. by apply impl_elim. Qed.

  (** The exponential is unique. Any [e] with the universal property of
      [x ⇨ y] is equal to it. *)
  Lemma impl_unique x y e : (∀ z, z ⊓ x ⊑ y ↔ z ⊑ e) -> e ≃ x ⇨ y.
  Proof.
    intros He. split.
    - apply impl_intro. by apply He.
    - apply He, impl_eval.
  Qed.

  (** *** Monotonicity

      [⊓] and [⊔] are monotone. [⇨] is antitone in its first argument
      and monotone in its second, exactly like [⟶] in [Entails.v]. The
      [Proper] instances let [rewrite] use [⊑] and [≃]. *)
  #[export] Instance meet_mono : Proper ((⊑) ==> (⊑) ==> (⊑)) (@meet H _).
  Proof.
    intros x x' Hx y y' Hy. apply meet_glb.
    - by rewrite meet_l.
    - by rewrite meet_r.
  Qed.

  #[export] Instance join_mono : Proper ((⊑) ==> (⊑) ==> (⊑)) (@join H _).
  Proof.
    intros x x' Hx y y' Hy. apply join_lub.
    - by rewrite <- join_l.
    - by rewrite <- join_r.
  Qed.

  #[export] Instance impl_mono : Proper (flip (⊑) ==> (⊑) ==> (⊑)) (@himpl H _).
  Proof.
    intros x x' Hx y y' Hy. apply impl_intro.
    etrans; [| exact Hy]. etrans; [| apply impl_eval].
    apply meet_mono; [reflexivity | exact Hx].
  Qed.

  #[export] Instance meet_heq : Proper (heq ==> heq ==> heq) (@meet H _).
  Proof. intros x x' [] y y' []. split; by apply meet_mono. Qed.
  #[export] Instance join_heq : Proper (heq ==> heq ==> heq) (@join H _).
  Proof. intros x x' [] y y' []. split; by apply join_mono. Qed.
  #[export] Instance impl_heq : Proper (heq ==> heq ==> heq) (@himpl H _).
  Proof. intros x x' [] y y' []. split; by apply impl_mono. Qed.

  (** *** Lattice laws *)
  Lemma meet_comm x y : x ⊓ y ⊑ y ⊓ x.
  Proof. apply meet_glb; [apply meet_r | apply meet_l]. Qed.

  Lemma meet_top_l x : ⊤ ⊓ x ≃ x.
  Proof. split; [apply meet_r | apply meet_glb; [apply top_greatest | done]]. Qed.

  (** *** Distributivity

      Every Heyting algebra is distributive. The proof is the algebraic
      version of [case_under] in [Entails.v]: [z ⊓ −] has a right adjoint,
      so it preserves joins. *)
  Lemma distr x y z : z ⊓ (x ⊔ y) ⊑ (z ⊓ x) ⊔ (z ⊓ y).
  Proof.
    rewrite meet_comm. apply impl_spec, join_lub; apply impl_spec;
      rewrite meet_comm; [apply join_l | apply join_r].
  Qed.

  (** *** Implication and the order

      [x ⊑ y] holds exactly when [x ⇨ y] is the top element. This is the
      algebraic deduction theorem. *)
  Lemma impl_top x y : x ⊑ y ↔ ⊤ ⊑ x ⇨ y.
  Proof.
    rewrite <- impl_spec, meet_top_l. done.
  Qed.

  (** *** Negation

      Negation [x ⇨ ⊥] has the intuitionistic laws, but not the classical
      ones. *)
  Lemma neg_contra x : x ⊓ (x ⇨ ⊥) ⊑ ⊥.
  Proof. rewrite meet_comm. apply impl_eval. Qed.

  Lemma double_neg_intro x : x ⊑ (x ⇨ ⊥) ⇨ ⊥.
  Proof. apply impl_intro, neg_contra. Qed.
End Laws.

(** ** First instance: [Prop]

    Rocq's propositions form a Heyting algebra. The order is implication,
    the operations are Rocq's own connectives. This is the "intended"
    model of intuitionistic logic: Rocq _is_ an intuitionistic logic. *)
#[export] Instance prop_sqsubseteq : SqSubsetEq Prop := λ P Q, P → Q.
#[export] Instance prop_top : Top Prop := True.
#[export] Instance prop_bottom : Bottom Prop := False.
#[export] Instance prop_meet : Meet Prop := and.
#[export] Instance prop_join : Join Prop := or.
#[export] Instance prop_himpl : HImpl Prop := λ P Q, P → Q.

#[export] Instance prop_heyting : Heyting Prop.
Proof.
  split; unfold sqsubseteq, prop_sqsubseteq, top, prop_top, bottom, prop_bottom,
    meet, prop_meet, join, prop_join, himpl, prop_himpl; [| intros; tauto ..].
  split; [intros P HP; exact HP | intros P Q R HPQ HQR HP; auto].
Qed.

(** Is [Prop] a Boolean algebra? Exactly when excluded middle holds.
    Rocq neither proves nor refutes excluded middle, so the question is
    left open. Excluded middle can be added as an axiom without
    inconsistency ([Canonical.v] does so). *)
Lemma prop_boolean_iff : boolean Prop ↔ ∀ P : Prop, P ∨ ¬ P.
Proof.
  unfold boolean, sqsubseteq, prop_sqsubseteq, top, prop_top, bottom, prop_bottom,
    join, prop_join, himpl, prop_himpl.
  split; intros Hlem P; [by apply Hlem | intros _; apply Hlem].
Qed.
