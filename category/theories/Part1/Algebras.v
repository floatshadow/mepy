(** * Algebras: algebras of an endofunctor, Lambek's lemma, comma categories

    Book §4.1 (Definitions 4.1.1–4.1.4, Proposition 4.1.3, Example 4.1.5).

    UniMath: [CategoryTheory.FunctorAlgebras], [CategoryTheory.CommaCategories],
    [CategoryTheory.slicecat], [CategoryTheory.coslicecat],
    [CategoryTheory.Categories.HSET.Core], [CategoryTheory.Categories.HSET.Univalence]. *)

(** ** Introduction

    An algebra, in the sense of universal algebra, is a set with operations: a
    monoid is a set with a constant and a binary operation, the natural numbers
    are a set with a constant [0] and a unary operation [S].  Section 4.1 of the
    book recasts this in categorical terms.  The operations of a signature are
    collected into one endofunctor [T], and an algebra becomes a single arrow
    [α : T c → c].  Homomorphisms are the arrows that commute with these
    structure maps.

    The payoff for computing is that inductive data types are exactly the
    _initial_ algebras.  The natural numbers are the initial algebra of
    [X ↦ 1 + X]; the unique algebra morphism out of them is definition by
    recursion (a "fold"); and Lambek's lemma (Proposition 4.1.3) says that the
    structure map of an initial algebra is an isomorphism, so that [nat] is
    isomorphic to [1 + nat].  In this chapter we build that example by hand in
    the category of sets and watch Rocq compute the inverse isomorphism, which
    is the predecessor function.

    The last part of the section generalizes algebras to comma categories, of
    which slice categories and the category of graphs are instances.

    This chapter uses the foundations introduced in
    [Preliminaries/UnivalentFoundations.v] and the tactics of
    [Preliminaries/Tactics.v].  From the book's earlier chapters it uses
    categories, functors, initial objects and the slice category; in UniMath
    these live in [CategoryTheory.Core] and [CategoryTheory.Limits.Initial]. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Core.Univalence.
Require Import UniMath.CategoryTheory.PrecategoryBinProduct.
Require Import UniMath.CategoryTheory.Limits.Initial.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Limits.BinCoproducts.
Require Import UniMath.CategoryTheory.FunctorAlgebras.
Require Import UniMath.CategoryTheory.CommaCategories.
Require Import UniMath.CategoryTheory.slicecat.
Require Import UniMath.CategoryTheory.coslicecat.
Require Import UniMath.CategoryTheory.Categories.StandardCategories.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Limits.
Require Import UniMath.CategoryTheory.Categories.HSET.Colimits.
Require Import UniMath.CategoryTheory.Categories.HSET.Univalence.
Require Import CTS.Prelude.

Local Open Scope cat.

(** ** Definition 4.1.1: Ω-algebras

    The book starts from a set [Ω] of operator symbols, each with an arity
    [n].  An Ω-algebra is a carrier set [A] together with, for each symbol [ρ]
    of arity [n], a function [α_ρ : A^n → A].  A morphism from [(A, α)] to
    [(A', α')] is a function [f : A → A'] that commutes with every operation:
    [f (α_ρ (a1, ..., an)) = α'_ρ (f a1, ..., f an)].

    UniMath formalizes this in [Algebra.Universal] ([Signatures.v],
    [Algebras.v]), even in the many-sorted generality of the book's stack
    example: a [signature] there is a decidable set of sorts, a set of operation
    names, and for each name a list of argument sorts and a result sort.  We do
    not follow that route here, because the book immediately replaces
    Ω-algebras by something more categorical.  It observes that the signature
    determines a functor [T : Set → Set],

<<
      T(A) = { ρ(a1, ..., an) | ρ ∈ Ω of arity n, a1, ..., an ∈ A }
>>

    the set of "formal operations applied to elements of [A]", and that an
    Ω-algebra is the same thing as a single function [T(A) → A].

    We work this out for the simplest signature with a constant and an
    operation: one symbol [z] of arity 0 and one symbol [s] of arity 1.  Then
    [T(A)] is a copy of the one-point set (for [z]) next to a copy of [A] (for
    [s] applied to an element), that is, the disjoint union [1 + A].  The
    natural numbers, with [0] and the successor, are an algebra for this
    signature.

    *** The functor [E + _] on sets, built by hand

    In UniMath the category of sets is [HSET].  Its objects are the elements
    of [hSet], types together with a proof that they are sets (see
    [Preliminaries/UnivalentFoundations.v]); its arrows [X --> Y] are plain
    functions between the underlying types.  The disjoint union of types is
    [X ⨿ Y], with injections [ii1] and [ii2]; [setcoprod X Y] is the same
    type packaged as an [hSet].

    We define the functor [X ↦ E + X] for an arbitrary set [E], not just for
    [1], because chapter [Part1/Monads.v] reuses it as the exceptions monad.
    A functor is built in UniMath's layers: the data (action on objects and on
    arrows, assembled by [make_functor_data]), then the proof [is_functor] of
    the two functor laws, then the package [make_functor].  On arrows,
    [coprodf g f] maps [ii1 e] to [ii1 (g e)] and [ii2 x] to [ii2 (f x)].
    The named arguments [(C := HSET) (C' := HSET)] fill in the two implicit
    categories of [make_functor_data]; Rocq could not guess them from a
    function on [hSet]. *)

Section PlusFunctor.
Context (E : hSet).

Definition plus_ob (X : hSet) : hSet := setcoprod E X.

Definition plus_functor_data : functor_data HSET HSET :=
  make_functor_data (C := HSET) (C' := HSET) plus_ob (λ X Y f, coprodf (idfun E) f).

(** Two arrows of [HSET] are equal when they are equal as functions, which
    by function extensionality ([funextfun], from
    [Preliminaries/UnivalentFoundations.v]) means equal at every argument.
    So each functor law starts with [apply: funextfun].  The intro pattern
    [-[e|x]] then does case analysis on the argument, which lies in [E ⨿ X]:
    the first branch names an element [e] of [E], the second an element [x]
    of [X] (the leading [-] tells SSReflect not to keep the unanalysed
    argument).  In both branches the two sides compute to the same value, and
    [//] closes such goals. *)

Lemma plus_is_functor : is_functor plus_functor_data.
Proof.
split.
- by move=> X; apply: funextfun => -[e|x].
- by move=> X Y Z f g; apply: funextfun => -[e|x].
Qed.

Definition plus_functor : HSET ⟶ HSET := make_functor plus_functor_data plus_is_functor.

(** UniMath has this functor too, for any category with binary coproducts:
    [constcoprod_functor1 BC E] is [X ↦ E + X].  On objects ours is the same
    on the nose, because [HSET]'s chosen coproduct is [setcoprod].  On arrows
    the library's version is defined from the universal property of the
    coproduct, so it is a different term that agrees with ours at every
    argument. *)

Lemma plus_functor_ob_library (X : hSet) :
  plus_functor X = constcoprod_functor1 BinCoproductsHSET E X.
Proof. exact: idpath. Qed.

Lemma plus_functor_mor_library (X Y : hSet) (f : HSET⟦X, Y⟧) :
  # plus_functor f = # (constcoprod_functor1 BinCoproductsHSET E) f.
Proof. by apply: funextfun => -[e|x]. Qed.

End PlusFunctor.

(** ** Definition 4.1.2: algebras of an endofunctor

    Let [T : C → C] be an endofunctor.  A [T]-algebra is a pair [(c, α)] of an
    object [c] and an arrow [α : T(c) → c].  An arrow from [(c, α)] to
    [(c', α')] is an arrow [h : c → c'] of [C] such that [α' ∘ T(h) = h ∘ α]:

<<
            T(h)
     T(c) -------> T(c')
      |              |
    α |              | α'
      v              v
      c  --------->  c'
             h
>>

    Identities and composition are those of [C].  This defines the category
    [T]-alg.

    UniMath's version is in [CategoryTheory.FunctorAlgebras]: the category is
    [category_FunctorAlg F] (also called [FunctorAlg F]), its objects have type
    [algebra_ob F], with accessors [alg_carrier] and [alg_map].  The following
    lemmas state that these are the book's definitions. *)

Section AlgebraDefinitions.
Context {C : category} (F : C ⟶ C).

Lemma algebra_ob_book : algebra_ob F = ∑ c : C, F c --> c.
Proof. exact: idpath. Qed.

Lemma alg_carrier_book (X : algebra_ob F) : alg_carrier F X = pr1 X.
Proof. exact: idpath. Qed.

Lemma alg_map_book (X : algebra_ob F) : alg_map F X = pr2 X.
Proof. exact: idpath. Qed.

(** The condition on arrows is [is_algebra_mor].  UniMath writes the square
    as [alg_map X · h = # F h · alg_map Y]; read with [∘], this is
    [h ∘ α = α' ∘ T(h)], the book's equation with its two sides exchanged.
    Rocq accepts the [∘] form as a definitional restatement. *)

Lemma is_algebra_mor_book (X Y : algebra_ob F) (h : alg_carrier F X --> alg_carrier F Y) :
  is_algebra_mor F X Y h = (h ∘ alg_map F X = alg_map F Y ∘ # F h).
Proof. exact: idpath. Qed.

(** An arrow of the category of algebras is a pair: the underlying arrow of
    [C], and a proof that it makes the square commute. *)

Lemma algebra_mor_book (X Y : algebra_ob F) :
  (X --> Y) = ∑ h : alg_carrier F X --> alg_carrier F Y, is_algebra_mor F X Y h.
Proof. exact: idpath. Qed.

(** Identity and composition are inherited from [C]: the first components
    are computed by [C]'s identity and composition. *)

Lemma algebra_identity_book (X : algebra_ob F) :
  pr1 (identity X) = identity (alg_carrier F X).
Proof. exact: idpath. Qed.

Lemma algebra_comp_book {X Y Z : algebra_ob F} (f : X --> Y) (g : Y --> Z) :
  pr1 (f · g) = pr1 f · pr1 g.
Proof. exact: idpath. Qed.

End AlgebraDefinitions.

(** *** Remark: the commuting square is a proposition

    [is_algebra_mor F X Y h] is an equation between two arrows of [C], and in
    a UniMath [category] the arrows between two objects form a set.  So the
    condition is a proposition: it has at most one proof.  The consequence is
    that two algebra morphisms are equal as soon as their underlying arrows
    are; UniMath's lemma for this is [algebra_mor_eq].  Without set-ness of
    hom-types this would fail, because two morphisms with the same underlying
    arrow could differ in the proof of the square, and the category of
    algebras would not have the book's arrows.

    UniMath assembles [category_FunctorAlg] as a _displayed category_ over [C]
    (each object of [C] carries the extra structure [F c --> c], each arrow
    the extra property of commuting), and takes its total category.  This
    is a general technique of the library; for the reader it means only that
    objects are pairs and arrows are pairs, as the lemmas above show. *)

(** ** Ω-algebras are [T]-algebras

    Back to the signature with one constant and one unary operation.  An
    algebra for [plus_functor unitset] (the functor [X ↦ 1 + X]) is a function
    [1 + X → X].  Such a function is determined by its value on the unique
    element of [1], which is the constant, and by its restriction to [X],
    which is the unary operation.  The constructor below goes from the
    operations to the algebra, using [sumofmaps], UniMath's function out of a
    disjoint union defined by cases. *)

Definition make_algebra_from_operations (X : hSet) (z : X) (s : X → X)
  : algebra_ob (plus_functor unitset) :=
  tpair (λ c : HSET, HSET⟦plus_functor unitset c, c⟧) X (sumofmaps (λ _, z) s).

(** The correspondence is an equivalence of types ([weq], written [≃]):
    the structure maps [1 + X → X] are the same as pairs of a point and an
    endofunction.  This is the book's informal remark "an Ω-algebra determines
    a function [T(A) → A]", made exact.  [weq_iso] builds an equivalence from
    two maps and the two round-trip equations.  One round trip needs function
    extensionality and a case analysis (the pattern [-[[]|x]] also destructs
    the element of [unit] into [tt]); the other holds by computation, because
    a pair is equal to the pair of its projections by definition. *)

Definition algebra_structure_weq (X : hSet)
  : HSET⟦plus_functor unitset X, X⟧ ≃ (X × (X → X)).
Proof.
apply: (weq_iso (λ α, α (ii1 tt) ,, λ x, α (ii2 x))
                (λ p, sumofmaps (λ _, pr1 p) (pr2 p))).
- by move=> α; apply: funextfun => -[[]|x].
- by move=> p.
Defined.

(** *** Worked example: the natural numbers

    The natural numbers [natset] carry the operations [0] and [S]. *)

Definition nat_alg_map : HSET⟦plus_functor unitset natset, natset⟧ :=
  sumofmaps (λ _, 0) S.

Definition nat_algebra : algebra_ob (plus_functor unitset) :=
  make_algebra_from_operations natset 0 S.

(** Given any other algebra [X], with structure map [α], a function from
    [nat] to the carrier of [X] is defined by recursion: [0] goes to the
    constant [α (ii1 tt)], and [S n] goes to [α] applied to the image of [n].
    This is the usual "fold" over the natural numbers.  It is data, so it is
    written as a term ([nat_rect] is the recursor of [nat]).  The first
    argument of [alg_carrier] and [alg_map] is the functor, which we leave
    to Rocq as [_]. *)

Section NatFold.
Context (X : algebra_ob (plus_functor unitset)).

Definition nat_fold : HSET⟦natset, alg_carrier _ X⟧ :=
  nat_rect _ (alg_map _ X (ii1 tt)) (λ _ x, alg_map _ X (ii2 x)).

(** The fold is an algebra morphism.  After extensionality, the two cases
    [ii1 tt] and [ii2 n] both hold by computation: that is just the two
    defining equations of [nat_fold]. *)

Lemma nat_fold_is_algebra_mor : is_algebra_mor _ nat_algebra X nat_fold.
Proof. by apply: funextfun => -[[]|n]. Qed.

Definition nat_fold_mor : nat_algebra --> X := nat_fold ,, nat_fold_is_algebra_mor.

(** It is the only one.  Let [h] be an algebra morphism.  Its commuting
    square, an equation between functions, gives an equation at each argument
    by [toforallpaths]; we call that family [e].  At [ii1 tt] it says that
    [h 0] is the constant, at [ii2 n] that [h (S n)] is [α (ii2 (h n))].  An
    induction on [n] (SSReflect's [elim: n => [|n IH]]) finishes the proof.
    In the successor case the goal is a chain of two equations, composed with
    [@]: the square at [ii2 n], then the induction hypothesis pushed under
    [α ∘ ii2] with [maponpaths].

    The first step, [algebra_mor_eq], reduces equality of algebra morphisms to
    equality of their underlying functions, as explained in the remark
    above. *)

Lemma nat_fold_unique (h : nat_algebra --> X) : h = nat_fold_mor.
Proof.
apply: algebra_mor_eq; apply: funextfun => n.
have e := toforallpaths _ _ _ (algebra_mor_commutes _ _ _ h).
elim: n => [|n IH].
- exact: (e (ii1 tt)).
- exact: (e (ii2 n) @ maponpaths (λ x, alg_map _ X (ii2 x)) IH).
Qed.

End NatFold.

(** So [nat_algebra] is an initial object of the category of algebras.  In
    UniMath, [isInitial C a] is [∏ b, iscontr (a --> b)]: "there is a unique
    arrow" is "the type of arrows is contractible", as for terminal objects in
    the book's chapter 2.  [make_iscontr] takes the centre of contraction
    and the proof that everything equals it. *)

Lemma isInitial_book (C : category) (a : C) : isInitial C a = ∏ b : C, iscontr (a --> b).
Proof. exact: idpath. Qed.

Definition nat_algebra_isInitial
  : isInitial (category_FunctorAlg (plus_functor unitset)) nat_algebra :=
  λ X, make_iscontr (nat_fold_mor X) (nat_fold_unique X).

Definition nat_algebra_Initial : Initial (category_FunctorAlg (plus_functor unitset)) :=
  make_Initial nat_algebra nat_algebra_isInitial.

(** UniMath goes in the other direction, in the section [Nats] of
    [FunctorAlgebras.v]: in any category with a terminal object and binary
    coproducts, it takes an initial algebra of [X ↦ 1 + X] as the definition
    of the natural numbers ([nat_ob]) and derives recursion from it
    ([nat_ob_rec], [nat_ob_NNO]).  We have just checked that in [HSET] the
    type [nat] is such an initial algebra.

    *** Remark: the initial algebra is unique, not only up to isomorphism

    On paper, initial objects are unique up to a unique isomorphism, and one
    speaks of "the" initial algebra by abuse of language.  In univalent
    foundations the abuse disappears.  [HSET] is a _univalent_ category
    ([is_univalent_HSET]): isomorphic sets are equal, which is the univalence
    axiom read in [HSET].  UniMath shows that the category of algebras of an
    endofunctor on a univalent category is again univalent
    ([is_univalent_FunctorAlg]), and that in a univalent category the type of
    initial objects is a proposition ([isaprop_Initial]).  Together: any two
    initial algebras of [X ↦ 1 + X] are _equal_, and [nat_algebra_Initial] is
    literally the only one. *)

Lemma isaprop_Initial_plus_algebras
  : isaprop (Initial (category_FunctorAlg (plus_functor unitset))).
Proof.
exact: (isaprop_Initial _ (is_univalent_FunctorAlg is_univalent_HSET (plus_functor unitset))).
Qed.

(** *** Algebras in a preorder

    The book's next example takes for [C] a preorder.  A functor [T] is then a
    monotone map, and a [T]-algebra exists on [e] exactly when [T(e) ≤ e]:
    algebras are prefixed points.  An initial algebra is a least prefixed
    point, and the classical fact that a least prefixed point of a monotone map
    is a fixed point is the special case of the next proposition.  (A preorder
    category is built by hand in [Part1/Categories.v]; UniMath's is
    [po_category].) *)

(** ** Proposition 4.1.3: Lambek's lemma

    If [(c, α)] is an initial [T]-algebra, then [α : T(c) → c] is an
    isomorphism.

    The book's proof: [(T(c), T(α))] is again a [T]-algebra, and [α] is an
    algebra morphism from it to [(c, α)].  Initiality gives an algebra
    morphism [η : (c, α) → (T(c), T(α))].  Then [α ∘ η] is an algebra
    morphism from [(c, α)] to itself, so by initiality it is the identity.
    And [η ∘ α = T(α) ∘ T(η) = T(α ∘ η) = T(id) = id], using that [η] is an
    algebra morphism and that [T] is a functor.

    We follow the proof step by step.  The algebra [(T(c), T(α))] is
    [shift_algebra X]. *)

Section Lambek.
Context {C : category} {F : C ⟶ C} (X : algebra_ob F).

Definition shift_algebra : algebra_ob F :=
  tpair (λ c : C, F c --> c) (F (alg_carrier F X)) (# F (alg_map F X)).

(** [α] is an algebra morphism from [(T(c), T(α))] to [(c, α)]: the square
    reads [T(α) · α = T(α) · α], which holds by [idpath]. *)

Lemma alg_map_is_algebra_mor : is_algebra_mor F shift_algebra X (alg_map F X).
Proof. exact: idpath. Qed.

Definition alg_map_mor : shift_algebra --> X := alg_map F X ,, alg_map_is_algebra_mor.

(** Now assume [X] initial.  [InitialArrow] extracts the unique arrow; it
    is the centre of the contractible type of arrows, and so it is data that
    can be computed with. *)

Context (HX : isInitial (category_FunctorAlg F) X).

Definition lambek_inv_mor : X --> shift_algebra :=
  InitialArrow (make_Initial X HX) shift_algebra.

Definition lambek_inv : C⟦alg_carrier F X, F (alg_carrier F X)⟧ := pr1 lambek_inv_mor.

(** First equation, [α ∘ η = id] (in UniMath's order, [η · α = id]).  The
    composite [lambek_inv_mor · alg_map_mor] is an endomorphism of the initial
    algebra, so it is the identity ([InitialEndo_is_identity]).  Taking first
    components with [maponpaths pr1] turns this equation of algebra morphisms
    into the equation of arrows of [C] we want. *)

Lemma lambek_inv_after : lambek_inv · alg_map F X = identity _.
Proof.
exact: (maponpaths pr1
  (@InitialEndo_is_identity _ (make_Initial X HX) (lambek_inv_mor · alg_map_mor))).
Qed.

(** Second equation, [η ∘ α = id], by the book's chain of rewrites: the
    square of [η], then functoriality backwards, then the first equation,
    then [functor_id]. *)

Lemma lambek_after_inv : alg_map F X · lambek_inv = identity _.
Proof.
rewrite (algebra_mor_commutes _ _ _ lambek_inv_mor).
by rewrite -functor_comp lambek_inv_after functor_id.
Qed.

(** An isomorphism in UniMath, [is_z_isomorphism f], is a Σ-type: an inverse
    [g] together with the two equations [f · g = id] and [g · f = id].  The
    inverse is data and the equations are propositions. *)

Definition initial_algebra_is_z_iso : is_z_isomorphism (alg_map F X) :=
  lambek_inv ,, lambek_after_inv ,, lambek_inv_after.

(** UniMath's proof is [initialAlg_is_z_iso].  Both proofs choose the same
    inverse, the initial arrow into [(T(c), T(α))], so the two inverses agree
    by computation. *)

Lemma lambek_inv_library : lambek_inv = pr1 (initialAlg_is_z_iso C F X HX).
Proof. exact: idpath. Qed.

End Lambek.

(** *** Lambek's lemma computes the predecessor

    For [nat_algebra] Lambek's lemma gives an isomorphism between [1 + nat]
    and [nat].  Its forward direction is [nat_alg_map], that is, [0] and [S].
    Its inverse is the fold of the algebra [(1 + nat, 1 + [0, S])]: it must
    send [0] to the left summand and [S n] to [n] in the right summand.  This
    is the predecessor function with an error case, and Rocq computes it. *)

Definition nat_lambek : is_z_isomorphism nat_alg_map :=
  initial_algebra_is_z_iso nat_algebra nat_algebra_isInitial.

Definition nat_pred : HSET⟦natset, plus_functor unitset natset⟧ := pr1 nat_lambek.

Lemma nat_pred_0 : nat_pred 0 = ii1 tt.
Proof. exact: idpath. Qed.

Lemma nat_pred_5 : nat_pred 5 = ii2 4.
Proof. exact: idpath. Qed.

(** *** Remark: chosen witnesses compute

    These two lemmas are proved by [idpath], so Rocq evaluated the inverse
    produced by the proof of Lambek's lemma.  That is possible for two
    reasons.  Unique existence in UniMath is contractibility, and the centre
    of contraction is an actual arrow, not a mere claim that one exists; and
    all the data on the way ([nat_fold], [nat_algebra_isInitial],
    [lambek_inv]) was defined with transparent terms, while only proofs of
    propositions were closed with [Qed].  Had initiality been stated with
    the truncated [∃], the inverse would exist but could not be evaluated.
    The exercise [nat_pred_S] asks you to prove the value at every [S n]. *)

(** ** Definition 4.1.4: comma categories

    Let [F : C → A] and [G : D → A] be functors.  The comma category
    [(F ↓ G)] has as objects the triples [(c, f, d)] with [f : F(c) → G(d)],
    and as arrows from [(c, f, d)] to [(c', f', d')] the pairs
    [(h : c → c', k : d → d')] such that [f' ∘ F(h) = G(k) ∘ f]:

<<
            F(h)
     F(c) -------> F(c')
      |              |
    f |              | f'
      v              v
     G(d) -------> G(d')
            G(k)
>>

    Identities and composition are componentwise.  Algebras are the case
    [D = C], [G] the identity, [F = T], with the extra constraint [c = d]
    and [h = k]; the comma construction drops that constraint.

    UniMath's [comma F G] (in [CategoryTheory.CommaCategories]) is again a
    total category of a displayed category, this time over the product
    category [C × D].  So an object is a pair [((c, d), f)], and an arrow a
    pair [((h, k), p)] with [p] the commuting square.  As for algebras, the
    library writes the square with the two sides exchanged:
    [f · G(k) = F(h) · f'], that is [G(k) ∘ f = f' ∘ F(h)]. *)

Section CommaDefinitions.
Context {C D A : category} (F : C ⟶ A) (G : D ⟶ A).

Lemma comma_objects :
  ob (comma F G) = ∑ x : category_binproduct C D, F (pr1 x) --> G (pr2 x).
Proof. exact: idpath. Qed.

Lemma comma_arrows (x y : comma F G) :
  (x --> y) = ∑ hk : pr1 x --> pr1 y, # G (pr2 hk) ∘ pr2 x = pr2 y ∘ # F (pr1 hk).
Proof. exact: idpath. Qed.

Lemma comma_identity (x : comma F G) : pr1 (identity x) = identity (pr1 x).
Proof. exact: idpath. Qed.

Lemma comma_comp {x y z : comma F G} (f : x --> y) (g : y --> z) :
  pr1 (f · g) = pr1 f · pr1 g.
Proof. exact: idpath. Qed.

End CommaDefinitions.

(** UniMath also provides the projections [comma_pr1] and [comma_pr2], the
    natural transformation [comma_commute] that collects the arrows [f], and
    the universal property of the comma category ([comma_ump1],
    [comma_ump2]).  It proves that [comma F G] is univalent when [C], [D]
    and [A] are ([is_univalent_comma]).  The special case of a constant
    functor on one side, [(c ↓ K)], is [cComma]. *)

(** *** The slice category as a comma category

    The book observes that with a constant functor one recovers the category
    of objects over [a] of Definition 1.3.4.  One has to choose the functors
    with care.  The objects of the slice [C / a] are arrows [f : c → a] into
    [a].  They are the objects of [(Id_C ↓ K_a)] where [K_a : 1 → C] is the
    functor from the one-object category [1] that picks [a]: a triple
    [(c, f : c → K_a(∗), ∗)] is an arrow into [a] together with the unique
    object [∗] of [1].  (The book writes [(K_a ↓ Id_C)] with [K_a : C → C];
    that comma category has arrows _out of_ [a] as objects, together with a
    redundant object of [C], and is the category of objects under [a] up to
    that redundancy.)

    In UniMath the one-object category is [unit_category], whose unique
    object is [tt], and the constant functor is [constant_functor].  Recall
    that UniMath's [slice_cat C a] has objects [∑ c, c --> a] and arrows
    [∑ h, f = h · g] (see [Part1/Categories.v]).  We build the functor from
    the slice to the comma category, in layers as usual. *)

Section SliceAsComma.
Context (C : category) (a : C).

Definition const_at : unit_category ⟶ C := constant_functor unit_category C a.

Definition slice_to_comma_ob (f : slice_cat C a) : comma (functor_identity C) const_at :=
  (pr1 f ,, (tt : unit_category)) ,, pr2 f.

(** The square for the image of [h] reads [f · identity a = h · g]: the
    constant functor sends every arrow to [identity a].  It follows from the
    slice condition [f = h · g] after removing the identity. *)

Lemma slice_to_comma_mor_eq {f g : slice_cat C a} (h : f --> g) :
  pr2 f · # const_at (identity (tt : unit_category)) = # (functor_identity C) (pr1 h) · pr2 g.
Proof. by rewrite id_right; exact: (pr2 h). Qed.

Definition slice_to_comma_data
  : functor_data (slice_cat C a) (comma (functor_identity C) const_at) :=
  make_functor_data (C := slice_cat C a) (C' := comma (functor_identity C) const_at)
    slice_to_comma_ob
    (λ f g h, (pr1 h ,, identity (tt : unit_category)) ,, slice_to_comma_mor_eq h).

(** The functor laws are equations between arrows of the comma category,
    that is, between pairs whose second component is a proof of a commuting
    square.  [subtypePath] reduces such an equation to one between the first
    components, provided the second components live in propositions; here
    they are equations between arrows, propositions by [homset_property].
    The remaining equations between first components hold by computation. *)

Lemma slice_to_comma_is_functor : is_functor slice_to_comma_data.
Proof.
split.
- move=> f; apply: subtypePath; first by move=> ?; exact: homset_property.
  exact: idpath.
- move=> f g k h1 h2; apply: subtypePath; first by move=> ?; exact: homset_property.
  exact: idpath.
Qed.

Definition slice_to_comma : slice_cat C a ⟶ comma (functor_identity C) const_at :=
  make_functor slice_to_comma_data slice_to_comma_is_functor.

End SliceAsComma.

(** The functor in the opposite direction forgets the component [tt], and the
    two functors are inverse to each other up to the equation [x = tt] for
    [x : unit].  That equation holds, but only propositionally: [unit] has no
    definitional η-rule in UniMath, so the round trip on objects is not an
    [idpath].  The coslice is the exercise [coslice_to_comma]. *)

(** ** Example 4.1.5: graphs as a comma category (reading)

    A graph is a triple [(T, ∂, V)] of a set [T] of arcs, a set [V] of
    nodes, and a function [∂ : T → V × V] giving the source and target of each
    arc.  A morphism of graphs is a pair of functions [f : T → T'] and
    [g : V → V'] that commutes with [∂].  The book notes that the category
    [Graph] of graphs is the comma category [(Id ↓ Δ)], where [Δ] is the
    functor [V ↦ V × V] on sets.

    With UniMath's pieces this is one line: [Δ] is the diagonal functor
    [bindelta_functor] into [HSET × HSET], followed by the binary product
    functor of [HSET]. *)

Definition square_functor : HSET ⟶ HSET :=
  bindelta_functor HSET ∙ binproduct_functor BinProductsHSET.

Definition graph_category : category := comma (functor_identity HSET) square_functor.

(** An object is a pair of sets [(T, V)] and a function [T → V × V], as in the
    book. *)

Lemma graph_objects :
  ob graph_category
  = ∑ x : category_binproduct HSET HSET, HSET⟦pr1 x, setdirprod (pr2 x) (pr2 x)⟧.
Proof. exact: idpath. Qed.

(** The book's exercises on graphs ([Graph] is Cartesian; the forgetful
    functor from categories to graphs) are not formalized here; the first
    step of the first one, the terminal graph, is the exercise
    [graph_Terminal]. *)

(** ** Summary

    - Ω-algebras (4.1.1) became algebras for a functor: for the signature
      [{z, s}] the functor is [plus_functor unitset], built by hand, and
      [algebra_structure_weq] identifies its algebras with sets carrying a
      point and an endofunction.
    - [T]-algebras (4.1.2) are UniMath's [algebra_ob], [alg_carrier],
      [alg_map], [is_algebra_mor], [category_FunctorAlg]; the [_book] lemmas
      check them against the book (with the commuting square written in the
      other direction).
    - [nat_algebra] is initial ([nat_algebra_isInitial]); its unique morphisms
      are folds ([nat_fold]); in a univalent setting the initial algebra is
      unique up to equality ([isaprop_Initial_plus_algebras]).
    - Lambek's lemma (4.1.3) is reproved as [initial_algebra_is_z_iso] and
      matched with [initialAlg_is_z_iso]; for [nat] its inverse computes the
      predecessor ([nat_pred_5]).
    - Comma categories (4.1.4) are UniMath's [comma]; slices are comma
      categories ([slice_to_comma]); graphs are [graph_category] (4.1.5).

    ** UniMath pointers

    - [CategoryTheory/FunctorAlgebras.v]: the category of algebras, its
      univalence, Lambek's lemma, natural numbers objects.
    - [CategoryTheory/Categories/Dialgebras.v]: algebras for a pair of
      functors, a further generalization in the direction of comma categories.
    - [CategoryTheory/Chains/Adamek.v]: constructing initial algebras as
      colimits of chains, the subject of the book's section 6.5.
    - [CategoryTheory/Inductives/Lists.v] and [Trees.v]: lists and trees as
      initial algebras in [HSET].
    - [Algebra/Universal/]: many-sorted universal algebra, signatures, terms.
    - [CategoryTheory/CommaCategories.v], [slicecat.v], [coslicecat.v]. *)

(** ** Exercises *)

(** **** Exercise: [is_algebra_mor_comp] (recommended)

    The composite of two algebra morphisms is an algebra morphism.  Prove it
    for the underlying arrows, without using the composition of
    [category_FunctorAlg] (which would make it trivial).  Use
    [functor_comp], [assoc], and the two hypotheses. *)

Lemma is_algebra_mor_comp {C : category} {F : C ⟶ C} {X Y Z : algebra_ob F}
    (f : alg_carrier F X --> alg_carrier F Y) (g : alg_carrier F Y --> alg_carrier F Z) :
  is_algebra_mor F X Y f → is_algebra_mor F Y Z g → is_algebra_mor F X Z (f · g).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [is_algebra_mor_inv] (practice)

    If an algebra morphism is an isomorphism in [C], its inverse is again an
    algebra morphism.  (UniMath: [inv_algebra_mor_from_is_z_iso].)  Useful
    lemmas: [z_iso_inv_after_z_iso], [z_iso_after_z_iso_inv],
    [functor_on_inv_from_z_iso], [id_left], [id_right], [assoc]. *)

Lemma is_algebra_mor_inv {C : category} {F : C ⟶ C} {X Y : algebra_ob F}
    (f : z_iso (alg_carrier F X) (alg_carrier F Y)) :
  is_algebra_mor F X Y f → is_algebra_mor F Y X (inv_from_z_iso f).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [double_is_fold] (recommended)

    Doubling is a fold: find a point and an endofunction of [natset] whose
    fold is [n ↦ n + n].  You will need UniMath's lemma [plus_n_Sm] (or
    [natplusnsm]) about addition on [nat]. *)

Lemma double_is_fold :
  ∑ (z : natset) (s : natset → natset),
    ∏ n : nat, nat_fold (make_algebra_from_operations natset z s) n = n + n.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [nat_pred_S] (practice)

    Prove that [nat_pred] sends every [S n] to [ii2 n].  Hint: one of the two
    equations of [nat_lambek], read at the argument [n] with [toforallpaths],
    says that [nat_alg_map (nat_pred n) = n]; and [nat_pred (S n)] computes to
    [ii2 (nat_alg_map (nat_pred n))]. *)

Lemma nat_pred_S (n : nat) : nat_pred (S n) = ii2 n.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [coslice_to_comma] (recommended)

    The category of objects under [a] ([coslice_cat C a], objects
    [∑ c, a --> c], arrows [∑ h, f · h = g]) maps to the comma category
    [(K_a ↓ Id_C)], where [K_a] is now the functor from [unit_category]
    picking [a].  Build this functor, following [slice_to_comma]. *)

Definition coslice_to_comma (C : category) (a : C)
  : coslice_cat C a ⟶ comma (const_at C a) (functor_identity C).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [graph_Terminal] (stretch)

    Book exercise 4.1.1 asks to prove that [Graph] is Cartesian.  Do the first
    half: the graph with one node and one loop is terminal in
    [graph_category].  You will need [subtypePath], [pathsdirprod],
    [funextfun], and the fact that [unit] is a proposition ([isapropunit]). *)

Definition graph_Terminal : Terminal graph_category.
Proof.
(* FILL IN HERE *)
Admitted.
