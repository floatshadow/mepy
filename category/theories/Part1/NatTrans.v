(** * Natural transformations and functor categories

    Book §3.2, and the natural isomorphisms of §3.3.

    UniMath: [CategoryTheory.Core.NaturalTransformations],
    [CategoryTheory.FunctorCategory], [CategoryTheory.whiskering],
    [CategoryTheory.HorizontalComposition], [CategoryTheory.Core.Univalence],
    [CategoryTheory.Categories.HSET.Univalence],
    [CategoryTheory.Limits.BinProducts], [CategoryTheory.Limits.Terminal],
    [CategoryTheory.yoneda], [CategoryTheory.covyoneda]. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Core.Univalence.
Require Import UniMath.CategoryTheory.Core.NaturalTransformations.
Require Import UniMath.CategoryTheory.FunctorCategory.
Require Import UniMath.CategoryTheory.whiskering.
Require Import UniMath.CategoryTheory.HorizontalComposition.
Require Import UniMath.CategoryTheory.opp_precat.
Require Import UniMath.CategoryTheory.PrecategoryBinProduct.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Exponentials.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Univalence.
Require Import UniMath.CategoryTheory.yoneda.
Require Import UniMath.CategoryTheory.covyoneda.
Require Import CTS.Prelude.
Require Import CTS.Part1.Functors.

Local Open Scope cat.

(** ** Introduction

    Functors are the maps between categories.  Natural transformations
    are the maps between functors: given [F, G : C -> D], a natural
    transformation picks, for every object [a], an arrow [F(a) -> G(a)],
    uniformly in [a].  "Uniformly" is made precise by a commuting square,
    the naturality condition.

    The notion has a direct reading in programming.  A polymorphic
    function such as [snd : X × A -> A] or [reverse : list A -> list A] is
    a family of functions, one for each type [A], defined without looking
    at what [A] is.  Such a family commutes with every [map f]: reversing
    and then mapping [f] gives the same list as mapping [f] and then
    reversing.  That equation is exactly naturality, and Reynolds'
    parametricity explains why every polymorphic function of the language
    satisfies it ("theorems for free").  We build [snd] as a natural
    transformation below.

    The chapter follows book §3.2: the definition, examples, equality of
    natural transformations, functor categories and natural isomorphisms
    (with Proposition 3.2.3), whiskering and horizontal composition.  It
    ends with §3.3, where products are recast as a natural isomorphism of
    hom-functors (one direction of Proposition 3.3.1).

    The chapter uses the functors built by hand in [Functors.v]. *)

(** ** Definition 3.2.1: natural transformations

    The book: [τ : F -> G] is a natural transformation if
    - [τ_a ∈ D[F(a), G(a)]] for every object [a], and
    - [τ_b ∘ F(f) = G(f) ∘ τ_a] for every [f : a -> b].

    UniMath has the same layers as for functors: data, law, package.  The
    data [nat_trans_data F G] is a family of arrows, and the law
    [is_nat_trans F G τ] is the naturality square.  Both are the book's
    formulation on the nose (read [g ∘ f] as UniMath's [f · g]). *)

Lemma nat_trans_data_book {C D : category} (F G : C ⟶ D) :
  nat_trans_data F G = ∏ a : C, F a --> G a.
Proof. exact: idpath. Qed.

Lemma is_nat_trans_book {C D : category} (F G : C ⟶ D) (τ : nat_trans_data F G) :
  is_nat_trans F G τ = ∏ (a b : C) (f : a --> b), τ b ∘ #F f = #G f ∘ τ a.
Proof. exact: idpath. Qed.

(** [nat_trans F G], written [F ⟹ G], is the Σ-type of the two.  A natural
    transformation [τ] coerces to its family of components, so [τ a] is the
    component at [a], and [nat_trans_ax τ] is the naturality square. *)

Lemma nat_trans_book {C D : category} (F G : C ⟶ D) :
  (F ⟹ G) = ∑ τ : nat_trans_data F G, is_nat_trans F G τ.
Proof. exact: idpath. Qed.

(** ** Natural transformations built by hand *)

(** *** [snd] is natural

    Fix a set [X], and recall the writer functor [prod_set_functor X] of
    [Functors.v], which sends [A] to [X × A].  The second projection
    [X × A -> A] is a natural transformation from it to the identity
    functor.  Naturality says that for [f : A -> B], projecting and then
    applying [f] is the same as applying [f] to the second component and
    then projecting.  Both sides are the function [λ p, f (pr2 p)], so the
    square commutes by computation and its proof is [idpath]. *)

Definition snd_nat_trans (X : hSet) : prod_set_functor X ⟹ functor_identity HSET :=
  make_nat_trans (prod_set_functor X) (functor_identity HSET)
    (λ (A : hSet) (p : X × A), pr2 p)
    (λ A B f, idpath _).

(** *** Example 3.2.2: pre-composition between hom-functors

    An arrow [h : a' -> a] induces a natural transformation
    [C[h,_] : C[a,_] -> C[a',_]] whose component at [b] is the function
    [C[a,b] -> C[a',b]] sending [f] to [f ∘ h].  (The book calls the two
    hom-functors contravariant; they are the covariant ones of Definition
    3.1.5, and it is the assignment [h ↦ C[h,_]] that reverses arrows.)

    Naturality at [g : b -> b'] says that [(g ∘ f) ∘ h = g ∘ (f ∘ h)]: it
    is associativity.  The proof first uses function extensionality to
    compare the two functions at an argument [f].  The tactic [cbn] then
    computes the composite of functions in [HSET] and the actions of the
    hom-functors, leaving [hom_precomp_data b' (f · g) = hom_precomp_data b f · g];
    unfolding [hom_precomp_data] exposes [assoc].  ([cbn] is Rocq's
    simplification by computation; SSReflect's [/=] is a gentler version of
    it, which here stops too early.)  We use our hom-functor
    [cov_hom_functor] from [Functors.v]. *)

Section HomPrecomposition.
Context {C : category} {a a' : C} (h : a' --> a).

Definition hom_precomp_data : nat_trans_data (cov_hom_functor a) (cov_hom_functor a') :=
  λ (b : C) (f : a --> b), h · f.

Lemma hom_precomp_is_nat_trans :
  is_nat_trans (cov_hom_functor a) (cov_hom_functor a') hom_precomp_data.
Proof.
by move=> b b' g; apply: funextfun => f; cbn; rewrite /hom_precomp_data assoc.
Qed.

Definition hom_precomp_nat_trans : cov_hom_functor a ⟹ cov_hom_functor a' :=
  make_nat_trans _ _ _ hom_precomp_is_nat_trans.

(** In UniMath this is [covyoneda_morphisms C a a' h], the action on arrows
    of the covariant Yoneda functor, to which we return in [Yoneda.v]. *)

Lemma hom_precomp_is_covyoneda_morphisms :
  pr1 hom_precomp_nat_trans = pr1 (covyoneda_morphisms C a a' h).
Proof. exact: idpath. Qed.

End HomPrecomposition.

(** The dual half of Example 3.2.2, post-composition [C[_,k] : C[_,b] -> C[_,b']],
    is the exercise [hom_postcomp_is_nat_trans]. *)

(** ** Equality of natural transformations

    On paper two natural transformations are equal when their components
    are.  In type theory a natural transformation is a pair of the
    components and a proof of naturality, and equal pairs need equal
    second components too.  The proof of naturality is a family of
    equations between arrows of [D]; because [D] is a category, these
    arrows form a set, each equation is a proposition, and so naturality is
    a proposition ([isaprop_is_nat_trans]).  That is what makes the second
    component irrelevant.

    The library lemma is [nat_trans_eq].  Its proof is short enough to
    give here.  [subtypePath] says that two elements of a Σ-type whose
    second component is a proposition are equal when their first
    components are; it leaves two goals: the second component is a
    proposition, and the first components are equal.  The first
    components are functions, compared with [funextsec]. *)

Lemma book_nat_trans_eq {C D : category} {F G : C ⟶ D} (α β : F ⟹ G) :
  (∏ a : C, α a = β a) → α = β.
Proof.
move=> e; apply: subtypePath.
- by move=> τ; exact: (isaprop_is_nat_trans _ _ (homset_property D)).
- exact: funextsec.
Qed.

(** *** Remark: why the set-ness of arrows is needed

    In a [precategory], where hom-types need not be sets, this lemma fails
    in general: two families of arrows can be equal while the two proofs
    that they are natural are different paths.  This is why UniMath's
    [nat_trans_eq] takes the argument [has_homsets D].  For a [category]
    the argument is [homset_property D], and the stronger statement holds:
    equality of natural transformations is equivalent to equality of
    components ([nat_trans_eq_weq]).  The same fact makes [F ⟹ G] a set
    ([isaset_nat_trans]), which is what lets natural transformations be
    the arrows of a category. *)

(** ** Functor categories

    Natural transformations compose componentwise, [(τ ∘ β)_a = τ_a ∘ β_a]
    ("vertical" composition, [nat_trans_comp]), and every functor has an
    identity transformation ([nat_trans_id]).  The book concludes that
    functors from [C] to [D] and natural transformations form a category
    [Funct(C, D)], and writes [Nat(F, G)] for its hom-sets.  In UniMath it
    is [functor_category C D], written [[C, D]]. *)

Section FunctorCategory.
Context (C D : category).

Lemma functor_category_ob : ob [C, D] = (C ⟶ D).
Proof. exact: idpath. Qed.

Lemma functor_category_mor (F G : C ⟶ D) : [C, D]⟦F, G⟧ = (F ⟹ G).
Proof. exact: idpath. Qed.

Lemma functor_category_comp {F G H : C ⟶ D} (α : F ⟹ G) (β : G ⟹ H) (a : C) :
  ((α : [C, D]⟦F, G⟧) · β : F ⟹ H) a = α a · β a.
Proof. exact: idpath. Qed.

Lemma functor_category_id (F : C ⟶ D) (a : C) :
  (identity (F : [C, D]) : F ⟹ F) a = identity (F a).
Proof. exact: idpath. Qed.

End FunctorCategory.

(** The type ascriptions above are needed because Rocq does not see on
    its own that an object of [[C, D]] is a functor, or that an arrow of
    [[C, D]] is a natural transformation; the conversions hold by
    computation, and an ascription [(α : [C, D]⟦F, G⟧)] asks Rocq to use
    them. *)

(** ** Natural isomorphisms

    The book: two functors are naturally isomorphic when they are
    isomorphic as objects of [Funct(C, D)].  UniMath has both that notion,
    [z_iso (C := [C, D]) F G], and a pointwise one: [nat_z_iso F G] is a
    natural transformation together with [is_nat_z_iso τ], a proof that
    every component is an isomorphism. *)

Lemma nat_z_iso_book {C D : category} (F G : C ⟶ D) :
  nat_z_iso F G = ∑ τ : F ⟹ G, ∏ a : C, is_z_isomorphism (τ a).
Proof. exact: idpath. Qed.

(** *** Proposition 3.2.3

    If every component of [τ : F -> G] is an isomorphism, then [τ] is a
    natural isomorphism.  The content is that the pointwise inverses form a
    natural transformation.  The book's calculation, in UniMath's order,
    for [f : a -> b] and [ι_a] the inverse of [τ_a]:
    [G f · ι_b = ι_a · τ_a · G f · ι_b = ι_a · F f · τ_b · ι_b = ι_a · F f].

    In the proof, [make_z_iso'] packages [τ a] and the proof that it is an
    isomorphism as an element of [z_iso].  The rewrite
    [-[#G f]id_left] inserts an identity in front of [#G f] (the pattern in
    brackets selects which occurrence to rewrite), and
    [-(z_iso_after_z_iso_inv (i a))] expands that identity into
    [ι_a · τ_a].  After reassociating, [maponpaths] strips the common
    factor [ι_a] on the left of both sides. *)

Section PointwiseInverse.
Context {C D : category} {F G : C ⟶ D} (τ : F ⟹ G) (H : is_nat_z_iso τ).

Let i (a : C) : z_iso (F a) (G a) := make_z_iso' (τ a) (H a).

Definition pointwise_inv_data : nat_trans_data G F := λ a, inv_from_z_iso (i a).

Lemma pointwise_inv_is_nat_trans : is_nat_trans G F pointwise_inv_data.
Proof.
move=> a b f; rewrite /pointwise_inv_data.
rewrite -[#G f]id_left -(z_iso_after_z_iso_inv (i a)) !assoc'.
apply: maponpaths.
rewrite assoc -(nat_trans_ax τ) assoc'.
by rewrite (z_iso_inv_after_z_iso (i b)) id_right.
Qed.

Definition pointwise_inv : G ⟹ F := make_nat_trans _ _ _ pointwise_inv_is_nat_trans.

(** With the inverse in hand, the two equations in [[C, D]] are checked
    componentwise with [book_nat_trans_eq]; at each component they are the
    equations of the isomorphism [i a].  The result is an isomorphism in
    the functor category, data first and proof second, as in the rest of
    the development. *)

Lemma pointwise_inv_is_inverse :
  is_inverse_in_precat (C := [C, D]) (τ : [C, D]⟦F, G⟧) pointwise_inv.
Proof.
split; apply: book_nat_trans_eq => a.
- exact: (z_iso_inv_after_z_iso (i a)).
- exact: (z_iso_after_z_iso_inv (i a)).
Qed.

Definition pointwise_z_iso : z_iso (C := [C, D]) F G :=
  make_z_iso (C := [C, D]) (τ : [C, D]⟦F, G⟧) pointwise_inv pointwise_inv_is_inverse.

End PointwiseInverse.

(** UniMath's names are [nat_z_iso_to_trans_inv] for the inverse,
    [nat_trafo_z_iso_if_pointwise_z_iso] for the proposition, and
    [z_iso_from_nat_z_iso] for the resulting isomorphism.  The converse,
    that an isomorphism in [[C, D]] is a pointwise isomorphism, is the
    exercise [z_iso_is_pointwise]; the library packages both directions as
    an equivalence of types, [z_iso_is_nat_z_iso]. *)

(** *** Example: [A × 1 ≅ A], naturally

    The book's first example: every set [A] is isomorphic to [A × 1], and
    in fact the functor [_ × 1] is naturally isomorphic to the identity.
    With the writer functor, which puts the fixed set on the left, this is
    [1 × A ≅ A], and the natural transformation is [snd].  Its inverse at
    [A] is [λ a, (tt ,, a)].

    One composite, [snd] after the inverse, is the identity by computation.
    The other sends [(u ,, a)] to [(tt ,, a)], and [u = tt] holds because
    [unit] has only one element; the intro pattern [-[[] a]] destructs the
    pair and then the element of [unit], after which both sides are
    [(tt ,, a)].  (The leading [-] only tells SSReflect that what follows is
    an intro pattern.) *)

Lemma unit_prod_is_nat_z_iso : is_nat_z_iso (snd_nat_trans unitset).
Proof.
move=> A; exists (λ a, tt ,, a); split.
- by apply: funextfun => -[[] a].
- by [].
Qed.

Definition unit_prod_nat_z_iso : nat_z_iso (prod_set_functor unitset) (functor_identity HSET) :=
  make_nat_z_iso _ _ _ unit_prod_is_nat_z_iso.

Definition unit_prod_z_iso :
  z_iso (C := [HSET, HSET]) (prod_set_functor unitset) (functor_identity HSET) :=
  pointwise_z_iso _ unit_prod_is_nat_z_iso.

(** *** Remark: isomorphic functors are equal

    Here univalent foundations make a visible difference.  A category is
    _univalent_ when the canonical map from equalities [a = b] between
    objects to isomorphisms [z_iso a b] is an equivalence; its inverse is
    [isotoid].  [HSET] is univalent ([is_univalent_HSET]): this is the
    univalence axiom, restricted to sets.  And [[C, D]] is univalent as soon
    as [D] is ([is_univalent_functor_category]).  So the natural isomorphism
    just built yields an _equality_ of functors: *)

Definition unit_prod_functor_eq :
  (prod_set_functor unitset : [HSET, HSET]) = functor_identity HSET :=
  isotoid _ (is_univalent_functor_category _ _ is_univalent_HSET) unit_prod_z_iso.

(** On paper, [_ × 1] and the identity are different functors that happen
    to be isomorphic; [1 × A] and [A] are different sets.  In univalent
    foundations an isomorphism of sets is an equality of sets, and an
    isomorphism of functors into [HSET] is an equality of functors.  The
    equality is defined, not assumed; it is data (a path in a type that is
    not a set), so it is a [Definition] and not a [Lemma]. *)

(** *** Equivalence of categories

    The book defines [C] and [D] to be equivalent when there are functors
    [F : C -> D] and [G : D -> C] with [G ∘ F ≅ id] and [F ∘ G ≅ id], as
    opposed to isomorphic, where the composites are equal to the
    identities.  UniMath's notion is [adj_equivalence_of_cats F] (in
    [Equivalences.Core]): an adjunction whose unit and counit are natural
    isomorphisms; it needs the adjunctions of book chapter 5 and is not
    developed here.  For univalent categories the distinction the book
    draws disappears: equivalent univalent categories are equal, which is
    the univalence of the bicategory of univalent categories
    ([univalent_cat_is_univalent_2] in
    [Bicategories.Core.Examples.BicatOfUnivCats]). *)

(** ** Whiskering

    Given functors [H : A -> B], [F G : B -> C], [K : C -> D] and
    [τ : F -> G], the book defines [Kτ : KF -> KG] with components
    [K(τ_b)], and [τH : FH -> GH] with components [τ_(H(a))].  These are
    UniMath's [post_whisker τ K] and [pre_whisker H τ].  Since UniMath
    writes composition of functors diagrammatically, [KF] is [F ∙ K] and
    [FH] is [H ∙ F]. *)

Section Whiskering.
Context {A B C D : category} (H : A ⟶ B) {F G : B ⟶ C} (τ : F ⟹ G) (K : C ⟶ D).

Lemma post_whisker_book (b : B) : post_whisker τ K b = #K (τ b).
Proof. exact: idpath. Qed.

Lemma pre_whisker_book (a : A) : pre_whisker H τ a = τ (H a).
Proof. exact: idpath. Qed.

(** The book checks naturality of [Kτ] by the calculation
    [K(τ_b') ∘ KF(f) = K(τ_b' ∘ F f) = K(G f ∘ τ_b) = KG(f) ∘ K(τ_b)].
    In SSReflect: fold both sides with [-functor_comp], then rewrite with
    the naturality of [τ]. *)

Lemma post_whisker_data_is_nat_trans : is_nat_trans (F ∙ K) (G ∙ K) (λ b, #K (τ b)).
Proof. by move=> b b' f; rewrite /= -!functor_comp nat_trans_ax. Qed.

(** Naturality of [τH] is the naturality of [τ] at the arrows [H f]; in
    the library it is [is_nat_trans_pre_whisker]. *)

End Whiskering.

(** ** Horizontal composition

    Let [τ : F -> G] with [F, G : B -> C], and [σ : H -> K] with
    [H, K : C -> D].  The horizontal composite [στ : HF -> KG] has
    component [σ_(G b) ∘ H(τ_b) = K(τ_b) ∘ σ_(F b)] at [b]; the two
    expressions agree by naturality of [σ] at the arrow [τ_b].

    UniMath's [horcomp τ σ : F ∙ H ⟹ G ∙ K] is defined with the second
    expression, which in diagrammatic order is [σ (F b) · #K (τ b)]: *)

Section Horizontal.
Context {B C D : category} {F G : B ⟶ C} {H K : C ⟶ D} (τ : F ⟹ G) (σ : H ⟹ K).

Lemma horcomp_book (b : B) : horcomp τ σ b = #K (τ b) ∘ σ (F b).
Proof. exact: idpath. Qed.

(** The book's first expression needs one step, naturality of [σ]: *)

Lemma horcomp_book' (b : B) : horcomp τ σ b = σ (G b) ∘ #H (τ b).
Proof. by rewrite /= /horcomp_data nat_trans_ax. Qed.

End Horizontal.

(** The book asks why whiskering is a special case of horizontal
    composition: [Kτ] is the horizontal composite of [τ] with the identity
    transformation of [K], and [τH] that of the identity of [H] with [τ].
    The library proves both, as [horcomp_id_postwhisker] and
    [horcomp_id_prewhisker].  The interchange law
    [(ν ∘ μ)(τ ∘ σ) = (ντ) ∘ (μσ)] is the exercise [horcomp_interchange]. *)

(** ** §3.3: products as a natural isomorphism

    In a Cartesian category, the pairing [<f, g>_c : C[c,a] × C[c,b] -> C[c, a × b]]
    is natural in [c]: [<f, g> ∘ k = <f ∘ k, g ∘ k>].  The proof in the book
    rewrites with the two projection equations; UniMath's statement is
    [precompWithBinProductArrow]. *)

Lemma book_pairing_natural {C : category} (P : BinProducts C) {a b c c' : C}
    (f : c --> a) (g : c --> b) (k : c' --> c) :
  BinProductArrow C (P a b) f g ∘ k = BinProductArrow C (P a b) (f ∘ k) (g ∘ k).
Proof. exact: precompWithBinProductArrow. Qed.

(** The book reads this as naturality of a transformation between two
    contravariant functors [C -> Set]: from [C × C[_,(a,b)] ∘ Δ] to
    [C[_, a × b]].  The first is the composite of the dual of the diagonal
    [Δ : C -> C × C] with the contravariant hom-functor of the product
    category at [(a, b)].  We build it literally that way, from
    [functor_opp], [bindelta_functor] and [yoneda_objects]. *)

Definition hom_pair_functor {C : category} (a b : C) : op_cat C ⟶ HSET :=
  functor_opp (bindelta_functor C) ∙ yoneda_objects (category_binproduct C C) (a ,, b).

(** It sends [c] to pairs [(f, g)] of arrows [c --> a] and [c --> b], and
    [h : c' --> c] to [(f, g) ↦ (f ∘ h, g ∘ h)], by computation: *)

Lemma hom_pair_functor_ob {C : category} (a b c : C) :
  pr1hSet (hom_pair_functor a b c) = ((c --> a) × (c --> b))%type.
Proof. exact: idpath. Qed.

Lemma hom_pair_functor_mor {C : category} (a b : C) {c c' : C} (h : c' --> c)
    (f : c --> a) (g : c --> b) :
  #(hom_pair_functor a b) h (f ,, g) = (f ∘ h ,, g ∘ h).
Proof. exact: idpath. Qed.

(** *** Proposition 3.3.1, the product half

    The pairing is a natural isomorphism [C × C[_,(a,b)] ∘ Δ ≅ C[_, a × b]].
    The components are pairing; naturality is [book_pairing_natural].  In
    the proof, [cbn] unfolds the composition of functions in [HSET] and the
    action of the two functors, leaving the equation of
    [precompWithBinProductArrow]. *)

Section PairingIso.
Context {C : category} (P : BinProducts C) (a b : C).

Definition pairing_data : nat_trans_data (hom_pair_functor a b) (yoneda_objects C (P a b)) :=
  λ c fg, BinProductArrow C (P a b) (pr1 fg) (pr2 fg).

Lemma pairing_is_nat_trans :
  is_nat_trans (hom_pair_functor a b) (yoneda_objects C (P a b)) pairing_data.
Proof.
move=> c c' h; apply: funextfun => -[f g]; cbn.
by rewrite precompWithBinProductArrow.
Qed.

Definition pairing_nat_trans : hom_pair_functor a b ⟹ yoneda_objects C (P a b) :=
  make_nat_trans _ _ _ pairing_is_nat_trans.

(** The inverse at [c] sends [h : c --> a × b] to [(p1 ∘ h, p2 ∘ h)].  One
    round trip is the pair of projection equations ([pathsdirprod] proves
    an equation between pairs from equations between components); the
    other is the η-law [BinProductArrowEta], used from right to left: the
    path inverse [! e] of an equation [e] is the reversed equation.  In the
    binder [λ h : C⟦c, P a b⟧, ...] the category is written out because [c]
    is an object of [op_cat C], where the plain arrow [c --> P a b] would
    mean an arrow of the dual category. *)

Lemma pairing_is_nat_z_iso : is_nat_z_iso pairing_nat_trans.
Proof.
move=> c.
exists (λ h : C⟦c, P a b⟧, (h · BinProductPr1 C (P a b) ,, h · BinProductPr2 C (P a b))).
split.
- apply: funextfun => -[f g]; apply: pathsdirprod.
  + exact: BinProductPr1Commutes.
  + exact: BinProductPr2Commutes.
- apply: funextfun => h.
  exact: (! BinProductArrowEta _ _ _ _ _ h).
Qed.

Definition pairing_nat_z_iso : nat_z_iso (hom_pair_functor a b) (yoneda_objects C (P a b)) :=
  make_nat_z_iso _ _ _ pairing_is_nat_z_iso.

End PairingIso.

(** The book also proves the converse: if for an object [p] there is a
    natural isomorphism [τ : C × C[_,(a,b)] ∘ Δ ≅ C[_, p]], then [p] is a
    product, with projections [(q1, q2) = τ⁻¹_p(id_p)].  This is the
    exercise [isBinProduct_from_nat_z_iso].  Together the two directions
    say that [a × b] is a _representing object_ for the functor
    [C × C[_,(a,b)] ∘ Δ], a notion taken up in [Yoneda.v].

    For exponents, Proposition 3.3.2 says that [C] is Cartesian closed iff
    there are natural isomorphisms [Λ : C[_ × a, b] ≅ C[_, b^a]].  In
    UniMath this is not a proposition but the definition itself, phrased
    as an adjunction ([is_exponentiable P a] says that [constprod_functor1 P a]
    has a right adjoint); the chapter on exponentials explains it, and the
    natural bijection of hom-sets appears in the chapter on adjunctions. *)

(** *** Remark 3.3.3: natural isomorphisms in Cartesian categories

    The book lists isomorphisms that hold in every CCC, naturally in all
    variables:
    [t × A ≅ A], [A × B ≅ B × A], [(A × B) × C ≅ A × (B × C)],
    [(A × B) → C ≅ A → (B → C)], [A → (B × C) ≅ (A → B) × (A → C)],
    [t → A ≅ A], [A → t ≅ t].
    The first three need only products; they are the exercises
    [terminal_prod_nat_z_iso], [prod_swap_nat_z_iso] and [prod_assoc_z_iso].
    The ones with exponents follow from the adjunction defining
    exponentials and are left for the chapters on exponentials and
    adjunctions.  That these are _all_ the isomorphisms valid in every CCC
    is a theorem about the typed λ-calculus, mentioned in book chapter 9. *)

(** ** Summary

    - A natural transformation is [nat_trans_data] plus [is_nat_trans],
      both the book's formulation on the nose ([is_nat_trans_book]).
    - Built by hand: [snd_nat_trans], natural by computation;
      [hom_precomp_nat_trans] (Example 3.2.2), equal to the library's
      [covyoneda_morphisms].
    - Natural transformations are equal when their components are
      ([book_nat_trans_eq], UniMath's [nat_trans_eq]), because the arrows of
      the target form a set.
    - The functor category [[C, D]] has natural transformations as arrows
      and componentwise composition.
    - Proposition 3.2.3: [pointwise_inv] and [pointwise_z_iso].  Example:
      [unit_prod_z_iso], and by univalence [unit_prod_functor_eq].
    - Whiskering [post_whisker], [pre_whisker]; horizontal composition
      [horcomp], in both of the book's forms.
    - §3.3: the pairing is a natural isomorphism [pairing_nat_z_iso] from
      [hom_pair_functor a b] to [C[_, a × b]].

    ** UniMath pointers

    - [CategoryTheory/Core/NaturalTransformations.v]: natural
      transformations, natural isomorphisms, their inverses and composites.
    - [CategoryTheory/FunctorCategory.v]: [functor_category], the relation
      between [z_iso] in [[C, D]] and [nat_z_iso], univalence of functor
      categories.
    - [CategoryTheory/whiskering.v], [CategoryTheory/HorizontalComposition.v].
    - [CategoryTheory/Equivalences/Core.v]: equivalences of categories. *)

(** ** Exercises *)

(** **** Exercise: [hom_postcomp_is_nat_trans] (recommended)

    Example 3.2.2, second half.  For [k : b --> b'], post-composition with
    [k] is a natural transformation [C[_,b] -> C[_,b']] between
    contravariant hom-functors. *)

Lemma hom_postcomp_is_nat_trans {C : category} {b b' : C} (k : b --> b') :
  is_nat_trans (yoneda_objects C b) (yoneda_objects C b') (λ (a : C) (f : a --> b), f · k).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [z_iso_is_pointwise] (recommended)

    The converse of Proposition 3.2.3: an isomorphism in the functor
    category is an isomorphism at every component.  Take the components of
    the inverse; for the equations, apply [nat_trans_eq_pointwise] to the
    two equations of the isomorphism in [[C, D]].  (Library:
    [nat_trafo_pointwise_z_iso_if_z_iso].) *)

Lemma z_iso_is_pointwise {C D : category} {F G : C ⟶ D} (τ : z_iso (C := [C, D]) F G) :
  is_nat_z_iso (pr1 τ : F ⟹ G).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [horcomp_interchange] (recommended)

    Book, exercise at the end of §3.2: the interchange law.  Horizontal
    composition of vertical composites is the vertical composite of the
    horizontal composites.  Compare components with [book_nat_trans_eq];
    the key step is naturality of [σ']. *)

Lemma horcomp_interchange {B C D : category} {F F' F'' : B ⟶ C} {H H' H'' : C ⟶ D}
    (τ : F ⟹ F') (τ' : F' ⟹ F'') (σ : H ⟹ H') (σ' : H' ⟹ H'') :
  horcomp (nat_trans_comp _ _ _ τ τ') (nat_trans_comp _ _ _ σ σ')
  = nat_trans_comp _ _ _ (horcomp τ σ) (horcomp τ' σ').
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [terminal_prod_nat_z_iso] (recommended)

    Remark 3.3.3(2): [t × A ≅ A], naturally in [A].  The functor [t × _] is
    [constprod_functor1 P t]; on an arrow [f] it is
    [BinProductOfArrows _ _ _ (identity t) f].  Build the natural
    isomorphism with components [BinProductPr2]: the naturality square is
    [BinProductOfArrowsPr2], and the inverse is
    [BinProductArrow _ _ (TerminalArrow T A) (identity A)].  To prove two
    arrows into [t × A] equal, use [BinProductArrowsEq] and
    [TerminalArrowEq]. *)

Definition terminal_prod_nat_z_iso {C : category} (T : Terminal C) (P : BinProducts C) :
  nat_z_iso (constprod_functor1 P T) (functor_identity C).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [prod_swap_nat_z_iso] (practice)

    Remark 3.3.3(3): [a × B ≅ B × a], naturally in [B].  The components are
    [BinProductArrow _ _ (BinProductPr2 _ _) (BinProductPr1 _ _)], and the
    inverse has the same shape.  [postcompWithBinProductArrow] and
    [BinProductOfArrowsPr1], [BinProductOfArrowsPr2] help with naturality. *)

Definition prod_swap_nat_z_iso {C : category} (P : BinProducts C) (a : C) :
  nat_z_iso (constprod_functor1 P a) (constprod_functor2 P a).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [prod_assoc_z_iso] (practice)

    Remark 3.3.3(4), for objects: [(a × b) × c ≅ a × (b × c)].  Write the
    two arrows with [BinProductArrow] and the projections, and prove the
    two equations with [BinProductArrowsEq]. *)

Definition prod_assoc_z_iso {C : category} (P : BinProducts C) (a b c : C) :
  z_iso (P (P a b) c) (P a (P b c)).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [isBinProduct_from_nat_z_iso] (stretch)

    Proposition 3.3.1, the converse half.  Given a natural isomorphism
    [τ : C × C[_,(a,b)] ∘ Δ ≅ C[_, p]], let [q = τ⁻¹_p(id_p)].  Show that
    [p] with projections [pr1 q] and [pr2 q] is a product of [a] and [b].
    First prove that [τ⁻¹_c(h) = (h · pr1 q, h · pr2 q)] for every
    [h : c --> p], by naturality of [τ⁻¹] (use [eqtohomot] to apply an
    equation between functions to an argument).  Then the mediating arrow
    for [f] and [g] is [τ_c (f ,, g)]; use [unique_exists]. *)

Lemma isBinProduct_from_nat_z_iso {C : category} {a b p : C}
    (τ : nat_z_iso (hom_pair_functor a b) (yoneda_objects C p)) :
  let q := nat_z_iso_inv τ p (identity p) in
  isBinProduct C a b p (pr1 q) (pr2 q).
Proof.
(* FILL IN HERE *)
Admitted.
