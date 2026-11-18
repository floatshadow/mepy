(** * Indexed categories

    Book §7.1.

    UniMath: [CategoryTheory.IndexedCategories.IndexedCategory],
    [CategoryTheory.IndexedCategories.IndexedFunctor],
    [CategoryTheory.IndexedCategories.IndexedTransformation],
    [CategoryTheory.IndexedCategories.OpIndexedCategory],
    [CategoryTheory.IndexedCategories.FibrationToIndexedCategory], [CategoryTheory.opp_precat],
    [CategoryTheory.DisplayedCats.Codomain]. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Core.Univalence.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.NaturalTransformations.
Require Import UniMath.CategoryTheory.OppositeCategory.Core.
Require Import UniMath.CategoryTheory.opp_precat.
Require Import UniMath.CategoryTheory.Limits.Pullbacks.
Require Import UniMath.CategoryTheory.DisplayedCats.Core.
Require Import UniMath.CategoryTheory.DisplayedCats.Codomain.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Univalence.
Require Import UniMath.CategoryTheory.Categories.HSET.Limits.
Require Import UniMath.CategoryTheory.IndexedCategories.IndexedCategory.
Require Import UniMath.CategoryTheory.IndexedCategories.IndexedFunctor.
Require Import UniMath.CategoryTheory.IndexedCategories.IndexedTransformation.
Require Import UniMath.CategoryTheory.IndexedCategories.OpIndexedCategory.
Require Import UniMath.CategoryTheory.IndexedCategories.FibrationToIndexedCategory.
Require Import CTS.Prelude.

Local Open Scope cat.

(** ** Introduction

    An _indexed category_ is a family of categories [A(s)], one for each object [s] of a base
    category [S], together with _substitution_ functors [f^* : A(s') → A(s)] for the arrows
    [f : s → s'] of the base.  The motivating picture comes from logic and type theory: [s] is
    a context, [A(s)] is the category of types (or propositions) in context [s], and [f^*]
    substitutes along a map of contexts.  The book uses indexed categories in chapter 11, to
    model the second-order λ-calculus, where a type may depend on type variables.

    The book (§7.1) states at the start that its exposition is an "(over)simplification":
    it asks the substitution functors to compose _on the nose_, [(g ∘ f)^* = f^* ∘ g^*], while
    in the main examples they compose only up to canonical isomorphism, subject to coherence
    conditions that the book chooses not to spell out.  UniMath makes the opposite choice: its
    [indexed_cat] is the general notion, with the isomorphisms and their coherence laws as
    part of the definition.  The main work of this chapter is to read that definition, to see
    the coherence laws the book glosses over, and to see why the standard example (slices,
    with substitution by pullback) needs them.

    The chapter is short, and mostly reading: UniMath has all the definitions.  It ends with
    the connection to internal categories, which [Part1/Internal.v] develops. *)

(** ** Definition 7.1.1: indexed categories

    The book: "an [S]-indexed category is a functor [A : S^op → CAT]".  Explicitly, a category
    [A(s)] for every object [s], and a functor [A(f) : A(s') → A(s)] for every [f : s → s'].
    As a functor, [A] would also have to satisfy [A(id) = id] and [A(g ∘ f) = A(f) ∘ A(g)],
    equations between functors.

    UniMath's definition comes in three layers.  The data: *)

Lemma indexed_cat_data_book (C : category) :
  indexed_cat_data C
  = ∑ (F₀ : C → univalent_category) (F₁ : ∏ (x y : C), x --> y → F₀ x ⟶ F₀ y),
     (∏ (x : C), functor_identity _ ⟹ F₁ x x (identity x))
     × (∏ (x y z : C) (f : x --> y) (g : y --> z), F₁ x y f ∙ F₁ y z g ⟹ F₁ x z (f · g)).
Proof. exact: idpath. Qed.

(** Four differences from the book are visible already.

    - _Variance._  [indexed_cat C] is _covariant_ in [C]: an arrow [x --> y] gives a functor
      [F x ⟶ F y].  The book's [S]-indexed category, contravariant on [S], is therefore an
      [indexed_cat (S^opp)], where [S^opp] is UniMath's opposite category (notation from
      [CategoryTheory.OppositeCategory.Core]).  An arrow [x --> y] of [S^opp] is an arrow
      [y --> x] of [S], and gives the book's [f^* : A(x) → A(y)].
    - _Fibres are univalent categories_ ([univalent_category]).  We come back to this in a
      remark below.
    - _Identities and composites are preserved up to a transformation, not on the nose._  The
      third component, the _identitor_, is a natural transformation from the identity functor
      to [F $ identity x] (UniMath's notation [F $ f] is the functor [F₁ x y f]).  The fourth,
      the _compositor_, goes from [F $ f] followed by [F $ g] (written [(F $ f) ∙ (F $ g)],
      diagrammatic composition of functors) to [F $ (f · g)].
    - Equalities between functors never appear.  In UniMath, equality of functors is
      awkward (functors into a category whose objects do not form a set do not in general form
      a set), and it is in any case false in the examples.

    The second layer says that the identitor and the compositor are isomorphisms, pointwise: *)

Lemma indexed_cat_isos_book {C : category} (F : indexed_cat_data C) :
  indexed_cat_isos F
  = ((∏ (x : C) (xx : F x), is_z_isomorphism (indexed_cat_id F x xx))
    × (∏ (x y z : C) (f : x --> y) (g : y --> z) (xx : F x),
       is_z_isomorphism (indexed_cat_comp F f g xx)))%type.
Proof. exact: idpath. Qed.

(** The third layer is the coherence the book leaves out.  Composites of arrows in the base
    can be bracketed and padded with identities in several ways, and each way gives an
    isomorphism built from identitors and compositors.  The laws say that these agree.  There
    are three:
    - [indexed_cat_lunitor]: for [f : x --> y], the isomorphism
      [(F $ f) xx ≅ (F $ f) ((F $ identity x) xx) ≅ (F $ (identity x · f)) xx] (identitor, then
      compositor) agrees with the one obtained from the equation [identity x · f = f];
    - [indexed_cat_runitor]: the same with [f · identity y];
    - [indexed_cat_lassociator]: for [f], [g], [h], the two ways of going from
      [(F $ h) ((F $ g) ((F $ f) ww))] to [(F $ (f · g · h)) ww] using compositors agree, again
      up to the equation [assoc f g h].

    How does an equation [p : f = f'] between arrows of the base give an isomorphism
    [(F $ f) xx ≅ (F $ f') xx]?  Apply [λ g, (F $ g) xx] to [p] ([maponpaths]), which gives an
    equality of objects of [F y], and turn that equality into an isomorphism with [idtoiso]
    (by path induction, [idtoiso] sends [idpath] to the identity).  Here is the left unit
    law as UniMath states it: *)

Lemma indexed_cat_lunitor_book {C : category} (Φ : indexed_cat C) {x y : C}
  (f : x --> y) (xx : Φ x) :
  identity ((Φ $ f) xx)
  = # (Φ $ f) (indexed_cat_id Φ x xx)
    · indexed_cat_comp Φ (identity x) f xx
    · idtoiso (maponpaths (λ g, (Φ $ g) xx) (id_left f)).
Proof. exact: indexed_cat_lunitor. Qed.

(** _Remark (why the laws mention idtoiso)._  On paper one writes [F(id ∘ f) = F(f)] and
    moves on.  In type theory [(Φ $ (identity x · f)) xx] and [(Φ $ f) xx] are different
    terms: they are only _propositionally_ equal, via [id_left f].  An arrow between them must
    be produced from that equality, and [idtoiso] is how one does it.  This is the general
    shape of "transport" in univalent foundations: an equality is used by converting it into
    the structure at hand, here an isomorphism.

    _Remark (why univalent fibres)._  UniMath's header for this file says that an
    [indexed_cat C] "represents a pseudofunctor from [C] to the bicategory of univalent
    categories" ([indexed_cat_to_psfunctor] makes this precise, with target
    [bicat_of_univ_cats]), and the correspondence between indexed categories and cloven
    fibrations ([IndexedCategoryToFibration.v], [FibrationToIndexedCategory.v]) is stated
    for univalent fibres.  In a univalent category isomorphic objects are equal, so "up to
    isomorphism" and "up to equality" mean the same; that is what makes a pseudofunctor the
    right notion. *)

(** Finally, the packaged notion: data, isomorphisms and laws. *)

Lemma indexed_cat_book (C : category) :
  indexed_cat C = (∑ (F : indexed_cat_data C), indexed_cat_isos F × indexed_cat_laws F)%type.
Proof. exact: idpath. Qed.

(** ** A strict example built by hand: the constant indexed category

    When the identitors and compositors are identities, an indexed category is exactly the
    book's notion: a functor into [CAT] in the strict sense.  The simplest instance assigns
    the same univalent category [D] to every object, and the identity functor to every arrow.
    We build it with [make_indexed_cat_data] and [make_indexed_cat]. *)

Section ConstantIndexedCat.
Context (C : category) (D : univalent_category).

(** The identitor and compositor are [nat_trans_id (functor_identity D)].  This
    type-checks at the type of the compositor, which mentions [functor_identity D ∙
    functor_identity D], because the composite of two identity functors computes to the same
    object and arrow functions as the identity functor. *)

Definition constant_indexed_cat_data : indexed_cat_data C :=
  make_indexed_cat_data (λ _, D) (λ _ _ _, functor_identity D)
    (λ _, nat_trans_id (functor_identity D))
    (λ _ _ _ _ _, nat_trans_id (functor_identity D)).

Lemma constant_indexed_cat_isos : indexed_cat_isos constant_indexed_cat_data.
Proof. by split => *; exact: is_z_isomorphism_identity. Qed.

(** In the laws, the [idtoiso] term is [idtoiso (maponpaths (λ g, d) p)]: the function
    [λ g, d] ignores its argument, so the path is [idpath d] by the library lemma
    [maponpaths_for_constant_function], and its [idtoiso] is the identity.  What remains is a
    composite of identities. *)

Lemma constant_indexed_cat_laws : indexed_cat_laws constant_indexed_cat_data.
Proof.
refine (_ ,, _ ,, _) => /=.
- by move=> x y f d; rewrite maponpaths_for_constant_function /= !id_left.
- by move=> x y f d; rewrite maponpaths_for_constant_function /= !id_left.
- by move=> w x y z f g h d; rewrite maponpaths_for_constant_function /= !id_left.
Qed.

Definition constant_indexed_cat : indexed_cat C :=
  make_indexed_cat _ constant_indexed_cat_isos constant_indexed_cat_laws.

Lemma constant_indexed_cat_subst {x y : C} (f : x --> y) :
  constant_indexed_cat $ f = functor_identity D.
Proof. exact: idpath. Qed.

End ConstantIndexedCat.

(** ** The book's example: slices, indexed by the base

    The book's example of §7.1 is the self-indexing [S/] of a category [S] with pullbacks:
    the category over [r] is the slice [S/r], whose objects are arrows [h : s → r], thought of
    as families [{h^-1(i) | i ∈ r}]; and for [f : s → s'] the functor [f^* : S/s' → S/s] pulls
    back along [f].  The book adds: "pullbacks are usually defined only up to isomorphism,
    while we are here implicitly supposing a canonical choice".

    Even with a canonical choice, [f^*] and [g^*] do not compose strictly: [f^* (g^* h)] is a
    pullback of a pullback, while [(g ∘ f)^* h] is a pullback along the composite.  By the
    pasting lemma for pullbacks they are isomorphic, and that isomorphism is the compositor.
    So this example is a genuine pseudofunctor, and the book's strict definition does not
    literally apply to it.

    UniMath obtains it in two steps, both from the library.  [disp_codomain C] is the
    _codomain fibration_, a displayed category whose fibre over [x] is the slice over [x];
    [disp_codomain_cleaving PB] makes it a cloven fibration using the chosen pullbacks
    [PB : Pullbacks C].  Then [cleaving_to_indexed_cat] turns any cloven fibration (with
    univalent fibres) into an indexed category over [C^opp].  The univalence of the fibres
    holds when [C] is univalent ([univalent_disp_codomain]); this is why the construction asks
    for a [univalent_category]. *)

Definition cod_indexed_cat (C : univalent_category) (PB : Pullbacks C) : indexed_cat (C^opp) :=
  cleaving_to_indexed_cat (univalent_disp_codomain C) (disp_codomain_cleaving PB).

(** Two checks that this is the book's example.  The category over [x] has as objects the
    pairs of an object [y] and an arrow [y --> x], as the slice [C / x] does
    ([slice_objects] in [Part1/Categories.v]). *)

Lemma cod_indexed_cat_ob (C : univalent_category) (PB : Pullbacks C) (x : C) :
  ob (cod_indexed_cat C PB x) = ∑ y : C, y --> x.
Proof. exact: idpath. Qed.

(** And substitution along [f : y --> x] (an arrow [x --> y] of [C^opp]) sends [g : a --> x]
    to the second projection of the chosen pullback of [g] and [f]. *)

Lemma cod_indexed_cat_subst (C : univalent_category) (PB : Pullbacks C) {x y : C}
  (f : y --> x) (a : C) (g : a --> x) :
  (cod_indexed_cat C PB $ f) (a ,, g)
  = (PullbackObject (PB _ _ _ g f) ,, PullbackPr2 (PB _ _ _ g f) : ∑ b : C, b --> y).
Proof. exact: idpath. Qed.

(** Both hold by [idpath]: the library's construction computes.  The running concrete model
    is [HSET], which is univalent ([HSET_univalent_category]) and has pullbacks
    ([PullbacksHSET]).  Over a set [X] the objects are the [X]-indexed families of sets, in
    the form of a set [Y] with a map [Y → X]. *)

Definition HSET_cod_indexed_cat : indexed_cat (HSET^opp) :=
  cod_indexed_cat HSET_univalent_category PullbacksHSET.

(** ** Definition 7.1.2: constructions on indexed categories

    The book defines the product [A × B], the dual [A^op] and the "shifted" category [A_r]
    with [A_r(s) = A(r × s)].  UniMath has the dual, [op_indexed_cat], with fibres the
    opposite univalent categories: *)

Lemma op_indexed_cat_ob {C : category} (Φ : indexed_cat C) (x : C) :
  op_indexed_cat Φ x = op_unicat (Φ x).
Proof. exact: idpath. Qed.

(** Its identitor and compositor are not identities even when those of [Φ] are close to
    being so: they are the inverses of those of [Φ], seen in the opposite category, composed
    with the canonical isomorphisms between [functor_opp] of a composite and the composite of
    the [functor_opp]s.  This is the coherence bookkeeping that the book's
    "[A^op(f) = A(f)^op], defined in the obvious way" hides.

    The product and [A_r] are not in UniMath and are not formalized here; they are built in
    the same way, the product from [category_binproduct] fibrewise. *)

(** ** Definition 7.1.3: indexed functors

    The book: an [S]-indexed functor [H : A → B] is a natural transformation between the
    functors [A, B : S^op → CAT], that is, functors [H(s) : A(s) → B(s)] with
    [H(s) ∘ f^* = f^* ∘ H(s')], an equation between functors.

    UniMath replaces the equation by a natural isomorphism ([nat_z_iso]), and adds two
    coherence laws relating it to the identitors and compositors ([indexed_functor_laws]):
    this is a pseudonatural transformation. *)

Lemma indexed_functor_data_book {C : category} (Φ Ψ : indexed_cat C) :
  indexed_functor_data Φ Ψ
  = ∑ (τ₀ : ∏ x : C, Φ x ⟶ Ψ x), ∏ (x y : C) (f : x --> y),
      nat_z_iso (τ₀ x ∙ (Ψ $ f)) ((Φ $ f) ∙ τ₀ y).
Proof. exact: idpath. Qed.

(** For the identity indexed functor the naturality isomorphisms are identities.  The data is
    below; its laws are an exercise. *)

Definition id_indexed_functor_data {C : category} (Φ : indexed_cat C) :
  indexed_functor_data Φ Φ :=
  make_indexed_functor_data (λ x, functor_identity (Φ x)) (λ x y f, nat_z_iso_id (Φ $ f)).

(** Composition of indexed functors is componentwise, as in the book, with the naturality
    isomorphisms pasted together.  UniMath does not package indexed functors into a category:
    they are the 1-cells of a bicategory, and their composition is only associative up to
    isomorphism.  The book's componentwise composition, associative on the nose, is again a
    consequence of its strict simplification. *)

(** ** Definition 7.1.4: indexed natural transformations

    The book: [τ(s) : H(s) ⟹ K(s)] for each [s], with [τ(s)] whiskered by [f^*] equal to
    [f^*] applied to [τ(s')], which the book spells out as
    [τ(s)_{A(f)(a)} = B(f)(τ(s')_a)].  In UniMath the two sides live over different objects,
    [(Ψ $ f) (H x xx)] and [H y ((Φ $ f) xx)], and the naturality isomorphisms of [H] and [K]
    are inserted to compare them: *)

Lemma indexed_nat_trans_law_book {C : category} {Φ Ψ : indexed_cat C}
  {H K : indexed_functor Φ Ψ} (m : indexed_nat_trans_data H K) :
  indexed_nat_trans_law m
  = ∏ (x y : C) (f : x --> y) (xx : Φ x),
      indexed_functor_natural H f xx · m y ((Φ $ f) xx)
      = # (Ψ $ f) (m x xx) · indexed_functor_natural K f xx.
Proof. exact: idpath. Qed.

(** When the naturality isomorphisms are identities, the law becomes the book's equation
    [m y ((Φ $ f) xx) = # (Ψ $ f) (m x xx)].  This is how the book's notion embeds into
    UniMath's: the strict notions are the special case where all the structural isomorphisms
    are identities. *)

(** ** Definitions 7.1.5–7.1.7: indexed adjunctions

    The book defines an indexed adjunction [<H, K, η, ε>] as a pair of indexed functors with
    indexed unit and counit satisfying the triangle laws, equivalently [<H, K, φ>] with a
    family of hom-set bijections [φ(s)] natural in the index [s] (equation ii of 7.1.6), and
    the version with parameters (7.1.7), which is what exponentials need.  The book proves the
    passage from [η, ε] to [φ] by a short computation.

    UniMath's [IndexedCategories] directory has no indexed adjunctions, and they are not
    formalized here.  In the bicategorical setting they are adjunctions in the bicategory of
    indexed categories, which can be obtained from UniMath's general theory of adjunctions in
    bicategories ([Bicategories/Morphisms/Adjunctions.v]) applied to the bicategory of
    pseudofunctors into univalent categories, or fibrewise from UniMath's displayed and
    fibred adjunctions ([DisplayedCats/Adjunctions.v]).  Connecting either to the book's
    formulation would be a project of its own. *)

(** ** Indexed and internal categories

    [Part1/Internal.v] defines internal categories [c] of a category [E] with pullbacks, and
    their _externalization_ (book §7.4): for every object [e] of [E] a category [[e, c]]
    (there [ext_category PB c e]), and for every arrow [s : e' --> e] a reindexing functor
    [[s, c] : [e, c] ⟶ [e', c]] (there [ext_reindex PB c s]).  This is an [E]-indexed
    category in the book's sense: [e ↦ [e, c]] is contravariant, and it is even strict,
    since reindexing is precomposition, and precomposition composes on the nose up to the
    associativity of [E].  It is how internal category theory becomes indexed category
    theory: the book's Proposition 7.4.11 turns an internal adjunction into an indexed one.
    Conversely, §7.5 shows that every indexed category over a small [E] is an internal
    category of the presheaf category on [E].

    In UniMath's terms the externalization is not quite an [indexed_cat (E^opp)]: its fibres
    [[e, c]] are setcategories (their objects, the arrows [e --> int_ob c], form a set), and a
    setcategory is univalent only when isomorphic objects are equal and no object has a
    non-trivial automorphism, as in a partial order; the categories [[e, c]] rarely have
    this property.  To obtain an [indexed_cat] one would
    have to replace each fibre by a univalent category (UniMath has the Rezk completion for
    this) and check that the construction is pseudofunctorial.  We leave the connection at
    this level.  The difference is instructive: internal categories are inherently _strict_
    (their objects form an object [c0] of [E], so equality of objects is an arrow-level
    notion), while UniMath's indexed categories are inherently _univalent_. *)

(** ** Summary

    - [indexed_cat_data_book], [indexed_cat_isos_book], [indexed_cat_lunitor_book],
      [indexed_cat_book]: UniMath's [indexed_cat] read against Definition 7.1.1, with the
      coherence laws the book leaves out.
    - [constant_indexed_cat]: a strict indexed category built by hand.
    - [cod_indexed_cat], [HSET_cod_indexed_cat]: the book's example, slices indexed by the
      base with substitution by pullback, from the library's codomain fibration;
      [cod_indexed_cat_ob], [cod_indexed_cat_subst] check it.
    - [op_indexed_cat_ob]: the dual of Definition 7.1.2.
    - [indexed_functor_data_book], [id_indexed_functor_data]: Definition 7.1.3 as a
      pseudonatural transformation.
    - [indexed_nat_trans_law_book]: Definition 7.1.4.
    - Not formalized: the product and shifted indexed categories of 7.1.2, indexed
      adjunctions (7.1.5–7.1.7).

    ** UniMath pointers

    - [CategoryTheory/IndexedCategories/]: [IndexedCategory.v] (definitions and derived laws
      such as [indexed_cat_lunitor_alt]), [IndexedFunctor.v], [IndexedTransformation.v],
      [OpIndexedCategory.v], [CoreIndexedCategory.v] (the fibrewise core).
    - [IndexedCategoryToFibration.v] and [FibrationToIndexedCategory.v]: the
      correspondence between indexed categories and cloven fibrations, the "fibred" view of
      the same structure.
    - [CategoryTheory/DisplayedCats/Codomain.v]: the codomain fibration and its cleaving.
    - [Bicategories/PseudoFunctors/Examples/PseudoFunctorsIntoCat.v]: indexed categories as
      pseudofunctors into the bicategory of univalent categories ([indexed_cat_to_psfunctor]). *)

(** ** Exercises *)

(** **** Exercise: [constant_indexed_cat_comp] (practice)

    The compositor of the constant indexed category is the identity, by computation. *)

Lemma constant_indexed_cat_comp {C : category} (D : univalent_category) {x y z : C}
  (f : x --> y) (g : y --> z) (d : D) :
  indexed_cat_comp (constant_indexed_cat C D) f g d = identity d.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [op_indexed_cat_subst] (practice)

    On objects, substitution in the dual indexed category is substitution in the original
    one (the functor [functor_opp F] acts on objects as [F]). *)

Lemma op_indexed_cat_subst {C : category} (Φ : indexed_cat C) {x y : C} (f : x --> y)
  (xx : Φ x) : (op_indexed_cat Φ $ f) xx = (Φ $ f) xx.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [id_indexed_functor_laws] (recommended)

    The identity indexed functor satisfies the coherence laws.  Unfold
    [indexed_functor_laws]; you will need [functor_id], [id_left] and [id_right]. *)

Lemma id_indexed_functor_laws {C : category} (Φ : indexed_cat C) :
  indexed_functor_laws (id_indexed_functor_data Φ).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [constant_indexed_functor_laws] (recommended)

    A functor [G : D ⟶ D'] gives an indexed functor between the constant indexed
    categories, with [G] in every fibre and identity naturality isomorphisms.  Prove the
    coherence laws. *)

Definition constant_indexed_functor_data (C : category) {D D' : univalent_category}
  (G : D ⟶ D') :
  indexed_functor_data (constant_indexed_cat C D) (constant_indexed_cat C D') :=
  make_indexed_functor_data (Φ := constant_indexed_cat C D) (Ψ := constant_indexed_cat C D')
    (λ _, G) (λ _ _ _, nat_z_iso_id G).

Lemma constant_indexed_functor_laws (C : category) {D D' : univalent_category}
  (G : D ⟶ D') : indexed_functor_laws (constant_indexed_functor_data C G).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [id_indexed_nat_trans_law] (practice)

    The identity transformations [nat_trans_id (τ x)] on the components of an indexed
    functor [τ] satisfy the law of indexed natural transformations. *)

Lemma id_indexed_nat_trans_law {C : category} {Φ Ψ : indexed_cat C}
  (τ : indexed_functor Φ Ψ) :
  indexed_nat_trans_law (τ := τ) (θ := τ) (λ x, nat_trans_id (τ x)).
Proof.
(* FILL IN HERE *)
Admitted.
