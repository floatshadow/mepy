(** * Functors: structure-preserving maps between categories

    Book §3.1, and the functors of §3.3 (the product functor and the
    diagonal).

    UniMath: [CategoryTheory.Core.Functors], [CategoryTheory.opp_precat],
    [CategoryTheory.covyoneda], [CategoryTheory.yoneda],
    [CategoryTheory.Categories.HSET.Core], [CategoryTheory.PrecategoryBinProduct],
    [CategoryTheory.Limits.BinProducts], [CategoryTheory.Exponentials],
    [CategoryTheory.IdempotentsAndSplitting.Retracts],
    [CategoryTheory.Categories.PreorderCategory.Core],
    [CategoryTheory.Categories.Monoid]. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.opp_precat.
Require Import UniMath.CategoryTheory.PrecategoryBinProduct.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Exponentials.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Limits.
Require Import UniMath.CategoryTheory.Categories.PreorderCategory.Core.
Require Import UniMath.CategoryTheory.Categories.Monoid.
Require Import UniMath.CategoryTheory.Monics.
Require Import UniMath.CategoryTheory.covyoneda.
Require Import UniMath.CategoryTheory.yoneda.
Require Import UniMath.CategoryTheory.IdempotentsAndSplitting.Retracts.
Require Import CTS.Prelude.

Local Open Scope cat.

(** ** Introduction

    A category packages a kind of structure together with the maps that
    preserve it.  Categories are themselves a kind of structure, and a
    _functor_ is a map between categories that preserves theirs: it sends
    objects to objects and arrows to arrows, and it respects sources,
    targets, identities and composition.

    For a programmer, functors are familiar under that very name.  A type
    constructor such as "pairs with a fixed first component" or "lists"
    sends each type [A] to a type [F A], and its [map] operation sends each
    function [f : A -> B] to a function [F A -> F B]; the "functor laws"
    of a functional programming language are the two equations of
    Definition 3.1.1 below.  Over the category of sets [HSET] these
    functors are literally functors, and we build two of them by hand.

    The chapter follows book §3.1 in order: the definition, examples,
    preservation of isomorphisms and retractions, full and faithful
    functors, contravariant functors, and the hom-functors.  It ends with
    the two functors of §3.3, the product functor and the diagonal, which
    the next chapter, [NatTrans.v], uses to restate products as natural
    isomorphisms.

    The univalent foundations used here are introduced in
    [Preliminaries/UnivalentFoundations.v], and the proof language in
    [Preliminaries/Tactics.v]. *)

(** ** Definition 3.1.1: functors

    The book: a functor [F : C -> D] is a pair of operations [F_ob] on
    objects and [F_mor] on morphisms such that, for [f : a -> b] and
    [g : b -> c] in [C],
    - [F_mor(f) : F_ob(a) -> F_ob(b)],
    - [F_mor(g ∘ f) = F_mor(g) ∘ F_mor(f)],
    - [F_mor(id_a) = id_(F_ob(a))].

    UniMath builds a functor in the same layers as a category (data, then
    laws, then the package).  The data is [functor_data C D]: a function on
    objects, and for every pair of objects [a b] a function from [a --> b]
    to [F a --> F b].  The book's first condition, that [F_mor(f)] goes from
    [F_ob(a)] to [F_ob(b)], is not a condition at all here: it is part of
    the type of the second component.  This is the same move that turned
    the book's [dom] and [cod] into indices of the hom-types in chapter 1.

    As in the earlier chapters, a lemma named [X_book] states that
    UniMath's [X] is the book's formulation, and is proved by [idpath]:
    when it type-checks, the two sides are equal by mere computation. *)

Lemma functor_data_book (C D : category) :
  functor_data C D = ∑ F : ob C → ob D, ∏ a b : C, a --> b → F a --> F b.
Proof. exact: idpath. Qed.

(** The laws are [is_functor F], a pair of the identity law [functor_idax]
    and the composition law [functor_compax].  UniMath lists them in the
    opposite order to the book and writes composition diagrammatically;
    with the input notation [g ∘ f] the statement reads exactly as in the
    book.  Two notations are used throughout: the functor [F] applied to
    an object [a] is written [F a] (a coercion turns functors into
    functions on objects), and its action on an arrow [f] is [#F f].  In
    the statement, the annotation [%type] says that [×] is the product of
    two types here; in the category scope it would otherwise be read as
    the product of two categories. *)

Lemma is_functor_book {C D : category} (F : functor_data C D) :
  is_functor F
  = ((∏ a : C, #F (identity a) = identity (F a))
     × (∏ (a b c : C) (f : a --> b) (g : b --> c), #F (g ∘ f) = #F g ∘ #F f))%type.
Proof. exact: idpath. Qed.

(** A functor is the pair of the data and a proof of the laws. *)

Lemma functor_book (C D : category) :
  functor C D = ∑ F : functor_data C D, is_functor F.
Proof. exact: idpath. Qed.

(** The notation [C ⟶ D] (a long arrow) stands for [functor C D].  The
    accessors [functor_id] and [functor_comp] give back the two laws. *)

Section FunctorLaws.
Context {C D : category} (F : C ⟶ D) {a b c : C} (f : a --> b) (g : b --> c).

Lemma book_functor_comp : #F (g ∘ f) = #F g ∘ #F f.
Proof. exact: functor_comp. Qed.

Lemma book_functor_id : #F (identity a) = identity (F a).
Proof. exact: functor_id. Qed.

End FunctorLaws.

(** *** Remark: the laws are a proposition

    [is_functor F] is a proposition ([isaprop_is_functor]) as soon as the
    arrows of [D] form a set, because then each of the two laws is a family
    of equations between elements of a set.  Hence a functor is determined
    by its data: UniMath's [functor_eq] says that two functors [F G : C ⟶ D]
    are equal as soon as [pr1 F = pr1 G].  On paper this is never
    mentioned, because "satisfies the laws" is not thought of as extra
    information.  In type theory the proof of the laws is a component of
    the pair, and it is the set-ness of the hom-types, built into UniMath's
    notion of [category], that makes this component irrelevant. *)

(** ** Building a functor by hand: pairing with a fixed set

    Our first functor goes from [HSET] to [HSET].  Recall from chapter 1
    that the objects of [HSET] are [hSet]s (types together with a proof that
    they are sets) and that an arrow [A --> B] is an ordinary function
    [A → B].  Fix a set [X].  The functor sends a set [A] to the product set
    [X × A] and a function [f] to the function that applies [f] to the
    second component.  In Haskell this is the "writer" functor, with
    [fmap f (x, a) = (x, f a)].

    The product of two [hSet]s is written [(X × A)%set]; its underlying
    type is the product type [X × A], and a proof that it is a set comes
    with it. *)

Section ProductWithASet.
Context (X : hSet).

Definition prod_set_ob (A : hSet) : hSet := (X × A)%set.

Definition prod_set_mor {A B : hSet} (f : A → B) : (X × A)%set → (X × B)%set :=
  λ p, pr1 p ,, f (pr2 p).

(** The data is assembled with [make_functor_data].  The two implicit
    arguments say in which categories we are: without them Rocq could not
    guess that the functions [prod_set_ob] and [prod_set_mor] are meant as
    operations on [HSET]. *)

Definition prod_set_functor_data : functor_data HSET HSET :=
  make_functor_data (C := HSET) (C' := HSET) prod_set_ob (λ A B f, prod_set_mor f).

(** Both laws hold by computation.  Composition in [HSET] is composition of
    functions, so [prod_set_mor (f · g)] and [prod_set_mor f · prod_set_mor g]
    are the same function [λ p, pr1 p ,, g (f (pr2 p))].  The identity law
    needs one more fact: the function [λ p, pr1 p ,, pr2 p] is the identity
    function.  That holds by computation too, because UniMath declares
    Σ-types with primitive projections, which gives them the η-rule
    [p ≡ pr1 p ,, pr2 p].  So [split] produces the two laws and [by]
    closes both with [idpath]. *)

Lemma prod_set_is_functor : is_functor prod_set_functor_data.
Proof. by split. Qed.

Definition prod_set_functor : HSET ⟶ HSET :=
  make_functor prod_set_functor_data prod_set_is_functor.

(** The library has this functor too.  [BinProductsHSET] is the chosen
    binary product structure of [HSET], and [constprod_functor1 P X] is
    the functor [X × _] for any category with products [P] (it is the
    functor whose right adjoint defines exponentials, see the chapter on
    exponentials).  Our data agrees with it on the nose: *)

Lemma prod_set_functor_data_is_constprod :
  prod_set_functor_data = pr1 (constprod_functor1 BinProductsHSET X).
Proof. exact: idpath. Qed.

End ProductWithASet.

(** ** Examples 3.1.2 *)

(** *** 1. Monotone maps are functors between preorders

    A preorder is a category with at most one arrow between two objects.
    UniMath's [po_category R] is the category of a preorder [R : po X] (a
    reflexive and transitive relation on a type [X]): its objects are the
    elements of [X], and an arrow [a --> b] is a proof of [R a b].  Since
    [R a b] is a proposition, any two parallel arrows are equal
    ([po_homsets_isaprop]).

    The book observes that a functor between preorders is just a monotone
    function.  One direction: a monotone [m] has exactly one way to act on
    arrows, namely by monotonicity itself, and the functor laws are
    equations between arrows of a preorder, hence trivial. *)

Section MonotoneMaps.
Context {X Y : UU} (R : po X) (S : po Y).

Definition monotone_functor_data (m : X → Y) (mono : ∏ a b : X, R a b → S (m a) (m b)) :
  functor_data (po_category R) (po_category S) :=
  make_functor_data (C := po_category R) (C' := po_category S) m mono.

(** In the proof, the intro pattern [[a | a b c f g]] names the variables
    of the two goals produced by [split].  Each goal is then an equation
    in a proposition, which [proofirrelevance] proves from the fact that
    the type is a proposition. *)

Lemma monotone_is_functor (m : X → Y) (mono : ∏ a b : X, R a b → S (m a) (m b)) :
  is_functor (monotone_functor_data m mono).
Proof.
by split=> [a | a b c f g]; apply: proofirrelevance; exact: po_homsets_isaprop.
Qed.

Definition monotone_functor (m : X → Y) (mono : ∏ a b : X, R a b → S (m a) (m b)) :
  po_category R ⟶ po_category S :=
  make_functor _ (monotone_is_functor m mono).

(** The other direction: the action of any functor on arrows is a proof of
    monotonicity of its action on objects. *)

Definition functor_monotone (F : po_category R ⟶ po_category S) :
  ∏ a b : X, R a b → S (F a) (F b) :=
  λ a b r, #F r.

End MonotoneMaps.

(** *** 2. Identity and composite functors

    The identity functor [functor_identity C] and the composite
    [functor_composite F G], also written [F ∙ G] (first [F], then [G], in
    UniMath's diagrammatic order), are what one expects, on the nose: *)

Lemma functor_identity_mor {C : category} {a b : C} (f : a --> b) :
  #(functor_identity C) f = f.
Proof. exact: idpath. Qed.

Lemma functor_composite_mor {C D E : category} (F : C ⟶ D) (G : D ⟶ E)
    {a b : C} (f : a --> b) :
  #(F ∙ G) f = #G (#F f).
Proof. exact: idpath. Qed.

(** The book now forms the category [Cat] of small categories and
    functors.  Two remarks on how that looks in UniMath.

    First, the unit and associativity laws for functors,
    [functor_identity_left], [functor_identity_right] and [functor_assoc],
    are equalities between functors, which is a stronger statement than an
    equality between arrows of a category: functors from [C] to [D] form a
    set only when the objects of [D] form a set ([functor_isaset]).  For
    general categories the collection of functors is a groupoid-like type,
    not a set, so [Cat] is not a category in UniMath's sense.  UniMath has
    the category of set-categories [cat_of_setcategory] (in
    [Categories.CategoryOfSetCategories]), which is the book's [Cat] when
    "small" is read as "the objects form a set", and the bicategory of
    univalent categories [bicat_of_univ_cats] (in
    [Bicategories.Core.Examples.BicatOfUnivCats]), which is the natural home
    for categories, functors and natural transformations together.

    Second, the book's size distinctions (small, locally small) have no
    counterpart here: UniMath switches universe checking off, so sizes are
    not tracked (see [docs/design.md], section 2.3). *)

(** *** 3. The product functor

    In a category with a chosen binary product for each pair of objects,
    [binproduct_functor P : C × C ⟶ C] sends a pair of objects to their
    product and a pair of arrows [(f, g)] to [f × g = <f ∘ p1, g ∘ p2>].
    The book notes that a "canonical choice" of products is needed; in
    UniMath that choice is the argument [P : BinProducts C], chosen
    structure rather than a property of [C].  The source category is the
    product category [category_binproduct C C] of Definition 1.3.3, whose
    arrows are pairs [f ,, g].  On arrows the functor is [BinProductOfArrows],
    which unfolds to the book's formula: *)

Lemma binproduct_functor_mor_book {C : category} (P : BinProducts C)
    {a b c d : C} (f : a --> c) (g : b --> d) :
  #(binproduct_functor P) ((f ,, g) : category_binproduct C C ⟦a ,, b, c ,, d⟧)
  = BinProductArrow C (P c d) (f ∘ BinProductPr1 C (P a b)) (g ∘ BinProductPr2 C (P a b)).
Proof. exact: idpath. Qed.

(** The two laws are the book's calculations
    [id_a × id_b = <p1, p2> = id] and [(f ∘ h) × (g ∘ k) = (f × g) ∘ (h × k)];
    in the library they are [BinProduct_endo_is_identity] and
    [BinProductOfArrows_comp], used in the proof of [binproduct_functor]. *)

(** *** 4. The power-set functor

    The covariant power-set functor sends a set [A] to the set of its
    subsets, and a function [f : A → B] to the direct image
    [P(f)(A') = { y ∈ B | ∃ x ∈ A', y = f x }].

    In UniMath a subset of [A] is a predicate [A → hProp], the type
    [hsubtype A]; [isasethsubtype] says that subsets form a set.  The direct
    image is where the truncated existential matters.  The untruncated
    [∑ x : A, S x × (f x = y)] is a type that may have many elements (one
    for each [x] in [S] with [f x = y]), so it is not a proposition and
    does not define a subset.  The truncated [∃ x : A, S x × (f x = y)]
    is a proposition: it says that some such [x] exists, without
    recording which. *)

Definition powerset_ob (A : hSet) : hSet := make_hSet (hsubtype A) (isasethsubtype A).

Definition image_mor {A B : hSet} (f : A → B) (S : hsubtype A) : hsubtype B :=
  λ y, ∃ x : A, S x × (f x = y).

Definition powerset_functor_data : functor_data HSET HSET :=
  make_functor_data (C := HSET) (C' := HSET) powerset_ob (λ A B f, image_mor f).

(** Unlike the writer functor, this one does not satisfy its laws by
    computation.  The identity law asks that the subset
    [λ y, ∃ x, S x × (x = y)] be equal to [S].  Two subsets are equal when
    they are equal as functions into [hProp], which by function
    extensionality ([funextsec]) reduces to equality of the propositions at
    each point, and equality of propositions is logical equivalence by
    univalence for propositions ([hPropUnivalence]).  This is the exercise
    [powerset_is_functor] at the end of the chapter. *)

(** ** Proposition 3.1.3: functors preserve retractions and isomorphisms

    A functor preserves a property of arrows when it sends arrows with the
    property to arrows with the property.  Every functor preserves
    retraction pairs and isomorphisms.  The proof in the book is one line:
    if [f ∘ g = id] then [F(f) ∘ F(g) = F(f ∘ g) = F(id) = id].

    Recall from chapter 1 that [retraction a b] is the book's [a < b]: a
    section [s : a --> b], a retraction [r : b --> a], and a proof of
    [is_retraction s r], which unfolds to [s · r = identity a].  We build
    the image retraction in two steps, as UniMath does for data: the
    equation is a lemma closed with [Qed], and the retraction itself is a
    term.  In the proof, [rewrite /is_retraction] unfolds the definition so
    that the equation becomes visible.  The rest of the rewrite chain is the
    book's calculation: [-functor_comp] folds [#F s · #F r] into
    [#F (s · r)], then the retraction equation and [functor_id] finish. *)

Section PreservesRetractions.
Context {C D : category} (F : C ⟶ D) {a b : C} (r : retraction a b).

Lemma functor_on_is_retraction :
  is_retraction (#F (retraction_section r)) (#F (retraction_retraction r)).
Proof. by rewrite /is_retraction -functor_comp retraction_is_retraction functor_id. Qed.

Definition functor_on_retraction : retraction (F a) (F b) :=
  make_retraction _ _ functor_on_is_retraction.

(** UniMath calls this [functor_preserves_retraction].  The two agree on
    the arrows by computation.  They do not agree on the nose as elements
    of [retraction (F a) (F b)], because the proofs of the equation are two
    different opaque constants; but those proofs live in a proposition, so
    the two retractions are equal (by [subtypePath]). *)

Lemma functor_on_retraction_arrows :
  (retraction_section functor_on_retraction
   = retraction_section (functor_preserves_retraction F r))
  × (retraction_retraction functor_on_retraction
     = retraction_retraction (functor_preserves_retraction F r)).
Proof. by split. Qed.

End PreservesRetractions.

(** For isomorphisms UniMath provides [functor_on_z_iso F f], whose arrow
    and inverse are [#F f] and [#F] of the inverse of [f]: *)

Lemma functor_on_z_iso_arrows {C D : category} (F : C ⟶ D) {a b : C} (f : z_iso a b) :
  (z_iso_mor (functor_on_z_iso F f) = #F f)
  × (inv_from_z_iso (functor_on_z_iso F f) = #F (inv_from_z_iso f)).
Proof. by split. Qed.

(** Rebuilding it by hand is the exercise [functor_preserves_z_iso].

    The book then asks whether every functor preserves monics or epics.
    It does not.  On paper: let [2] be the preorder category [0 ≤ 1], in
    which every arrow is monic because all parallel arrows are equal, and
    let [F : 2 → Set] send [0] to a two-element set, [1] to a one-element
    set, and the arrow to the unique function between them, which is not
    injective.  What is true is that functors preserve split monics (a
    section is sent to a section, by the proposition above), and that a
    faithful functor reflects monics; the latter is the exercise
    [faithful_reflects_isMonic]. *)

(** ** Faithful, full, and forgetful functors

    The book: [F] is _faithful_ if [F(f) = F(g)] implies [f = g] for all
    parallel [f g]; it is _full_ if every [h : F(a) -> F(b)] is [F(g)] for
    some [g : a -> b]; a _full embedding_ is full, faithful, and injective
    on objects. *)

(** *** Faithful

    UniMath's [faithful F] says that each function [#F : a --> b → F a --> F b]
    is an _inclusion_ ([isincl]): each of its fibres is a proposition.  For
    a function between sets this is the same as injectivity, but the two
    are stated differently, so we give adapters in both directions.  The
    constructor uses [isinclbetweensets]: a function between sets that is
    injective is an inclusion. *)

Lemma faithful_from_injective {C D : category} (F : C ⟶ D)
    (inj : ∏ (a b : C) (f g : a --> b), #F f = #F g → f = g) :
  faithful F.
Proof.
move=> a b; apply: isinclbetweensets.
- exact: homset_property.
- exact: homset_property.
- exact: inj.
Qed.

Lemma book_faithful {C D : category} {F : C ⟶ D} (HF : faithful F) {a b : C}
    (f g : a --> b) :
  #F f = #F g → f = g.
Proof. exact: faithful_reflects_morphism_equality. Qed.

(** *** Full

    UniMath's [full F] is the book's definition on the nose, once one
    notices which "there is" the book means.  [issurjective] is stated with
    the truncated existential [∃]: the definition asserts that a preimage
    exists without choosing one.  This is the right reading, because a
    full functor may have many preimages for the same [h], and nothing
    singles one out. *)

Lemma full_book {C D : category} (F : C ⟶ D) :
  full F = ∏ (a b : C) (h : F a --> F b), ∃ g : a --> b, #F g = h.
Proof. exact: idpath. Qed.

(** *** Remark: fully faithful, and full embeddings

    When [F] is both full and faithful, the preimage of [h] is unique, and
    a unique witness can be extracted from a truncation.  UniMath therefore
    works mostly with [fully_faithful F], which says that each [#F] is an
    equivalence of types ([isweq]); its inverse [fully_faithful_inv_hom]
    returns the preimage as data.  The two formulations are equivalent
    ([weq_fully_faithful_full_and_faithful]), and both are propositions.

    "Injective on objects" is a delicate condition in univalent
    foundations, because the objects of a category need not form a set.
    UniMath has no general definition of full embeddings.  It proves instead that, when
    [C] and [D] are univalent, a fully faithful functor is automatically an
    inclusion on objects ([ff_is_inclusion_on_objects]): isomorphic objects
    are equal, and a fully faithful functor reflects isomorphisms.  So for
    univalent categories the book's "full embedding" is just "fully
    faithful".  For categories that are not univalent, the extra condition
    has no canonical formulation, and we do not add one. *)

(** *** Forgetful functors

    "Forgetful" is not a precise notion, as the book says, but the
    examples are.  UniMath's category of monoids has a forgetful functor to
    [HSET], sending a monoid to its carrier and a homomorphism to its
    underlying function, and the library proves that it is faithful: a
    homomorphism is determined by its underlying function. *)

Lemma monoid_forgetful_faithful : faithful monoid_forgetful_functor.
Proof. exact: monoid_forgetful_functor_is_faithful. Qed.

(** ** Definition 3.1.4: contravariant functors

    A contravariant functor reverses arrows: [F_mor(f) : F(b) -> F(a)] for
    [f : a -> b], and [F(g ∘ f) = F(f) ∘ F(g)].  The book also observes
    that this is the same as a functor from the dual category [C^op].
    UniMath takes that as the definition: there is no separate notion, and
    a contravariant functor from [C] to [D] is an element of
    [op_cat C ⟶ D].  Unfolding the data shows the book's typing condition,
    with the arrow reversed: *)

Lemma contravariant_functor_data_book (C D : category) :
  functor_data (op_cat C) D = ∑ F : ob C → ob D, ∏ b a : C, a --> b → F b --> F a.
Proof. exact: idpath. Qed.

(** The composition law, in the book's form.  The arrows [f] and [g] of [C]
    are arrows of [op_cat C] in the opposite direction, and composition in
    [op_cat C] is composition in [C] read backwards; Rocq checks both facts
    by computation, so the law of the functor applies directly. *)

Lemma book_contravariant_comp {C D : category} (F : op_cat C ⟶ D) {a b c : C}
    (f : a --> b) (g : b --> c) :
  #F (g ∘ f) = #F f ∘ #F g.
Proof. exact: functor_comp. Qed.

(** *** Examples

    1. The book's [F^op]: a functor [F : C -> D] induces
    [functor_opp F : C^op ⟶ D^op], equal to [F] on objects and on arrows.

    2. The contravariant power-set functor sends [A] to its subsets and
    [f : A → B] to the inverse image [f⁻¹(B') = { x ∈ A | f x ∈ B' }].
    (The book writes [{ x | ∃ y ∈ B', f x = y }], which is the same subset:
    [y] is forced to be [f x].)  Here no truncation is needed, and both laws
    hold by computation, since the inverse image along a composite is the
    composite of the inverse images, as functions. *)

Definition preimage_functor_data : functor_data (op_cat HSET) HSET :=
  make_functor_data (C := op_cat HSET) (C' := HSET) powerset_ob
    (λ (B A : hSet) (f : A → B) (S : hsubtype B), λ x : A, S (f x)).

Lemma preimage_is_functor : is_functor preimage_functor_data.
Proof. by split. Qed.

Definition preimage_functor : op_cat HSET ⟶ HSET :=
  make_functor preimage_functor_data preimage_is_functor.

(** The chapter [Yoneda.v] shows that this functor is _representable_: it
    is isomorphic to the functor of maps into [hProp].

    3. The pullback functor [f^* : C ↓ b -> C ↓ a] along [f : a -> b] is
    UniMath's [base_change_functor] (in [slicecat]); it needs a choice of
    pullbacks [Pullbacks C], which are the subject of book §2.5.  The
    exponent functor [exp_c] is contravariant in the exponent; it is built
    from the operations of the chapter on exponentials.  Neither is
    formalized in this chapter. *)

(** ** Definitions 3.1.5 to 3.1.7: hom-functors

    For each object [a], the covariant hom-functor [C[a,_] : C -> Set] sends
    [b] to the hom-set [C[a,b]] and [g : b -> b'] to post-composition
    [g ∘ _].  The book requires [C] to be locally small, so that [C[a,b]] is
    a set.  In UniMath, [C⟦a, b⟧] is a set by the definition of [category]
    ([homset_property C a b]), and [C[a,b]] becomes an object of [HSET] by
    pairing the type with that proof.

    We build the covariant hom-functor by hand; the book leaves this as an
    exercise, and the contravariant one is our exercise
    [contra_hom_is_functor].  In the laws, both sides are functions, so we
    need function extensionality [funextfun] to reduce an equation between
    functions to an equation at each argument; after that the identity and
    associativity laws of [C] do the rest. *)

Section CovariantHom.
Context {C : category} (a : C).

Definition cov_hom_ob (b : C) : hSet := make_hSet (a --> b) (homset_property C a b).

Definition cov_hom_functor_data : functor_data C HSET :=
  make_functor_data (C' := HSET) cov_hom_ob (λ b b' (g : b --> b') (f : a --> b), f · g).

Lemma cov_hom_is_functor : is_functor cov_hom_functor_data.
Proof.
split.
- by move=> b; apply: funextfun => f; exact: id_right.
- by move=> b b' b'' g g'; apply: funextfun => f; exact: assoc.
Qed.

Definition cov_hom_functor : C ⟶ HSET := make_functor _ cov_hom_is_functor.

(** UniMath's covariant hom-functor is [covyoneda_objects C a], from the
    file [covyoneda.v], where it is the object part of the covariant Yoneda
    functor.  Our data is the library's, by computation: *)

Lemma cov_hom_functor_data_is_covyoneda :
  cov_hom_functor_data = pr1 (covyoneda_objects C a).
Proof. exact: idpath. Qed.

End CovariantHom.

(** The book writes the action of [C[a,_]] on [g] as [C[a,g]] or [g ∘ _].
    The contravariant hom-functor [C[_,b] : C^op -> Set] acts on
    [h : a' -> a] by pre-composition [_ ∘ h].  In UniMath it is
    [yoneda_objects C b], the object part of the Yoneda functor of
    [yoneda.v]. *)

Lemma covyoneda_objects_mor_book {C : category} {a b b' : C} (g : b --> b') (f : a --> b) :
  #(covyoneda_objects C a) g f = g ∘ f.
Proof. exact: idpath. Qed.

Lemma yoneda_objects_mor_book {C : category} {a a' b : C} (h : a' --> a) (f : a --> b) :
  #(yoneda_objects C b) h f = f ∘ h.
Proof. exact: idpath. Qed.

(** The two-variable hom-functor [C[_,_] : C^op × C -> Set] of Definition
    3.1.7 sends [(h, g)] to [g ∘ _ ∘ h].  UniMath's is [homSet_functor], in
    [Categories.HSET.Core]: *)

Lemma homSet_functor_mor_book {C : category} {a a' b b' : C}
    (h : a' --> a) (g : b --> b') (f : a --> b) :
  #(homSet_functor (C := C))
    ((h ,, g) : category_binproduct (op_cat C) C ⟦a ,, b, a' ,, b'⟧) f
  = g ∘ (f ∘ h).
Proof. exact: idpath. Qed.

(** ** §3.3: the diagonal functor

    Section 3.3 of the book rephrases products through hom-functors.  Two
    functors are involved: the product functor, seen above, and the
    _diagonal_ [Δ : C -> C × C], with [Δ(c) = (c, c)] and [Δ(f) = (f, f)].
    It is UniMath's [bindelta_functor C]: *)

Lemma bindelta_functor_ob {C : category} (c : C) : bindelta_functor C c = (c ,, c).
Proof. exact: idpath. Qed.

Lemma bindelta_functor_mor {C : category} {c d : C} (f : c --> d) :
  #(bindelta_functor C) f = (f ,, f).
Proof. exact: idpath. Qed.

(** The functor [C × C[_,(a,b)] ∘ Δ] of §3.3 is the composite of the dual
    of [Δ] with a contravariant hom-functor of [C × C].  The chapter
    [NatTrans.v] builds it and shows that it is naturally isomorphic to
    [C[_, a × b]]. *)

(** ** Summary

    - A functor is [functor_data] (objects and arrows, with the typing
      condition built in) plus [is_functor] (identity and composition
      laws): [functor_data_book], [is_functor_book].  The laws are a
      proposition, so functors with the same data are equal.
    - Built by hand: the writer functor [prod_set_functor X] on [HSET],
      equal on the nose to the library's [constprod_functor1]; functors
      between preorders from monotone maps; the contravariant power-set
      functor [preimage_functor]; the covariant hom-functor
      [cov_hom_functor a], equal on the nose to [covyoneda_objects].
    - Proposition 3.1.3: [functor_on_retraction], against the library's
      [functor_preserves_retraction] and [functor_on_z_iso].
    - Faithful is "an inclusion on hom-sets"; adapters
      [faithful_from_injective] and [book_faithful].  Full is surjectivity
      with a truncated existential: [full_book].
    - Contravariant functors are functors on [op_cat C]:
      [contravariant_functor_data_book], [book_contravariant_comp].
    - Hom-functors: [covyoneda_objects], [yoneda_objects], [homSet_functor];
      the product functor [binproduct_functor] and the diagonal
      [bindelta_functor].

    ** UniMath pointers

    - [CategoryTheory/Core/Functors.v]: functors, composition, identity,
      full, faithful, fully faithful, essentially surjective.
    - [CategoryTheory/opp_precat.v]: [functor_opp].
    - [CategoryTheory/covyoneda.v] and [CategoryTheory/yoneda.v]: the
      hom-functors, and the Yoneda functors built from them.
    - [CategoryTheory/Categories/CategoryOfSetCategories.v] and
      [Bicategories/Core/Examples/BicatOfUnivCats.v]: two ways of making
      [Cat] precise. *)

(** ** Exercises *)

(** **** Exercise: [contra_hom_is_functor] (recommended)

    Book, exercise after Definition 3.1.7.  Prove that the contravariant
    hom-functor [C[_,b]], which sends [h : a' --> a] to pre-composition
    with [h], satisfies the functor laws.  Follow the proof of
    [cov_hom_is_functor]. *)

Definition contra_hom_functor_data {C : category} (b : C) : functor_data (op_cat C) HSET :=
  make_functor_data (C := op_cat C) (C' := HSET)
    (λ a : C, make_hSet (a --> b) (homset_property C a b))
    (λ (a a' : C) (h : a' --> a) (f : a --> b), h · f).

Lemma contra_hom_is_functor {C : category} (b : C) : is_functor (contra_hom_functor_data b).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [functor_preserves_z_iso] (recommended)

    Proposition 3.1.3 for isomorphisms.  Build the image of an isomorphism
    under a functor, with arrow [#F f] and inverse [#F (inv_from_z_iso f)].
    Use [make_z_iso], and prove the two equations in a separate lemma (it
    is a proposition) in the style of [functor_on_is_retraction].  The
    library's version is [functor_on_z_iso]. *)

Definition functor_preserves_z_iso {C D : category} (F : C ⟶ D) {a b : C} (f : z_iso a b) :
  z_iso (F a) (F b).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [faithful_reflects_isMonic] (practice)

    Book, exercise after Proposition 3.1.3.  Functors need not preserve
    monics, but a faithful functor reflects them: if [#F f] is monic then
    so is [f].  Use [book_faithful] and [functor_comp]. *)

Lemma faithful_reflects_isMonic {C D : category} (F : C ⟶ D) (HF : faithful F)
    {a b : C} (f : a --> b) :
  isMonic (#F f) → isMonic f.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [faithful_composite] (practice)

    The composite of two faithful functors is faithful.  Prove it with
    [faithful_from_injective] and [book_faithful], without unfolding
    [isincl].  The library's version is [comp_faithful_is_faithful]. *)

Lemma faithful_composite {C D E : category} (F : C ⟶ D) (G : D ⟶ E) :
  faithful F → faithful G → faithful (F ∙ G).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [maybe_is_functor] (practice)

    The "maybe" (or "option") functor of functional programming sends a set
    [A] to [A ⨿ 1] (the coproduct set [setcoprod A unitset]) and a function
    [f] to the function that applies [f] to the left summand and leaves the
    extra point alone ([coprodf f (idfun _)]).  Prove the functor laws.
    After [funextfun], a case analysis [case] on the element of the
    coproduct reduces each law to [idpath]. *)

Definition maybe_functor_data : functor_data HSET HSET :=
  make_functor_data (C := HSET) (C' := HSET) (λ A : hSet, setcoprod A unitset)
    (λ (A B : hSet) (f : A → B), coprodf f (idfun unit)).

Lemma maybe_is_functor : is_functor maybe_functor_data.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [powerset_is_functor] (stretch)

    Example 3.1.2(4).  Prove that direct images satisfy the functor laws.
    To prove two subsets equal, use [funextsec] and then [hPropUnivalence],
    which turns an equality of propositions into a pair of implications.
    To use a hypothesis [∃ x, ...] while proving a proposition, open it with
    [squash_to_prop] or with [hinhuniv]; to prove [∃ x, ...], give the
    witness under [hinhpr]. *)

Lemma powerset_is_functor : is_functor powerset_functor_data.
Proof.
(* FILL IN HERE *)
Admitted.
