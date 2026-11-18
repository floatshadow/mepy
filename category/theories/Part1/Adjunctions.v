(** * Universal arrows and adjunctions

    Book §5.1–5.3.

    UniMath: [CategoryTheory.Adjunctions.Reflections],
    [CategoryTheory.Adjunctions.Coreflections], [CategoryTheory.Adjunctions.Core],
    [CategoryTheory.Adjunctions.Examples], [CategoryTheory.Exponentials],
    [CategoryTheory.Categories.Monoid]. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.NaturalTransformations.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Core.Univalence.
Require Import UniMath.CategoryTheory.PrecategoryBinProduct.
Require Import UniMath.CategoryTheory.Categories.StandardCategories.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.Limits.Initial.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Limits.BinCoproducts.
Require Import UniMath.CategoryTheory.Adjunctions.Core.
Require Import UniMath.CategoryTheory.Adjunctions.Reflections.
Require Import UniMath.CategoryTheory.Adjunctions.Coreflections.
Require Import UniMath.CategoryTheory.Adjunctions.Examples.
Require Import UniMath.CategoryTheory.Exponentials.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Limits.
Require Import UniMath.CategoryTheory.Categories.HSET.Structures.
Require Import UniMath.Combinatorics.Lists.
Require Import UniMath.Algebra.Monoids2.
Require Import UniMath.Algebra.IteratedBinaryOperations.
Require Import UniMath.CategoryTheory.Categories.Magma.
Require Import UniMath.CategoryTheory.Categories.Monoid.
Require Import CTS.Prelude.

Local Open Scope cat.

(** ** Introduction

    Almost every construction of chapter 2 had the same shape: "for all ...
    there exists a unique ... such that ...".  The terminal object, the
    product, the exponent: each is an object together with an arrow through
    which every other arrow of a certain kind factors uniquely.  The book
    calls such an arrow _universal_, and this chapter studies the notion in
    general.

    The payoff is the notion of _adjunction_.  When a functor [G] has a
    universal arrow at every object, the choices assemble into a functor [F]
    going the other way, and the two are related by a bijection of hom-sets
    [C[F d, c] ≅ D[d, G c]], natural in both arguments.  For the exponent this
    bijection is currying: arrows [a × c → b] correspond to arrows
    [c → b^a].  This is exactly the λ-abstraction of the typed λ-calculus,
    and it is why UniMath defines exponentials as an adjunction from the
    start, as the chapter on exponentials announced.  Here we finally explain
    that definition.

    The chapter follows the book's order.

    - Section 5.1: universal arrows, which UniMath calls _reflections_ and
      _coreflections_; the product and the terminal object as examples;
      uniqueness (5.1.5); an equational characterization (5.1.6).
    - Section 5.2: a universal arrow at every object yields an adjoint
      functor (5.2.1, 5.2.2).
    - Section 5.3: adjunctions as natural bijections of hom-sets (5.3.1),
      UniMath's definition by unit, counit and triangle identities, and the
      equivalence between the two (5.3.2, 5.3.5, 5.3.6).
    - Worked adjunctions: the diagonal and the product, [a × _] and the
      exponential, and the free monoid on a set.

    The monad of an adjunction (section 5.4) is the subject of the next
    chapter, [Part1/Resolutions.v].

    Foundational notions are used as in [Preliminaries/UnivalentFoundations.v]:
    [∑]-types with [pr1], [pr2] and [,,]; paths [=], with [!] for inverses and
    [@] for composition; [∃!] as contractibility of a [∑]-type; and
    equivalences [≃].  The proof style is the one of
    [Preliminaries/Tactics.v]. *)

(** ** A note on directions

    The book and UniMath name the two categories of an adjunction
    differently, and the book itself changes convention between sections.

    In sections 5.1 and 5.2 we keep the book's letters: the functor that has
    universal arrows goes [C → D] and is called [F] or [G] as in the book,
    and the adjoint built from them goes back [D → C].  From section 5.3 on
    we keep UniMath's names:

    - [F : C ⟶ D] is the left adjoint and [G : D ⟶ C] the right adjoint;
    - the bijection goes [D⟦F a, b⟧ ≃ C⟦a, G b⟧], for [a : C] and [b : D].

    In Definition 5.3.1 the book writes [F : D → C] and [G : C → D], so its
    [D] is our [C] and its [C] is our [D]; in Theorem 5.3.5 it switches to our
    convention.  Composition in UniMath is diagrammatic, [f · g] is "[f], then
    [g]"; the book's [g ∘ f] is accepted as input and printed as [f · g].  In
    statements that quote the book we write [∘]. *)

(** * 5.1 Universal arrows *)

(** ** Definition 5.1.1: universal arrow from [d] to [F]

    Let [F : C → D] and [d] an object of [D].  The book says that [⟨u, c⟩] is
    universal from [d] to [F] when [u : d → F c] and

    for every [c'] and every [f : d → F c'] there is a unique [f' : c → c']
    with [f = F(f') ∘ u].

    UniMath calls such a pair a _reflection_ of [d] along [F].  It splits the
    definition into data and property, as it does for every structure.  The
    data is a [∑]-type: an object [c] and an arrow [d --> F c]. *)

Lemma reflection_data_book {C D : category} (d : D) (F : C ⟶ D) :
  reflection_data d F = ∑ c : C, d --> F c.
Proof. exact: idpath. Qed.

(** The accessors are [reflection_data_object] for [c] and
    [reflection_data_arrow] for [u]; the latter is a coercion, so a
    [reflection_data] can be used wherever an arrow is expected.

    The property quantifies over all pairs [(c', f)] at once, as a single
    element [f'] of [reflection_data d F], rather than over [c'] and then [f].
    The factorization is written [u · #F g], which is the book's
    [F(g) ∘ u]. *)

Lemma is_reflection_book {C D : category} {d : D} {F : C ⟶ D}
    (u : reflection_data d F) :
  is_reflection u
  = ∏ f' : (∑ c' : C, d --> F c'),
      ∃! g : reflection_data_object u --> pr1 f', pr2 f' = #F g ∘ u.
Proof. exact: idpath. Qed.

(** The book's own formulation quantifies over [c'] and [f] separately.  The
    two types are not equal by computation (a function out of a [∑]-type is
    not literally a function of two arguments), but they are equivalent.  We
    give the book's form a name and prove the equivalence. *)

Definition is_universal_arrow {C D : category} {d : D} {F : C ⟶ D}
    (u : reflection_data d F) : UU :=
  ∏ (c' : C) (f : d --> F c'), ∃! g : reflection_data_object u --> c', f = #F g ∘ u.

Lemma isaprop_is_universal_arrow {C D : category} {d : D} {F : C ⟶ D}
    (u : reflection_data d F) : isaprop (is_universal_arrow u).
Proof. by apply: impred => c'; apply: impred => f; exact: isapropiscontr. Qed.

(** Both predicates are propositions, so an equivalence between them is just
    a pair of implications.  [weqimplimpl] packages exactly that: two maps
    and two proofs of [isaprop].  The two maps are currying and uncurrying;
    the intro pattern [[c' f]] takes a pair apart. *)

Definition is_reflection_weq_universal_arrow {C D : category} {d : D} {F : C ⟶ D}
    (u : reflection_data d F) : is_reflection u ≃ is_universal_arrow u.
Proof.
apply: weqimplimpl.
- move=> H c' f; exact: (H (c' ,, f)).
- move=> H [c' f]; exact: (H c' f).
- exact: isaprop_is_reflection.
- exact: isaprop_is_universal_arrow.
Defined.

(** *** Remark: what [∃!] buys

    "There exists a unique [g]" is [∃! g, P g], which unfolds to
    [iscontr (∑ g, P g)]: the type of pairs [(g, proof of P g)] has a centre,
    and every other pair equals it.  The centre is data, so a universal
    arrow comes with its factorizations, not merely with the knowledge that
    they exist.  UniMath's accessors read them off:

    - [reflection_arrow u f'] is the unique [g];
    - [reflection_arrow_commutes u f'] says [f' = u · #F g];
    - [reflection_arrow_unique u f' g' e] says that any [g'] with
      [f' = u · #F g'] is equal to it;
    - [reflection_arrow_eq u f' g g'] says that [u · #F g = u · #F g'] implies
      [g = g'].

    Being universal is a property: [isaprop_is_reflection] says it is a
    proposition, because a contractible type has only one proof of its
    contractibility.  A universal arrow, [reflection d F], is a [∑]-type of the
    data and the property, and is _structure_.  Whether that structure is
    unique is the subject of Proposition 5.1.5 below. *)

(** ** Definition 5.1.2: couniversal arrow from [F] to [d]

    Dually, [⟨u, c⟩] is couniversal from [F] to [d] when [u : F c → d] and
    every [f : F c' → d] factors uniquely as [f = u ∘ F(f')].  This is the
    shape of the examples of chapter 2.  UniMath calls it a _coreflection_. *)

Lemma is_coreflection_book {C D : category} {d : D} {F : C ⟶ D}
    (u : coreflection_data d F) :
  is_coreflection u
  = ∏ f' : (∑ c' : C, F c' --> d),
      ∃! g : pr1 f' --> coreflection_data_object u, pr2 f' = u ∘ #F g.
Proof. exact: idpath. Qed.

(** The accessors are named as before: [coreflection_arrow],
    [coreflection_arrow_commutes], [coreflection_arrow_unique],
    [coreflection_arrow_eq]. *)

(** ** Theorem 5.1.6: universal arrows by equations

    We take this theorem before the book's examples, because it is the
    easiest way to build them.  Theorem 5.1.6 replaces unique existence by an
    operation and two equations.  [⟨u, c_d⟩] is universal from [d] to [G] iff there are
    functions [τ_c : D[d, G c] → C[c_d, c]] such that

    - (1) [G(τ_c(f)) ∘ u = f], and
    - (2) [τ_c(G(h) ∘ u) = h].

    We prove the direction that builds a universal arrow; it is a constructor
    of the kind [make_X_from_...].  The proof uses UniMath's
    [make_reflection_arrow], which asks for the witness, the proof that it
    factors, and the proof that every other factorization equals it.
    UniMath's tactic [use] applies it and leaves one goal for each of the
    three. *)

Section EquationalReflection.
Context {C D : category} {G : C ⟶ D} {d : D} (cd : C) (u : d --> G cd).
Context (τ : ∏ c : C, d --> G c → cd --> c).
Context (τ_beta : ∏ (c : C) (f : d --> G c), #G (τ c f) ∘ u = f).
Context (τ_eta : ∏ (c : C) (h : cd --> c), τ c (#G h ∘ u) = h).

(** Uniqueness is where (2) is used: if [f = u · #G g] then
    [g = τ (u · #G g) = τ f].  [maponpaths (τ c)] applies [τ c] to both sides
    of an equation.

    Being universal is a proposition, but its proof contains the
    factorizations [τ c f], and we want [reflection_arrow] to compute to them.
    So the proof ends with [Defined] and uses no [rewrite]: it is a term in
    disguise. *)

Definition make_is_reflection_from_equations : is_reflection (make_reflection_data cd u).
Proof.
move=> [c f].
use make_reflection_arrow.
- exact: (τ c f).
- exact: (! τ_beta c f).
- move=> g Hg; exact: (! τ_eta c g @ maponpaths (τ c) (! Hg)).
Defined.

Lemma make_is_reflection_from_equations_arrow (c : C) (f : d --> G c) :
  reflection_arrow (make_reflection _ make_is_reflection_from_equations)
    (make_reflection_data c f)
  = τ c f.
Proof. exact: idpath. Qed.

End EquationalReflection.

(** Conversely, a universal arrow satisfies (1) and (2) with [τ] its
    [reflection_arrow]: (1) is [reflection_arrow_commutes] and (2) is
    uniqueness applied to [h] itself.

    Theorem 5.1.7, the third characterization, says that [⟨u, c_d⟩] is
    universal iff [h ↦ G(h) ∘ u] is a natural bijection
    [C[c_d, _] ≅ D[d, G _]].  Its two directions are the exercises
    [is_reflection_isweq] and [isweq_is_reflection].  Corollary 5.1.8, the
    reformulation through representable functors, is not formalized here;
    UniMath's representable functors are in
    [CategoryTheory.RepresentableFunctors]. *)

Section ReflectionEquations.
Context {C D : category} {G : C ⟶ D} {d : D} (u : reflection d G).

Lemma book_reflection_beta {c : C} (f : d --> G c) :
  #G (reflection_arrow u (make_reflection_data c f)) ∘ u = f.
Proof. exact: (! reflection_arrow_commutes _ _). Qed.

Lemma book_reflection_eta {c : C} (h : reflection_data_object u --> c) :
  reflection_arrow u (make_reflection_data c (#G h ∘ u)) = h.
Proof.
exact: (! reflection_arrow_unique u (make_reflection_data c (#G h ∘ u)) h (idpath _)).
Qed.

End ReflectionEquations.

(** The dual constructor, for couniversal arrows, is the same proof with the
    composites reversed.  Here [τ_c] goes from [D[F c, d]] to [C[c, c_d]]. *)

Section EquationalCoreflection.
Context {C D : category} {F : C ⟶ D} {d : D} (cd : C) (u : F cd --> d).
Context (τ : ∏ c : C, F c --> d → c --> cd).
Context (τ_beta : ∏ (c : C) (f : F c --> d), u ∘ #F (τ c f) = f).
Context (τ_eta : ∏ (c : C) (h : c --> cd), τ c (u ∘ #F h) = h).

Definition make_is_coreflection_from_equations :
  is_coreflection (make_coreflection_data cd u).
Proof.
move=> [c f].
use make_coreflection_arrow.
- exact: (τ c f).
- exact: (! τ_beta c f).
- move=> g Hg; exact: (! τ_eta c g @ maponpaths (τ c) (! Hg)).
Defined.

End EquationalCoreflection.

(** ** Example (chapter introduction): the product is couniversal for the diagonal

    The diagonal functor [Δ : C → C × C] sends [c] to [(c, c)] and [f] to
    [(f, f)].  UniMath calls it [bindelta_functor]; the product category is
    [category_binproduct], written [C × C] in the category scope, its objects
    are pairs [make_catbinprod a b] and its arrows are pairs
    [catbinprodmor f g].

    A product [a × b] with its projections is a couniversal arrow from [Δ] to
    [(a, b)]: an arrow [Δ c → (a, b)] is a pair [(f, g)], and its unique
    factorization through [(p1, p2)] is [⟨f, g⟩]. *)

Section ProductAsCoreflection.
Context {C : category} {a b : C} (P : BinProduct C a b).

Let prs : bindelta_functor C P --> make_catbinprod a b :=
  catbinprodmor (BinProductPr1 C P) (BinProductPr2 C P).

(** Arrows of [C × C] compose componentwise, by computation, and two pairs
    are equal when their components are: [pathsdirprod]. *)

Lemma BinProduct_coreflection_beta (c : C) (fg : bindelta_functor C c --> make_catbinprod a b) :
  #(bindelta_functor C) (BinProductArrow C P (pr1 fg) (pr2 fg)) · prs = fg.
Proof.
apply: pathsdirprod.
- exact: BinProductPr1Commutes.
- exact: BinProductPr2Commutes.
Qed.

Lemma BinProduct_coreflection_eta (c : C) (h : c --> P) :
  BinProductArrow C P (h · BinProductPr1 C P) (h · BinProductPr2 C P) = h.
Proof. exact: (! BinProductArrowEta _ _ _ _ _ h). Qed.

Definition BinProduct_coreflection :
  coreflection (make_catbinprod a b) (bindelta_functor C) :=
  make_coreflection' (BinProductObject C P) prs
    (make_is_coreflection_from_equations _ prs
       (λ c fg, BinProductArrow C P (pr1 fg) (pr2 fg))
       BinProduct_coreflection_beta
       BinProduct_coreflection_eta).

End ProductAsCoreflection.

(** ** Example 5.1.3: the terminal object

    Let [!C : C → 1] be the unique functor into the category with one object.
    An object [t] is terminal iff [id : !C(t) → *] is couniversal from [!C]
    to the object [*] of [1].

    UniMath's one-object category is [unit_category], and [!C] is
    [functor_to_unit C].  The category [unit_category] is the _path groupoid_
    of the type [unit]: its objects are the elements of [unit] and its arrows
    [x --> y] are the paths [x = y].  This is a typical univalent
    construction; since [unit] is a proposition there is exactly one arrow
    between any two objects. *)

Lemma unit_category_arrow_eq {x y : unit_category} (f g : x --> y) : f = g.
Proof. exact: proofirrelevancecontr (isapropunit x y) f g. Qed.

Section TerminalAsCoreflection.
Context {C : category} (T : Terminal C).

(** We state the coreflection at an arbitrary object [x] of [unit_category].
    Each [x : unit] is equal to [tt], but not by computation, because [unit]
    is an inductive type; quantifying over [x] avoids having to transport.
    The arrow [!C(t) --> x] is a path [tt = x]: [isapropunit] says that the
    paths between two elements of [unit] form a contractible type, and
    [iscontrpr1] takes its centre. *)

Definition Terminal_coreflection_arrow (x : unit_category) :
  functor_to_unit C T --> x :=
  iscontrpr1 (isapropunit _ x).

Definition Terminal_coreflection (x : unit_category) :
  coreflection x (functor_to_unit C) :=
  make_coreflection' T (Terminal_coreflection_arrow x)
    (make_is_coreflection_from_equations _ _
       (λ c _, TerminalArrow T c)
       (λ c f, unit_category_arrow_eq _ _)
       (λ c h, ! TerminalArrowUnique T c h)).

End TerminalAsCoreflection.

(** The dual statement, the initial object as a universal arrow from [*] to
    [!C], is the book's exercise after Example 5.1.4, and is
    [Initial_reflection] in the exercises.  Example 5.1.4, the lifting of a
    category of partial morphisms, needs section 2.6, which is not
    formalized. *)

(** ** Proposition 5.1.5: universal arrows are unique up to isomorphism

    (1) If [⟨u, c⟩] and [⟨u', c'⟩] are both universal from [d] to [F], then
    [c ≅ c'].  The book's proof: the factorizations [h : c → c'] of [u']
    through [u] and [h' : c' → c] of [u] through [u'] compose to a
    factorization of [u] through itself, and so does the identity; by
    uniqueness [h' ∘ h = id].

    In UniMath, "by uniqueness" is [reflection_arrow_eq]: to show two arrows
    out of [c] equal, it suffices that they give the same composite with
    [u]. *)

Lemma book_reflection_arrow_inverse {C D : category} {F : C ⟶ D} {d : D}
    (u u' : reflection d F) :
  reflection_arrow u u' · reflection_arrow u' u = identity _.
Proof.
apply: (reflection_arrow_eq u u).
rewrite functor_comp functor_id id_right assoc.
by rewrite -!reflection_arrow_commutes.
Qed.

(** After expanding [#F] on a composite, the two [rewrite -reflection_arrow_commutes]
    steps fold [u · #F h] back to [u'] and then [u' · #F h'] back to [u].
    The isomorphism is data, given by a term; only its two equations were
    proved by tactics. *)

Definition book_reflection_z_iso {C D : category} {F : C ⟶ D} {d : D}
    (u u' : reflection d F) :
  z_iso (reflection_data_object u) (reflection_data_object u') :=
  make_z_iso (reflection_arrow u u') (reflection_arrow u' u)
    (make_is_inverse_in_precat (book_reflection_arrow_inverse u u')
       (book_reflection_arrow_inverse u' u)).

(** UniMath's version is [reflection_uniqueness_iso], with the same proof,
    and [coreflection_uniqueness_iso] for the dual.  Part (2) of the
    proposition, transporting a universal arrow along an isomorphism, is the
    exercise [book_reflection_along_iso]; the library has it as
    [is_reflection_along_iso].

    *** Remark: unique up to isomorphism, or simply unique

    The book observes that the isomorphism is itself unique.  Univalent
    foundations turn this into a stronger statement.  A category [C] is
    _univalent_ ([is_univalent C]) when equality of objects is equivalent to
    isomorphism.  In a univalent category, the isomorphism of Proposition
    5.1.5 becomes an equality of objects, and one can show that the whole
    universal arrows are equal:

    [isaprop_reflection : is_univalent C → isaprop (reflection d F)].

    So in a univalent category "a universal arrow from [d] to [F]" is a
    proposition: there is at most one, and choosing one is no choice at all.
    In a category that is not univalent it is genuine structure, and
    different choices are merely isomorphic.  This is the precise sense in
    which the book's "the" product, "the" exponent, are justified. *)

(** * 5.2 From universal arrows toward adjunctions *)

(** ** Theorem 5.2.1

    Let [G : C → D] have a universal arrow [⟨u_d, c_d⟩] from every [d].  Then
    [d ↦ c_d] extends to a functor [F : D → C], and [C[F d, c] ≅ D[d, G c]]
    naturally.

    UniMath's [reflections_to_functor] is that functor.  On objects it picks
    [c_d]; on an arrow [f : d → d'] it picks the unique arrow [F f] with
    [G(F f) ∘ u_d = u_d' ∘ f], the factorization of [u_d' ∘ f] through
    [u_d]. *)

Section ReflectionsToAdjunction.
Context {C D : category} {G : C ⟶ D} (u : ∏ d : D, reflection d G).

Lemma reflections_to_functor_on_objects (d : D) :
  reflections_to_functor u d = reflection_data_object (u d).
Proof. exact: idpath. Qed.

Lemma book_reflections_to_functor_square {d d' : D} (f : d --> d') :
  #G (#(reflections_to_functor u) f) ∘ u d = u d' ∘ f.
Proof. exact: (! reflection_arrow_commutes (u d) (reflection_data_precompose f (u d'))). Qed.

(** The book proves the functor laws "by the uniqueness property"; UniMath's
    [reflections_to_is_functor] does the same with [reflection_arrow_unique].
    The adjunction is [reflections_to_is_right_adjoint u : is_right_adjoint G],
    whose left adjoint is the functor above, and the bijection
    [D[d, G c] → C[F d, c]] is factorization through [u_d]
    ([reflections_to_are_adjoints_φ_adj_inv]). *)

Lemma reflections_to_left_adjoint :
  left_adjoint (reflections_to_is_right_adjoint u) = reflections_to_functor u.
Proof. exact: idpath. Qed.

End ReflectionsToAdjunction.

(** The book adds that [F] is unique up to isomorphism.  UniMath proves
    something sharper: the construction is one half of an equivalence of
    types

    [left_adjoint_weq_reflections G : is_right_adjoint G ≃ ∏ d, reflection d G].

    Having a left adjoint _is_ the same as having a universal arrow at every
    object; nothing is lost in either direction.

    *** Remark: when is having an adjoint a property?

    Combine this equivalence with the remark after Proposition 5.1.5.  If [C]
    is univalent, each [reflection d G] is a proposition, a product of
    propositions is a proposition ([impred]), and a type equivalent to a
    proposition is one ([isofhlevelweqb]).  Hence: *)

Lemma isaprop_is_right_adjoint_of_univalent {C D : category} (HC : is_univalent C)
    (G : C ⟶ D) :
  isaprop (is_right_adjoint G).
Proof.
apply: (isofhlevelweqb 1 (left_adjoint_weq_reflections G)).
by apply: impred => d; exact: isaprop_reflection.
Qed.

(** When the domain [C] of [G] is univalent, "[G] has a left adjoint" is a
    property of [G], as it is on paper.  Note which category matters: the
    left adjoint takes values in [C], and it is objects of [C] that the
    reflections choose.  The library proves the same for functors between
    univalent categories by a bicategorical argument ([isaprop_is_left_adjoint]
    in [Bicategories.Core.Examples.BicatOfUnivCats]); the argument above needs
    univalence of [C] only. *)

(** ** Theorem 5.2.2: the dual

    If [F : C → D] has a couniversal arrow [⟨u_d, c_d⟩] from [F] to every [d],
    then [d ↦ c_d] extends to a right adjoint [G].  UniMath:
    [coreflections_to_functor], [coreflections_to_is_left_adjoint] and the
    equivalence [right_adjoint_weq_coreflections].

    The book's second proof observes that the action of [G] on arrows "was
    forced": [G(k) = τ⁻¹(k ∘ u_c)], the factorization of [k ∘ u_c] through
    [u_c'].  This is UniMath's definition, literally. *)

Lemma book_coreflections_to_functor_on_arrows {C D : category} {F : C ⟶ D}
    (v : ∏ d : D, coreflection d F) {d d' : D} (k : d --> d') :
  #(coreflections_to_functor v) k
  = coreflection_arrow (v d')
      (make_coreflection_data (coreflection_data_object (v d)) (k ∘ v d)).
Proof. exact: idpath. Qed.

(** ** Example 5.2.3: the product functor and the terminal object

    If [C] has binary products, every [(a, b)] has a couniversal arrow from
    [Δ], so [Δ] has a right adjoint by Theorem 5.2.2.  That right adjoint is
    the product functor [C × C → C]. *)

Section ProductAdjunction.
Context {C : category} (P : BinProducts C).

Definition bindelta_is_left_adjoint : is_left_adjoint (bindelta_functor C) :=
  coreflections_to_is_left_adjoint
    (λ ab : category_binproduct C C, BinProduct_coreflection (P (pr1 ab) (pr2 ab))).

Lemma bindelta_right_adjoint_on_objects (a b : C) :
  right_adjoint bindelta_is_left_adjoint (make_catbinprod a b) = BinProductObject C (P a b).
Proof. exact: idpath. Qed.

(** On arrows the book computes [f × g = ⟨f ∘ p1, g ∘ p2⟩].  This is
    UniMath's [BinProductOfArrows], and it is what Theorem 5.2.2 produces, on
    the nose. *)

Lemma bindelta_right_adjoint_on_arrows {a b a' b' : C} (f : a --> a') (g : b --> b') :
  #(right_adjoint bindelta_is_left_adjoint) (catbinprodmor f g : category_binproduct C C ⟦_, _⟧)
  = BinProductOfArrows C (P a' b') (P a b) f g.
Proof. exact: idpath. Qed.

End ProductAdjunction.

(** The library proves the same adjunction directly, by giving unit and
    counit: [is_left_adjoint_bindelta_functor] in
    [CategoryTheory.Adjunctions.Examples], with right adjoint
    [binproduct_functor].

    For the terminal object the book notes that the existence of [t] is
    expressed by the natural isomorphism [1[!C(c), *] ≅ C[c, t]]: the functor
    [!C] has a right adjoint, the functor [1 → C] that picks [t]. *)

Definition functor_to_unit_is_left_adjoint {C : category} (T : Terminal C) :
  is_left_adjoint (functor_to_unit C) :=
  coreflections_to_is_left_adjoint (Terminal_coreflection T).

Lemma functor_to_unit_right_adjoint_on_objects {C : category} (T : Terminal C)
    (x : unit_category) :
  right_adjoint (functor_to_unit_is_left_adjoint T) x = TerminalObject T.
Proof. exact: idpath. Qed.

(** The exponent, the third part of Example 5.2.3, gets its own section
    below, after adjunctions have been defined. *)

(** * 5.3 Adjunctions *)

(** ** Definition 5.3.1: adjunction as a natural bijection of hom-sets

    An adjunction is a triple [⟨F, G, ϕ⟩] with [ϕ : C[F_, _] ≅ D[_, G_]] a
    natural isomorphism.  In our names (see "A note on directions"):
    [F : C ⟶ D], [G : D ⟶ C], and for [a : C], [b : D] a bijection

    [ϕ_{a,b} : D⟦F a, b⟧ ≃ C⟦a, G b⟧],

    natural in [a] and [b].  Spelled out, the book's naturality conditions
    are, for [f : F a → b], [h : a' → a] and [k : b → b']:

    - (1) [ϕ(k ∘ f) = G(k) ∘ ϕ(f)];
    - (2) [ϕ(f ∘ F(h)) = ϕ(f) ∘ h].

    UniMath's [natural_hom_weq F G] is this definition: a family of
    equivalences ([≃], a function with contractible fibres, so a bijection
    of sets) and the two naturality laws. *)

Lemma natural_hom_weq_book {C D : category} (F : C ⟶ D) (G : D ⟶ C) :
  natural_hom_weq F G
  = ∑ ϕ : ∏ (a : C) (b : D), F a --> b ≃ a --> G b,
      (∏ (a : C) (b : D) (f : F a --> b) (a' : C) (h : a' --> a),
         ϕ a' b (f ∘ #F h) = ϕ a b f ∘ h)
      × (∏ (a : C) (b : D) (f : F a --> b) (b' : D) (k : b --> b'),
           ϕ a b' (k ∘ f) = #G k ∘ ϕ a b f).
Proof. exact: idpath. Qed.

(** The accessors are [hom_weq], [hom_natural_precomp] (law 2) and
    [hom_natural_postcomp] (law 1).  The book notes that [ϕ⁻¹] is then
    natural too, laws (3) and (4); in UniMath these are [inv_natural_precomp]
    and [inv_natural_postcomp]. *)

(** ** Adjunction by unit, counit and triangle identities

    UniMath's main definition is the other one the book mentions after
    Proposition 5.3.6: natural transformations

    - [η : Id_C ⟹ G F], the unit,
    - [ε : F G ⟹ Id_D], the counit,

    satisfying the triangle identities [(εF) ∘ (Fη) = id_F] and
    [(Gε) ∘ (ηG) = id_G].  [are_adjoints F G] is the [∑]-type of the pair
    [(η, ε)] and the two identities, stated pointwise. *)

Lemma are_adjoints_book {C D : category} (F : C ⟶ D) (G : D ⟶ C) :
  are_adjoints F G
  = ∑ ηε : (functor_identity C ⟹ F ∙ G) × (G ∙ F ⟹ functor_identity D),
      (∏ a : C, pr2 ηε (F a) ∘ #F (pr1 ηε a) = identity (F a))
      × (∏ b : D, #G (pr2 ηε b) ∘ pr1 ηε (G b) = identity (G b)).
Proof. exact: idpath. Qed.

(** The accessors are [unit_from_are_adjoints], [counit_from_are_adjoints],
    [triangle_id_left_ad] and [triangle_id_right_ad].  [is_left_adjoint F] is
    [∑ G, are_adjoints F G] and [is_right_adjoint G] is [∑ F, are_adjoints F G];
    [right_adjoint] and [left_adjoint] project the other functor out.

    Why does UniMath prefer this definition?  It is purely equational: no
    equivalence of types needs to be carried around, and the unit and counit
    are the components one actually computes with (the exponential's [eval]
    is a counit).  The next subsection shows that nothing is lost. *)

(** ** From unit and counit to the bijection

    Given an adjunction [H], UniMath defines

    - [φ_adj H f := η a · #G f] for [f : F a --> b], and
    - [φ_adj_inv H g := #F g · ε b] for [g : a --> G b].

    In the book's notation, [ϕ(f) = G(f) ∘ η_a] and
    [ϕ⁻¹(g) = ε_b ∘ F(g)]. *)

Section HomBijection.
Context {C D : category} {F : C ⟶ D} {G : D ⟶ C} (H : are_adjoints F G).

Let η := unit_from_are_adjoints H.
Let ε := counit_from_are_adjoints H.

Lemma φ_adj_book {a : C} {b : D} (f : F a --> b) : φ_adj H f = #G f ∘ η a.
Proof. exact: idpath. Qed.

Lemma φ_adj_inv_book {a : C} {b : D} (g : a --> G b) : φ_adj_inv H g = ε b ∘ #F g.
Proof. exact: idpath. Qed.

(** That [φ_adj] and [φ_adj_inv] are inverse uses naturality of the unit and
    one triangle identity.  We reprove one direction; the library's proof is
    [φ_adj_after_φ_adj_inv], and the other direction is the exercise
    [book_φ_adj_inv_after_φ_adj].

    The naturality square of [η] at [g] reads
    [g · η (G b) = η a · #G (#F g)]; we use it right to left.  It cannot be
    used by [rewrite] directly, because its right-hand side mentions the
    composite functor [F ∙ G], which only computes to [#G (#F g)].  The idiom
    for "replace this subterm by something convertible to an instance of a
    lemma" is [etrans] followed by [apply: maponpaths_2], which strips the
    common right factor, and [exact:], which checks up to computation. *)

Lemma book_φ_adj_after_φ_adj_inv {a : C} {b : D} (g : a --> G b) :
  φ_adj H (φ_adj_inv H g) = g.
Proof.
rewrite /φ_adj /φ_adj_inv functor_comp assoc.
etrans. { apply: maponpaths_2; exact: (! nat_trans_ax η _ _ g). }
by rewrite /= assoc' (triangle_id_right_ad H) id_right.
Qed.

(** The key step is the naturality square, which moves [g] in front of the
    unit; what remains is the triangle identity at [b].

    The naturality laws (1) and (2) of [φ_adj] are [φ_adj_natural_postcomp]
    and [φ_adj_natural_precomp]; for [φ_adj_inv] they are
    [φ_adj_inv_natural_postcomp] and [φ_adj_inv_natural_precomp].  Together
    they give [nathomweq_from_adj H : natural_hom_weq F G]. *)

End HomBijection.

(** ** From the bijection to unit and counit

    Conversely, [adj_from_nathomweq] builds unit and counit from a natural
    bijection [ϕ], as Theorem 5.3.2 does:

    - the unit at [a] is [ϕ(id_{F a})];
    - the counit at [b] is [ϕ⁻¹(id_{G b})]. *)

Section UnitFromHom.
Context {C D : category} {F : C ⟶ D} {G : D ⟶ C} (ϕ : natural_hom_weq F G).

Lemma unit_from_hom_book (a : C) :
  unit_from_are_adjoints (adj_from_nathomweq ϕ) a = hom_weq ϕ (identity (F a)).
Proof. exact: idpath. Qed.

Lemma counit_from_hom_book (b : D) :
  counit_from_are_adjoints (adj_from_nathomweq ϕ) b = invmap (hom_weq ϕ) (identity (G b)).
Proof. exact: idpath. Qed.

End UnitFromHom.

(** The two constructions are inverse to each other:

    [adjunction_homsetiso_weq : are_adjoints F G ≃ natural_hom_weq F G].

    This settles the book's exercise after Proposition 5.3.6 (the equivalence
    of the two definitions of adjunction), and it does so as an equivalence
    of types, not only a logical equivalence: an adjunction _is_ a natural
    bijection of hom-sets.

    *** Remark: why the equivalence needs hom-sets

    The proof that the round trip [natural_hom_weq → are_adjoints →
    natural_hom_weq] is the identity compares two families of equivalences.
    Two equivalences are equal when their functions are ([isapropisweq]),
    and two naturality proofs are always equal because equations between
    arrows are propositions; this is where [has_homsets] enters.  On paper
    "the naturality conditions are properties" is taken for granted; here it
    is a theorem about sets. *)

(** ** Theorem 5.3.2: unit and counit are universal

    If [⟨F, G, ϕ⟩] is an adjunction, then [⟨ϕ(id_{F a}), F a⟩] is universal
    from [a] to [G], and [⟨ϕ⁻¹(id_{G b}), G b⟩] is couniversal from [F] to
    [b].  These are UniMath's [left_adjoint_to_reflection] and
    [right_adjoint_to_coreflection]. *)

Section UnitIsUniversal.
Context {C D : category} {F : C ⟶ D} {G : D ⟶ C} (H : are_adjoints F G).

Definition unit_reflection (a : C) : reflection a G :=
  left_adjoint_to_reflection (are_adjoints_to_is_right_adjoint F G H) a.

Lemma unit_reflection_arrow (a : C) :
  reflection_data_arrow (unit_reflection a) = unit_from_are_adjoints H a.
Proof. exact: idpath. Qed.

(** The factorization of [g : a --> G b] through the unit is the transpose
    [φ_adj_inv H g].  This is the book's remark that [ϕ⁻¹] "is" the
    operation [τ] of Theorem 5.1.6. *)

Lemma unit_reflection_factorization {a : C} {b : D} (g : a --> G b) :
  reflection_arrow (unit_reflection a) (make_reflection_data b g) = φ_adj_inv H g.
Proof. exact: idpath. Qed.

Definition counit_coreflection (b : D) : coreflection b F :=
  right_adjoint_to_coreflection (are_adjoints_to_is_left_adjoint F G H) b.

Lemma counit_coreflection_arrow (b : D) :
  coreflection_data_arrow (counit_coreflection b) = counit_from_are_adjoints H b.
Proof. exact: idpath. Qed.

End UnitIsUniversal.

(** The converse half of Theorem 5.3.2 is Theorems 5.2.1 and 5.2.2.
    Corollary 5.3.3 restates chapter 2 in one line each: [C] has a terminal
    object iff [!C] has a right adjoint ([functor_to_unit_is_left_adjoint]
    above, and the exercise [functor_to_unit_right_adjoint_Terminal] for the
    converse); [C] has binary products iff [Δ] has a right adjoint
    ([bindelta_is_left_adjoint]); and [C] is Cartesian closed iff moreover
    every [a × _] has a right adjoint, which in UniMath is the definition
    (below). *)

(** ** Theorem 5.3.5: adjunctions by equations

    An adjunction is determined by the right adjoint [G], an object map
    [F0], arrows [unit_c : c → G(F0 c)], and functions
    [τ_{c,d} : C[c, G d] → D[F0 c, d]] such that

    - (1) [G(τ(h)) ∘ unit_c = h], and
    - (2) [τ(G(k) ∘ unit_c) = k].

    The book remarks that this is Theorem 5.3.2 combined with Theorem 5.1.6.
    In UniMath it is exactly that composite: build a universal arrow at each
    [c] from the equations, then apply Theorem 5.2.1. *)

Section EquationalAdjunction.
Context {C D : category} (G : D ⟶ C) (F0 : C → D).
Context (unit : ∏ c : C, c --> G (F0 c)).
Context (τ : ∏ (c : C) (d : D), c --> G d → F0 c --> d).
Context (τ_beta : ∏ (c : C) (d : D) (h : c --> G d), #G (τ c d h) ∘ unit c = h).
Context (τ_eta : ∏ (c : C) (d : D) (k : F0 c --> d), τ c d (#G k ∘ unit c) = k).

Definition make_is_right_adjoint_from_equations : is_right_adjoint G :=
  reflections_to_is_right_adjoint
    (λ c, make_reflection' (F0 c) (unit c)
            (make_is_reflection_from_equations (F0 c) (unit c) (τ c) (τ_beta c) (τ_eta c))).

(** The book's proof extends [F0] to arrows by [F(k) = τ(unit_c' ∘ k)].
    Because every construction above was transparent, this holds by
    computation. *)

Lemma make_is_right_adjoint_from_equations_on_arrows {c c' : C} (k : c --> c') :
  #(left_adjoint make_is_right_adjoint_from_equations) k = τ c (F0 c') (unit c' ∘ k).
Proof. exact: idpath. Qed.

End EquationalAdjunction.

(** ** Proposition 5.3.6: unit and counit are natural

    The book constructs the unit and counit of an adjunction pointwise and
    then proves them natural.  In UniMath they are natural transformations
    by definition.  When an adjunction is given as a natural bijection, the
    naturality of [unit_from_hom] and [counit_from_hom] is proved from the
    laws (1)–(4), which is the book's exercise.

    *** Examples the book gives that are not formalized here

    Adjunctions between partial orders (Galois connections: [⌊_⌋] and [⌈_⌉]
    as right and left adjoints of the inclusion of the integers into the
    reals), the free category on a graph, adjunctions between discrete
    categories, the lifting functor of a category of partial maps (Example
    5.2.4, Corollary 5.3.4), and the adjunctions between topological, limit
    and filter spaces (Example 5.3.7) are discussed in the book but need
    categories not yet built in this tutorial. *)

(** * Worked adjunctions *)

(** ** The diagonal and the product

    We have already met [bindelta_is_left_adjoint].  Its unit at [c] is the
    diagonal arrow [⟨id, id⟩ : c → c × c], and its counit at [(a, b)] is the
    pair of projections.  Both hold by computation, because every step of the
    construction was transparent. *)

Section ProductUnitCounit.
Context {C : category} (P : BinProducts C).

Lemma bindelta_unit (c : C) :
  unit_from_left_adjoint (bindelta_is_left_adjoint P) c
  = BinProductArrow C (P c c) (identity c) (identity c).
Proof. exact: idpath. Qed.

Lemma bindelta_counit (a b : C) :
  counit_from_left_adjoint (bindelta_is_left_adjoint P) (make_catbinprod a b)
  = catbinprodmor (BinProductPr1 C (P a b)) (BinProductPr2 C (P a b)).
Proof. exact: idpath. Qed.

End ProductUnitCounit.

(** ** The exponential: [a × _] and its right adjoint

    This is where UniMath's definition of exponentials is explained.  Fix
    [P : BinProducts C] and an object [a].  The functor [a × _ : C → C] is
    [constprod_functor1 P a]: on objects [c ↦ a × c], on arrows
    [h ↦ id_a × h]. *)

Section ExponentialAdjunction.
Context {C : category} (P : BinProducts C) (a : C).

Lemma constprod_functor1_on_objects (c : C) :
  constprod_functor1 P a c = BinProductObject C (P a c).
Proof. exact: idpath. Qed.

Lemma constprod_functor1_on_arrows {c c' : C} (h : c --> c') :
  #(constprod_functor1 P a) h = BinProductOfArrows C (P a c') (P a c) (identity a) h.
Proof. exact: idpath. Qed.

(** [a] is exponentiable when this functor has a right adjoint.  That is the
    whole definition. *)

Lemma is_exponentiable_as_adjunction :
  is_exponentiable P a = is_left_adjoint (constprod_functor1 P a).
Proof. exact: idpath. Qed.

(** Now read the book's Definition 2.3.1 through Theorem 5.3.2.  The right
    adjoint sends [b] to the exponent [b^a], written [exp E b]; the counit at
    [b] is evaluation [exp_eval E b : a × b^a → b]; and the bijection
    [φ_adj] is currying, [exp_lam E]. *)

Context (E : is_exponentiable P a).

Lemma exp_is_right_adjoint (b : C) : exp E b = right_adjoint E b.
Proof. exact: idpath. Qed.

Lemma exp_eval_is_counit (b : C) : exp_eval E b = counit_from_left_adjoint E b.
Proof. exact: idpath. Qed.

Lemma exp_lam_is_φ_adj {b c : C} (f : P a c --> b) : exp_lam E f = φ_adj (pr2 E) f.
Proof. exact: idpath. Qed.

(** By Theorem 5.3.2 the counit is couniversal.  Unfolded, this is the
    universal property of the exponent with which this chapter began: for
    every [f : a × c → b] there is a unique [h : c → b^a] with
    [f = eval ∘ (id × h)]. *)

Definition exp_eval_coreflection (b : C) : coreflection b (constprod_functor1 P a) :=
  right_adjoint_to_coreflection E b.

Lemma book_exp_universal {b c : C} (f : P a c --> b) :
  ∃! h : c --> exp E b, f = exp_eval E b ∘ BinProductOfArrows C _ _ (identity a) h.
Proof. exact: (coreflection_is_coreflection (exp_eval_coreflection b) (c ,, f)). Qed.

(** Example 5.2.3 gives the action of the exponent functor [_^a] on an arrow
    [g : b → b'] as [Λ(g ∘ eval)].  In UniMath, [exp_mor E g] is the action
    of the right adjoint.  The two agree, and the proof is a good exercise in
    the hom-bijection: by naturality (1), [φ(eval · g) = φ(eval) · #G g], and
    [φ(eval) = φ(ε) = η · #G ε] is the identity by a triangle identity. *)

Lemma book_exp_mor {b b' : C} (g : b --> b') :
  exp_mor E g = exp_lam E (exp_eval E b · g).
Proof.
rewrite exp_lam_is_φ_adj (φ_adj_natural_postcomp (pr2 E)) /φ_adj.
by rewrite (triangle_id_right_ad (pr2 E)) id_left.
Qed.

End ExponentialAdjunction.

(** Conversely, the book's data for an exponent (an object [b^a] for each
    [b], an evaluation, and the universal property) is a couniversal arrow at
    every [b], and Theorem 5.2.2 turns it into UniMath's [is_exponentiable].
    Combined with Theorem 5.1.6 we obtain the book's equational Definition
    2.3.1, with [Λ] and the equations (β) and (η), as a constructor. *)

Section ExponentialFromEquations.
Context {C : category} (P : BinProducts C) (a : C).
Context (expo : C → C) (ev : ∏ b : C, P a (expo b) --> b).
Context (lam : ∏ (b c : C), P a c --> b → c --> expo b).
Context (beta : ∏ (b c : C) (f : P a c --> b),
           ev b ∘ BinProductOfArrows C _ _ (identity a) (lam b c f) = f).
Context (eta : ∏ (b c : C) (h : c --> expo b),
           lam b c (ev b ∘ BinProductOfArrows C _ _ (identity a) h) = h).

Definition make_is_exponentiable_from_beta_eta : is_exponentiable P a :=
  coreflections_to_is_left_adjoint
    (λ b, make_coreflection' (F := constprod_functor1 P a) (expo b) (ev b)
            (make_is_coreflection_from_equations (F := constprod_functor1 P a)
               (expo b) (ev b) (lam b) (beta b) (eta b))).

Lemma make_is_exponentiable_from_beta_eta_eval (b : C) :
  exp_eval make_is_exponentiable_from_beta_eta b = ev b.
Proof. exact: idpath. Qed.

End ExponentialFromEquations.

(** *** The exponential in [HSET]

    In the category of sets, [Exponentials_HSET] makes [b^a] the set of
    functions [a → b].  The adjunction then computes: evaluation applies a
    function, and [exp_lam] curries.  (UniMath puts the argument on the left,
    so evaluation takes a pair [(x, f)].) *)

Section HSETExponential.
Context (X Y Z : hSet).

Lemma HSET_exp_eval (x : X) (f : pr1hSet (exp (Exponentials_HSET X) Y)) :
  exp_eval (Exponentials_HSET X) Y (x ,, f) = f x.
Proof. exact: idpath. Qed.

Lemma HSET_exp_lam (g : HSET⟦BinProductsHSET X Z, Y⟧) (z : Z) (x : X) :
  exp_lam (Exponentials_HSET X) g z x = g (x ,, z).
Proof. exact: idpath. Qed.

End HSETExponential.

(** ** A free/forgetful pair: the free monoid on a set

    The second example of section 5.3 is the free structure: the left adjoint
    of a forgetful functor.  UniMath has the category of monoids
    [monoid_category], the forgetful functor [monoid_forgetful_functor] to
    [HSET], and the free monoid functor [monoid_free_functor], which sends a
    set [X] to the monoid of lists over [X] under concatenation.  Its
    adjunction is stated with unit and counit in
    [CategoryTheory.Categories.Monoid]; we package it as [are_adjoints]. *)

Definition monoid_free_forgetful_are_adjoints :
  are_adjoints monoid_free_functor monoid_forgetful_functor :=
  make_are_adjoints _ _ monoid_free_forgetful_unit monoid_free_forgetful_counit
    monoid_free_forgetful_adjunction.

(** The unit at [X] sends [x] to the one-element list. *)

Lemma monoid_free_forgetful_unit_computes (X : hSet) (x : X) :
  unit_from_are_adjoints monoid_free_forgetful_are_adjoints X x = cons x Lists.nil.
Proof. exact: idpath. Qed.

(** The transpose of a function [f : X → M] into (the carrier of) a monoid
    [M] is the monoid homomorphism that maps [f] over a list and multiplies
    the results, Haskell's [foldMap].  This is the universal property of the
    free monoid, and it is what [φ_adj_inv] computes. *)

Lemma monoid_free_forgetful_transpose (X : hSet) (M : monoid_category)
    (f : HSET⟦X, monoid_forgetful_functor M⟧) (l : list (pr1hSet X)) :
  #monoid_forgetful_functor (φ_adj_inv monoid_free_forgetful_are_adjoints f) l
  = iterop_list_mon (map f l).
Proof. exact: idpath. Qed.

(** The library states the same bijection directly as
    [free_monoid_universal_property] in [Algebra.Free_Monoids_and_Groups].
    The monad of this adjunction is the list monad; see
    [Part1/Resolutions.v]. *)

(** ** Summary

    - A universal arrow from [d] to [F] is UniMath's [reflection d F]: data
      [reflection_data] and a proposition [is_reflection]; dually
      [coreflection].  The book's curried form is equivalent
      ([is_reflection_weq_universal_arrow]).
    - Products and the terminal object are couniversal arrows
      ([BinProduct_coreflection], [Terminal_coreflection]).
    - Universal arrows are unique up to isomorphism
      ([book_reflection_z_iso]); in a univalent category they are unique
      ([isaprop_reflection]).
    - Theorem 5.1.6 as a constructor ([make_is_reflection_from_equations])
      and its converse ([book_reflection_beta], [book_reflection_eta]).
    - Universal arrows everywhere give an adjoint, and conversely
      ([left_adjoint_weq_reflections], [right_adjoint_weq_coreflections]);
      in a univalent category having an adjoint is a property
      ([isaprop_is_right_adjoint_of_univalent]).
    - Adjunctions as natural hom-bijections ([natural_hom_weq]) and as unit,
      counit and triangle identities ([are_adjoints]) are equivalent
      ([adjunction_homsetiso_weq]); [φ_adj] and [φ_adj_inv] are the
      transposition maps.
    - Theorem 5.3.5 as a constructor ([make_is_right_adjoint_from_equations]).
    - Exponentials: [is_exponentiable] is [is_left_adjoint] of [a × _],
      [exp_eval] is the counit, [exp_lam] is [φ_adj]; the book's (β)/(η)
      definition gives one ([make_is_exponentiable_from_beta_eta]).
    - The free monoid functor is left adjoint to the forgetful functor, and
      its transposition is [foldMap].

    ** UniMath pointers

    - [CategoryTheory.Adjunctions.Core]: adjunctions, composition of
      adjunctions ([are_adjoints_functor_composite]), invariance under
      natural isomorphism.
    - [CategoryTheory.Adjunctions.Reflections] and [Coreflections]: section 5
      transports universal arrows along isomorphisms.
    - [CategoryTheory.Adjunctions.Examples]: the diagonal against products
      and coproducts, also for arbitrary index types.
    - [CategoryTheory.Equivalences.Core]: adjoint equivalences, the subject of
      the book's first exercise after Proposition 5.3.6.
    - [CategoryTheory.Limits.Graphs.Limits]: [right_adjoint_preserves_limit],
      used in chapter 6. *)

(** * Exercises *)

(** **** Exercise: [Initial_reflection] (recommended)

    The book's exercise after Example 5.1.4: define an initial object as a
    universal arrow from the object of [1] to [!C].  Mirror
    [Terminal_coreflection]; the factoring arrow is [InitialArrow]. *)

Definition Initial_reflection {C : category} (I : Initial C) (x : unit_category) :
  reflection x (functor_to_unit C).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [BinCoproduct_reflection] (practice)

    The book's example after Definition 5.1.1: a coproduct [a + b] with its
    injections is universal from [(a, b)] to [Δ].  Mirror
    [BinProduct_coreflection], using [make_is_reflection_from_equations] and
    the lemmas [BinCoproductIn1Commutes], [BinCoproductIn2Commutes] and
    [BinCoproductArrowEta]. *)

Definition BinCoproduct_reflection {C : category} {a b : C} (P : BinCoproduct a b) :
  reflection (make_catbinprod a b) (bindelta_functor C).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [book_reflection_along_iso] (practice)

    Proposition 5.1.5 (2): if [⟨u, c⟩] is universal from [d] to [F] and
    [h : c ≅ c'], then [⟨F(h) ∘ u, c'⟩] is universal.  Prove it with
    [make_is_reflection_from_equations], taking
    [τ c'' f := inv_from_z_iso h · reflection_arrow u (c'' ,, f)].  Compare
    with [is_reflection_along_iso]. *)

Lemma book_reflection_along_iso {C D : category} {F : C ⟶ D} {d : D}
    (u : reflection d F) {c' : C} (h : z_iso (reflection_data_object u) c') :
  is_reflection (make_reflection_data c' (#F h ∘ u)).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [is_reflection_isweq] (practice)

    One direction of Theorem 5.1.7: if [u] is universal, then for every [c]
    the map [h ↦ G(h) ∘ u] from [C[c_d, c]] to [D[d, G c]] is a bijection.
    (Naturality in [c] holds by [functor_comp], so this is the natural
    isomorphism [C[c_d, _] ≅ D[d, G_]] of the theorem.)  Use [isweq_iso] with
    the inverse [f ↦ reflection_arrow u (c ,, f)]. *)

Lemma is_reflection_isweq {C D : category} {G : C ⟶ D} {d : D} (u : reflection d G)
    (c : C) :
  isweq (λ h : reflection_data_object u --> c, #G h ∘ u).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [isweq_is_reflection] (practice)

    The other direction of Theorem 5.1.7.  Apply
    [make_is_reflection_from_equations] with [τ c := invmap (make_weq _ (H c))];
    the equations are [homotweqinvweq] and [homotinvweqweq]. *)

Lemma isweq_is_reflection {C D : category} {G : C ⟶ D} {d : D} (cd : C) (u : d --> G cd)
    (H : ∏ c : C, isweq (λ h : cd --> c, #G h ∘ u)) :
  is_reflection (make_reflection_data cd u).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [book_φ_adj_inv_after_φ_adj] (recommended)

    The other half of the hom-bijection.  Mirror
    [book_φ_adj_after_φ_adj_inv], using naturality of the counit and the
    first triangle identity [triangle_id_left_ad].  Compare with
    [φ_adj_inv_after_φ_adj]. *)

Lemma book_φ_adj_inv_after_φ_adj {C D : category} {F : C ⟶ D} {G : D ⟶ C}
    (H : are_adjoints F G) {a : C} {b : D} (f : F a --> b) :
  φ_adj_inv H (φ_adj H f) = f.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [isaprop_is_left_adjoint_of_univalent] (practice)

    The dual of [isaprop_is_right_adjoint_of_univalent]: if [C] is univalent,
    having a right adjoint is a property of [F : C ⟶ D].  (The right adjoint
    takes values in [C], so it is univalence of [C] that is needed; check
    where the objects of a [coreflection d F] live.) *)

Lemma isaprop_is_left_adjoint_of_univalent {C D : category} (HC : is_univalent C)
    (F : C ⟶ D) :
  isaprop (is_left_adjoint F).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [functor_to_unit_right_adjoint_Terminal] (practice)

    The converse half of Corollary 5.3.3 (i): if [!C] has a right adjoint,
    [C] has a terminal object.  Use [right_adjoint_to_coreflection] at [tt]
    and read off the universal property; [make_Terminal] and
    [make_isTerminal] build the result. *)

Definition functor_to_unit_right_adjoint_Terminal {C : category}
    (H : is_left_adjoint (functor_to_unit C)) : Terminal C.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [HSET_exp_mor] (practice)

    Compute the exponent functor of [HSET] on an arrow: post-composition.
    Use [book_exp_mor] to rewrite, then the computation lemmas. *)

Lemma HSET_exp_mor (X Y Y' : hSet) (g : HSET⟦Y, Y'⟧)
    (f : pr1hSet (exp (Exponentials_HSET X) Y)) (x : X) :
  exp_mor (Exponentials_HSET X) g f x = g (f x).
Proof.
(* FILL IN HERE *)
Admitted.
