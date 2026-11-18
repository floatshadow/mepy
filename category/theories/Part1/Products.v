(** * Products: initial and terminal objects, products and coproducts

    Book: §2.1 (initial and terminal objects, generators) and §2.2 (products,
    Cartesian categories, coproducts).

    UniMath: [CategoryTheory.Limits.Initial], [CategoryTheory.Limits.Terminal],
    [CategoryTheory.Limits.BinProducts], [CategoryTheory.Limits.BinCoproducts],
    [CategoryTheory.Categories.HSET.Limits], [CategoryTheory.Categories.HSET.Colimits],
    [CategoryTheory.Categories.HSET.Univalence]. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Core.Univalence.
Require Import UniMath.CategoryTheory.opp_precat.
Require Import UniMath.CategoryTheory.Limits.Initial.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Limits.BinCoproducts.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Limits.
Require Import UniMath.CategoryTheory.Categories.HSET.Colimits.
Require Import UniMath.CategoryTheory.Categories.HSET.Univalence.
Require Import CTS.Prelude.

Local Open Scope cat.

(** ** Introduction

    Chapter 2 of the book is about constructions: objects and arrows singled out
    by how they relate to all other objects, never by what they contain.  The
    book compares this with an abstract data type, which is specified by its
    operations and their laws, against a concrete implementation.  A product
    [a × b] is anything that comes with two projections and a pairing operation
    obeying three equations; the set of ordered pairs is one implementation.

    Every construction of this chapter has the same shape, a _universal
    property_: for every object of some kind there is exactly one arrow making
    some diagram commute.  In univalent foundations "there is exactly one" has a
    precise meaning that pays off immediately.  Recall from
    [Preliminaries/UnivalentFoundations.v] that [iscontr X] is the type
    [∑ x : X, ∏ y : X, y = x]: a _centre_ [x] together with a proof that every
    element equals it.  So a proof of unique existence contains the witness, and
    UniMath reads the mediating arrow off that proof.  The pairing [⟨f, g⟩] of
    a product is literally the first component of a proof of contractibility.

    The chapter has two threads.  The first is the book's: initial and terminal
    objects (§2.1), products and coproducts (§2.2), with the category of sets
    [HSET] as running example.  The second is where univalent foundations make
    a visible difference: being a product is a _property_ of a cone, but
    "the" product is _structure_, and the two are reconciled only in a
    univalent category, where isomorphic objects are equal.

    The reader should know the chapters on categories and on morphisms
    ([Part1/Categories.v], [Part1/Morphisms.v]): we use [z_iso], monics, and the
    dual category [op_cat C] (written [C^op]). *)

(** ** 2.1 Initial and terminal objects *)

(** *** Definition 2.1.1: initial objects

    The book: an object [0] of [C] is _initial_ iff for every object [b] there is
    a unique arrow in [C[0, b]].

    UniMath's [isInitial C a] says that each hom-type out of [a] is
    contractible, which is the book's definition read through the dictionary
    "unique existence = contractibility". *)

Lemma isInitial_book (C : category) (i : C) :
  isInitial C i = ∏ b : C, iscontr (i --> b).
Proof. exact: idpath. Qed.

(** [isInitial] is a predicate on objects.  An initial object is an object
    together with a proof that it is initial, packed as a Σ-type in the usual
    UniMath way.  [Initial C] coerces to an object of [C] (the coercion is
    [InitialObject]), so we may write [i --> b] for [i : Initial C]. *)

Lemma Initial_book (C : category) : Initial C = ∑ i : C, isInitial C i.
Proof. exact: idpath. Qed.

(** The interface to an initial object [i]:
    - [InitialArrow i b : i --> b], the centre of contraction;
    - [InitialArrowUnique f : f = InitialArrow i b], the contraction;
    - [InitialArrowEq f g : f = g], which is what one uses most often;
    - [make_Initial a H], to build one.

    _Univalent remark: property versus structure._  The lemma
    [isaprop_isInitial] says that [isInitial C a] is a proposition: there is at
    most one way for a given object to be initial, because [iscontr] is always a
    proposition.  The type [Initial C] is a different matter.  Two of its
    elements may have different underlying objects, so it is not a proposition
    in general.  It becomes one when isomorphic objects are equal, that
    is, when [C] is univalent: this is [isaprop_Initial C H] with
    [H : is_univalent C].  We shall see the same pattern for terminal objects,
    products and exponents. *)

Check (@isaprop_isInitial : ∏ (C : category) (a : C), isaprop (isInitial C a)).
Check (isaprop_Initial : ∏ C : category, is_univalent C → isaprop (Initial C)).

(** *** Example: the empty set is initial in [HSET]

    The book's first example.  The objects of [HSET] are [hSet]s, sets in the
    sense of univalent foundations (types whose equality types are
    propositions), and its arrows are functions.  The empty set is [emptyHSET].
    The function out of it is [fromempty], defined by the empty case analysis.
    That every other function equals it needs function extensionality: two
    functions are equal when they agree at every argument, and there is no
    argument to check.  [funextfun] is UniMath's name for this principle.

    We give the centre as a term and prove the uniqueness as a separate lemma.
    The pattern recurs throughout: data is kept transparent so that it
    computes, while proofs of propositions are opaque ([Qed]).  In the proof,
    the intro pattern [-[]] takes the argument and destructs it; an element of
    the empty type has no cases, so nothing is left to prove. *)

Lemma emptyHSET_arrow_unique (X : hSet) (f : HSET⟦emptyHSET, X⟧) : f = fromempty.
Proof. by apply: funextfun => -[]. Qed.

Definition emptyHSET_isInitial : isInitial HSET emptyHSET :=
  λ X, fromempty ,, emptyHSET_arrow_unique X.

(** UniMath's initial object of [HSET] is [InitialHSET].  Its object is ours, by
    computation. *)

Lemma InitialHSET_object : InitialObject InitialHSET = emptyHSET.
Proof. exact: idpath. Qed.

(** The book's second example, the initial Σ-algebra, is the syntax of a
    language, and the unique homomorphism out of it is the semantics.  Initial
    algebras are the subject of book §4.1; UniMath's version is in
    [CategoryTheory.FunctorAlgebras]. *)

(** *** Proposition 2.1.2: initial objects are unique up to isomorphism

    The book's proof: the two arrows [i : 0 → 0'] and [j : 0' → 0] given by
    initiality compose to endomorphisms of [0] and [0'], which must be the
    identities because there is only one arrow [0 → 0] and one [0' → 0'].

    In UniMath an isomorphism [z_iso a b] is data: an arrow, an inverse and the
    two equations.  The arrows are given explicitly with [exists]; the two
    equations are propositions and are proved by [InitialArrowEq].  The proof
    ends in [Defined], because the result is data. *)

Definition Initial_z_iso {C : category} (i i' : Initial C) : z_iso i i'.
Proof.
exists (InitialArrow i i'), (InitialArrow i' i).
by split; exact: InitialArrowEq.
Defined.

(** UniMath's version is [ziso_Initials]. *)

(** *** Duality and terminal objects

    The book now explains duality: reversing all arrows turns "for every [b] a
    unique arrow [c → b]" into "for every [b] a unique arrow [b → c]", which
    defines _terminal_ objects.  In UniMath the dual statement is the original
    one in [op_cat C], and the translation is by computation. *)

Lemma isTerminal_book (C : category) (t : C) :
  isTerminal C t = ∏ a : C, iscontr (a --> t).
Proof. exact: idpath. Qed.

Lemma isTerminal_is_isInitial_op (C : category) (t : C) :
  isTerminal C t = isInitial (op_cat C) t.
Proof. exact: idpath. Qed.

(** The interface mirrors the initial one: [TerminalArrow T a : a --> T] is the
    book's [!a] (not to be confused with UniMath's [!], the inverse of a
    path), with [TerminalArrowUnique], [TerminalArrowEq] and [make_Terminal].

    *** Proposition 2.1.3: terminal objects are unique up to isomorphism

    The book proves this "by duality and by proposition 2.1.2".  So do we.  A
    terminal object of [C] is an initial object of [op_cat C], and
    [Initial_z_iso] in [op_cat C] gives an isomorphism there.  The library
    function [opp_z_iso] turns an isomorphism [a ≅ b] of any category [D] into
    an isomorphism [b ≅ a] of [op_cat D].  Taking [D := op_cat C], and since
    [op_cat (op_cat C)] is [C] by computation, the whole proof is one term. *)

Definition Terminal_z_iso {C : category} (t t' : Terminal C) : z_iso t t' :=
  @opp_z_iso (op_cat C) t' t (@Initial_z_iso (op_cat C) t' t).

(** Duality has produced the expected arrow, as a computation shows. *)

Lemma Terminal_z_iso_mor {C : category} (t t' : Terminal C) :
  z_iso_mor (Terminal_z_iso t t') = TerminalArrow t' t.
Proof. exact: idpath. Qed.

(** UniMath's direct proof is [z_iso_Terminals].

    _Univalent remark: equal, not just isomorphic._  In a univalent category
    the type [Terminal C] is a proposition ([isaprop_Terminal]), so any two
    terminal objects are _equal_, as objects-with-proofs.  [HSET] is univalent
    ([is_univalent_HSET]: an isomorphism of sets is a bijection, and by
    univalence a bijection of sets is an equality).  So in [HSET] the
    terminal object is unique in the strongest sense. *)

Lemma HSET_Terminal_unique (T T' : Terminal HSET) : T = T'.
Proof. exact: (Terminal_unique_up_to_id_if_univalent HSET_univalent_category T T'). Qed.

(** *** Example: a one-point set is terminal in [HSET]

    The constant function to [tt] is the only function into [unit]: any other
    [f] agrees with it at every [x], by case analysis on [f x]. *)

Lemma unitHSET_arrow_unique (X : hSet) (f : HSET⟦X, unitHSET⟧) : f = (λ _, tt).
Proof. by apply: funextfun => x; case: (f x). Qed.

Definition unitHSET_isTerminal : isTerminal HSET unitHSET :=
  λ X, (λ _, tt) ,, unitHSET_arrow_unique X.

Lemma TerminalHSET_object : TerminalObject TerminalHSET = unitHSET.
Proof. exact: idpath. Qed.

(** The book says "any singleton set is terminal".  In univalent foundations
    a singleton is a _contractible_ type, and the exercise
    [iscontr_isTerminal_HSET] asks you to prove the book's statement in that
    form.

    *** Points

    An arrow [x : t --> a] out of a terminal object is called a _point_ (or
    global element) of [a].  In [HSET] the points of [X] are its elements:
    UniMath's [weqfunfromunit_HSET] is an equivalence (a bijection, in the
    sense of [Preliminaries/UnivalentFoundations.v]) between the two. *)

Check (weqfunfromunit_HSET : ∏ X : hSet, HSET⟦TerminalHSET, X⟧ ≃ X).

(** In a general category points can be scarce.  The book's example is the
    preorder [0 ≤ 1 ≤ 2] viewed as a category: [2] is terminal, and the
    object [1] has no point, because there is no arrow [2 → 1].  The next
    definition isolates the categories in which points are plentiful.

    *** Definition 2.1.4: generators and enough points

    The book: [t] is a _generator_ iff for all [f, g : a → b],
    [f ≠ g] implies that there is [h : t → a] with [f ∘ h ≠ g ∘ h].  A category
    has _enough points_ if some terminal object is a generator.

    UniMath has neither notion, so we add them.  Two choices have to be made.

    First, the book's formulation is a contrapositive.  In classical logic it
    says the same as "if [f ∘ h = g ∘ h] for all [h : t → a], then [f = g]".
    Univalent foundations do not assume excluded middle, and constructively
    the two forms differ; the positive form is the one used in proofs, and it
    needs no negation and no existential.  We take it as the definition.  The
    stretch exercise [is_generator_LEM] shows that, assuming excluded middle,
    it agrees with the book's.

    Second, "there exists a generator that is terminal" is used only as a
    condition, with no particular generator in mind, so it is the truncated
    existential [∃].  This makes [has_enough_points C] a proposition, as a
    property of a category should be. *)

Definition is_generator {C : category} (t : C) : UU :=
  ∏ (a b : C) (f g : a --> b), (∏ h : t --> a, h · f = h · g) → f = g.

(** A function into propositions is a proposition ([impred]), and an equation
    between arrows is a proposition ([homset_property]).  [do 5] repeats a
    tactic five times, once for each [∏], and the intro pattern [?] introduces
    a variable with a name chosen by Rocq. *)

Lemma isaprop_is_generator {C : category} (t : C) : isaprop (is_generator t).
Proof. by do 5 (apply: impred => ?); exact: homset_property. Qed.

Definition has_enough_points (C : category) : UU :=
  ∃ T : Terminal C, is_generator (TerminalObject T).

Lemma isaprop_has_enough_points (C : category) : isaprop (has_enough_points C).
Proof. exact: propproperty. Qed.

(** [HSET] has enough points: this is function extensionality again.  If
    [f] and [g] agree after every point [λ _, x], they agree at every [x].
    [toforallpaths] turns an equation between functions into a pointwise one,
    the converse of [funextfun]. *)

Lemma unitHSET_is_generator : is_generator (C := HSET) unitHSET.
Proof.
move=> X Y f g e.
apply: funextfun => x.
exact: (toforallpaths _ _ _ (e (λ _, x)) tt).
Qed.

(** To prove a truncated existential, provide a witness under [hinhpr]. *)

Lemma HSET_has_enough_points : has_enough_points HSET.
Proof. exact: (hinhpr (TerminalHSET ,, unitHSET_is_generator)). Qed.

(** An object that is both initial and terminal is a _zero object_; UniMath
    has them in [CategoryTheory.Limits.Zero]. *)

(** ** 2.2 Products and coproducts

    For sets [A] and [B], the projections of [A × B] and the pairing
    [⟨f, g⟩(c) = (f c, g c)] satisfy [pA ∘ ⟨f, g⟩ = f], [pB ∘ ⟨f, g⟩ = g] and
    [⟨pA ∘ h, pB ∘ h⟩ = h].  The book takes these three equations as the
    definition. *)

(** *** Definition 2.2.1: the product by equations

    A product of [a] and [b] is an object [p] with projections
    [p1 : p → a] and [p2 : p → b] and, for every [c], an operation
    [⟨_, _⟩c : C[c, a] × C[c, b] → C[c, p]] such that

    - (ia) [p1 ∘ ⟨f, g⟩ = f],
    - (ib) [p2 ∘ ⟨f, g⟩ = g],
    - (ii) [⟨p1 ∘ h, p2 ∘ h⟩ = h].

    UniMath does not take this as the definition; it uses Definition 2.2.2
    below.  We formalize 2.2.1 as a _constructor_: from the book's data and
    equations we build a product in UniMath's sense.  The hypotheses are
    stated with [∘] so that they read like the book; Rocq prints them back in
    diagrammatic order, [pair c f g · p1 = f]. *)

Section EquationalProduct.
Context {C : category} {a b p : C} (p1 : p --> a) (p2 : p --> b).
Context (pair : ∏ c : C, c --> a → c --> b → c --> p).
Context (beta1 : ∏ c (f : c --> a) (g : c --> b), p1 ∘ pair c f g = f).
Context (beta2 : ∏ c (f : c --> a) (g : c --> b), p2 ∘ pair c f g = g).
Context (eta : ∏ c (h : c --> p), pair c (p1 ∘ h) (p2 ∘ h) = h).

(** Uniqueness is where (ii) is used: an arrow [h] that satisfies (ia) and (ib)
    for [f] and [g] is [⟨p1 ∘ h, p2 ∘ h⟩ = ⟨f, g⟩]. *)

Lemma pair_unique_from_equations (c : C) (f : c --> a) (g : c --> b) (h : c --> p) :
  (h · p1 = f) × (h · p2 = g) → h = pair c f g.
Proof. by move=> [e1 e2]; rewrite -(eta c h) e1 e2. Qed.

(** UniMath's [unique_exists x b H u] proves [∃! x, B x] from a witness [x], a
    proof [b : B x], a proof [H] that every [B y] is a proposition, and
    uniqueness [u].  We apply it as a term, so that the witness, our [pair],
    remains visible to computation.  Rocq cannot guess the predicate [B] from
    the other arguments, so we pass it explicitly with [@].  [make_dirprod]
    pairs two proofs into a proof of a [×], and [isapropdirprod] says that a
    [×] of two propositions is a proposition. *)

Definition isBinProduct_from_equations : isBinProduct C a b p p1 p2 :=
  λ c f g,
    @unique_exists _ (λ h, (h · p1 = f) × (h · p2 = g))
      (pair c f g) (make_dirprod (beta1 c f g) (beta2 c f g))
      (λ h, isapropdirprod _ _ (homset_property C _ _ _ _) (homset_property C _ _ _ _))
      (λ h, pair_unique_from_equations c f g h).

Definition make_BinProduct_from_equations : BinProduct C a b :=
  make_BinProduct C a b p p1 p2 isBinProduct_from_equations.

(** The pairing of the product so built is the given [pair], by computation.
    Had we proved [isBinProduct_from_equations] with tactics and [Qed], this
    would fail: the witness would be hidden inside an opaque proof. *)

Lemma BinProductArrow_from_equations (c : C) (f : c --> a) (g : c --> b) :
  BinProductArrow C make_BinProduct_from_equations f g = pair c f g.
Proof. exact: idpath. Qed.

End EquationalProduct.

(** The book remarks that (ia), (ib), (ii) say exactly that pairing is a
    bijection [C[c, a] × C[c, b] → C[c, p]], with inverse
    [h ↦ (p1 ∘ h, p2 ∘ h)].  UniMath has this form too, as [isBinProduct'],
    with the lemmas [isBinProduct_to_isBinProduct'] and
    [isBinProduct'_to_isBinProduct] for the two directions. *)

Lemma isBinProduct'_book {C : category} {a b p : C} (p1 : p --> a) (p2 : p --> b) :
  isBinProduct' C a b p p1 p2 = ∏ c : C, isweq (λ h : c --> p, make_dirprod (h · p1) (h · p2)).
Proof. exact: idpath. Qed.

(** *** Definition 2.2.2: the product by unique existence

    The book: a product of [a] and [b] is [p] with [p1], [p2] such that for all
    [f : c → a] and [g : c → b] there is exactly one [h : c → p] with
    [p1 ∘ h = f] and [p2 ∘ h = g].  This is UniMath's [isBinProduct], on the
    nose. *)

Lemma isBinProduct_book (C : category) (a b p : C) (p1 : p --> a) (p2 : p --> b) :
  isBinProduct C a b p p1 p2
  = ∏ (c : C) (f : c --> a) (g : c --> b), ∃! h : c --> p, (p1 ∘ h = f) × (p2 ∘ h = g).
Proof. exact: idpath. Qed.

(** A [BinProduct C a b] is the object with its two projections, together with
    the proof that they form a product.  Note that [C] is an explicit argument
    of the product functions, unlike most of UniMath. *)

Lemma BinProduct_book (C : category) (a b : C) :
  BinProduct C a b
  = ∑ (pp : ∑ p : C, (p --> a) × (p --> b)),
      isBinProduct C a b (pr1 pp) (pr1 (pr2 pp)) (pr2 (pr2 pp)).
Proof. exact: idpath. Qed.

(** The interface to [P : BinProduct C a b]:
    - [BinProductObject C P], also written [P] (a coercion);
    - [BinProductPr1 C P], [BinProductPr2 C P], the projections;
    - [BinProductArrow C P f g], the book's [⟨f, g⟩];
    - [BinProductPr1Commutes], [BinProductPr2Commutes], the equations (ia), (ib);
    - [BinProductArrowUnique], [BinProductArrowEta], uniqueness;
    - [BinProductArrowsEq]: two arrows into [P] are equal when their two
      projections are.

    As promised in the introduction, the pairing is read off the proof of
    unique existence: it is the first component of the centre of
    contraction, which [iscontrpr1] extracts. *)

Lemma BinProductArrow_is_centre {C : category} {a b c : C} (P : BinProduct C a b)
    (f : c --> a) (g : c --> b) :
  BinProductArrow C P f g = pr1 (iscontrpr1 (isBinProduct_BinProduct C P c f g)).
Proof. exact: idpath. Qed.

(** _Univalent remark._  As for initial objects, [isBinProduct] is a
    proposition ([isaprop_isBinProduct]): a cone either is a product or not.
    But [BinProduct C a b] is a choice of a cone; it is a proposition when [C]
    is univalent ([isaprop_BinProduct]), and not in general. *)

Check (@isaprop_BinProduct : ∏ (C : category), is_univalent C → ∏ a b : C,
         isaprop (BinProduct C a b)).

(** *** From unique existence back to the equations

    Conversely a UniMath product satisfies the book's three equations; they are
    the accessor lemmas, up to the direction of an equation.  Together with
    [make_BinProduct_from_equations] this gives both directions of the
    equivalence between Definitions 2.2.1 and 2.2.2. *)

Section ProductEquations.
Context {C : category} {a b : C} (P : BinProduct C a b).
Context {c : C} (f : c --> a) (g : c --> b) (h : c --> P).

Lemma book_product_beta1 : BinProductPr1 C P ∘ BinProductArrow C P f g = f.
Proof. exact: BinProductPr1Commutes. Qed.

Lemma book_product_beta2 : BinProductPr2 C P ∘ BinProductArrow C P f g = g.
Proof. exact: BinProductPr2Commutes. Qed.

Lemma book_product_eta :
  BinProductArrow C P (BinProductPr1 C P ∘ h) (BinProductPr2 C P ∘ h) = h.
Proof. by rewrite -BinProductArrowEta. Qed.

End ProductEquations.

(** *** The basic proof idiom for products

    To show that two arrows into a product are equal, compare their
    projections: this is [BinProductArrowsEq], and it reduces the goal to two
    equations, each of which usually closes by rewriting with
    [BinProductPr1Commutes] or [BinProductPr2Commutes].  Here is the idiom on
    the law [⟨f, g⟩ ∘ k = ⟨f ∘ k, g ∘ k⟩] (UniMath's
    [precompWithBinProductArrow]).

    [apply: BinProductArrowsEq] leaves two goals; [rewrite ... assoc'] is
    performed on both before the bullets split them.  [assoc'] reassociates
    [(x · y) · z] to [x · (y · z)], so that the projection meets the
    pairing. *)

Lemma book_pair_natural {C : category} {a b c d : C} (P : BinProduct C a b)
    (f : c --> a) (g : c --> b) (k : d --> c) :
  BinProductArrow C P f g ∘ k = BinProductArrow C P (f ∘ k) (g ∘ k).
Proof.
apply: BinProductArrowsEq; rewrite assoc'.
- by rewrite !BinProductPr1Commutes.
- by rewrite !BinProductPr2Commutes.
Qed.

(** *** Definition 2.2.3: the product of two arrows

    For [f : a → c] and [g : b → d] the book sets
    [f × g = ⟨f ∘ pa, g ∘ pb⟩ : a × b → c × d].  This is UniMath's
    [BinProductOfArrows].  It needs both products, and takes the _target_
    first. *)

Lemma BinProductOfArrows_book {C : category} {a b c d : C}
    (Pab : BinProduct C a b) (Pcd : BinProduct C c d) (f : a --> c) (g : b --> d) :
  BinProductOfArrows C Pcd Pab f g
  = BinProductArrow C Pcd (f ∘ BinProductPr1 C Pab) (g ∘ BinProductPr2 C Pab).
Proof. exact: idpath. Qed.

(** Its laws in UniMath: [BinProductOfArrowsPr1] and [BinProductOfArrowsPr2]
    (the projections), [BinProductOfArrows_comp] (functoriality:
    [(f × g) · (f' × g') = (f · f') × (g · g')]), [BinProductOfArrows_id]
    ([1 × 1 = 1]), and [postcompWithBinProductArrow], which is the book's
    exercise [(f × g) ∘ ⟨h, k⟩ = ⟨f ∘ h, g ∘ k⟩] and our exercise
    [book_product_arrows_pair].  UniMath states functoriality for a chosen
    product structure [CC : BinProducts C]; here is the same law for arbitrary
    individual products, by the idiom above. *)

Lemma book_product_arrows_comp {C : category} {a b c d e f : C}
    (Pab : BinProduct C a b) (Pcd : BinProduct C c d) (Pef : BinProduct C e f)
    (h : a --> c) (k : b --> d) (h' : c --> e) (k' : d --> f) :
  BinProductOfArrows C Pef Pcd h' k' ∘ BinProductOfArrows C Pcd Pab h k
  = BinProductOfArrows C Pef Pab (h' ∘ h) (k' ∘ k).
Proof.
apply: BinProductArrowsEq; rewrite assoc'.
- by rewrite !BinProductOfArrowsPr1 assoc BinProductOfArrowsPr1 assoc'.
- by rewrite !BinProductOfArrowsPr2 assoc BinProductOfArrowsPr2 assoc'.
Qed.

(** The key step was to push the projection through both arrows, one at a
    time, with [BinProductOfArrowsPr1]; reassociating in between is what the
    [assoc] and [assoc'] rewrites do. *)

(** *** Proposition 2.2.4: the product is unique up to isomorphism

    The book: if [a ⊗ b] with [qa], [qb] is another product, then
    [⟨qa, qb⟩ ∘ ⟨pa, pb⟩] and the identity both satisfy the universal property
    of [a × b] for [pa] and [pb], so they are equal; symmetrically for
    [a ⊗ b].

    Again the arrows are given as terms, and the equations are proved by
    comparing projections. *)

Definition BinProduct_z_iso {C : category} {a b : C} (P Q : BinProduct C a b) : z_iso P Q.
Proof.
exists (BinProductArrow C Q (BinProductPr1 C P) (BinProductPr2 C P)).
exists (BinProductArrow C P (BinProductPr1 C Q) (BinProductPr2 C Q)).
split.
- apply: BinProductArrowsEq; rewrite assoc' id_left.
  + by rewrite !BinProductPr1Commutes.
  + by rewrite !BinProductPr2Commutes.
- apply: BinProductArrowsEq; rewrite assoc' id_left.
  + by rewrite !BinProductPr1Commutes.
  + by rewrite !BinProductPr2Commutes.
Defined.

(** UniMath's version is [iso_between_BinProduct].

    A word on [Defined] here, since [ssreflect.md] says not to [rewrite]
    inside a proof that ends with [Defined].  The rewrites above happen only
    inside the proofs of the two equations, which are propositions; the two
    arrows were given by [exists] before any rewriting.  So the data still
    computes. *)

Lemma BinProduct_z_iso_mor {C : category} {a b : C} (P Q : BinProduct C a b) :
  z_iso_mor (BinProduct_z_iso P Q) = BinProductArrow C Q (BinProductPr1 C P) (BinProductPr2 C P).
Proof. exact: idpath. Qed.

(** *** Definition 2.2.5: Cartesian categories

    The book: [C] is Cartesian iff it has a terminal object and every pair of
    objects has a product.

    _Univalent remark: chosen structure._  "Has" can be read in two ways.  As
    a property, it is [hasBinProducts C]: for all [a] and [b], _merely_ there is
    a product, [∥ BinProduct C a b ∥].  As structure, it is [BinProducts C]: a
    function choosing a product for every pair.  The book uses the second
    reading as soon as it writes [a × b] as if it were an operation on objects,
    and the semantics of the λ-calculus (book chapter 8, [Part2/Lambda.v])
    needs it: the meaning of a pair type is computed from the chosen product.
    So in this tutorial a Cartesian category is a category with two pieces of
    structure, passed as separate arguments [T : Terminal C] and
    [P : BinProducts C]. *)

Lemma BinProducts_book (C : category) : BinProducts C = ∏ a b : C, BinProduct C a b.
Proof. exact: idpath. Qed.

Lemma hasBinProducts_book (C : category) :
  hasBinProducts C = ∏ a b : C, ∥ BinProduct C a b ∥.
Proof. exact: idpath. Qed.

(** Structure gives the property, by forgetting the choice. *)

Lemma BinProducts_hasBinProducts (C : category) : BinProducts C → hasBinProducts C.
Proof. by move=> P a b; exact: hinhpr. Qed.

(** The converse fails in general: from a mere existence one cannot extract a
    product.  A truncation [∥ X ∥] can be eliminated only into a proposition;
    [squash_to_prop h H k] does so, given [h : ∥ X ∥], a proof [H] that the goal
    is a proposition, and [k] from [X] to the goal.  In a univalent category
    [BinProduct C a b] _is_ a proposition, so the converse holds there: in a
    univalent category the property and the structure coincide.  Here [k] is
    the identity function [idfun], since the goal is [BinProduct C a b]
    itself. *)

Definition univalent_hasBinProducts_BinProducts (C : category) (HC : is_univalent C) :
  hasBinProducts C → BinProducts C :=
  λ H a b, squash_to_prop (H a b) (isaprop_BinProduct HC a b) (idfun _).

(** The same holds for terminal objects, with [hasTerminal] and
    [isaprop_Terminal].

    The book's examples of Cartesian categories are [Set], [Top], [Grp], and
    the category [EN] of numbered sets, whose product uses a recursive pairing
    of natural numbers.  We do [Set]. *)

(** *** Products in [HSET], by hand

    The product of [X] and [Y] in [HSET] is the set of pairs [(X × Y)%set],
    with [pr1] and [pr2] as projections and [λ z, (f z ,, g z)] as pairing.
    We build it with the equational constructor of Definition 2.2.1.  All three
    equations hold by computation, so each is [idpath]: (ia) and (ib) because
    [pr1 (f z ,, g z)] reduces to [f z], and (ii) because UniMath's pairs
    satisfy the η-law [(pr1 w ,, pr2 w) ≡ w] definitionally. *)

Definition HSET_BinProduct (X Y : hSet) : BinProduct HSET X Y :=
  @make_BinProduct_from_equations HSET X Y (X × Y)%set pr1 pr2
    (λ Z f g z, f z ,, g z)
    (λ Z f g, idpath _) (λ Z f g, idpath _) (λ Z h, idpath _).

Lemma HSET_BinProduct_arrow (X Y Z : hSet) (f : HSET⟦Z, X⟧) (g : HSET⟦Z, Y⟧) (z : Z) :
  BinProductArrow HSET (HSET_BinProduct X Y) f g z = (f z ,, g z).
Proof. exact: idpath. Qed.

(** UniMath's choice of products in [HSET] is [BinProductsHSET].  It has the
    same object and the same pairing. *)

Lemma BinProductsHSET_object (X Y : hSet) :
  BinProductObject HSET (BinProductsHSET X Y) = (X × Y)%set.
Proof. exact: idpath. Qed.

Lemma BinProductsHSET_arrow (X Y Z : hSet) (f : HSET⟦Z, X⟧) (g : HSET⟦Z, Y⟧) (z : Z) :
  BinProductArrow HSET (BinProductsHSET X Y) f g z = (f z ,, g z).
Proof. exact: idpath. Qed.

(** Are the two products equal?  One could compare them component by
    component.  But there is no need: [HSET] is univalent, so
    [BinProduct HSET X Y] is a proposition, and any two of its elements are
    equal.  [proofirrelevance] turns a proof of [isaprop T] into equality of
    any two elements of [T]. *)

Lemma HSET_BinProduct_eq (X Y : hSet) : HSET_BinProduct X Y = BinProductsHSET X Y.
Proof. exact: (proofirrelevance _ (isaprop_BinProduct is_univalent_HSET X Y)). Qed.

(** [HSET] is Cartesian, with chosen structure. *)

Definition HSET_Cartesian : Terminal HSET × BinProducts HSET :=
  make_dirprod TerminalHSET BinProductsHSET.

(** The book's exercises on products follow in the Exercises section:
    associativity and commutativity of the product up to isomorphism,
    [t × b ≅ b], and the product of isomorphisms.  Its exercise on arbitrary
    products is answered in UniMath by [CategoryTheory.Limits.Products], where
    [Product I C a] is the product of a family [a : I → C].  Finite products
    from binary ones and a terminal object are in
    [CategoryTheory.Limits.FinOrdProducts]. *)

(** *** Definition 2.2.6: coproducts

    The book: a coproduct of [a] and [b] is an object [a + b] with injections
    [qa : a → a + b] and [qb : b → a + b] such that for all [f : a → c] and
    [g : b → c] there is exactly one [h : a + b → c] with [h ∘ qa = f] and
    [h ∘ qb = g].  This is UniMath's [isBinCoproduct], and it is the product in
    the dual category, by computation. *)

Lemma isBinCoproduct_book (C : category) (a b co : C) (ia : a --> co) (ib : b --> co) :
  isBinCoproduct C a b co ia ib
  = ∏ (c : C) (f : a --> c) (g : b --> c), ∃! h : co --> c, (h ∘ ia = f) × (h ∘ ib = g).
Proof. exact: idpath. Qed.

Lemma isBinCoproduct_is_isBinProduct_op (C : category) (a b co : C)
    (ia : a --> co) (ib : b --> co) :
  isBinCoproduct C a b co ia ib = isBinProduct (op_cat C) a b co ia ib.
Proof. exact: idpath. Qed.

(** The interface is [BinCoproductIn1], [BinCoproductIn2], [BinCoproductArrow],
    [BinCoproductIn1Commutes], [BinCoproductIn2Commutes],
    [BinCoproductArrowUnique], [BinCoproductArrowsEq].  A small irregularity of
    the library: [BinCoproduct a b] takes the category implicitly, so we write
    [@BinCoproduct C a b] when it must be given.

    "By duality, the coproduct is unique up to isomorphism."  The same one-line
    argument as for terminal objects: a coproduct in [C] is a product in
    [op_cat C]. *)

Definition BinCoproduct_z_iso {C : category} {a b : C} (P Q : @BinCoproduct C a b) :
  z_iso P Q :=
  @opp_z_iso (op_cat C) _ _ (@BinProduct_z_iso (op_cat C) a b Q P).

(** *** Coproducts in [HSET]

    In [Set] the coproduct is the disjoint union: [setcoprod X Y], with
    injections [ii1] and [ii2], and copairing [sumofmaps f g], which sends
    [ii1 x] to [f x] and [ii2 y] to [g y].  Uniqueness is proved by
    extensionality and case analysis on the two kinds of elements; the
    intro pattern [-[x|y]] performs that case analysis.  The type ascriptions
    [(ii1 : HSET⟦X, setcoprod X Y⟧)] tell Rocq to read the injections as
    arrows of [HSET], so that [·] is composition in [HSET]. *)

Lemma HSET_copair_unique (X Y Z : hSet) (f : HSET⟦X, Z⟧) (g : HSET⟦Y, Z⟧)
    (h : HSET⟦setcoprod X Y, Z⟧) :
  ((ii1 : HSET⟦X, setcoprod X Y⟧) · h = f) × ((ii2 : HSET⟦Y, setcoprod X Y⟧) · h = g) →
  h = sumofmaps f g.
Proof.
move=> [e1 e2]; apply: funextfun => -[x|y].
- exact: (toforallpaths _ _ _ e1 x).
- exact: (toforallpaths _ _ _ e2 y).
Qed.

Definition HSET_isBinCoproduct (X Y : hSet) :
  isBinCoproduct HSET X Y (setcoprod X Y) ii1 ii2 :=
  λ Z f g,
    @unique_exists _ (λ h, ((ii1 : HSET⟦X, setcoprod X Y⟧) · h = f)
                           × ((ii2 : HSET⟦Y, setcoprod X Y⟧) · h = g))
      (sumofmaps f g) (make_dirprod (idpath f) (idpath g))
      (λ h, isapropdirprod _ _ (homset_property HSET _ _ _ _) (homset_property HSET _ _ _ _))
      (HSET_copair_unique X Y Z f g).

Definition HSET_BinCoproduct (X Y : hSet) : @BinCoproduct HSET X Y :=
  make_BinCoproduct HSET X Y (setcoprod X Y) ii1 ii2 (HSET_isBinCoproduct X Y).

Lemma HSET_BinCoproduct_arrow (X Y Z : hSet) (f : HSET⟦X, Z⟧) (g : HSET⟦Y, Z⟧) (x : X) :
  BinCoproductArrow (HSET_BinCoproduct X Y) f g (ii1 x) = f x.
Proof. exact: idpath. Qed.

(** UniMath's coproducts of sets are [BinCoproductsHSET], with the same
    object. *)

Lemma BinCoproductsHSET_object (X Y : hSet) :
  BinCoproductObject (BinCoproductsHSET X Y) = setcoprod X Y.
Proof. exact: idpath. Qed.

(** The book's other examples, in prose.  In a preorder viewed as a category
    the product of two elements is their greatest lower bound and the
    coproduct their least upper bound, when these exist.  In the category of
    complete partial orders with strict continuous maps the coproduct is the
    coalesced sum (the disjoint union with the two bottoms identified); with
    all continuous maps there is no coproduct.  Complete partial orders return
    in the next chapter, [Part1/Exponentials.v], as an example of a Cartesian
    closed category. *)

(** ** Summary

    - Initial and terminal objects are UniMath's [isInitial] and [isTerminal],
      on the nose ([isInitial_book], [isTerminal_book]); a terminal object of
      [C] is an initial object of [op_cat C] by computation.
    - Proposition 2.1.2 ([Initial_z_iso]) is proved directly, and 2.1.3
      ([Terminal_z_iso]) by duality in one term.
    - In [HSET]: the empty set is initial, a one-point set terminal, the
      terminal object is unique up to _equality_ ([HSET_Terminal_unique]).
    - New notions: [is_generator] and [has_enough_points] (2.1.4), in a
      constructive form with the truncated [∃]; [HSET] has enough points.
    - Products: the book's equational definition 2.2.1 is the constructor
      [make_BinProduct_from_equations]; its unique-existence definition 2.2.2
      is [isBinProduct] ([isBinProduct_book]); the equations of a UniMath
      product are [book_product_beta1], [book_product_beta2],
      [book_product_eta].
    - [f × g] is [BinProductOfArrows]; products are unique up to isomorphism
      ([BinProduct_z_iso]).
    - Cartesian structure is chosen ([Terminal C], [BinProducts C]); the
      truncated [hasBinProducts C] gives the structure back in univalent
      categories ([univalent_hasBinProducts_BinProducts]).
    - Products and coproducts of sets by hand ([HSET_BinProduct],
      [HSET_BinCoproduct]), equal to the library's by univalence.

    ** UniMath pointers

    - [CategoryTheory/Limits/Terminal.v], [Initial.v], [Zero.v].
    - [CategoryTheory/Limits/BinProducts.v]: besides the interface, the
      product functor [binproduct_functor], [BinProduct_assoc],
      [prod_swap], [terminal_binprod_unit_l_z].
    - [CategoryTheory/Limits/BinCoproducts.v], and [Limits/Opp.v] for the
      systematic translation between a structure and its dual.
    - [CategoryTheory/Limits/Products.v] for arbitrary products.
    - [CategoryTheory/Categories/HSET/Limits.v], [Colimits.v] and
      [Univalence.v] for the category of sets. *)

(** ** Exercises *)

(** **** Exercise: [is_z_isomorphism_opp] (recommended)

    The book (before 2.1.3): "the property to be an isomorphism is the dual of
    itself".  Show that an isomorphism in [C] is an isomorphism in [op_cat C].
    Since the inverse is data, end the proof with [Defined]. *)

Definition is_z_isomorphism_opp {C : category} {a b : C} (f : a --> b) :
  is_z_isomorphism f → @is_z_isomorphism (op_cat C) b a f.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [iscontr_isTerminal_HSET] (practice)

    "Any singleton set is terminal in Set."  A singleton is a contractible
    set.  Hint: [iscontrpr1] and [iscontr_uniqueness]. *)

Definition iscontr_isTerminal_HSET (X : hSet) (H : iscontr X) : isTerminal HSET X.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [is_generator_z_iso] (practice)

    Being a generator is invariant under isomorphism. *)

Lemma is_generator_z_iso {C : category} {t t' : C} (i : z_iso t t') :
  is_generator t → is_generator t'.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [has_enough_points_Terminal] (practice)

    If a category has enough points, then _every_ terminal object is a
    generator.  You will need to open the truncated existential with
    [squash_to_prop]: the goal is a proposition by [isaprop_is_generator].
    Then combine [Terminal_z_iso] with the previous exercise. *)

Lemma has_enough_points_Terminal {C : category} (T : Terminal C) :
  has_enough_points C → is_generator (TerminalObject T).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [book_product_arrows_pair] (recommended)

    The book's exercise after Definition 2.2.3:
    [(f × g) ∘ ⟨h, k⟩ = ⟨f ∘ h, g ∘ k⟩].  Use the idiom of
    [book_pair_natural].  UniMath: [postcompWithBinProductArrow]. *)

Lemma book_product_arrows_pair {C : category} {a b c d e : C}
    (Pab : BinProduct C a b) (Pcd : BinProduct C c d)
    (f : a --> c) (g : b --> d) (h : e --> a) (k : e --> b) :
  BinProductOfArrows C Pcd Pab f g ∘ BinProductArrow C Pab h k
  = BinProductArrow C Pcd (f ∘ h) (g ∘ k).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [BinProductOfArrows_z_iso] (recommended)

    The book's exercise after 2.2.4, part 1: [a ≅ a'] and [b ≅ b'] imply
    [a × b ≅ a' × b'].  Give the two arrows with [exists], as in
    [BinProduct_z_iso].  UniMath: [binproduct_of_z_iso]. *)

Definition BinProductOfArrows_z_iso {C : category} {a a' b b' : C}
    (P : BinProduct C a b) (P' : BinProduct C a' b') (f : z_iso a a') (g : z_iso b b') :
  z_iso P P'.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [BinProduct_swap_z_iso] (recommended)

    Part 2 of the same exercise: [a × b ≅ b × a].  UniMath: [prod_swap] and
    [prod_swap_swap]. *)

Definition BinProduct_swap_z_iso {C : category} {a b : C}
    (P : BinProduct C a b) (Q : BinProduct C b a) : z_iso P Q.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [terminal_BinProduct_z_iso] (practice)

    The book's exercise 3 after Definition 2.2.5: [t × b ≅ b].  Hint: the
    composite [BinProductArrow ... (TerminalArrow T b) (identity b) · p2] is
    the identity because both its projections are; for the first projection use
    [TerminalArrowEq].  UniMath: [terminal_binprod_unit_l_z]. *)

Definition terminal_BinProduct_z_iso {C : category} (T : Terminal C) {b : C}
    (P : BinProduct C T b) : z_iso P b.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [book_product_assoc] (practice)

    The product is associative up to isomorphism:
    [a × (b × c) ≅ (a × b) × c], here for a chosen product structure.
    UniMath: [BinProduct_assoc]. *)

Definition book_product_assoc {C : category} (P : BinProducts C) (a b c : C) :
  z_iso (P a (P b c)) (P (P a b) c).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [book_coproduct_eta] (practice)

    The dual of [book_product_eta]: [[h ∘ qa, h ∘ qb] = h].  Prove it in one
    line, by applying [book_product_eta] in [op_cat C]. *)

Lemma book_coproduct_eta {C : category} {a b c : C} (Q : @BinCoproduct C a b) (h : Q --> c) :
  BinCoproductArrow Q (h ∘ BinCoproductIn1 Q) (h ∘ BinCoproductIn2 Q) = h.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [is_generator_LEM] (stretch)

    Assuming the law of excluded middle, our [is_generator] agrees with the
    book's formulation.  UniMath's [LEM] is not an axiom but a proposition you
    may assume: [LEM = ∀ P : hProp, P ⨿ ¬ P].  Hints: an equation of arrows
    becomes an [hProp] with [make_hProp (f = g) (homset_property C _ _ f g)];
    the truncated existential [∃ h, ...] is itself an [hProp]; and from
    [¬ ¬ P] one gets [P] by case analysis on [lem P]. *)

Lemma is_generator_LEM (lem : LEM) {C : category} (t : C) :
  is_generator t
  <-> (∏ (a b : C) (f g : a --> b), f != g → ∃ h : t --> a, h · f != h · g).
Proof.
(* FILL IN HERE *)
Admitted.
