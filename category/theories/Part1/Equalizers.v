(** * Equalizers and pullbacks

    Book: section 2.5 (Definitions 2.5.1 and 2.5.4, Propositions 2.5.2,
    2.5.3, 2.5.5, 2.5.6, 2.5.8, the Pullback Lemma 2.5.7).

    UniMath: [CategoryTheory.Limits.Equalizers],
    [CategoryTheory.Limits.Pullbacks],
    [CategoryTheory.Limits.PullbackConstructions],
    [CategoryTheory.Limits.Coequalizers], [CategoryTheory.Limits.Pushouts],
    [CategoryTheory.Categories.HSET.Limits]. *)

(** ** Introduction

    Products (chapter [Part1/Products.v]) put two objects side by side.
    This chapter is about the two constructions that cut an object down:
    the equalizer of two parallel arrows, which in sets is the subset on
    which two functions agree, and the pullback of two arrows with a
    common target, which in sets is the set of pairs on which two
    functions agree.  Together with a terminal object they give every
    finite limit (chapter [Part1/Limits.v]), and they are the raw material
    of the next sections of the book: partial maps are spans whose left
    leg is monic and are composed by pullback (section 2.6), and a
    subobject classifier is defined by a pullback square (section 2.7).
    In logic, pulling back a subobject along an arrow is substitution
    into a predicate, a reading that comes back with the indexed
    categories of chapter 7.

    On the way the chapter meets three things that univalent foundations
    make visible.  The "subset where [f] and [g] agree" is a subtype only
    because equality of elements of a set is a proposition.  "The"
    equalizer is a piece of chosen data, and it is really unique only in
    a univalent category.  And a universal property, stated with [∃!],
    hands us the mediating arrow as data that can be computed with. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Core.Univalence.
Require Import UniMath.CategoryTheory.opp_precat.
Require Import UniMath.CategoryTheory.Monics.
Require Import UniMath.CategoryTheory.Epis.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Limits.Equalizers.
Require Import UniMath.CategoryTheory.Limits.Coequalizers.
Require Import UniMath.CategoryTheory.Limits.Pullbacks.
Require Import UniMath.CategoryTheory.Limits.Pushouts.
Require Import UniMath.CategoryTheory.Limits.PullbackConstructions.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Limits.
Require Import CTS.Prelude.

Local Open Scope cat.

(** ** Definition 2.5.1: equalizers

    The book starts in [Set].  For two parallel functions [f g : A → B]
    the subset [E = {x ∈ A | f x = g x}] comes with its inclusion
    [i : E → A], which satisfies [f ∘ i = g ∘ i].  It is the largest such
    subset: any function [h : C → A] with [f ∘ h = g ∘ h] lands in [E],
    so it factors through [i], and in exactly one way.  The categorical
    definition keeps only this factorization property.

    Definition 2.5.1.  Given [f, g ∈ C[a,b]], an equalizer of [f] and
    [g] is a pair [(e, i ∈ C[e,a])] such that
    - (i) [f ∘ i = g ∘ i], and
    - (ii) for every [h ∈ C[c,a]], [f ∘ h = g ∘ h] implies that there is
      a unique [k ∈ C[c,e]] with [i ∘ k = h].

    UniMath splits this into a property and a structure, as it does for
    products.  The property is [isEqualizer f g i H]: it takes the arrow
    [i] together with a proof [H] of condition (i), and says (ii).  We
    write the book's side of the equation with [∘], which Rocq accepts as
    input and prints back in diagrammatic order, [i · f]. *)

Lemma isEqualizer_book {C : category} {e a b : C} (f g : a --> b) (i : e --> a)
  (H : f ∘ i = g ∘ i) :
  isEqualizer f g i H
  = ∏ (c : C) (h : c --> a), f ∘ h = g ∘ h → ∃! k : c --> e, i ∘ k = h.
Proof. exact: idpath. Qed.

(** The proof is [idpath]: the two sides are the same term once the
    notations are unfolded, so UniMath's definition is the book's on the
    nose.  Three remarks on its shape.

    First, [∃! k, P k] is not a proposition-valued "there is exactly
    one".  It is [iscontr (∑ k, P k)], the statement that the type of
    pairs [(k, proof of P k)] is contractible: it has a centre, and every
    element is equal to the centre.  The centre is a pair whose first
    component is the factorization [k] itself.  So a proof of
    [isEqualizer] is a function that computes the factorization; nothing
    is lost by stating uniqueness, and nothing has to be chosen later.

    Second, [isEqualizer] takes the proof [H] of [f ∘ i = g ∘ i] as an
    argument although the right-hand side above does not mention it.  It
    is there so that the statement of the property is only made about
    arrows that do equalize.  Since arrows form a set, any two proofs of
    [f ∘ i = g ∘ i] are equal, and the choice of [H] never matters
    ([isEqualizer_path] in the library transports the property from one
    proof to another).

    Third, the property is a proposition, which is what one expects of
    "being an equalizer". *)

Lemma isaprop_isEqualizer_check {C : category} {e a b : C} (f g : a --> b) (i : e --> a)
  (H : i · f = i · g) : isaprop (isEqualizer f g i H).
Proof. exact: isaprop_isEqualizer. Qed.

(** The structure [Equalizer f g] packs an object, an arrow into [a], the
    equation and the property into one iterated Σ-type, built with
    [make_Equalizer] and taken apart with accessors. *)

Lemma Equalizer_book {C : category} {a b : C} (f g : a --> b) :
  Equalizer f g
  = ∑ ei : (∑ e : C, e --> a), ∑ H : f ∘ pr2 ei = g ∘ pr2 ei, isEqualizer f g (pr2 ei) H.
Proof. exact: idpath. Qed.

(** The accessors, for [E : Equalizer f g]:
    - [EqualizerObject E] is the object [e]; it is a coercion, so [E]
      can be written where an object is expected;
    - [EqualizerArrow E : E --> a] is [i];
    - [EqualizerEqAr E] is condition (i);
    - [EqualizerIn E c h H : c --> E] is the factorization [k] of an [h]
      with [H : h · f = h · g];
    - [EqualizerCommutes E c h H] says [EqualizerIn E c h H · EqualizerArrow E = h];
    - [EqualizerInsEq E k k'] says that two arrows into [E] are equal as
      soon as their composites with [EqualizerArrow E] are.

    The plural [Equalizers C] is "every pair of parallel arrows has a
    chosen equalizer"; the truncated [hasEqualizers C] says only that an
    equalizer exists for every pair. *)

(** *** Remark: "the" equalizer

    The book speaks of "the" equalizer, meaning one determined up to a
    unique isomorphism.  [Equalizer f g] is a type of structures, and two
    of its elements can have different objects.  The library builds the
    comparison isomorphism, [z_iso_from_Equalizer_to_Equalizer].  In a
    univalent category ([is_univalent C]: the canonical map from
    equalities [a = b] of objects to isomorphisms [z_iso a b] is an
    equivalence, so isomorphic objects are equal), the type
    [Equalizer f g] is a proposition ([isaprop_Equalizer]): there is at
    most one equalizer, and then "the" equalizer is literally correct. *)

Lemma isaprop_Equalizer_check {C : category} (HC : is_univalent C) {a b : C} (f g : a --> b) :
  isaprop (Equalizer f g).
Proof. exact: isaprop_Equalizer. Qed.

(** ** Proposition 2.5.2: every equalizer is monic

    The book's proof: if [i ∘ j = i ∘ l], then [i ∘ j] equalizes [f] and
    [g], and both [j] and [l] are factorizations of it through [i]; by
    uniqueness [j = l].

    In UniMath, "both are factorizations, so they are equal" is one
    lemma about contractible types.  [proofirrelevancecontr] says that
    any two elements of a contractible type are equal.  Applied to the
    contractible type of factorizations, it identifies the pair [(j, _)]
    with the pair [(l, _)]; applying [pr1] to both sides, written
    [maponpaths pr1], gives [j = l].  We state the proposition for any
    arrow with the equalizer property, not only for the [EqualizerArrow]
    of a packed structure. *)

Lemma isEqualizer_isMonic {C : category} {e a b : C} {f g : a --> b} {i : e --> a}
  {H : i · f = i · g} (E : isEqualizer f g i H) : isMonic i.
Proof.
move=> c j l e_ji.
have Hj : (j · i) · f = (j · i) · g by rewrite !assoc' H.
have pairs_eq := proofirrelevancecontr (E c (j · i) Hj) (j ,, idpath _) (l ,, ! e_ji).
exact: (maponpaths pr1 pairs_eq).
Qed.

(** The proof names the hypotheses ([move=>]), derives that [j · i]
    equalizes with a [have] closed by rewriting ([rewrite !assoc']
    reassociates every composite to the right, which exposes [i · f] and
    [i · g], and [H] then turns one into the other), and then compares
    two elements of the contractible type
    [∑ k, k · i = j · i]: the pair [(j, idpath)] and the pair [(l, ! e_ji)],
    where [! e_ji] is the inverse of the path [e_ji : j · i = l · i].
    UniMath states the same fact for packed equalizers as
    [EqualizerArrowisMonic]. *)

Lemma EqualizerArrow_isMonic {C : category} {a b : C} {f g : a --> b} (E : Equalizer f g) :
  isMonic (EqualizerArrow E).
Proof. exact: (isEqualizer_isMonic (isEqualizer_Equalizer E)). Qed.

(** ** Proposition 2.5.3: every epic equalizer is iso

    Let [i : e → a] equalize [f, g : a → b] and be epic.  From
    [f ∘ i = g ∘ i] and epicity, [f = g].  Then [id_a] equalizes [f] and
    [g], so it factors as [i ∘ h] for a unique [h : a → e].  Finally
    [i ∘ h ∘ i = i = i ∘ id_e], and since [i] is monic (2.5.2),
    [h ∘ i = id_e].

    The conclusion "[i] is iso" is the type [is_z_isomorphism i] of
    chapter [Part1/Morphisms.v]: an inverse together with the two
    equations.  The inverse is data, so we follow the convention of
    [docs/ssreflect.md]: the arrow is defined by a term, transparently,
    and only the equations, which are propositions, are proved by
    tactics and closed with [Qed]. *)

Section EpicEqualizer.
Context {C : category} {e a b : C} {f g : a --> b} {i : e --> a} {H : i · f = i · g}.
Context (E : isEqualizer f g i H) (i_epi : isEpi i).

Lemma epic_equalizer_eq : f = g.
Proof. exact: i_epi _ _ _ H. Qed.

Lemma epic_equalizer_id_eq : identity a · f = identity a · g.
Proof. by rewrite !id_left epic_equalizer_eq. Qed.

(** [iscontrpr1] takes the centre of a contractible type.  Here the
    centre is a pair (factorization, equation), and its first component
    is the inverse we want. *)

Definition epic_equalizer_inv : a --> e :=
  pr1 (iscontrpr1 (E a (identity a) epic_equalizer_id_eq)).

Lemma epic_equalizer_inv_after : epic_equalizer_inv · i = identity a.
Proof. exact: (pr2 (iscontrpr1 (E a (identity a) epic_equalizer_id_eq))). Qed.

Lemma epic_equalizer_after_inv : i · epic_equalizer_inv = identity e.
Proof.
apply: (isEqualizer_isMonic E).
by rewrite assoc' epic_equalizer_inv_after id_left id_right.
Qed.

Definition epic_equalizer_is_z_iso : is_z_isomorphism i :=
  make_is_z_isomorphism i epic_equalizer_inv
    (make_dirprod epic_equalizer_after_inv epic_equalizer_inv_after).

End EpicEqualizer.

(** The key step is the last lemma: monicity turns the equation
    [(i · h) · i = identity e · i] into [i · h = identity e].  The
    library's [z_iso_Equalizer_of_same_map] proves the variant that
    starts from [f = g] directly. *)

(** ** Example: equalizers in [HSET]

    The running example is the category [HSET] of sets.  Its objects are
    elements of [hSet], pairs of a type and a proof that the type is a
    set (its equality types are propositions); its arrows
    [HSET⟦X, Y⟧] are the functions [X → Y], composed by [(h · f) x = f (h x)].

    The equalizer of [f, g : X → Y] is the book's subset
    [{x ∈ X | f x = g x}].  In type theory a subset of [X] is given by a
    predicate, and its elements are pairs: an [x] together with a proof
    that [x] satisfies the predicate.  So the carrier is the Σ-type
    [∑ x : X, f x = g x]. *)

(** *** Remark: why this is a subset

    In ordinary Rocq one would not think twice about this carrier.  In
    univalent foundations the Σ-type [∑ x : X, P x] is a subtype of [X]
    (two of its elements are equal as soon as their first components
    are) only when every [P x] is a proposition.  Here [P x] is the
    identity type [f x = g x] in [Y], and it is a proposition precisely
    because [Y] is a set.  If [Y] were an arbitrary type, a point [x]
    could satisfy [f x = g x] "in several ways", and the Σ-type would
    contain several copies of [x]: it would be a space of solutions, not
    a subset.  The objects of [HSET] are sets for exactly this kind of
    reason.

    The set-ness of the carrier is a proposition and is proved first. *)

Section EqualizerHSET.
Context {X Y : hSet} (f g : HSET⟦X, Y⟧).

Lemma isaset_equalizer_set : isaset (∑ x : X, f x = g x).
Proof.
apply: isaset_total2; first exact: setproperty.
by move=> x; apply: isasetaprop; exact: setproperty.
Qed.

(** [isaset_total2] reduces the set-ness of a Σ-type to that of its base
    and of its fibres, so it leaves two subgoals; the SSReflect tactical
    [first] applies a tactic to the first of them only.  [isasetaprop]
    says that a proposition is a set, and [setproperty Y (f x) (g x)] is
    the proof that [f x = g x] is a proposition. *)

Definition equalizer_set : hSet := make_hSet (∑ x : X, f x = g x) isaset_equalizer_set.

Definition equalizer_incl : HSET⟦equalizer_set, X⟧ := λ p, pr1 p.

(** Two functions are equal when they agree at every point: this is
    function extensionality, available in UniMath as [funextsec] (and
    [funextfun] for non-dependent functions).  Its converse,
    [eqtohomot], turns an equation between functions into a pointwise
    one. *)

Lemma equalizer_incl_eq : equalizer_incl · f = equalizer_incl · g.
Proof. by apply: funextsec => p; exact: (pr2 p). Qed.

(** The factorization of [h : W → X] with [h · f = h · g] sends [w] to
    the pair of [h w] and the pointwise instance of the equation.  It is
    data, so it is a term. *)

Definition equalizer_set_in {W : hSet} (h : HSET⟦W, X⟧) (Hh : h · f = h · g) :
  HSET⟦W, equalizer_set⟧ :=
  λ w, (h w ,, eqtohomot Hh w).

Lemma equalizer_set_in_commutes {W : hSet} (h : HSET⟦W, X⟧) (Hh : h · f = h · g) :
  equalizer_set_in h Hh · equalizer_incl = h.
Proof. exact: idpath. Qed.

(** Uniqueness: an element of [equalizer_set] is determined by its first
    component, because the second lives in a proposition.  [subtypePath]
    is that principle: to prove [s = s'] in [∑ x, P x] with every [P x] a
    proposition, it suffices to prove [pr1 s = pr1 s']. *)

Lemma equalizer_set_in_unique {W : hSet} (h : HSET⟦W, X⟧) (Hh : h · f = h · g)
  (k : HSET⟦W, equalizer_set⟧) (Hk : k · equalizer_incl = h) :
  k = equalizer_set_in h Hh.
Proof.
apply: funextsec => w.
apply: subtypePath; first by move=> x; exact: setproperty.
exact: (eqtohomot Hk w).
Qed.

(** [unique_exists] assembles a proof of [∃! k, P k] from a witness, the
    proof that it works, the proof that [P] is a proposition, and
    uniqueness.  With UniMath's [use] the last three become subgoals.
    The proof ends with [Defined] so that the witness stays visible. *)

Definition equalizer_set_isEqualizer :
  isEqualizer f g equalizer_incl equalizer_incl_eq.
Proof.
move=> W h Hh.
use (unique_exists (equalizer_set_in h Hh)).
- exact: equalizer_set_in_commutes.
- by move=> k; exact: homset_property.
- exact: equalizer_set_in_unique.
Defined.

Definition Equalizer_HSET : Equalizer f g :=
  make_Equalizer f g equalizer_incl equalizer_incl_eq equalizer_set_isEqualizer.

(** Because everything above is transparent, the factorization computes:
    [EqualizerIn] applied to our equalizer reduces to the function we
    wrote. *)

Lemma Equalizer_HSET_in_computes {W : hSet} (h : HSET⟦W, X⟧) (Hh : h · f = h · g) :
  EqualizerIn Equalizer_HSET W h Hh = λ w, (h w ,, eqtohomot Hh w).
Proof. exact: idpath. Qed.

End EqualizerHSET.

(** UniMath has the same construction as [Equalizers_in_HSET], with the
    proof of the equation [f x = g x] packed as an [hProp]. *)

(** ** Definition 2.5.4: pullbacks

    Given [f : b → a] and [g : c → a] with common target, the pullback of
    [(f, g)] is an object [b ×_a c] with arrows [p : b ×_a c → b] and
    [q : b ×_a c → c] such that
    - [f ∘ p = g ∘ q], and
    - for every [(d, h : d → b, k : d → c)] with [f ∘ h = g ∘ k] there is
      a unique [<h,k>_a : d → b ×_a c] with [p ∘ <h,k>_a = h] and
      [q ∘ <h,k>_a = k].
<<
      d ----------- k ----------+
      |  .                      |
      |    . <h,k>_a            |
      h      .                  v
      |       b×_a c ---q-----> c
      |         |               |
      |         p               g
      v         v               v
      +-------> b -----f------> a
>>
    UniMath's [isPullback] takes [f], [g], the projections and the proof
    [H] of the square; all but [H] are implicit, since they can be read
    off the type of [H]. *)

Lemma isPullback_book {C : category} {a b c d : C} (f : b --> a) (g : c --> a)
  (p : d --> b) (q : d --> c) (H : f ∘ p = g ∘ q) :
  isPullback H
  = ∏ (e : C) (h : e --> b) (k : e --> c), f ∘ h = g ∘ k →
      ∃! hk : e --> d, (p ∘ hk = h) × (q ∘ hk = k).
Proof. exact: idpath. Qed.

(** As for equalizers, the structure [Pullback f g] packs the object,
    the two projections, the square and the property: *)

Lemma Pullback_book {C : category} {a b c : C} (f : b --> a) (g : c --> a) :
  Pullback f g
  = ∑ pq : (∑ d : C, (d --> b) × (d --> c)),
      ∑ H : f ∘ pr1 (pr2 pq) = g ∘ pr2 (pr2 pq), isPullback H.
Proof. exact: idpath. Qed.

(** For [P : Pullback f g] the accessors are [PullbackObject P] (a
    coercion), [PullbackPr1 P] for [p], [PullbackPr2 P] for [q],
    [PullbackSqrCommutes P] for the square, [PullbackArrow P e h k H]
    for the book's [<h,k>_a], with the equations
    [PullbackArrow_PullbackPr1] and [PullbackArrow_PullbackPr2], and
    [MorphismsIntoPullbackEqual] for uniqueness.

    The book apologizes for the notation [b ×_a c], which hides the
    arrows [f] and [g].  The formal notation cannot hide them: the type
    [Pullback f g] is indexed by the two arrows, not by the object [a].
    And, as for equalizers, a pullback is a chosen structure: in a
    univalent category [Pullbacks C] is a proposition
    ([isaprop_Pullbacks]), otherwise only the comparison isomorphism
    [z_iso_from_Pullback_to_Pullback] is available. *)

(** ** Example: pullbacks in [HSET] as fibred products

    In [Set] the pullback of [f : B → A] and [g : C → A] is
    [{(x, y) | x ∈ B, y ∈ C, f x = g y}] with the two projections.  The
    same remark as for equalizers applies: the condition [f x = g y] is
    a proposition because [A] is a set, so this is a subset of [B × C].
    We build the object and the square here; the universal property is
    an exercise, on the model of [equalizer_set_isEqualizer]. *)

Section FibredProduct.
Context {A B C' : hSet} (f : HSET⟦B, A⟧) (g : HSET⟦C', A⟧).

Lemma isaset_fibred_product : isaset (∑ xy : B × C', f (pr1 xy) = g (pr2 xy)).
Proof.
apply: isaset_total2; first by apply: isasetdirprod; exact: setproperty.
by move=> xy; apply: isasetaprop; exact: setproperty.
Qed.

Definition fibred_product : hSet :=
  make_hSet (∑ xy : B × C', f (pr1 xy) = g (pr2 xy)) isaset_fibred_product.

Definition fibred_pr1 : HSET⟦fibred_product, B⟧ := λ p, pr1 (pr1 p).
Definition fibred_pr2 : HSET⟦fibred_product, C'⟧ := λ p, pr2 (pr1 p).

Lemma fibred_product_sqr : fibred_pr1 · f = fibred_pr2 · g.
Proof. by apply: funextsec => p; exact: (pr2 p). Qed.

(** UniMath's pullbacks in [HSET], [PullbacksHSET], use the same carrier,
    on the nose: *)

Lemma PullbacksHSET_carrier :
  pr1hSet (PullbackObject (PullbacksHSET A B C' f g))
  = ∑ xy : B × C', f (pr1 xy) = g (pr2 xy).
Proof. exact: idpath. Qed.

End FibredProduct.

(** ** Proposition 2.5.5: products from pullbacks

    The book numbers the next four results 2.6.5 to 2.6.8; they belong
    to section 2.5 and we call them 2.5.5 to 2.5.8.

    Let [t] be terminal and write [!a] for the unique arrow [a → t].  The
    pullback of [!a] and [!b] is a product of [a] and [b].  The proof is
    almost nothing: the condition [!a ∘ h = !b ∘ k] holds for every pair
    [(h, k)], because both sides are arrows into a terminal object, and
    once this condition is discharged the universal property of the
    pullback is word for word that of the product (chapter
    [Part1/Products.v]: [isBinProduct C a b p p1 p2] says
    [∏ c f g, ∃! h, (h · p1 = f) × (h · p2 = g)]). *)

Section ProductsFromPullbacks.
Context {C : category} (T : Terminal C) {a b : C}.
Context (P : Pullback (TerminalArrow T a) (TerminalArrow T b)).

Lemma Pullback_Terminal_isBinProduct : isBinProduct C a b P (PullbackPr1 P) (PullbackPr2 P).
Proof.
move=> c h k.
exact: (isPullback_Pullback P c h k (TerminalArrowEq _ _)).
Qed.

Definition BinProduct_from_Pullback : BinProduct C a b :=
  make_BinProduct C a b P (PullbackPr1 P) (PullbackPr2 P) Pullback_Terminal_isBinProduct.

End ProductsFromPullbacks.

(** [TerminalArrowEq] says that any two arrows into a terminal object
    are equal.  The library's version of the proposition is
    [BinProductsFromPullbacks], from [Pullbacks C] and [Terminal C]. *)

(** ** Proposition 2.5.6: equalizers from pullbacks

    A category with pullbacks and a terminal object has equalizers.  The
    book takes the pullback of [<f, id_a>] and [<g, id_a>] (arrows
    [a → b × a], the product being obtained by 2.5.5) and shows that
    either projection is an equalizer of [f] and [g].  UniMath's
    construction, in [CategoryTheory.Limits.PullbackConstructions], pulls
    back the diagonal [b → b × b] along [<f, g> : a → b × b]; the idea is
    the same.  The book's version is left as an exercise. *)

Definition Equalizers_from_Pullbacks_Terminal {C : category} (PB : Pullbacks C)
  (T : Terminal C) : Equalizers C :=
  equalizers_from_pullbacks_terminal PB T.

(** In the other direction, products and equalizers give pullbacks:
    the pullback of [f] and [g] is the equalizer of [f ∘ π1] and
    [g ∘ π2] on [b × c] ([Pullbacks_from_Equalizers_BinProducts]).  This
    is the construction we used for [fibred_product] in [HSET]: the
    subset of the product where two functions agree. *)

Definition Pullbacks_from_Equalizers_Products {C : category} (P : BinProducts C)
  (E : Equalizers C) : Pullbacks C :=
  Pullbacks_from_Equalizers_BinProducts C P E.

(** ** Lemma 2.5.7: the Pullback Lemma

    Consider a commutative diagram of two adjacent squares:
<<
        x ---j---> e ---k---> c
        |          |          |
        m          h          g
        v          v          v
        d ---i---> b ---f---> a
>>
    with left square [Hl : m · i = j · h] and right square
    [Hr : h · f = k · g].  Then
    - (i) if both squares are pullbacks, so is the outer rectangle;
    - (ii) if the outer rectangle and the right square are pullbacks, so
      is the left square.

    The outer rectangle commutes by [glueSquares Hr Hl], a proof of
    [m · (i · f) = (j · k) · g].  The book leaves the lemma as an
    exercise; UniMath proves both parts, as [isPullbackGluedSquare] and
    [isPullback_two_pullback].  We state them in the book's form. *)

Section PullbackLemma.
Context {C : category} {a b c d e x : C}.
Context {f : b --> a} {g : c --> a} {h : e --> b} {k : e --> c}.
Context {i : d --> b} {j : x --> e} {m : x --> d}.
Context (Hr : h · f = k · g) (Hl : m · i = j · h).

Lemma book_pullback_lemma_i :
  isPullback Hr → isPullback Hl → isPullback (glueSquares Hr Hl).
Proof. by move=> Pr Pl; exact: (isPullbackGluedSquare Pr Pl). Qed.

Lemma book_pullback_lemma_ii :
  isPullback Hr → isPullback (glueSquares Hr Hl) → isPullback Hl.
Proof. by move=> Pr Po; exact: (isPullback_two_pullback _ _ _ _ _ Hr Pr Hl Po). Qed.

End PullbackLemma.

(** In part (i) the mediating arrow into [x] is built in two steps:
    first into [e] with the right square, then into [x] with the left
    one.  Part (ii) is the converse direction that one uses most: to
    show a square is a pullback, paste it to a known pullback and check
    the rectangle. *)

(** ** Proposition 2.5.8: monics are stable under pullback

    If the square [f ∘ p = g ∘ q] is a pullback and [g] is monic, then
    [p] is monic.  The book leaves this as an exercise and so do we
    (Exercise [pullback_isMonic] below); the library's version is
    [MonicPullbackisMonic'].

    The proposition is what makes the following generalization of
    inverse images work.  In [Set], if [m : C ↪ B] is the inclusion of a
    subset and [f : A → B], the pullback of [m] along [f] is
    [f⁻¹(C) = {x | f x ∈ C}] with its inclusion into [A].  In general,
    the inverse image of a monic [g : c → b] along [f : a → b] is the
    subobject of [a] obtained by pulling back [g] along [f], when this
    pullback exists; 2.5.8 says that it is again a monic.  The library
    lemma [hfiber_is_pullback] treats the case where [C] is a single
    point [y]: the pullback is the fibre [hfiber f y]. *)

(** ** Coequalizers and pushouts, by duality

    A coequalizer of [f, g : a → b] is a pair [(e, i ∈ C[b,e])] with
    [i ∘ f = i ∘ g] through which every [h] with [h ∘ f = h ∘ g] factors
    uniquely; a pushout is a pullback with all arrows reversed.  UniMath
    defines both directly, in [CategoryTheory.Limits.Coequalizers] and
    [CategoryTheory.Limits.Pushouts]: *)

Lemma isCoequalizer_book {C : category} {a b e : C} (f g : a --> b) (i : b --> e)
  (H : i ∘ f = i ∘ g) :
  isCoequalizer f g i H
  = ∏ (c : C) (h : b --> c), h ∘ f = h ∘ g → ∃! k : e --> c, k ∘ i = h.
Proof. exact: idpath. Qed.

(** Duality is again a matter of computation: a coequalizer in [C] is an
    equalizer in the dual category [op_cat C], and a pushout is a
    pullback there, both by [idpath].  This is why the book can say "by
    duality" and why we can transfer proofs with a one-line [exact:]. *)

Lemma isCoequalizer_is_isEqualizer_op {C : category} {a b e : C} (f g : a --> b)
  (i : b --> e) (H : f · i = g · i) :
  isCoequalizer f g i H = @isEqualizer (op_cat C) e b a f g i H.
Proof. exact: idpath. Qed.

Lemma isPushout_is_isPullback_op {C : category} {a b c d : C} (f : a --> b) (g : a --> c)
  (i1 : b --> d) (i2 : c --> d) (H : f · i1 = g · i2) :
  isPushout f g i1 i2 H = @isPullback (op_cat C) a b c d f g i1 i2 H.
Proof. exact: idpath. Qed.

(** ** Summary

    - Definition 2.5.1: [isEqualizer] and [Equalizer] are the book's
      equalizers on the nose ([isEqualizer_book], [Equalizer_book]).
    - Proposition 2.5.2: [isEqualizer_isMonic], by contractibility of
      the type of factorizations.
    - Proposition 2.5.3: [epic_equalizer_is_z_iso], with the inverse as
      transparent data.
    - Equalizers in [HSET], built by hand: [equalizer_set],
      [Equalizer_HSET]; the mediating map computes
      ([Equalizer_HSET_in_computes]).
    - Definition 2.5.4: [isPullback_book], [Pullback_book]; the fibred
      product [fibred_product] in [HSET].
    - Propositions 2.5.5 and 2.5.6: [Pullback_Terminal_isBinProduct]
      (proved), [Equalizers_from_Pullbacks_Terminal] and
      [Pullbacks_from_Equalizers_Products] (from the library).
    - Lemma 2.5.7: [book_pullback_lemma_i], [book_pullback_lemma_ii].
    - Coequalizers and pushouts are equalizers and pullbacks in
      [op_cat C], by [idpath].
    - Univalent remarks: a Σ-type over a set-valued equation is a subset;
      equalizers and pullbacks are chosen structure, unique up to
      equality only in a univalent category.

    ** UniMath pointers

    - [CategoryTheory/Limits/Equalizers.v]: the alternative universal
      property [isEqualizer'] (precomposition is an equivalence),
      equalizers of isomorphisms and of retracts.
    - [CategoryTheory/Limits/Pullbacks.v]: symmetry
      ([is_symmetric_isPullback]), pullbacks of isomorphisms, pullbacks
      in functor categories ([FunctorcategoryPullbacks]), and the
      preservation of pullbacks by fully faithful, essentially
      surjective functors.
    - [CategoryTheory/Limits/PullbackConstructions.v]: the constructions
      of 2.5.6.
    - [CategoryTheory/Limits/Opp.v]: the transfer of all these notions
      between [C] and its dual.
    - Chapter [Part1/Limits.v] shows equalizers and pullbacks as limits
      of diagrams of a particular shape. *)

(** ** Exercises *)

(** **** Exercise: [identity_isEqualizer] (practice)

    The identity of [a] is an equalizer of an arrow with itself.  (Compare
    [identity_asEqualizer] in the library.) *)

Lemma identity_isEqualizer {C : category} {a b : C} (f : a --> b) :
  isEqualizer f f (identity a) (idpath _).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [isCoequalizer_isEpi] (practice)

    Every coequalizer is epic.  Prove it by duality from
    [isEqualizer_isMonic], in one line, using
    [isCoequalizer_is_isEqualizer_op] as a guide to the arguments. *)

Lemma isCoequalizer_isEpi {C : category} {a b e : C} {f g : a --> b} {i : b --> e}
  {H : f · i = g · i} (E : isCoequalizer f g i H) : isEpi i.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [HSET_equalizer_point] (recommended)

    The book's argument at the start of section 2.5: in [HSET], an
    equalizer contains every point on which [f] and [g] agree.  Given any
    [i] with the equalizer property and a point [x] with [f x = g x],
    produce a point of [e] that [i] sends to [x].  Hint: factor the
    function [λ _ : unit, x] from the one-point set [unitset] through
    [i]. *)

Definition HSET_equalizer_point {X Y e : hSet} {f g : HSET⟦X, Y⟧} {i : HSET⟦e, X⟧}
  {H : i · f = i · g} (E : isEqualizer f g i H) (x : X) (Hx : f x = g x) :
  ∑ y : e, i y = x.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [fibred_product_isPullback] (recommended)

    Complete the example of pullbacks in [HSET]: [fibred_product] with
    its two projections is a pullback.  Follow the pattern of
    [equalizer_set_isEqualizer]: give the mediating function explicitly,
    then prove the two equations and uniqueness. *)

Lemma fibred_product_isPullback {A B C' : hSet} (f : HSET⟦B, A⟧) (g : HSET⟦C', A⟧) :
  isPullback (fibred_product_sqr f g).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [pullback_isMonic] (recommended)

    Proposition 2.5.8: if the square is a pullback and [g] is monic,
    then [p] is monic.  Hint: to show [u = v] for [u, v] into [d], use
    [MorphismsIntoPullbackEqual]; the second equation it asks for
    follows from the first, the square, and monicity of [g].  (Compare
    [MonicPullbackisMonic'].) *)

Lemma pullback_isMonic {C : category} {a b c d : C} {f : b --> a} {g : c --> a}
  {p : d --> b} {q : d --> c} {H : p · f = q · g} (P : isPullback H) :
  isMonic g → isMonic p.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [isMonic_kernel_pair] (practice)

    An arrow [f] is monic if and only if the square with two identities
    over [f], [identity a · f = identity a · f], is a pullback.  Prove
    the direction from monic to pullback. *)

Lemma isMonic_kernel_pair {C : category} {a b : C} (f : a --> b) :
  isMonic f → isPullback (idpath (identity a · f)).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [book_equalizer_from_pullback] (stretch)

    The book's proof of 2.5.6.  Let [P] be a product of [b] and [a], and
    let [Pb] be a pullback of [<f, id_a>] and [<g, id_a>].  Show that the
    first projection of [Pb] equalizes [f] and [g] (part one), and that
    it has the equalizer property (part two).  Hint: compose the square
    of [Pb] with the two projections of [P]; with [BinProductPr2] it
    shows that the two projections of [Pb] are equal. *)

Lemma book_equalizer_from_pullback_eq {C : category} {a b : C} (f g : a --> b)
  (P : BinProduct C b a)
  (Pb : Pullback (BinProductArrow C P f (identity a)) (BinProductArrow C P g (identity a))) :
  PullbackPr1 Pb · f = PullbackPr1 Pb · g.
Proof.
(* FILL IN HERE *)
Admitted.

Lemma book_equalizer_from_pullback {C : category} {a b : C} (f g : a --> b)
  (P : BinProduct C b a)
  (Pb : Pullback (BinProductArrow C P f (identity a)) (BinProductArrow C P g (identity a))) :
  isEqualizer f g (PullbackPr1 Pb) (book_equalizer_from_pullback_eq f g P Pb).
Proof.
(* FILL IN HERE *)
Admitted.
