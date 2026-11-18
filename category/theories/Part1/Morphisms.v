(** * Morphisms: monic, epic, iso, principal, retractions, subobjects

    Book: sections 1.4 (Monic, epic, and principal morphisms) and 1.5
    (Subobjects).

    UniMath: [CategoryTheory.Monics], [CategoryTheory.Epis],
    [CategoryTheory.Core.Isos], [CategoryTheory.SplitMonicsAndEpis],
    [CategoryTheory.Categories.HSET.MonoEpiIso],
    [CategoryTheory.IdempotentsAndSplitting.Retracts],
    [CategoryTheory.Categories.KaroubiEnvelope.SetKaroubi],
    [CategoryTheory.Subobjects]. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.opp_precat.
Require Import UniMath.CategoryTheory.slicecat.
Require Import UniMath.CategoryTheory.Monics.
Require Import UniMath.CategoryTheory.Epis.
Require Import UniMath.CategoryTheory.SplitMonicsAndEpis.
Require Import UniMath.CategoryTheory.IdempotentsAndSplitting.Retracts.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.MonoEpiIso.
Require Import UniMath.CategoryTheory.Categories.KaroubiEnvelope.SetKaroubi.
Require Import UniMath.CategoryTheory.Subobjects.
Require Import CTS.Prelude.
Require Import CTS.Part1.Categories.

Local Open Scope cat.

(** ** Introduction

    Since objects of a category have no elements, the familiar properties of
    functions (injective, surjective, bijective) have to be restated in
    terms of composition.  Section 1.4 of the book does this and adds two
    notions that come from recursion theory and will matter in Part II:
    principal morphisms and retractions.  Section 1.5 uses monics to define
    subobjects, the categorical version of subsets.

    This chapter builds on [Part1/Categories]: we use the category [HSET]
    of sets as the running example, and the category [two_category] from
    there gives a cheap counterexample.  Two features of univalent
    foundations are prominent here.  The first is the choice between data
    and mere existence: "there exists an inverse" is kept as data, "there
    exists a factorization" is truncated, and "[f] is split" comes in both
    forms.  The second is the quotient by an equivalence relation that
    defines subobjects, which UniMath either performs as a set quotient or
    avoids by working with a category of representatives. *)

(** ** 1.4.1 Monic, epic, iso

    The book motivates the definitions in [Set].  A function [f : A → B] is
    injective iff it is left cancellable: [f ∘ g = f ∘ h] implies [g = h] for
    all [g h : C → A].  The proof of "only if" composes pointwise; the proof
    of "if" applies cancellability to constant functions.  Similarly [f] is
    surjective iff it is right cancellable.  This motivates Definition
    1.4.1. *)

(** *** Monic

    An arrow [h : a --> b] is monic when [h ∘ g = h ∘ f] implies [g = f].
    UniMath's [isMonic] is literally this, in its own composition order. *)

Section Definitions.
Context {C : category} {a b : C} (h : a --> b).

Lemma isMonic_book :
  isMonic h = ∏ (c : C) (g f : c --> a), h ∘ g = h ∘ f → g = f.
Proof. exact: idpath. Qed.

(** *** Epic

    [h] is epic when [g ∘ h = f ∘ h] implies [g = f].  Epic in [C] is monic in
    [C^op], by computation: the two definitions differ only in the order of
    composition, and [op_cat C] swaps it. *)

Lemma isEpi_book :
  isEpi h = ∏ (c : C) (g f : b --> c), g ∘ h = f ∘ h → g = f.
Proof. exact: idpath. Qed.

Lemma isEpi_is_isMonic_op : isEpi h = @isMonic (op_cat C) b a h.
Proof. exact: idpath. Qed.

(** *** Iso

    [h] is iso when there is [g : b --> a] with [g ∘ h = id] and [h ∘ g = id].
    UniMath's [is_z_isomorphism] is the Σ-type of such a [g] with the two
    equations. *)

Lemma is_z_isomorphism_book :
  is_z_isomorphism h = ∑ g : b --> a, (g ∘ h = identity a) × (h ∘ g = identity b).
Proof. exact: idpath. Qed.

End Definitions.

(** **** Remark: properties, data, and propositions

    Monic and epic are properties, and they are propositions: [isapropisMonic]
    and [isapropisEpi] hold because each conclusion [g = f] is an equation
    between arrows, which is a proposition in a category.

    "Iso" is different.  The book's "there exists [g]" is read as a Σ-type:
    the inverse is data, and [inv_from_z_iso] retrieves it.  One might expect
    the truncated [∃ g, ...] here, so that "iso" stays a property.  It is not
    needed, because inverses are unique, and a Σ-type with at most one
    element is already a proposition ([isaprop_is_z_isomorphism]).  Here is
    the uniqueness, by the usual argument
    [g = g ∘ (h ∘ g') = (g ∘ h) ∘ g' = g'], written in UniMath's order: *)

Lemma inverse_unique {C : category} {a b : C} {h : a --> b} {g g' : b --> a}
  (e1 : h · g = identity a) (e2 : g' · h = identity b) : g = g'.
Proof. by rewrite -(id_left g) -e2 assoc' e1 id_right. Qed.

(** So the book's property is recovered as a type with at most one element,
    while the inverse remains available to compute with.  A [z_iso a b] is an
    arrow paired with a proof that it is iso.  The book's relation "[a] and
    [b] are isomorphic" is a relation, so a proposition; there UniMath does
    truncate. *)

Lemma are_z_isomorphic_book {C : category} (a b : C) : are_z_isomorphic a b = ∥ z_iso a b ∥.
Proof. exact: idpath. Qed.

(** *** In [HSET]

    UniMath proves the book's characterizations: [MonosAreInjective_HSET]
    and [EpisAreSurjective_HSET] in [CategoryTheory.Categories.HSET.MonoEpiIso].
    We redo the first, and one direction of the second, by the book's
    arguments.  [isInjectiveFunction f] is the proposition
    [∏ x x', f x = f x' → x = x'].

    "Monic implies injective": given [f x = f x'], compare the constant
    functions [λ _, x] and [λ _, x'] out of the one-element set [unitset].
    Their composites with [f] agree pointwise, hence are equal by function
    extensionality ([funextfun]).  Cancelling [f] and evaluating at [tt]
    gives [x = x'].  [eqtohomot] turns an equation between functions into
    pointwise equations. *)

Lemma HSET_isMonic_injective {X Y : hSet} (f : HSET⟦X, Y⟧) :
  isMonic f → isInjectiveFunction f.
Proof.
move=> hf x x' e.
have hc : @compose HSET unitset X Y (λ _, x) f = @compose HSET unitset X Y (λ _, x') f
  := funextfun _ _ (λ _, e).
exact: (eqtohomot (hf unitset _ _ hc) tt).
Qed.

Lemma HSET_injective_isMonic {X Y : hSet} (f : HSET⟦X, Y⟧) :
  isInjectiveFunction f → isMonic f.
Proof.
move=> hf Z g h e; apply: funextfun => z.
exact: (hf _ _ (eqtohomot e z)).
Qed.

(** "Surjective implies epic".  In UniMath, [f] is surjective when every
    fibre is inhabited, [issurjective f := ∏ y, ∥ hfiber f y ∥].  The
    truncation matters: a Σ-type here would be a choice of preimages, a
    section of [f], which is more than surjectivity.

    To show [g y = h y] we open the truncation [∥ hfiber f y ∥].  This is
    allowed because the goal is a proposition, an equation in the set [Z]
    ([setproperty Z]).  [squash_to_prop] takes the truncated hypothesis and
    the proof that the goal is a proposition, and hands the untruncated
    pair to the rest of the proof.  The intro pattern [-[x <-]] destructs
    the pair into [x] and [f x = y], and rewrites [y] to [f x]. *)

Lemma HSET_surjective_isEpi {X Y : hSet} (f : HSET⟦X, Y⟧) : issurjective f → isEpi f.
Proof.
move=> hf Z g h e; apply: funextfun => y.
apply: (squash_to_prop (hf y) (setproperty Z _ _)) => -[x <-].
exact: (eqtohomot e x).
Qed.

(** Here a set-ness hypothesis is visible: if [Z] were an arbitrary type the
    goal would not be a proposition and the proof would not go through.  The
    converse, "epic implies surjective", is the library's
    [EpisAreSurjective_HSET].  Its proof tests [f] against two maps into the
    set of propositions [hProp] (the map "[y] has a preimage" and the
    constantly true map), and so uses propositional extensionality.

    Isomorphisms of [HSET] are the bijections: [hset_z_iso_equiv_weq] gives
    an equivalence between [z_iso X Y] and [X ≃ Y].  An example, with
    negation on the booleans as its own inverse: *)

Lemma negb_is_inverse : @is_inverse_in_precat HSET boolset boolset negb negb.
Proof. by split; apply: funextfun; case. Qed.

Definition negb_z_iso : @z_iso HSET boolset boolset :=
  @make_z_iso HSET boolset boolset negb negb negb_is_inverse.

(** *** Every isomorphism is monic and epic

    UniMath proves this as [is_iso_isMonic] and [is_iso_isEpi].  We reprove
    it: insert identities, expand them as [f] followed by its inverse, and
    reassociate. *)

Lemma z_iso_isMonic {C : category} {a b : C} (f : z_iso a b) : isMonic f.
Proof.
move=> x g h e.
rewrite -(id_right g) -(id_right h) -(z_iso_inv_after_z_iso f) !assoc.
by rewrite e.
Qed.

(** The dual statement is the same proof in the dual category: [opp_z_iso]
    views [f] as an isomorphism of [op_cat C], where being monic is being
    epic in [C]. *)

Lemma z_iso_isEpi {C : category} {a b : C} (f : z_iso a b) : isEpi f.
Proof. exact: (@z_iso_isMonic (op_cat C) b a (opp_z_iso f)). Qed.

(** *** Monic and epic, but not iso

    The book's example is the inclusion of the positive integers into the
    integers in the category of monoids: it is epic, because a monoid
    homomorphism out of the integers is determined by its values on positive
    numbers, but it is not an isomorphism.  Formalizing it requires the
    integers as a monoid and homomorphisms out of it, which is more work than
    the point deserves; we do not formalize it here.

    A preorder gives an example for free.  In [two_category] every arrow is
    monic and epic, because there is at most one arrow between any two
    objects, but [two_arrow : false --> true] has no inverse, since there is
    no arrow back. *)

Lemma two_arrow_isMonic : isMonic two_arrow.
Proof. by move=> c g h _; exact: preorder_arrow_eq. Qed.

Lemma two_arrow_isEpi : isEpi two_arrow.
Proof. by move=> c g h _; exact: preorder_arrow_eq. Qed.

Lemma two_arrow_not_z_iso : is_z_isomorphism two_arrow → ∅.
Proof. by case=> g _; exact: two_no_arrow_back g. Qed.

(** *** Split monics and split epics

    A monic [h : a --> b] is split if there is [g : b --> a] with
    [g ∘ h = id]; an epic [h'] is split if there is [g'] with [h' ∘ g' = id].
    (Such an [h] is automatically monic, and such an [h'] epic:
    [split_monic_is_monic], [split_epi_is_epi].)

    UniMath has both readings of "there is".  [is_split_monic m] keeps the
    section [r] as data; [is_merely_split_monic m] truncates it.  Unlike the
    inverse of an isomorphism, a splitting is not unique, so the two differ:
    [is_split_monic m] is a set ([isaset_is_split_monic]) but not in general a
    proposition, while [is_merely_split_monic m] is a proposition and is the
    faithful reading of the book's property. *)

Section Split.
Context {C : category} {a b : C}.

Lemma is_split_monic_book (m : a --> b) :
  is_split_monic m = ∑ r : b --> a, m · r = identity a.
Proof. exact: idpath. Qed.

Lemma is_merely_split_monic_book (m : a --> b) :
  is_merely_split_monic m = ∥ ∑ r : b --> a, m · r = identity a ∥.
Proof. exact: idpath. Qed.

Lemma is_split_epi_book (h : b --> a) :
  is_split_epi h = ∑ g : a --> b, g · h = identity a.
Proof. exact: idpath. Qed.

End Split.

(** The book's exercise 3 of this section, "a split monic is an iso", is
    false as stated (an exercise below asks for a counterexample in
    [HSET]).  What holds is that a split monic that is also epic is an iso;
    UniMath's [merely_split_monic_is_epi_to_is_z_iso] proves it for the
    truncated form, and another exercise asks for the untruncated one. *)

(** ** 1.4.2 Principal morphisms and retractions

    An arrow [h : a --> b] is principal when every [f : a --> b] factors as
    [f = h ∘ g] for some [g : a --> a]:
<<
          a
         / \
      g /   \ f
       v     v
       a --h--> b
>>
    UniMath has no principal morphisms; this is the first notion we add.
    The book's "for all [f] there exists [g]" asks for no particular [g],
    and nothing makes [g] unique, so the existential is the truncated one
    and the notion is a proposition. *)

Definition is_principal {C : category} {a b : C} (h : a --> b) : UU :=
  ∏ f : a --> b, ∃ g : a --> a, f = h ∘ g.

(** [impred] says that a dependent product of propositions is a
    proposition, and [propproperty] that each [∃ g, ...] is one. *)

Lemma isaprop_is_principal {C : category} {a b : C} (h : a --> b) :
  isaprop (is_principal h).
Proof. by apply: impred => f; exact: propproperty. Qed.

(** A pair [i : a --> b], [h : b --> a] with [h ∘ i = id] is a retraction
    pair, and [a] is then a retract of [b], written [a < b].  UniMath's
    [retraction a b] is the Σ-type of such pairs, with accessors
    [retraction_section] (the book's [i]), [retraction_retraction] ([h]),
    and [retraction_is_retraction] (the equation). *)

Lemma retraction_book {C : category} (a b : C) :
  retraction a b = ∑ (i : a --> b) (h : b --> a), h ∘ i = identity a.
Proof. exact: idpath. Qed.

(** The book's first exercise after Proposition 1.4.3 asks to characterize
    retractions by split monos and epis.  Half of the answer is a
    definitional equality: a retraction pair is a split monic, the section
    together with its splitting.  The other half is an exercise. *)

Lemma retraction_is_split_monic {C : category} (a b : C) :
  retraction a b = @split_monic C a b.
Proof. exact: idpath. Qed.

(** ** Proposition 1.4.3

    Let [C] be a category and [a], [b] objects.

    - (1) If [a < b] via [(i, h)], then [h] is epic and principal, and [i]
      is monic.
    - (2) If [h : a --> b] is principal and some [k : a --> b] is epic, then
      [h] is epic.
    - (3) If [a < b] and [f : b --> a] is principal, then [a < b] via
      [(g, f)] for some [g]. *)

(** *** Part 1

    [h] is principal: given [f], take [g := i ∘ f]; then [h ∘ g = f]. *)

Section Retractions.
Context {C : category} {a b : C} (r : retraction a b).

Let i : a --> b := retraction_section r.
Let h : b --> a := retraction_retraction r.

(** To prove a truncated existence, give the witness under [hinhpr] (which
    maps [X] to [∥ X ∥]) and then prove the property of the witness. *)

Lemma retraction_is_principal : is_principal h.
Proof.
move=> f; apply: hinhpr; exists (f · i).
by rewrite assoc' (retraction_is_retraction r) id_right.
Qed.

(** [h] is epic: [g ∘ h = f ∘ h] implies [g ∘ h ∘ i = f ∘ h ∘ i], that is,
    [g = f].  The script runs this backwards: it writes [g] as
    [identity a · g], replaces [identity a] by [i · h], does the same for
    [f], reassociates to [i · (h · g)], and uses the hypothesis. *)

Lemma retraction_isEpi : isEpi h.
Proof.
move=> c g f e.
rewrite -(id_left g) -(id_left f) -(retraction_is_retraction r) !assoc'.
by rewrite e.
Qed.

(** [i] is monic, by the dual argument. *)

Lemma section_isMonic : isMonic i.
Proof.
move=> c g f e.
rewrite -(id_right g) -(id_right f) -(retraction_is_retraction r) !assoc.
by rewrite e.
Qed.

End Retractions.

(** *** Part 2

    The book's proof: if [g ∘ h = f ∘ h], write the epic [k] as [k = h ∘ g']
    and compute [g ∘ k = f ∘ k], so [g = f].  The [g'] comes from
    [is_principal h], a truncated existence.  It can be opened, with
    [squash_to_prop], only because the goal [g = f] is a proposition:
    [homset_property C _ _ _ _] says so. *)

Lemma principal_isEpi {C : category} {a b : C} (h k : a --> b) :
  is_principal h → isEpi k → isEpi h.
Proof.
move=> hp ke c g f e.
apply: (squash_to_prop (hp k) (homset_property C _ _ _ _)) => -[g' kE].
by apply: ke; rewrite kE !assoc' e.
Qed.

(** *** Part 3

    Let [a < b] via [(i, h)].  Since [f : b --> a] is principal, [h] factors
    as [h = f ∘ s] for some [s : b --> b], and then [g := s ∘ i] satisfies
    [f ∘ g = h ∘ i = id].  (The book's text swaps the names of the two arrows
    of the retraction pair in this proof.)

    The conclusion "there exists [g]" is truncated, as is the hypothesis
    that provides [s].  This time the goal is itself a truncated existence,
    so instead of [squash_to_prop] we map a function over the truncation
    with [hinhfun : (X → Y) → ∥ X ∥ → ∥ Y ∥]. *)

Lemma principal_retraction {C : category} {a b : C} (r : retraction a b) (f : b --> a) :
  is_principal f → ∃ g : a --> b, is_retraction g f.
Proof.
move=> hf.
apply: (hinhfun _ (hf (retraction_retraction r))) => -[s es].
exists (retraction_section r · s).
by rewrite /is_retraction assoc' -es; exact: retraction_is_retraction.
Qed.

(** The book's second exercise after 1.4.3 defines a category [C_Ret] whose
    arrows are retraction pairs; composing retraction pairs is UniMath's
    [compose_retraction].  It is the last exercise of this chapter. *)

(** ** 1.4.4 Idempotents and the category [Ret_b]

    If [(i, h)] is a retraction pair, the endomorphism [i ∘ h] of [b] is
    idempotent: [(i ∘ h) ∘ (i ∘ h) = i ∘ (h ∘ i) ∘ h = i ∘ h].  UniMath's
    [is_idempotent e] is [e · e = e], and [idempotent b] is the Σ-type of
    idempotents on [b], coerced to arrows. *)

Lemma retraction_idempotent {C : category} {a b : C} (r : retraction a b) :
  is_idempotent (retraction_retraction r · retraction_section r).
Proof.
rewrite /is_idempotent assoc' (assoc (retraction_section r)).
by rewrite (retraction_is_retraction r) id_left.
Qed.

(** UniMath's [split_idempotent_is_idempotent] states the same for an
    idempotent presented as a split one.

    Definition 1.4.4 builds, for an object [b], the category [Ret_b] of
    idempotents on [b]:

    - objects are the idempotents [f : b --> b];
    - an arrow from [f] to [g] is a triple [(f, k, g)] with [k : b --> b]
      and [k = g ∘ k ∘ f];
    - the identity on [f] is [(f, f, f)];
    - [(f, k, g) ∘ (g', k', f) = (g', k ∘ k', g)].

    In UniMath style the source and target of the triple become indices, as
    in section 1.1, and an arrow from [e] to [e'] is a pair of [k] and the
    equation [k = e · k · e'].  We build [Ret_b] by hand.  First, two
    consequences of the equation: [k] absorbs [e] on the left and [e'] on the
    right.

    The rewrite [[in X in X = _](ek)] uses the hypothesis only on the left
    side of the goal (the contextual pattern names the left side [X]); a
    plain [rewrite ek] would also rewrite the [k] on the right. *)

Section RetCategory.
Context {C : category} (b : C).

Lemma idempotent_absorb_left {e e' : idempotent b} {k : b --> b} (ek : k = e · k · e') :
  e · k = k.
Proof.
rewrite [in X in X = _]ek !assoc (idempotent_is_idempotent e).
exact: (! ek).
Qed.

Lemma idempotent_absorb_right {e e' : idempotent b} {k : b --> b} (ek : k = e · k · e') :
  k · e' = k.
Proof.
rewrite [in X in X = _]ek !assoc' (idempotent_is_idempotent e') assoc.
exact: (! ek).
Qed.

Definition ret_ob_mor : precategory_ob_mor :=
  make_precategory_ob_mor (idempotent b) (λ e e', ∑ k : b --> b, k = e · k · e').

Lemma ret_id_subproof (e : idempotent b) : pr1 e = e · e · e.
Proof. by rewrite !(idempotent_is_idempotent e). Qed.

Lemma ret_comp_subproof {e e' e'' : idempotent b}
  (k : ret_ob_mor⟦e, e'⟧) (k' : ret_ob_mor⟦e', e''⟧) :
  pr1 k · pr1 k' = e · (pr1 k · pr1 k') · e''.
Proof.
rewrite assoc (idempotent_absorb_left (pr2 k)).
by rewrite assoc' (idempotent_absorb_right (pr2 k')).
Qed.

Definition ret_data : precategory_data :=
  make_precategory_data ret_ob_mor
    (λ e, pr1 e ,, ret_id_subproof e)
    (λ e e' e'' k k', pr1 k · pr1 k' ,, ret_comp_subproof k k').

(** Two arrows of [Ret_b] are equal when their [k] components are, because
    the second components are equations between arrows, hence propositions.
    [subtypePath] packages this: it reduces an equation between pairs to an
    equation between first components, given that the second components lie
    in propositions. *)

Lemma ret_mor_eq {e e' : ret_ob_mor} (k k' : e --> e') : pr1 k = pr1 k' → k = k'.
Proof.
move=> ek; apply: subtypePath; [move=> x; exact: homset_property | exact: ek].
Qed.

(** The identity laws are the absorption lemmas, and associativity is that
    of [C]. *)

Lemma ret_is_precategory : is_precategory ret_data.
Proof.
apply: make_is_precategory_one_assoc => [e e' k | e e' k | e1 e2 e3 e4 k k' k''];
  apply: ret_mor_eq.
- exact: (idempotent_absorb_left (pr2 k)).
- exact: (idempotent_absorb_right (pr2 k)).
- exact: assoc.
Qed.

(** The arrows form a set: a Σ-type over a set whose fibres are propositions
    ([isaset_total2], [isasetaprop]). *)

Lemma ret_has_homsets : has_homsets ret_ob_mor.
Proof.
move=> e e'; apply: isaset_total2; first exact: homset_property.
by move=> k; apply: isasetaprop; exact: homset_property.
Qed.

Definition ret_category : category :=
  make_category (make_precategory ret_data ret_is_precategory) ret_has_homsets.

End RetCategory.

(** **** Remark: [Ret_b] and the Karoubi envelope

    UniMath does not have [Ret_b], but it has the Karoubi envelope (or
    idempotent completion) of a category, [set_karoubi_cat C]
    ([CategoryTheory.Categories.KaroubiEnvelope.SetKaroubi]).  Its objects
    are pairs of an object and an idempotent on it, for all objects at
    once, and its arrows are arrows of [C] absorbing the idempotents on both
    sides: *)

Lemma set_karoubi_ob_book (C : category) : ob (set_karoubi_cat C) = ∑ x : C, idempotent x.
Proof. exact: idpath. Qed.

Lemma set_karoubi_mor_book {C : category} (x y : set_karoubi_cat C) :
  (x --> y) = ∑ f : pr1 x --> pr1 y,
    (set_karoubi_ob_idempotent C x · f = f × f · set_karoubi_ob_idempotent C y = f)%type.
Proof. exact: idpath. Qed.

(** The book's condition [k = g ∘ k ∘ f] and the Karoubi envelope's pair of
    absorption equations are equivalent (an exercise), so [Ret_b] is the part
    of the Karoubi envelope that lies over [b].  It is not literally the full
    subcategory on the objects [(x ,, e)] with [x = b]: [x = b] is an equation
    between objects, not a proposition in general (section "What univalence
    adds" of [Part1/Categories]), so "the objects over [b]" is not a
    predicate.  The right statement is that [e ↦ (b ,, e)] is a fully
    faithful functor into [set_karoubi_cat C]; functors come in chapter 3.

    The Karoubi envelope is the universal way to make every idempotent split
    ([set_karoubi_idempotent_splits]).  The book uses [Ret_b] when [b] is a
    reflexive object of a model of the λ-calculus (section 8.8); UniMath's
    [AlgebraicTheories/CategoryOfRetracts.v] builds that category for its
    λ-theories. *)

(** ** 1.5 Subobjects

    A subobject of [a] generalizes a subset: a monic [f : b --> a],
    considered up to the equivalence of having "the same image".  For monics
    [f : b --> a] and [g : c --> a], [f ≤ g] when [f] factors through [g]:
    there is [h : b --> c] with [g ∘ h = f]. *)

(** *** The factorization is unique and monic

    The book observes that such [h] is unique, because [g] is monic.  In
    UniMath this has a precise consequence: the Σ-type of factorizations is
    a proposition, so it does not matter whether "there is [h]" is read as
    [∑] or as the truncated [∃]. *)

Section Factorization.
Context {C : category} {a b c : C}.

(** [invproofirrelevance] proves [isaprop X] from "any two elements of [X]
    are equal". *)

Lemma isaprop_factorization (f : b --> a) {g : c --> a} (hg : isMonic g) :
  isaprop (∑ h : b --> c, f = h · g).
Proof.
apply: invproofirrelevance => -[h eh] [h' eh'].
apply: subtypePath; first by move=> x; exact: homset_property.
by apply: hg; rewrite -eh -eh'.
Qed.

(** So from the truncated factorization we can extract the factorization
    itself, as data: *)

Definition factorization_from_exists {f : b --> a} {g : c --> a} (hg : isMonic g) :
  (∃ h : b --> c, f = h · g) → ∑ h : b --> c, f = h · g :=
  λ p, squash_to_prop p (isaprop_factorization f hg) (idfun _).

(** And [h] is monic, by the book's computation
    [h ∘ k = h ∘ k' ⇒ g ∘ h ∘ k = g ∘ h ∘ k' ⇒ f ∘ k = f ∘ k' ⇒ k = k'].  Only
    [f] needs to be monic.  This is UniMath's [isMonic_postcomp] in
    disguise. *)

Lemma factor_isMonic {f : b --> a} {g : c --> a} {h : b --> c} :
  isMonic f → f = h · g → isMonic h.
Proof. by move=> hf e d k k' ek; apply: hf; rewrite e !assoc ek. Qed.

End Factorization.

(** *** Monics over [a] as a category

    UniMath's [Subobjectscategory c] is the slice over [c] of the
    subcategory of monics: an object is a monic [Subobject_mor S] into [c]
    with source [Subobject_dom S], and an arrow is a monic [h] between the
    sources making the triangle commute. *)

Lemma Subobjectscategory_book {C : category} (c : C) :
  Subobjectscategory c = slice_cat (subcategory_of_monics C) (subprecategory_of_monics_ob C c).
Proof. exact: idpath. Qed.

(** The book's exercise in section 1.5 says that this is the full
    subcategory of [C / a] on the monics, and that it is a preorder.  The
    first half is [factor_isMonic]: requiring [h] to be monic is no
    restriction.  The second is [isaprop_factorization]: between two objects
    there is at most one arrow.

    The book's relation [≤] is UniMath's [monorel], which is a preorder
    ([ispreorder_monorel]): *)

Lemma monorel_book {C : category} (c : C) (S T : Subobjectscategory c) :
  monorel c S T = ∃ h, Subobject_mor S = h · Subobject_mor T.
Proof. exact: idpath. Qed.

(** *** Definition 1.5.1: subobjects as equivalence classes

    The book writes [f ≅ g] when [f ≤ g] and [g ≤ f], and calls the classes
    of this equivalence relation the subobjects of [a] (Definition 1.5.1).
    Mutual factorizations are inverse to each other, so [f ≅ g] says that the
    two monics are isomorphic over [a]: *)

Lemma mutual_factorization_inverse {C : category} {a b c : C}
  {f : b --> a} {g : c --> a} (h : b --> c) (h' : c --> b)
  (hf : isMonic f) (eh : f = h · g) (eh' : g = h' · f) : h · h' = identity b.
Proof. by apply: hf; rewrite id_left assoc' -eh' -eh. Qed.

(** Taking equivalence classes is a set quotient.  For an equivalence
    relation [R] (an [eqrel]) on a type [X], UniMath's [setquot R] is the set
    of equivalence classes, each represented as an [hProp]-valued predicate
    on [X]; [setquotpr] sends an element to its class and [setquotuniv]
    defines functions out of the quotient.  [SubObj c] is the quotient of
    the objects of [Subobjectscategory c] by "isomorphic", and it is a
    partially ordered set ([SubObjPoset c]). *)

Lemma SubObj_book {C : category} (c : C) :
  pr1 (SubObj c) = setquot (z_iso_eqrel (C := Subobjectscategory c)).
Proof. exact: idpath. Qed.

(** **** Remark: two ways to take the quotient

    The book's "we shall make no distinction between equivalence classes and
    their representatives" is exactly the choice UniMath offers.  The set
    quotient [SubObj c] is the faithful reading, and the right one when we
    need a set of subobjects (for the subobject classifier of section 2.7,
    for example).  The alternative is to keep the category
    [Subobjectscategory c] of representatives and treat isomorphic
    representatives as the same.  In a univalent category this costs
    nothing: [is_univalent_Subobjectscategory] says that
    [Subobjectscategory c] is then univalent, so isomorphic representatives
    are equal and no quotient is needed.  A univalent category in which
    every arrow type is a proposition is a partially ordered set of objects. *)

(** *** Subsets as subobjects in [HSET]

    In [HSET] a subset of [A] is a predicate [P : hsubtype A], and its
    elements form the set [carrier_subset P] of pairs [(x ,, p)] with
    [p : P x].  The first projection [pr1carrier P] is monic (an exercise),
    so every subset is a subobject.  Conversely every monic into [A]
    represents the subobject given by its image; this needs the image
    factorization and is not formalized here.  The book's examples beyond
    sets (subgroups, sub-posets with a bottom element) show that subobjects
    in other categories carry the structure of the category. *)

(** ** Summary

    - Definition 1.4.1: [isMonic_book], [isEpi_book] and
      [isEpi_is_isMonic_op], [is_z_isomorphism_book]; inverses are unique
      ([inverse_unique]), so "iso" is a proposition although the inverse is
      data; "isomorphic" is truncated ([are_z_isomorphic_book]).
    - In [HSET]: [HSET_isMonic_injective], [HSET_injective_isMonic],
      [HSET_surjective_isEpi]; [negb_z_iso].
    - Isos are monic and epic ([z_iso_isMonic], and [z_iso_isEpi] by
      duality); [two_arrow] is monic and epic but not iso.
    - Split monics and epics, as data ([is_split_monic_book]) and truncated
      ([is_merely_split_monic_book]).
    - Definition 1.4.2: [is_principal] (new), [retraction_book],
      [retraction_is_split_monic].
    - Proposition 1.4.3: [retraction_is_principal], [retraction_isEpi],
      [section_isMonic], [principal_isEpi], [principal_retraction].
    - Definition 1.4.4: [retraction_idempotent] and the category
      [ret_category], compared with [set_karoubi_cat].
    - Section 1.5: [isaprop_factorization], [factorization_from_exists],
      [factor_isMonic], [Subobjectscategory_book], [monorel_book],
      [mutual_factorization_inverse], [SubObj_book]. *)

(** ** UniMath pointers

    - [CategoryTheory/Monics.v], [Epis.v], [EpiFacts.v]: monics and epics,
      their closure properties, and the subcategories of monics and epis.
    - [CategoryTheory/Core/Isos.v]: [z_iso] and its many lemmas
      ([z_iso_inv_after_z_iso], [z_iso_comp], [z_iso_inv_from_z_iso]).
    - [CategoryTheory/SplitMonicsAndEpis.v]: both forms of splitting.
    - [CategoryTheory/IdempotentsAndSplitting/]: retractions, idempotents,
      and split idempotents; [Categories/KaroubiEnvelope/] for the
      idempotent completion.
    - [CategoryTheory/Subobjects.v]: subobjects as a category and as a set
      quotient, with pullback of subobjects; [Quotobjects.v] is the dual. *)

(** ** Exercises *)

(** **** Exercise: [z_iso_is_principal] (practice)

    Every isomorphism is principal.  Compare with [retraction_is_principal]. *)

Lemma z_iso_is_principal {C : category} {a b : C} (h : z_iso a b) : is_principal h.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [isMonic_comp_book] (practice)

    The composite of two monics is monic.  UniMath's [isMonic_comp] proves
    it; write your own proof. *)

Lemma isMonic_comp_book {C : category} {a b c : C} (f : a --> b) (g : b --> c) :
  isMonic f → isMonic g → isMonic (f · g).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [split_monic_isEpi_is_z_iso] (recommended)

    The corrected form of the book's exercise 3 in section 1.4: a split
    monic that is epic is an isomorphism.  The splitting [r] is the inverse;
    use that [m] is epic to prove [r · m = identity b]. *)

Lemma split_monic_isEpi_is_z_iso {C : category} {a b : C} (m : a --> b) :
  is_split_monic m → isEpi m → is_z_isomorphism m.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [split_monic_not_always_iso] (practice)

    The book's exercise 3 as stated ("a split monic is an iso") is false.
    Refute it with the function [λ _, true] from [unitset] to [boolset] in
    [HSET], split by [λ _, tt].  [nopathstruetofalse] refutes [true = false]. *)

Lemma split_monic_not_always_iso :
  (∏ (C : category) (a b : C) (m : a --> b), is_split_monic m → is_z_isomorphism m) → ∅.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [monics_both_ways_not_iso] (stretch)

    The book's exercise 2 in section 1.4: monics [a --> b] and [b --> a] do
    not make [a] and [b] isomorphic.  (In [Set] the classical
    Cantor-Schröder-Bernstein theorem says they do; in univalent foundations
    even that needs excluded middle.)  Build a category witnessing this.

    Hint: take the free category on two arrows [f : a --> b] and
    [g : b --> a].  Every arrow is an alternating path, determined by its
    endpoints and a natural number, so take [bool] as objects and [nat] as
    every type of arrows, with [0] as identities.  Composing [n : x --> y]
    with [m : y --> z] gives [n + m], plus [1] when [x = z] and [y] differs
    from both (a round trip has been completed).  Every arrow is monic by
    cancellation of addition ([natplusrcan]), and no arrow [true --> false]
    is invertible, because [n + m + 1] is never [0] ([negpathssx0]).  The
    arithmetic for associativity is the main work: UniMath has
    [natplusassoc] and [natpluscomm] but no decision procedure. *)

Definition monics_both_ways_not_iso :
  ∑ (C : category) (a b : C) (f : a --> b) (g : b --> a),
    (isMonic f × isMonic g × (z_iso a b → ∅))%type.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [retraction_weq_split_epi] (recommended)

    The other half of the book's exercise 1 after Proposition 1.4.3: a
    retraction pair is a split epi, the retraction together with its
    section.  Build the equivalence with [weq_iso]; both round trips hold by
    computation, because Rocq identifies a pair with the pair of its
    projections. *)

Definition retraction_weq_split_epi {C : category} (a b : C) :
  retraction a b ≃ @split_epi C b a.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [ret_mor_condition] (recommended)

    The book's condition on arrows of [Ret_b] is equivalent to the Karoubi
    envelope's.  ([X <-> Y] is a pair of functions in UniMath.) *)

Lemma ret_mor_condition {C : category} {b : C} (e e' : idempotent b) (k : b --> b) :
  k = e · k · e' <-> (e · k = k × k · e' = k)%type.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [hsubtype_incl_isMonic] (recommended)

    The inclusion of a subset is monic in [HSET].  Use
    [HSET_injective_isMonic] and [subtypePath]. *)

Lemma hsubtype_incl_isMonic (A : hSet) (P : hsubtype A) :
  @isMonic HSET (carrier_subset P) A (pr1carrier P).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [subobject_z_iso_from_factorizations] (practice)

    Two monics that factor through each other are isomorphic as objects of
    [Subobjectscategory c].  Use [make_z_iso_in_Subobjectscategory], which
    asks for an isomorphism between the sources and the triangle, and
    [mutual_factorization_inverse] twice ([Subobject_isM] says that the
    representing arrow is monic). *)

Definition subobject_z_iso_from_factorizations {C : category} {c : C}
  (S T : Subobjectscategory c)
  (h : Subobject_dom S --> Subobject_dom T) (h' : Subobject_dom T --> Subobject_dom S)
  (eh : Subobject_mor S = h · Subobject_mor T) (eh' : Subobject_mor T = h' · Subobject_mor S) :
  z_iso S T.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [retraction_is_precategory] (stretch)

    The book's exercise 2 after Proposition 1.4.3: the objects of [C] with
    retraction pairs as arrows form a category [C_Ret].  The data are given;
    prove the laws and that arrows form sets.  You will want a lemma saying
    that two retraction pairs are equal when their sections and their
    retractions are; prove it by destructing both pairs and using path
    induction ([induction e] on a path [e : x = y] whose right end is a
    variable).  [isaset_retraction] is in the library. *)

Section RetractionCategory.
Context (C : category).

Definition retraction_ob_mor : precategory_ob_mor :=
  make_precategory_ob_mor C (λ a b, retraction a b).

Definition retraction_data : precategory_data :=
  make_precategory_data retraction_ob_mor
    (λ a, make_retraction (identity a) (identity a) (id_left (identity a)))
    (λ a b c r r', compose_retraction r r').

Lemma retraction_is_precategory : is_precategory retraction_data.
Proof.
(* FILL IN HERE *)
Admitted.

Lemma retraction_has_homsets : has_homsets retraction_ob_mor.
Proof.
(* FILL IN HERE *)
Admitted.

End RetractionCategory.
