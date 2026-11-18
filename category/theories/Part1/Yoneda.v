(** * Representable functors, the Yoneda lemma, and presheaves

    Book §3.5–3.6.

    UniMath: [CategoryTheory.covyoneda], [CategoryTheory.yoneda],
    [CategoryTheory.RepresentableFunctors.Representation] (discussed, not
    imported), [CategoryTheory.Presheaf], [CategoryTheory.FunctorCategory],
    [CategoryTheory.Core.Functors]. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Core.NaturalTransformations.
Require Import UniMath.CategoryTheory.FunctorCategory.
Require Import UniMath.CategoryTheory.opp_precat.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Limits.Pullbacks.
Require Import UniMath.CategoryTheory.Exponentials.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Limits.
Require Import UniMath.CategoryTheory.yoneda.
Require Import UniMath.CategoryTheory.covyoneda.
Require Import UniMath.CategoryTheory.Presheaf.
Require Import CTS.Prelude.
Require Import CTS.Part1.Functors.
Require Import CTS.Part1.NatTrans.

Local Open Scope cat.

(** ** Introduction

    In [NatTrans.v] the product [a × b] was characterized by a natural
    isomorphism between two functors into [Set]: arrows [c --> a × b]
    correspond, naturally in [c], to pairs of arrows [c --> a] and
    [c --> b].  Exponents have the same kind of description.  A functor
    into [Set] that is isomorphic to a hom-functor in this way is called
    _representable_, and the object that does the representing is
    determined up to isomorphism.  So "universal properties" are statements
    of representability.

    The Yoneda lemma says what natural transformations out of a
    hom-functor are: a natural transformation [C[r,_] -> K] is the same
    thing as an element of the set [K(r)].  Its corollary, the Yoneda
    embedding, says that the hom-functors faithfully reflect the whole of
    [C]: an object is known by the arrows out of it (or into it).  The
    lemma is the reason why constructions in [C] can be checked "on
    elements", by computing in [Set].

    Section 3.6 then studies the category of presheaves [C^op -> Set],
    into which [C] embeds by Yoneda, and which has all the structure that
    [Set] has: limits, and exponents. *)

(** ** Definition 3.5.1: representable functors

    The book: [K : C -> Set] is representable if there are an object [r]
    and a natural isomorphism [φ : K ≅ C[r,_]].

    UniMath states representability only for presheaves, and in a different
    form (see the remark below).  We add the book's notion.  The data of a
    _representation_ is the object and the isomorphism, a Σ-type; the
    covariant hom-functor [C[r,_]] is [covyoneda_objects C r], seen in
    [Functors.v]. *)

Definition representation {C : category} (K : C ⟶ HSET) : UU :=
  ∑ r : C, nat_z_iso K (covyoneda_objects C r).

(** The book's "there exist an object and an isomorphism" is a property of
    [K].  A representation is data: it _chooses_ the object and the
    isomorphism.  To get a property we truncate, so that the statement
    only says that a representation exists.  The truncation [∥ X ∥] of a
    type is the proposition "[X] has an element" (see
    [Preliminaries/UnivalentFoundations.v]), and [isapropishinh] says that
    it is indeed a proposition. *)

Definition is_representable {C : category} (K : C ⟶ HSET) : UU := ∥ representation K ∥.

Lemma isaprop_is_representable {C : category} (K : C ⟶ HSET) :
  isaprop (is_representable K).
Proof. exact: isapropishinh. Qed.

(** The simplest example: a hom-functor is represented by its own object,
    via the identity natural isomorphism [nat_z_iso_id]. *)

Definition hom_representation {C : category} (a : C) : representation (covyoneda_objects C a) :=
  a ,, nat_z_iso_id _.

(** A less trivial one is the exercise [identity_representation]: the
    identity functor of [HSET] is represented by the one-point set, since
    an element of [A] is the same as a function [1 -> A].

    The book's motivating examples are contravariant: the functor
    [C × C[_,(a,b)] ∘ Δ] of [NatTrans.v] is represented by [a × b].  The
    dual notion (which the book leaves to the reader) replaces [C[r,_]] by
    the contravariant hom-functor [C[_,r]], UniMath's [yoneda_objects C r]: *)

Definition presheaf_representation {C : category} (F : op_cat C ⟶ HSET) : UU :=
  ∑ r : C, nat_z_iso F (yoneda_objects C r).

(** Proposition 3.3.1, as proved in [NatTrans.v], is then a representation
    of [hom_pair_functor a b]: *)

Definition hom_pair_representation {C : category} (P : BinProducts C) (a b : C) :
  presheaf_representation (hom_pair_functor a b) :=
  BinProductObject C (P a b) ,, pairing_nat_z_iso P a b.

(** *** Remark: representations in UniMath, and why choosing is harmless

    UniMath's [Representation X], for a presheaf [X : [C^op, HSET]] (in
    [RepresentableFunctors/Representation.v]), is a pair of an object [c]
    and a _universal element_ [x ∈ X(c)]: one such that every element of
    [X(c')] is [X(f)(x)] for exactly one [f : c' --> c].  By the Yoneda
    lemma below, a universal element is the same as a natural isomorphism
    [C[_,c] ≅ X], so the two notions agree.  UniMath also has the truncated
    [isRepresentable X := ∥ Representation X ∥].

    The interesting fact is [isaprop_Representation]: when [C] is a
    _univalent_ category, [Representation X] is already a proposition, so
    the truncation changes nothing.  The reason is the uniqueness of
    representing objects: two representations of the same functor have
    isomorphic objects (our exercise [representation_unique]), the
    isomorphism is unique once it is required to be compatible with the
    representations, and in a univalent category isomorphic objects are
    equal.  So "there is a representing object" and "here is the
    representing object" are the same statement, and the chosen structures
    of this development ([BinProducts], [Exponentials]) are, in univalent
    categories, mere properties of the category. *)

(** ** The key observation before the Yoneda lemma

    Let [φ : C[r,_] -> K] be a natural transformation.  Then [φ] is
    determined by the single element [φ_r(id_r) ∈ K(r)]: for [f : r --> d],
    [φ_d(f) = φ_d(id_r · f) = K(f)(φ_r(id_r))].

    The second equation is the naturality square of [φ] at the arrow [f],
    applied to the element [id_r].  Naturality is an equation between
    _functions_ [C[r,r] -> K(d)]; to use it at one argument we apply
    [eqtohomot], which turns an equation [p = q] between functions into the
    family of equations [p x = q x].  After [cbn], the hypothesis [e] reads
    [φ d (identity r · f) = #K f (φ r (identity r))], and [id_left]
    simplifies its left side.  ([rewrite ... in e] rewrites in a hypothesis
    instead of the goal.) *)

Section YonedaLemma.
Context {C : category} (r : C) (K : C ⟶ HSET).

Lemma nat_trans_from_hom_determined (φ : covyoneda_objects C r ⟹ K) {d : C} (f : r --> d) :
  φ d f = #K f (φ r (identity r)).
Proof.
have e := eqtohomot (nat_trans_ax φ r d f) (identity r).
cbn in e; rewrite id_left in e.
exact: e.
Qed.

(** ** Lemma 3.5.2: the Yoneda lemma

    The book: the map [ψ : Nat(C[r,_], K) -> K(r)] that sends [φ] to
    [φ_r(id_r)] is an isomorphism (of sets), natural in [r] and in [K].

    The map [ψ] is UniMath's [covyoneda_map_1], by computation. *)

Definition yoneda_book_map (φ : covyoneda_objects C r ⟹ K) : pr1hSet (K r) :=
  φ r (identity r).

Lemma yoneda_book_map_is_covyoneda_map_1 (φ : covyoneda_objects C r ⟹ K) :
  yoneda_book_map φ = covyoneda_map_1 C r K φ.
Proof. exact: idpath. Qed.

(** The inverse is suggested by the observation: an element [x ∈ K(r)]
    gives the family [λ d f, K(f)(x)].  It is natural because [K] preserves
    composition: at [g : d --> d'] both sides of the square send [f] to
    [K(f · g)(x) = K(g)(K(f)(x))], which is [functor_comp] applied to [x]. *)

Definition yoneda_book_inv_data (x : pr1hSet (K r)) : nat_trans_data (covyoneda_objects C r) K :=
  λ d f, #K f x.

Lemma yoneda_book_inv_is_nat_trans (x : pr1hSet (K r)) :
  is_nat_trans (covyoneda_objects C r) K (yoneda_book_inv_data x).
Proof.
move=> d d' g; apply: funextfun => f; cbn.
exact: (eqtohomot (functor_comp K f g) x).
Qed.

Definition yoneda_book_inv (x : pr1hSet (K r)) : covyoneda_objects C r ⟹ K :=
  make_nat_trans _ _ _ (yoneda_book_inv_is_nat_trans x).

(** This is UniMath's [covyoneda_map_2].  Now the two round trips.

    Starting from [φ]: the natural transformation rebuilt from [ψ(φ)] has
    component [f ↦ K(f)(φ_r(id_r))] at [d], and this is [φ_d(f)] by the
    observation.  Since natural transformations are equal when their
    components are ([book_nat_trans_eq] of [NatTrans.v]), and components
    are functions (compared with [funextfun]), this is the whole proof. *)

Lemma yoneda_book_inv_map (φ : covyoneda_objects C r ⟹ K) :
  yoneda_book_inv (yoneda_book_map φ) = φ.
Proof.
apply: book_nat_trans_eq => d; apply: funextfun => f.
exact: (! nat_trans_from_hom_determined φ f).
Qed.

(** Starting from [x]: [ψ] of the rebuilt transformation is [K(id_r)(x)],
    which is [x] because [K] preserves identities. *)

Lemma yoneda_book_map_inv (x : pr1hSet (K r)) : yoneda_book_map (yoneda_book_inv x) = x.
Proof. exact: (eqtohomot (functor_id K r) x). Qed.

(** The key step was the observation [nat_trans_from_hom_determined]: the
    rest is bookkeeping, plus the fact that a natural transformation is
    determined by its components.

    Two functions inverse to each other give an equivalence of types
    ([weq_iso]).  UniMath's versions are [covyoneda_weq] and, as an
    isomorphism in [HSET], [covyoneda_iso_sets].  The set
    [Nat(C[r,_], K)] is an object of [HSET] because natural
    transformations into [HSET] form a set ([isaset_nat_trans]); this is
    where the book needs [C] to be locally small. *)

Definition yoneda_book_weq : (covyoneda_objects C r ⟹ K) ≃ pr1hSet (K r) :=
  weq_iso yoneda_book_map yoneda_book_inv yoneda_book_inv_map yoneda_book_map_inv.

End YonedaLemma.

(** *** Naturality of the Yoneda bijection

    Naturality in [K]: for [μ : K -> K'], [ψ(φ ; μ) = μ_r(ψ(φ))].  Both
    sides are [μ_r(φ_r(id_r))], so this holds by computation. *)

Lemma yoneda_book_map_natural_K {C : category} {r : C} {K K' : C ⟶ HSET}
    (μ : K ⟹ K') (φ : covyoneda_objects C r ⟹ K) :
  yoneda_book_map r K' (nat_trans_comp _ _ _ φ μ) = μ r (yoneda_book_map r K φ).
Proof. exact: idpath. Qed.

(** Naturality in [r] involves the transformation [C[f,_] : C[d,_] -> C[r,_]]
    of Example 3.2.2, for [f : r --> d]; it is the exercise
    [yoneda_book_map_natural_r].  UniMath proves the naturality of the
    contravariant version as [is_natural_yoneda_iso]. *)

(** *** The contravariant Yoneda lemma

    UniMath's main file [yoneda.v] has the dual statement, for presheaves
    [F : C^op -> Set] and the contravariant hom-functor [C[_,r]]:
    [yoneda_map_1 C r F] sends a natural transformation
    [yoneda_objects C r ⟹ F] to its value at [identity r], [yoneda_map_2] is the
    inverse, and [yoneda_iso_sets] packages the bijection as an isomorphism
    in [HSET].  The proof is the dual one; the observation in this form is
    the exercise [yoneda_nat_trans_determined]. *)

Lemma yoneda_map_1_book {C : category} (r : C) (F : C^op ⟶ HSET) (φ : yoneda_objects C r ⟹ F) :
  yoneda_map_1 C r F φ = φ r (identity r).
Proof. exact: idpath. Qed.

(** ** Proposition 3.5.3: the Yoneda embeddings

    (i) The covariant one sends [r] to [C[r,_]] and [g : d --> r] to
    [C[g,_] : C[r,_] -> C[d,_]], pre-composition with [g].  It is a functor
    [C^op -> Funct(C, Set)]: UniMath's [covyoneda C].

    (ii) The contravariant one sends [r] to [C[_,r]] and [g : d --> r] to
    [C[_,g]], post-composition with [g].  It is a covariant functor
    [C -> Funct(C^op, Set)]: UniMath's [yoneda C].

    On arrows, by computation: *)

Lemma covyoneda_mor_book {C : category} {r d : C} (g : C⟦d, r⟧) (c : C) (f : C⟦r, c⟧) :
  (#(covyoneda C) g : nat_trans _ _) c f = f ∘ g.
Proof. exact: idpath. Qed.

Lemma yoneda_mor_book {C : category} {d r : C} (g : C⟦d, r⟧) (c : C) (f : C⟦c, d⟧) :
  (#(yoneda C) g : nat_trans _ _) c f = g ∘ f.
Proof. exact: idpath. Qed.

(** The book proves that [Y] preserves composition by a calculation on
    components ([is_functor_covyoneda] in the library), and deduces that
    [Y] is full and faithful from the Yoneda lemma with [K = C[d,_]].  We
    carry out that deduction.

    Fully faithful means that each map [g ↦ C[g,_]] from [C⟦d, r⟧] to
    [Nat(C[r,_], C[d,_])] is an equivalence.  Take [K = C[d,_]] in the
    Yoneda lemma: the inverse map [x ↦ (λ c f, K(f)(x))] sends
    [x : C⟦d, r⟧] to the family [λ c f, x · f], which is [C[x,_]].  So the
    action of [covyoneda C] on arrows agrees, pointwise, with the inverse
    of the Yoneda equivalence, and the inverse of an equivalence is an
    equivalence ([isweqinvmap]).  [isweqhomot] transfers the property of
    being an equivalence along a pointwise equality ([~]) of functions.
    The pointwise equality itself holds componentwise by computation. *)

Lemma covyoneda_fully_faithful_book (C : category) : fully_faithful (covyoneda C).
Proof.
move=> r d.
refine (isweqhomot (invmap (@yoneda_book_weq C r (covyoneda_objects C d))) _ _ _).
- move=> x; apply: book_nat_trans_eq => c; apply: funextfun => f.
  exact: idpath.
- exact: isweqinvmap.
Qed.

(** The library's proofs are [covyoneda_fully_faithful] and
    [yoneda_fully_faithful].  The book's "full embedding" also asks for
    injectivity on objects; [Functors.v] explains why UniMath replaces that
    by "fully faithful".  The two halves, full and faithful, are recovered
    with [fully_faithful_implies_full_and_faithful]: *)

Lemma yoneda_full_and_faithful (C : category) : full_and_faithful (yoneda C).
Proof.
apply: fully_faithful_implies_full_and_faithful.
exact: yoneda_fully_faithful.
Qed.

(** *** Remark: Yoneda and univalence

    A fully faithful functor reflects isomorphisms: [weq_ff_functor_on_z_iso]
    says that, for fully faithful [F], [F] induces an equivalence between
    [z_iso a b] and [z_iso (F a) (F b)].  For the Yoneda embedding this
    means: [C[_,a] ≅ C[_,b]] as presheaves iff [a ≅ b].  This is how the
    uniqueness of representing objects is proved (exercise
    [representation_unique]).  If moreover [C] is univalent, so is the
    presheaf category, and the embedding is an inclusion on objects
    ([ff_is_inclusion_on_objects]): an object _is_ its hom-functor, up to
    equality and not only up to isomorphism. *)

(** ** §3.6: presheaves

    A _presheaf_ on [C] is a functor [C^op -> Set], and presheaves with
    natural transformations form the functor category
    [Funct(C^op, Set)].  UniMath's notation is [PreShv C] for
    [[C^op, HSET]] (from [Presheaf.v]).  By the Yoneda embedding (ii), [C]
    is equivalent to a full subcategory of [PreShv C]. *)

Lemma PreShv_unfold (C : category) : PreShv C = [C^op, HSET].
Proof. exact: idpath. Qed.

(** *** A concrete presheaf: subsets

    The contravariant power-set functor [preimage_functor] of [Functors.v]
    is a presheaf on [HSET]: it sends [A] to the set of subsets of [A], and
    [f : A -> B] to the inverse image.  It is representable, and the
    representing object is the set of propositions [hProp_set]: a subset of
    [A] _is_ a function [A -> hProp], and the inverse image along [f] is
    pre-composition with [f].  So the components of the isomorphism
    [P ≅ HSET[_, hProp]] are identities, and both naturality and the
    inverse equations hold by computation. *)

Definition preimage_rep_data :
  nat_trans_data preimage_functor (yoneda_objects HSET hProp_set) :=
  λ (A : hSet) (S : hsubtype A), S.

Lemma preimage_rep_is_nat_trans :
  is_nat_trans preimage_functor (yoneda_objects HSET hProp_set) preimage_rep_data.
Proof. by []. Qed.

Definition preimage_rep : preimage_functor ⟹ yoneda_objects HSET hProp_set :=
  make_nat_trans _ _ _ preimage_rep_is_nat_trans.

Lemma preimage_rep_is_nat_z_iso : is_nat_z_iso preimage_rep.
Proof. by move=> A; exists (λ S, S). Qed.

Definition preimage_representation : presheaf_representation preimage_functor :=
  hProp_set ,, make_nat_z_iso _ _ _ preimage_rep_is_nat_z_iso.

(** *** Remark: [hProp] as a subobject classifier

    On paper, [P(A) ≅ Set[A, 2]] needs the law of excluded middle (a subset
    is decided by its characteristic function only classically).  Here the
    representing object is [hProp], the type of all propositions, and no
    classical principle is used.  This is the subobject classifier of
    [HSET] (book §2.7): [hProp] plays the role of the object of truth
    values.  That [hProp] is a set ([isasethProp]) is a consequence of
    univalence for propositions.  (That [hProp] lives in the same universe
    as the sets it classifies is one of the size issues that UniMath's
    disabled universe checking glosses over.) *)

(** *** Theorem 3.6.1: presheaves have pullbacks and are Cartesian closed

    (The book numbers it 3.5.1.)  The book constructs the terminal
    presheaf (constantly the one-point set), pullbacks computed objectwise,
    products as pullbacks over the terminal object, and exponents through
    the Yoneda lemma: [G^F(c) = Nat(C[_,c] × F, G)].

    All of this is in the library, for limits of any shape: *)

Definition PreShv_terminal (C : category) : Terminal (PreShv C) := Terminal_PreShv.

Definition PreShv_pullbacks (C : category) : Pullbacks (PreShv C) := Pullbacks_PreShv.

Definition PreShv_CCC (C : category) :
  Terminal (PreShv C) × ∑ P : BinProducts (PreShv C), Exponentials P :=
  Terminal_PreShv ,, BinProducts_PreShv ,, Exponentials_PreShv.

(** Limits in [PreShv C] are computed objectwise, as the book says, and the
    library's constructions compute: the terminal presheaf is the
    one-point set at every object, and the product of [F] and [G] at [c] is
    the product set [F c × G c]. *)

Lemma PreShv_terminal_ob {C : category} (c : C) :
  pr1hSet ((TerminalObject (PreShv_terminal C) : functor _ _) c) = unit.
Proof. exact: idpath. Qed.

Lemma PreShv_product_ob {C : category} (F G : PreShv C) (c : C) :
  pr1hSet ((BinProductObject _ (BinProducts_PreShv F G) : functor _ _) c)
  = (pr1hSet ((F : functor _ _) c) × pr1hSet ((G : functor _ _) c))%type.
Proof. exact: idpath. Qed.

(** The exponent is read here, not reproved.  [Exponentials_PreShv] is
    [Exponentials_functor_HSET] (in [Categories/HSET/Structures.v]) for the
    category [C^op], which builds, for functors [P Q : D -> HSET], the
    functor [Q^P] with [Q^P(d) = Nat(D[d,_] × P, Q)], exactly the book's
    formula with [D = C^op]; evaluation sends [(y, θ)] to [θ_d(id_d, y)],
    the book's [ε(σ, n) = σ(d)(id_d, n)].  The library proves the universal
    property through coreflections (universal arrows, book chapter 5) rather
    than through the two equations the book checks. *)

(** ** Summary

    - Definition 3.5.1, added: [representation K] (chosen) and
      [is_representable K] (truncated); the dual
      [presheaf_representation]; examples [hom_representation],
      [hom_pair_representation] (products), [preimage_representation]
      (subsets, represented by [hProp]).
    - The observation [nat_trans_from_hom_determined] and the Yoneda lemma
      in the book's form: [yoneda_book_map] (= [covyoneda_map_1]),
      [yoneda_book_inv] (= [covyoneda_map_2]), the round trips, and
      [yoneda_book_weq] (compare [covyoneda_weq], [covyoneda_iso_sets]);
      naturality in [K] by computation.
    - The Yoneda embeddings [covyoneda] and [yoneda]; full faithfulness of
      the first derived from the Yoneda lemma
      ([covyoneda_fully_faithful_book]), against the library's
      [covyoneda_fully_faithful] and [yoneda_fully_faithful].
    - Presheaves [PreShv C]; Theorem 3.6.1 from the library:
      [Terminal_PreShv], [Pullbacks_PreShv], [BinProducts_PreShv],
      [Exponentials_PreShv].

    ** UniMath pointers

    - [CategoryTheory/yoneda.v] and [CategoryTheory/covyoneda.v]: the two
      Yoneda lemmas and embeddings, and naturality of the Yoneda bijection.
    - [CategoryTheory/RepresentableFunctors/Representation.v]: universal
      elements, representations, [isaprop_Representation].
    - [CategoryTheory/Presheaf.v]: limits, colimits and exponentials of
      presheaves, and the presheaf of sieves [Ω_PreShv], the subobject
      classifier of a presheaf topos.
    - [CategoryTheory/Categories/HSET/Structures.v]: the exponential of
      functors into [HSET]. *)

(** ** Exercises *)

(** **** Exercise: [yoneda_book_map_natural_r] (recommended)

    Naturality of the Yoneda bijection in [r].  For [f : r --> d], the
    transformation [hom_precomp_nat_trans f : C[d,_] -> C[r,_]] of
    [NatTrans.v] is Example 3.2.2.  Show that [ψ_d(C[f,_] ; φ) = K(f)(ψ_r(φ))].
    After [cbn], unfold [hom_precomp_data] and use the observation. *)

Lemma yoneda_book_map_natural_r {C : category} {r d : C} (K : C ⟶ HSET) (f : r --> d)
    (φ : covyoneda_objects C r ⟹ K) :
  yoneda_book_map d K (nat_trans_comp _ _ _ (hom_precomp_nat_trans f) φ)
  = #K f (yoneda_book_map r K φ).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [representation_unique] (recommended)

    Representing objects are unique up to isomorphism.  From two
    representations, compose one isomorphism with the inverse of the other
    to get [C[r,_] ≅ C[r',_]] ([nat_z_iso_comp], [nat_z_iso_inv]); turn it
    into an isomorphism in [[C, HSET]] ([z_iso_from_nat_z_iso]); pull it
    back along the fully faithful [covyoneda C] with
    [weq_ff_functor_on_z_iso] (give its implicit arguments explicitly, as
    [@weq_ff_functor_on_z_iso (op_category C) [C, HSET] (covyoneda C)]);
    and convert the resulting isomorphism of [C^op] into one of [C]
    ([op_z_iso_is_cat_z_iso]). *)

Definition representation_unique {C : category} {K : C ⟶ HSET} (R R' : representation K) :
  z_iso (pr1 R) (pr1 R').
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [identity_representation] (practice)

    The identity functor of [HSET] is represented by the one-point set
    [unitset]: an element of [A] is a function [unit → A].  The component
    at [A] sends [a] to [λ _, a]; its inverse evaluates at [tt].  For the
    equation between functions [unit → A], use [funextfun] and the intro
    pattern [[]] for the element of [unit]. *)

Definition identity_representation : representation (functor_identity HSET).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [yoneda_nat_trans_determined] (practice)

    The observation for the contravariant Yoneda lemma: a natural
    transformation [φ : C[_,r] -> F] into a presheaf is determined by
    [φ_r(id_r)].  Adapt the proof of [nat_trans_from_hom_determined]. *)

Lemma yoneda_nat_trans_determined {C : category} (r : C) (F : C^op ⟶ HSET)
    (φ : yoneda_objects C r ⟹ F) {d : C} (f : d --> r) :
  φ d f = #F f (φ r (identity r)).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [eval_at_is_functor] (practice)

    Evaluation at an object [c] is a functor [PreShv C -> HSET]: it sends a
    presheaf [F] to the set [F c] and a natural transformation [α] to its
    component [α c].  Prove the functor laws; think about why they hold by
    computation. *)

Definition eval_at_functor_data {C : category} (c : C) : functor_data (PreShv C) HSET :=
  make_functor_data (C := PreShv C) (C' := HSET) (λ F : PreShv C, (F : functor _ _) c)
    (λ F G (α : PreShv C ⟦F, G⟧), (α : nat_trans _ _) c).

Lemma eval_at_is_functor {C : category} (c : C) : is_functor (eval_at_functor_data c).
Proof.
(* FILL IN HERE *)
Admitted.
