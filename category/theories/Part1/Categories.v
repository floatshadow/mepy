(** * Categories: objects, arrows, and composition

    Book: sections 1.1 (Category: definition and examples), 1.2 (Diagrams),
    1.3 (Categories out of categories).

    UniMath: [CategoryTheory.Core.Categories], [CategoryTheory.Categories.HSET.Core],
    [CategoryTheory.Categories.PreorderCategory.Core],
    [CategoryTheory.Categories.MonoidToCategory],
    [CategoryTheory.Categories.StandardCategories], [CategoryTheory.Categories.Rel],
    [CategoryTheory.Subcategory.Core], [CategoryTheory.Subcategory.Full],
    [CategoryTheory.opp_precat], [CategoryTheory.PrecategoryBinProduct],
    [CategoryTheory.slicecat], [CategoryTheory.coslicecat],
    [CategoryTheory.Core.Univalence]. *)

Require Import UniMath.Algebra.Monoids.
Require Import UniMath.NumberSystems.NaturalNumbersAlgebra.
Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Core.Univalence.
Require Import UniMath.CategoryTheory.Groupoids.
Require Import UniMath.CategoryTheory.opp_precat.
Require Import UniMath.CategoryTheory.PrecategoryBinProduct.
Require Import UniMath.CategoryTheory.slicecat.
Require Import UniMath.CategoryTheory.coslicecat.
Require Import UniMath.CategoryTheory.Subcategory.Core.
Require Import UniMath.CategoryTheory.Subcategory.Full.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Univalence.
Require Import UniMath.CategoryTheory.Categories.PreorderCategory.Core.
Require Import UniMath.CategoryTheory.Categories.MonoidToCategory.
Require Import UniMath.CategoryTheory.Categories.StandardCategories.
Require Import UniMath.CategoryTheory.Categories.Rel.
Require Import CTS.Prelude.

Local Open Scope cat.

(** ** Introduction

    The book opens by describing category theory as a theory of functions in
    which the only basic operation is composition.  Objects have no visible
    elements; everything one may say about an object is said through the
    arrows into and out of it.  The authors compare this with abstract data
    types: a specification that hides its implementation.  That is the reason
    the subject matters for programming languages, and it is also the reason
    it can be formalized so directly: a category is a small algebraic
    structure, and a proof about it is a calculation with arrows.

    This chapter reads Definition 1.1.1 against UniMath's definition of a
    category, builds the book's first examples (sets, preorders, monoids, the
    categories [1] and [2], discrete categories, relations, deductive
    systems), shows how commuting diagrams become rewrite chains (section
    1.2), and covers the constructions of section 1.3: subcategories, dual
    categories, product categories, and slice categories.  A final section
    explains the one notion UniMath adds that the book does not have,
    univalence of a category.

    We rely on the preliminary chapters [Preliminaries/UnivalentFoundations]
    and [Preliminaries/Tactics] for the foundations ([UU], Σ-types, identity
    types, h-levels, truncation) and the SSReflect tactics.  When a notion from
    there is used for the first time, a one-line reminder is given.

    One convention to keep in mind from the start: UniMath writes composition
    in diagrammatic order.  [f · g] is "first [f], then [g]", the arrow the
    book writes [g ∘ f].  Rocq accepts the book's [g ∘ f] as input and prints
    it back as [f · g]. *)

(** ** 1.1 Definition 1.1.1, layer by layer

    The book defines a category as

    - a collection of objects and a collection of morphisms,
    - operations [dom] and [cod] assigning to each arrow its source and target,
    - an identity [id_b : b → b] for each object,
    - a composition [g ∘ f], defined when [dom(g) = cod(f)],

    subject to the identity law ([id_b ∘ f = f], [g ∘ id_b = g]) and the
    associative law ([(h ∘ g) ∘ f = h ∘ (g ∘ f)]).

    UniMath builds the same structure in four layers, each a Σ-type over the
    previous one.  (A Σ-type [∑ x : A, B x] is the type of pairs [(x ,, y)]
    with [y : B x]; [pr1] and [pr2] are its projections.)  We look at the
    layers one at a time. *)

(** *** Layer 1: objects and arrows

    The first layer, [precategory_ob_mor], is a type of objects together
    with a family of types of arrows, indexed by source and target. *)

Lemma precategory_ob_mor_book : precategory_ob_mor = ∑ ob : UU, ob → ob → UU.
Proof. exact: idpath. Qed.

(** [ob C] is the first component (and [C] itself is coerced to it, so we
    write [a : C]), and [C⟦a, b⟧], also written [a --> b], is the type of
    arrows from [a] to [b].  This is the book's notation [C[a,b]] made
    primary: instead of one collection of arrows with two functions [dom] and
    [cod], there is one type of arrows for each pair of objects.

    The book's collection [Mor_C] can be recovered as a Σ-type, and [dom] and
    [cod] become projections ([pr12 f] abbreviates [pr1 (pr2 f)]). *)

Definition arrows_total (C : precategory_ob_mor) : UU := ∑ (a b : C), a --> b.

Definition arrow_dom {C : precategory_ob_mor} (f : arrows_total C) : C := pr1 f.

Definition arrow_cod {C : precategory_ob_mor} (f : arrows_total C) : C := pr12 f.

(** Why not take this as the definition?  With [arrows_total], composition
    would need a hypothesis [arrow_cod f = arrow_dom g], an equation between
    objects, and the composite would have to be transported along it.  In
    univalent foundations an equation between objects is a type that may
    have several distinct elements (we shall see in the last section that
    for sets, two sets can be equal in as many ways as there are bijections
    between them).  Composition would then depend on which proof of
    [arrow_cod f = arrow_dom g] was supplied.  Indexing arrows by source and
    target turns "[dom(g) = cod(f)]" into a typing condition that Rocq checks,
    and no equation between objects ever appears. *)

(** *** Layer 2: identities and composition

    The second layer adds the operations. *)

Lemma precategory_id_comp_book (C : precategory_ob_mor) :
  precategory_id_comp C = ((∏ c : C, c --> c) × (∏ a b c : C, a --> b → b --> c → a --> c))%type.
Proof. exact: idpath. Qed.

(** A [precategory_data] is a [precategory_ob_mor] with these two operations,
    accessed as [identity c] and [compose f g], the latter written [f · g].
    (The [%type] annotation tells Rocq that [×] is the product of types; in
    the category scope [×] may mean something else.)

    The argument order of composition follows the order in which the arrows
    are traversed: [f : a --> b] first, then [g : b --> c].  The book's
    notation is accepted as input only. *)

Lemma compose_book_order {C : precategory_data} {a b c : C} (f : a --> b) (g : b --> c) :
  g ∘ f = f · g.
Proof. exact: idpath. Qed.

(** *** Layer 3: the laws

    [is_precategory] states the identity laws and associativity.  Note that
    associativity appears twice, once in each direction. *)

Lemma is_precategory_book (C : precategory_data) :
  is_precategory C =
  (((∏ (a b : C) (f : a --> b), identity a · f = f) ×
    (∏ (a b : C) (f : a --> b), f · identity b = f)) ×
   ((∏ (a b c d : C) (f : a --> b) (g : b --> c) (h : c --> d), f · (g · h) = (f · g) · h) ×
    (∏ (a b c d : C) (f : a --> b) (g : b --> c) (h : c --> d), (f · g) · h = f · (g · h))))%type.
Proof. exact: idpath. Qed.

(** The redundant second associativity law is there for the dual category
    (section 1.3.2): forming the dual swaps the two associativity laws, so
    with both present the dual of the dual is the original category on the
    nose, by computation.  When building a category one supplies only one
    direction, through [make_is_precategory_one_assoc], and the other is
    derived.

    A [precategory] is a [precategory_data] with a proof of
    [is_precategory].  The laws are available as [id_left], [id_right],
    [assoc] and [assoc'].  Here they are in the book's notation. *)

Section BookLaws.
Context {C : category} {a b c d : C}.
Context (f : a --> b) (g : b --> c) (h : c --> d).

(** The identity law: [id_b ∘ f = f] and [g ∘ id_b = g]. *)
Lemma book_identity_law_1 : identity b ∘ f = f.
Proof. exact: id_right. Qed.

Lemma book_identity_law_2 : g ∘ identity b = g.
Proof. exact: id_left. Qed.

(** The associative law: [(h ∘ g) ∘ f = h ∘ (g ∘ f)]. *)
Lemma book_associative_law : (h ∘ g) ∘ f = h ∘ (g ∘ f).
Proof. exact: assoc. Qed.

End BookLaws.

(** Notice the names: the book's first identity law ([id ∘ f = f]) is
    UniMath's [id_right], because in diagrammatic order the identity sits on
    the right of [f].  Proof scripts always think in UniMath's order. *)

(** *** Layer 4: arrows form sets

    The last layer has no counterpart in the book.  A [category] is a
    precategory together with [has_homsets]: every type of arrows [a --> b]
    is a set.  Recall that a type is a set ([isaset]) when any two of its
    elements are equal in at most one way, i.e. its identity types are
    propositions ([isaprop]: any two elements are equal). *)

Lemma category_book : category = ∑ C : precategory, ∏ a b : C, isaset (a --> b).
Proof. exact: idpath. Qed.

(** Why demand it?  In set-theoretic mathematics the collection [C[a,b]] is
    a set automatically, and an equation [f = g] between arrows is a yes/no
    statement.  In type theory an arbitrary type can have many different
    proofs of [f = g], and they would have to be tracked.  With
    [has_homsets], [f = g] is a proposition ([homset_property C a b f g]),
    and three things follow that the book takes for granted:

    - the laws themselves form a proposition ([isaprop_is_precategory]), so a
      category is determined by its data: [category_eq] says that two
      categories with equal data are equal;
    - properties of arrows built from equations, such as "monic" in the next
      chapter, are propositions;
    - constructions whose arrows are pairs of an arrow and an equation, such
      as the slice category below, again have sets of arrows.

    A "category" in which the arrows need not form a set is a
    [precategory].  An example is [type_precat], whose objects are all types
    and whose arrows are all functions: a function type [A → B] is a set
    only when [B] is.  Throughout this tutorial "category" means UniMath's
    [category].

    A first use of the layers: the book remarks that the identity of an
    object is unique.  Its proof, [id_b' = id_b ∘ id_b' = id_b], is a two-step
    rewrite. *)

Lemma identity_unique {C : category} {b : C} (i : b --> b)
  (hi : ∏ (a : C) (f : a --> b), f · i = f) : i = identity b.
Proof. by rewrite -(id_left i) hi. Qed.

(** The script reads: replace [i] by [identity b · i] (the [-] rewrites the
    law [id_left i : identity b · i = i] from right to left), then use the
    hypothesis at [f := identity b].  [by] closes the remaining goal
    [identity b = identity b]. *)

(** ** 1.1 Examples

    The book lists categories of structured sets and their structure
    preserving maps, then turns to examples whose objects are not sets at
    all.  We build the most important ones by hand from UniMath's [make_]
    constructors, layer by layer, and compare each with the library's. *)

(** *** The category of sets

    In univalent foundations not every type is a set, so the objects of the
    category of sets are the types that are sets: elements of [hSet], pairs
    of a type and a proof that it is a set.  An [hSet] is coerced to its
    underlying type, so [X : hSet] can be used as a type.  Arrows are all
    functions. *)

Definition set_ob_mor : precategory_ob_mor :=
  make_precategory_ob_mor hSet (λ X Y : hSet, X → Y).

Definition set_data : precategory_data :=
  make_precategory_data set_ob_mor (λ X x, x) (λ X Y Z f g x, g (f x)).

(** All three laws hold by computation.  For instance [identity X · f]
    unfolds to [λ x, f x], which Rocq identifies with [f] (the η rule for
    functions).  So the proof is [make_is_precategory_one_assoc] with every
    goal closed by [by]. *)

Lemma set_is_precategory : is_precategory set_data.
Proof. by apply: make_is_precategory_one_assoc. Qed.

Definition set_precategory : precategory :=
  make_precategory set_data set_is_precategory.

(** That the arrows form sets is where the restriction of objects to sets is
    needed: [X → Y] is a set because [Y] is.  The library lemma
    [isaset_set_fun_space] proves it, using function extensionality (two
    functions are equal when they agree at every argument), an axiom of
    UniMath. *)

Lemma set_has_homsets : has_homsets set_ob_mor.
Proof. by move=> X Y; exact: isaset_set_fun_space. Qed.

Definition set_category : category :=
  make_category set_precategory set_has_homsets.

(** UniMath's category of sets is [hset_category], written [HSET]
    ([CategoryTheory.Categories.HSET.Core]).  Its data are ours by
    computation: *)

Lemma set_data_is_HSET_data : set_data = hset_precategory_data.
Proof. exact: idpath. Qed.

(** The proofs of the laws differ (ours and the library's are separate
    [Qed] lemmas), but this does not matter: the laws are propositions, so
    [category_eq] turns the equality of data into an equality of categories.
    This is the first place where [has_homsets] earns its keep.  The equality
    is data rather than a proposition (categories do not form a set), so it
    is a [Definition] given by a term. *)

Definition set_category_is_HSET : set_category = HSET :=
  category_eq set_category HSET (idpath _).

(** Since composition is a program, arrows of [HSET] can be run.  Here the
    composite "first successor, then doubling" is applied to [3]. *)

Lemma HSET_compose_computes :
  @compose HSET natset natset natset (λ n, S n) (λ n, n + n) 3 = 8.
Proof. exact: idpath. Qed.

(** *** Preorders

    A category is a preorder when there is at most one arrow between any two
    objects.  Conversely, a preorder relation [R] on a type [X] (reflexive
    and transitive) gives a category with an arrow [a --> b] exactly when
    [R a b].  For "at most one arrow" to make sense in UniMath, [R] must be
    proposition-valued: an [hrel X] is a function [X → X → hProp], where
    [hProp] is the type of propositions.  Then all equations between arrows
    hold for the same reason: two elements of a proposition are equal. *)

Section PreorderCategory.
Context (X : UU) (R : hrel X) (Rrefl : isrefl R) (Rtrans : istrans R).

Definition preorder_ob_mor : precategory_ob_mor :=
  make_precategory_ob_mor X (λ a b, R a b).

Definition preorder_data : precategory_data :=
  make_precategory_data preorder_ob_mor
    (λ a, Rrefl a) (λ a b c f g, Rtrans a b c f g).

(** [proofirrelevance] turns [isaprop A] into "any two elements of [A] are
    equal"; [propproperty] extracts the proof that an [hProp] is a
    proposition. *)

Lemma preorder_arrow_eq {a b : preorder_data} (f g : a --> b) : f = g.
Proof. exact: proofirrelevance (propproperty (R a b)) f g. Qed.

Lemma preorder_is_precategory : is_precategory preorder_data.
Proof.
by apply: make_is_precategory_one_assoc => *; exact: preorder_arrow_eq.
Qed.

(** The [=> *] introduces all the universally quantified variables of each
    of the three goals at once, and the same [exact:] closes all three. *)

Definition preorder_precategory : precategory :=
  make_precategory preorder_data preorder_is_precategory.

(** A proposition is a set ([isasetaprop]), so each arrow type is a set. *)

Lemma preorder_has_homsets : has_homsets preorder_ob_mor.
Proof. by move=> a b; apply: isasetaprop; exact: propproperty. Qed.

Definition preorder_category : category :=
  make_category preorder_precategory preorder_has_homsets.

(** UniMath's version is [po_category]
    ([CategoryTheory.Categories.PreorderCategory.Core]), which takes the
    relation and its two properties bundled as a [po X].  The data agree by
    computation, and so the categories are equal. *)

Lemma preorder_data_is_po_data :
  preorder_data = po_precategory_data (make_po R (Rtrans ,, Rrefl)).
Proof. exact: idpath. Qed.

Definition preorder_category_is_po_category :
  preorder_category = po_category (make_po R (Rtrans ,, Rrefl)) :=
  category_eq preorder_category (po_category (make_po R (Rtrans ,, Rrefl))) (idpath _).

End PreorderCategory.

(** The book also observes that every category [C] determines a preorder
    on its objects: [a] is related to [b] when there is an arrow from [a] to
    [b].  "There is an arrow" must be a proposition here, while [a --> b] is
    a set that may have many elements.  The propositional truncation
    [∥ a --> b ∥] (the proposition "[a --> b] is inhabited", which forgets
    which arrow) is the right reading.  That it is a preorder is an exercise. *)

Definition arrow_rel (C : category) : hrel C := λ a b, ∥ a --> b ∥.

(** *** The categories [1] and [2]

    [1] has one object and one arrow; [2] has two objects [0] and [1], their
    identities, and one arrow from [0] to [1].  Both are preorders, so we get
    them from [preorder_category].  For [1] the relation is constantly
    [htrue], the true proposition, whose type is [unit] with the single
    element [tt]. *)

Definition one_category : category :=
  preorder_category unit (λ _ _, htrue) (λ _, tt) (λ _ _ _ _ _, tt).

(** For [2] we take the booleans, with [false] as [0] and [true] as [1]; the
    only missing arrow is from [true] to [false].  The relation is defined by
    pattern matching, and reflexivity and transitivity by case analysis.
    They are data (they become the identities and the composition), so they
    end with [Defined]. *)

Definition two_rel : hrel bool :=
  λ x y, match x, y with true, false => hfalse | _, _ => htrue end.

Definition two_refl : isrefl two_rel.
Proof. by case; exact: tt. Defined.

(** In [two_trans] the intro pattern [[] [] []] splits on the three
    booleans, giving eight cases.  In each, either the goal is [htrue] and
    [tt] proves it, or one of the hypotheses lives in [hfalse], the empty
    type, and [case:] on it closes the goal. *)

Definition two_trans : istrans two_rel.
Proof. move=> [] [] [] f g; solve [exact: tt | case: f | case: g]. Defined.

Definition two_category : category :=
  preorder_category bool two_rel two_refl two_trans.

Definition two_arrow : two_category⟦false, true⟧ := tt.

Lemma two_no_arrow_back : two_category⟦true, false⟧ → ∅.
Proof. by case. Qed.

(** UniMath has [unit_category] and the "directed interval"
    [directed_interval_precategory] ([CategoryTheory.Categories.StandardCategories]).
    The second is [2] with the arrow running from [true] to [false].  The
    first is built differently, as a discrete category, which leads to the
    next example. *)

(** *** Discrete categories

    The book calls a category discrete when every arrow is the identity of
    some object.  This cannot be said literally in type theory: for an arrow
    [f : a --> b], "[f] is the identity" only typechecks once we know
    [a = b].  UniMath's answer is to make the arrows from [a] to [b] the
    proofs of [a = b] themselves, with [idpath] as identity and path
    composition [p @ q] as composition.  For the arrows to form sets, the
    identity types of the objects must be sets.  (UniMath's [path_groupoid]
    asks exactly that.  Its arrows are then genuinely different paths in
    general, and the result is a groupoid, not a discrete category.)  When
    the objects form a set ([X : hSet]), [x = y] is a proposition, written
    [eqset x y] as an [hProp], and the discrete category is a preorder.  So
    the book's "every discrete category is a preorder" holds by
    construction. *)

Definition discrete_cat (X : hSet) : category :=
  preorder_category X (λ x y, eqset x y) (λ x, idpath x) (λ x y z p q, p @ q).

(** The library's [discrete_category_hset X] has the same data. *)

Lemma discrete_cat_data_book (X : hSet) :
  (discrete_cat X : precategory_data) = pr1 (discrete_category_hset X).
Proof. exact: idpath. Qed.

(** In this form, "every arrow is an identity" says that the only arrow
    from [x] to itself is [identity x]: *)

Lemma discrete_cat_endo_is_identity (X : hSet) (x : X) (f : discrete_cat X⟦x, x⟧) :
  f = @identity (discrete_cat X) x.
Proof. exact: preorder_arrow_eq. Qed.

(** UniMath's general notion [is_discrete C] asks that objects and arrows
    form sets, that every arrow is invertible, and that [C] is univalent
    (the last section explains this word).  [unit_category] is the discrete
    category on the one-element type. *)

(** *** A monoid as a one-object category

    A monoid is a set with an associative operation and a unit.  A category
    with one object has, as its arrows, exactly such a thing: composition is
    the operation and the identity is the unit.  Conversely, any monoid [M]
    is a category with one object, which we take to be [tt : unit].

    UniMath's monoids live in [Algebra.Monoids]: for [M : monoid], [x * y]
    is the operation and [1] the unit (in the scope [multmonoid]), with laws
    [assocax], [lunax], [runax].  We compose in the book's order, so that
    [f · g] is the product [g * f], as UniMath does. *)

Section MonoidCategory.
Context (M : monoid).
Local Open Scope multmonoid.

Definition monoid_cat_ob_mor : precategory_ob_mor :=
  make_precategory_ob_mor unit (λ _ _, M).

Definition monoid_cat_data : precategory_data :=
  make_precategory_data monoid_cat_ob_mor (λ _, 1) (λ _ _ _ f g, g * f).

(** The branching intro pattern [[a b f | a b f | a b c d f g h]] names the
    variables of the three goals separately.  Each goal is a monoid law once
    [·] is unfolded: [identity a · f = f] is [f * 1 = f], the right unit law
    [runax]; the second is the left unit law; associativity of [·] is
    [assocax] read backwards.  [exact:] sees through the unfolding. *)

Lemma monoid_cat_is_precategory : is_precategory monoid_cat_data.
Proof.
apply: make_is_precategory_one_assoc => [a b f | a b f | a b c d f g h].
- exact: runax.
- exact: lunax.
- exact: assocax.
Qed.

Definition monoid_cat_precategory : precategory :=
  make_precategory monoid_cat_data monoid_cat_is_precategory.

Lemma monoid_cat_has_homsets : has_homsets monoid_cat_ob_mor.
Proof. by move=> a b; exact: isasetmonoid. Qed.

Definition monoid_cat : category :=
  make_category monoid_cat_precategory monoid_cat_has_homsets.

(** UniMath's [monoid_to_category_ob_data]
    ([CategoryTheory.Categories.MonoidToCategory]) is the same data.  The
    library goes further and proves that this construction is a fully
    faithful functor from monoids to categories whose objects form a set. *)

Lemma monoid_cat_data_book : monoid_cat_data = monoid_to_category_ob_data M.
Proof. exact: idpath. Qed.

End MonoidCategory.

(** The natural numbers under addition, [nataddabmonoid], give a
    one-object category in which composing [2] with [3] is [5]. *)

Lemma monoid_cat_nat_computes :
  @compose (monoid_cat nataddabmonoid) tt tt tt 2 3 = 5.
Proof. exact: idpath. Qed.

(** The converse direction, that the arrows from an object to itself form a
    monoid in any category, is an exercise. *)

(** *** Relations

    The book's category [Rel] has sets as objects and relations as arrows.
    UniMath's [REL] ([CategoryTheory.Categories.Rel]) takes an arrow from [X]
    to [Y] to be a function [X → Y → hProp].  The identity is equality and
    the composite of [r] and [s] relates [x] to [z] when some [y] is related
    to both. *)

Lemma REL_identity_book (X : hSet) (x x' : X) : @identity REL X x x' = eqset x x'.
Proof. exact: idpath. Qed.

Lemma REL_compose_book (X Y Z : hSet) (r : REL⟦X, Y⟧) (s : REL⟦Y, Z⟧) (x : X) (z : Z) :
  (r · s) x z = (∃ y : Y, r x y × s y z)%type.
Proof. exact: idpath. Qed.

(** Two choices here are forced by univalent foundations.

    - The composite uses the truncated [∃ y, ...] rather than the Σ-type
      [∑ y, ...].  The Σ-type would remember a witness [y] and would not be a
      proposition, so the composite would not be a relation in the sense of
      [hProp]-valued functions, and [REL⟦X, Y⟧] would not be a set.
    - The laws are equations between functions into [hProp].  Proving them
      needs function extensionality and propositional extensionality
      ([hPropUnivalence]: two propositions that imply each other are equal).

    We do not rebuild [REL]; its proof of the laws in UniMath is short and
    worth reading.  An exercise asks you to show that taking graphs of
    functions respects composition. *)

(** *** Deductive systems

    In the book's last example, objects are propositions and an arrow
    [f : a → b] is a proof of [a ⊢ b], up to a suitable equivalence of proofs.
    The identity is the trivial proof and composition is the cut rule.  This
    is the paradigm of Part II of the book, where types are objects and terms
    are arrows.

    Univalent foundations gives a clean example at one extreme: take the
    propositions [hProp] as objects and implications as arrows.  An arrow
    [P → Q] is a function from proofs of [P] to proofs of [Q], so a proof in
    the type-theoretic sense; and since [Q] is a proposition, any two such
    proofs are equal.  This is the deductive system in which "a suitable
    equivalence" identifies all proofs, and it is a preorder.  [himpl P Q] is
    [P → Q] packaged as an [hProp]. *)

Definition entailment_category : category :=
  preorder_category hProp (λ P Q, himpl P Q) (λ P p, p) (λ P Q R f g p, g (f p)).

(** At the other extreme, objects are all types and arrows all functions,
    so different proofs of [A ⊢ B] stay different.  This is UniMath's
    [type_precat], which is only a precategory, for the reason given in
    layer 4.  Part II of the book sits in between: arrows are terms of the
    λ-calculus up to βη-conversion, and the chapter on the λ-calculus will
    have to prove that these form a set. *)

(** ** 1.2 Diagrams

    A diagram commutes when any two paths between the same two objects
    compose to the same arrow.  A statement "if these diagrams commute, then
    that one does" is a conditional equation, and its proof is a chain of
    rewrites.  The standard example is pasting two commuting squares:
<<
        f       g
    a ----> b ----> c
    |       |       |
  h |       | k     | l
    v       v       v
    a' ---> b' ---> c'
        f'      g'
>>
    If the left square ([f · k = h · f']) and the right square
    ([g · l = k · g']) commute, so does the outer rectangle.  In the book's
    notation the conclusion reads [l ∘ (g ∘ f) = (g' ∘ f') ∘ h]. *)

Section Pasting.
Context {C : category} {a b c a' b' c' : C}.
Context (f : a --> b) (g : b --> c) (f' : a' --> b') (g' : b' --> c').
Context (h : a --> a') (k : b --> b') (l : c --> c').

Lemma square_paste (sq1 : f · k = h · f') (sq2 : g · l = k · g') :
  (f · g) · l = h · (f' · g').
Proof. by rewrite assoc' sq2 assoc sq1 assoc'. Qed.

End Pasting.

(** Read the rewrite chain as a walk through the diagram: reassociate to
    expose [g · l], replace it by [k · g'] (the right square), reassociate to
    expose [f · k], replace it by [h · f'] (the left square), and reassociate
    once more.  Each [assoc] or [assoc'] moves a bracket; each hypothesis
    moves across one square.  When [rewrite assoc] picks a different redex
    than the one intended, instantiate it, as in [rewrite (assoc f k g')]. *)

(** ** 1.3 Categories out of categories *)

(** *** Definition 1.3.1: subcategories

    [D] is a subcategory of [C] when [Ob_D ⊆ Ob_C], [D[a,b] ⊆ C[a,b]], and
    identities and composition are those of [C].  It is full when
    [D[a,b] = C[a,b]].

    In UniMath a subset is a predicate: an [hsubtype A] is a function
    [A → hProp].  A sub-precategory is given by a predicate on objects and a
    predicate on each type of arrows, closed under identities and
    composition: *)

Lemma is_sub_precategory_book {C : category} (P : hsubtype C)
  (Q : ∏ a b : C, hsubtype (a --> b)) :
  is_sub_precategory P Q =
  ((∏ a : C, P a → Q a a (identity a)) ×
   (∏ (a b c : C) (f : a --> b) (g : b --> c), Q a b f → Q b c g → Q a c (f · g)))%type.
Proof. exact: idpath. Qed.

(** [sub_precategories C] is the type of such predicate pairs with the
    closure proof, and each is coerced to a [category].  Its objects are
    pairs of an object of [C] and a proof that it satisfies the predicate,
    and likewise for its arrows: *)

Lemma sub_ob_book {C : category} (D : sub_precategories C) :
  sub_ob D = ∑ a : C, sub_precategory_predicate_objects D a.
Proof. exact: idpath. Qed.

Lemma sub_precategory_morphisms_book {C : category} (D : sub_precategories C) (a b : C) :
  sub_precategory_morphisms D a b = ∑ f : a --> b, sub_precategory_predicate_morphisms D a b f.
Proof. exact: idpath. Qed.

(** So "[Ob_D ⊆ Ob_C]" is not a containment but an injection: the first
    projection from [∑ a, P a] to [ob C], which is injective because each
    [P a] is a proposition.  The same holds for arrows.  Why the predicates
    must be propositions: if [Q a b f] could have two different proofs, [f]
    would appear twice in [D].

    A full subcategory is given by a predicate on objects alone, with the
    always-true predicate on arrows ([full_sub_category C P]).  Its arrows
    are pairs [(f ,, tt)], so "[D[a,b] = C[a,b]]" becomes an equivalence of
    types rather than an equality.  An equivalence [A ≃ B] ([weq]) is a
    function with contractible fibres; [weqpr1] says that the first
    projection of a Σ-type whose second components are contractible is one. *)

Lemma full_sub_category_arrows {C : category} (P : hsubtype C) (a b : full_sub_category C P) :
  (a --> b) = ∑ f : pr1 a --> pr1 b, htrue.
Proof. exact: idpath. Qed.

Definition full_sub_category_arrows_weq {C : category} (P : hsubtype C)
  (a b : full_sub_category C P) : (a --> b) ≃ (pr1 a --> pr1 b) :=
  weqpr1 _ (λ _, iscontrunit).

(** UniMath has a subcategory we shall use in section 1.5:
    [subcategory_of_monics C] ([CategoryTheory.Monics]), with all objects and
    the monic arrows.  An exercise builds the analogous subcategory of
    [HSET] with injective functions. *)

(** *** Definition 1.3.2: the dual category

    [C^op] has the same objects and arrows as [C], with source and target
    exchanged: [C^op[b,a] = C[a,b]], [id^op_b = id_b] and
    [f ∘^op g = g ∘ f].  UniMath's [op_cat C], written [C^op], is this, on
    the nose. *)

Lemma op_cat_arrows (C : category) (a b : C) : (op_cat C)⟦b, a⟧ = C⟦a, b⟧.
Proof. exact: idpath. Qed.

Lemma op_cat_identity (C : category) (a : C) : @identity (op_cat C) a = identity a.
Proof. exact: idpath. Qed.

(** For [f : C⟦a, b⟧] and [g : C⟦b, c⟧], viewed as arrows [f : C^op⟦b, a⟧]
    and [g : C^op⟦c, b⟧], the book's [f ∘^op g] is [g ∘ f]: *)

Lemma op_cat_compose (C : category) {a b c : C} (f : C⟦a, b⟧) (g : C⟦b, c⟧) :
  @compose (op_cat C) c b a g f = g ∘ f.
Proof. exact: idpath. Qed.

(** The book notes that [(C^op)^op = C].  In UniMath this holds by
    computation: the double swap of sources and targets, of the identity
    laws, and of the two associativity laws gives back the original
    category, component by component, and Rocq identifies a pair with the
    pair of its projections.  This is why [is_precategory] lists
    associativity twice. *)

Lemma op_cat_involutive (C : category) : op_cat (op_cat C) = C.
Proof. exact: idpath. Qed.

(** The duality principle says that if a statement holds in every category,
    so does its dual, obtained by reversing arrows and composites.  In
    UniMath the dual of a lemma is the same lemma applied to [op_cat C].
    For example, an endomorphism [i : b --> b] that is a left unit for all
    arrows out of [b] is the identity.  This is [identity_unique] read in
    [C^op]: *)

Lemma identity_unique_left {C : category} {b : C} (i : b --> b)
  (hi : ∏ (c : C) (f : b --> c), i · f = f) : i = identity b.
Proof. exact: (@identity_unique (op_cat C) b i hi). Qed.

(** The hypothesis [hi] has exactly the type that [identity_unique] expects
    in [op_cat C], because composition there is composition in [C] with the
    arguments swapped.  No rewriting is needed; Rocq checks it by unfolding.

    The book's exercise "[Set^op] is a subcategory of [Rel], but not of
    [Set]" is about embeddings, which need functors (chapter 3).  UniMath's
    [Rel.v] contains the covariant half of the story, sending a function to
    its graph ([function_to_bin_hrel]). *)

(** *** Definition 1.3.3: the product category

    [C × D] has pairs of objects as objects and pairs of arrows as arrows,
    with identities and composition componentwise.  UniMath's
    [category_binproduct C D] is the same. *)

Section ProductCategory.
Context (C D : category).

Lemma category_binproduct_objects :
  ob (category_binproduct C D) = (ob C × ob D)%type.
Proof. exact: idpath. Qed.

Lemma category_binproduct_arrows (x y : category_binproduct C D) :
  (x --> y) = ((pr1 x --> pr1 y) × (pr2 x --> pr2 y))%type.
Proof. exact: idpath. Qed.

Lemma category_binproduct_identity (x : category_binproduct C D) :
  identity x = (identity (pr1 x) ,, identity (pr2 x)).
Proof. exact: idpath. Qed.

(** The book's [(f, g) ∘ (f', g') = (f ∘ f', g ∘ g')], in UniMath's order: *)

Lemma category_binproduct_compose (x y z : category_binproduct C D)
  (f : x --> y) (g : y --> z) :
  f · g = (pr1 f · pr1 g ,, pr2 f · pr2 g).
Proof. exact: idpath. Qed.

End ProductCategory.

(** *** Definition 1.3.4: the slice category

    The category [C ↓ a] of objects over [a] has as objects the arrows into
    [a].  An arrow from [f : b --> a] to [g : c --> a] is an arrow
    [h : b --> c] with [g ∘ h = f]:
<<
    b ----h----> c
      \        /
     f \      / g
        v    v
          a
>>
    UniMath's [slice_cat C a] is the same, with the condition written
    [f = h · g]. *)

Section Slice.
Context (C : category) (a : C).

Lemma slice_objects : ob (slice_cat C a) = ∑ b : C, b --> a.
Proof. exact: idpath. Qed.

Lemma slice_arrows (f g : slice_cat C a) :
  (f --> g) = ∑ h : pr1 f --> pr1 g, pr2 f = pr2 g ∘ h.
Proof. exact: idpath. Qed.

(** Identities and composition are those of [C], on the first component. *)

Lemma slice_identity (f : slice_cat C a) : pr1 (identity f) = identity (pr1 f).
Proof. exact: idpath. Qed.

Lemma slice_compose {f g k : slice_cat C a} (h : f --> g) (h' : g --> k) :
  pr1 (h · h') = pr1 h · pr1 h'.
Proof. exact: idpath. Qed.

End Slice.

(** An arrow of the slice is a pair of an arrow and an equation.  Because
    [C] has sets of arrows, the equation is a proposition and two slice
    arrows are equal when their first components are ([eq_mor_slicecat]).
    Without [has_homsets] this would fail and the slice would not have sets
    of arrows: this is the third consequence of layer 4 listed above. *)

(** *** The slice of [HSET] as indexed families

    The book suggests reading an object [g : B → A] of [Set ↓ A] as the
    family of fibres [g⁻¹(a)], indexed by [a ∈ A].  In UniMath the fibre of
    [g] over [a] is [hfiber g a], the type of pairs [(b ,, e)] with
    [e : g b = a].  An arrow [h] of the slice maps fibres to fibres: if [b] is
    in the fibre over [a], so is [h b].

    The proof of membership is built from the equation of the slice arrow,
    [pr2 h : g = h · g'], an equation between functions; [eqtohomot] turns
    it into pointwise equations [g b = g' (h b)].  The map is data, so it is
    written as a term. *)

Section SliceHSET.
Context (A : hSet).

Definition slice_HSET_fibre_map {g g' : slice_cat HSET A} (h : g --> g') (a : A) :
  hfiber (pr2 g) a → hfiber (pr2 g') a :=
  λ bp, (pr1 h (pr1 bp) ,, ! eqtohomot (pr2 h) (pr1 bp) @ pr2 bp).

End SliceHSET.

(** Conversely, a function that sends each fibre to the corresponding fibre
    is a slice arrow (an exercise).  The book calls an object [g : A → I] of
    [C/I] a generalized object at stage [I], and a section [s] of [g]
    (with [g ∘ s = id]) picks an element in every fibre (another exercise).

    The dual notion, the category [a ↑ C] of objects under [a], is the
    book's exercise at the end of section 1.3; it is the last exercise of
    this chapter.  UniMath calls it [coslice_cat C a]. *)

(** ** What univalence adds

    Everything so far translates the book.  UniMath has one more notion, and
    the name of the library is taken from it, so we explain it here even
    though the book never needs it.

    In a category there are two ways for objects [a] and [b] to be "the
    same": an equality [p : a = b] in the type [ob C], and an isomorphism
    [z_iso a b] (an arrow with a two-sided inverse; the next chapter treats
    them in detail).  Every equality gives an isomorphism, [idtoiso p], by
    path induction (to define something for every path [p : a = b] it
    suffices to define it for [idpath a]): the identity path gives the
    identity isomorphism. *)

Lemma idtoiso_idpath_book {C : category} (a : C) : pr1 (idtoiso (idpath a)) = identity a.
Proof. exact: idpath. Qed.

(** A category is univalent when this map is an equivalence for all [a] and
    [b] ([isweq] is the property of being an equivalence): isomorphic objects
    are equal, in exactly as many ways as they are isomorphic. *)

Lemma is_univalent_book (C : category) :
  is_univalent C = ∏ a b : C, isweq (λ p : a = b, idtoiso p).
Proof. exact: idpath. Qed.

(** [univalent_category] is a category with this property.  The main
    example is [HSET]: its univalence ([is_univalent_HSET]) is the
    univalence axiom restricted to sets, and [hset_id_weq_z_iso] says that
    an equality between two sets is the same as a bijection between them.
    Because [boolset] has two bijections to itself (the identity and
    negation), it is equal to itself in two different ways; this is why
    the objects of a category cannot be assumed to form a set, and why
    section 1.1 avoided equations between objects.

    Not every category is univalent.  The chaotic category on a type [X] has
    exactly one arrow between any two objects, so any two objects are
    isomorphic; for univalence they would all have to be equal. *)

Definition chaotic_category (X : UU) : category :=
  preorder_category X (λ _ _, htrue) (λ _, tt) (λ _ _ _ _ _, tt).

(** The isomorphism between any two objects: both arrows are [tt], and the
    two equations hold because arrows are elements of a proposition.
    [make_z_iso] takes the arrow, its inverse, and the pair of equations. *)

Lemma chaotic_is_inverse {X : UU} (x y : chaotic_category X) :
  @is_inverse_in_precat (chaotic_category X) x y tt tt.
Proof. by split; exact: preorder_arrow_eq. Qed.

Definition chaotic_z_iso {X : UU} (x y : chaotic_category X) : z_iso x y :=
  @make_z_iso (chaotic_category X) x y tt tt (chaotic_is_inverse x y).

(** On the booleans, univalence would make [true] equal to [false].
    [isotoid] is the inverse of [idtoiso] that univalence provides, and
    [nopathstruetofalse] refutes [true = false]. *)

Lemma chaotic_bool_not_univalent : is_univalent (chaotic_category bool) → ∅.
Proof.
move=> H; apply: nopathstruetofalse.
exact: (isotoid _ H (chaotic_z_iso true false)).
Qed.

(** For preorders the library proves the general fact
    ([po_category_is_univalent_iff_is_antisymm]): on a set, the preorder
    category is univalent exactly when the preorder is antisymmetric, that is,
    a partial order.  So [two_category] is univalent (an exercise) and
    [chaotic_category bool] is not.

    Why the book never needs any of this: the book never compares objects
    for equality.  Every statement it makes about objects is up to
    isomorphism ("terminal objects are unique up to isomorphism",
    "subobjects are classes of monics up to isomorphism"), and every
    equation it writes is between arrows, which is a proposition in a
    category.  Univalence becomes visible only where the book identifies
    isomorphic things: in the uniqueness of chosen structure such as
    products, which in a univalent category is uniqueness up to equality,
    and in the quotient that defines subobjects, at the end of the next
    chapter. *)

(** ** Summary

    - A UniMath [category] is built in four layers: [precategory_ob_mor]
      (objects, arrows indexed by source and target), [precategory_data]
      (identities, diagrammatic composition [f · g]), [is_precategory] (the
      laws, with associativity in both directions), and [has_homsets] (arrows
      form sets).  The book's laws are [book_identity_law_1],
      [book_identity_law_2], [book_associative_law].
    - Built by hand and compared with the library: [set_category] with
      [HSET], [preorder_category] with [po_category], [monoid_cat] with
      [monoid_to_category_ob_data], [discrete_cat] with
      [discrete_category_hset]; also [one_category], [two_category],
      [entailment_category], [chaotic_category].  [REL] was read.
    - [category_eq]: categories with equal data are equal, because the laws
      are propositions.
    - Diagrams: [square_paste] as a rewrite chain.
    - Subcategories ([is_sub_precategory_book],
      [full_sub_category_arrows_weq]), duals ([op_cat_involutive] by
      computation, duality by instantiation in [identity_unique_left]),
      products ([category_binproduct_compose]), slices ([slice_arrows],
      [slice_HSET_fibre_map]).
    - Univalence: [idtoiso], [is_univalent]; [HSET] is univalent,
      [chaotic_category bool] is not ([chaotic_bool_not_univalent]). *)

(** ** UniMath pointers

    - [CategoryTheory/Core/Categories.v]: the definition and basic lemmas
      ([assoc4], [cancel_precomposition], [cancel_postcomposition]).
    - [CategoryTheory/Categories/]: one file per example category; [HSET/],
      [Rel.v], [StandardCategories.v], [PreorderCategory/Core.v],
      [MonoidToCategory.v].
    - [CategoryTheory/Subcategory/Core.v] and [Full.v]: subcategories,
      including the full image of a functor.
    - [CategoryTheory/opp_precat.v], [PrecategoryBinProduct.v],
      [slicecat.v], [coslicecat.v]: the constructions of section 1.3.
    - [CategoryTheory/Core/Univalence.v]: [idtoiso], [isotoid],
      [univalent_category]; [Categories/HSET/Univalence.v] for [HSET]. *)

(** ** Exercises *)

(** **** Exercise: [arrow_rel_ispreorder] (recommended)

    Book, section 1.1: for every category [C], the relation "there is an
    arrow from [a] to [b]" is a preorder.  Use [hinhpr] to put a witness
    under the truncation, and [hinhfun2] (or [squash_to_prop]) to use two
    truncated hypotheses at once. *)

Lemma arrow_rel_ispreorder (C : category) : ispreorder (arrow_rel C).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [endomorphisms_ismonoidop] (recommended)

    The converse of the one-object example: the arrows from an object to
    itself form a monoid under composition.  [homset a a] is [a --> a]
    packaged as an [hSet]; [ismonoidop] asks for associativity and a two-sided
    unit. *)

Lemma endomorphisms_ismonoidop {C : category} (a : C) :
  @ismonoidop (homset a a) (λ f g, f · g).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [square_paste_vertical] (practice)

    Stack two commuting squares vertically and show that the outer rectangle
    commutes.
<<
        f
    a ----> b
    |       |
  h |       | k
    v  f'   v
    a' ---> b'
    |       |
 h' |       | k'
    v  f''  v
    a'' --> b''
>>
    *)

Lemma square_paste_vertical {C : category} {a b a' b' a'' b'' : C}
  (f : a --> b) (f' : a' --> b') (f'' : a'' --> b'')
  (h : a --> a') (k : b --> b') (h' : a' --> a'') (k' : b' --> b'')
  (sq1 : f · k = h · f') (sq2 : f' · k' = h' · f'') :
  f · (k · k') = (h · h') · f''.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [op_cat_binproduct] (practice)

    The dual of a product category is the product of the duals.  First check
    that the data agree by computation, then use [category_eq].  (The
    statement is an equality of categories, which is data; the solution is
    still a short term.) *)

Definition op_cat_binproduct (C D : category) :
  op_cat (category_binproduct C D) = category_binproduct (op_cat C) (op_cat D).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [injections_is_sub_precategory] (practice)

    The sets and the injective functions form a subcategory of [HSET].
    [isInjectiveFunction f] is the proposition
    [∏ x x', f x = f x' → x = x']. *)

Lemma injections_is_sub_precategory :
  is_sub_precategory (C := HSET) (λ X, htrue) (λ X Y (f : HSET⟦X, Y⟧), isInjectiveFunction f).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [slice_HSET_mor_condition] (practice)

    The converse of [slice_HSET_fibre_map]: a function that respects the
    maps to [A] pointwise satisfies the equation of a slice arrow, so
    [(h ,, slice_HSET_mor_condition h e)] is an arrow of [HSET / A].  You
    will need [funextfun]. *)

Lemma slice_HSET_mor_condition {A : hSet} {g g' : slice_cat HSET A}
  (h : HSET⟦pr1 g, pr1 g'⟧) (e : ∏ b, pr2 g' (h b) = pr2 g b) :
  pr2 g = h · pr2 g'.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [section_to_fibres] (practice)

    A section of [g : B → A] chooses an element in every fibre of [g]. *)

Definition section_to_fibres {A : hSet} {g : slice_cat HSET A}
  (s : ∑ s : HSET⟦A, pr1 g⟧, s · pr2 g = @identity HSET A) : ∏ a : A, hfiber (pr2 g) a.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [graph_compose] (stretch)

    Taking graphs of functions respects composition: the graph of
    [λ x, g (f x)] is the composite in [REL] of the graphs of [f] and [g].
    You will need [funextsec] (twice), [hPropUnivalence], [hinhpr], and
    [squash_to_prop]. *)

Lemma graph_compose {X Y Z : hSet} (f : X → Y) (g : Y → Z) :
  function_to_bin_hrel (λ x, g (f x)) =
  (function_to_bin_hrel f : REL⟦X, Y⟧) · function_to_bin_hrel g.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [two_category_is_univalent] (stretch)

    The category [2] is univalent.  Use [po_category_is_univalent_iff_is_antisymm]
    (it needs [isasetbool]) for the category [po_category] of the same
    preorder, then transport along [preorder_category_is_po_category]. *)

Lemma two_category_is_univalent : is_univalent two_category.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [coslice_is_precategory] (recommended)

    Book, end of section 1.3: define the category [a ↑ C] of objects under
    [a], whose objects are arrows out of [a].  The data are given below; an
    arrow from [f : a --> b] to [g : a --> c] is an [h : b --> c] with
    [f · h = g].  Prove the laws and that arrows form sets.  The key step is
    an equality of pairs whose second components are equations between
    arrows: [subtypePath] reduces it to the first components, given that the
    second components are propositions ([homset_property]).  Afterwards,
    compare with UniMath's [coslice_cat C a]. *)

Section CosliceExercise.
Context (C : category) (a : C).

Definition coslice_ob_mor : precategory_ob_mor :=
  make_precategory_ob_mor (∑ b : C, a --> b) (λ f g, ∑ h : pr1 f --> pr1 g, pr2 f · h = pr2 g).

Lemma coslice_comp_subproof {f g k : coslice_ob_mor} (h : f --> g) (h' : g --> k) :
  pr2 f · (pr1 h · pr1 h') = pr2 k.
Proof. by rewrite assoc (pr2 h) (pr2 h'). Qed.

Definition coslice_data : precategory_data :=
  make_precategory_data coslice_ob_mor
    (λ f, identity (pr1 f) ,, id_right (pr2 f))
    (λ f g k h h', pr1 h · pr1 h' ,, coslice_comp_subproof h h').

Lemma coslice_is_precategory : is_precategory coslice_data.
Proof.
(* FILL IN HERE *)
Admitted.

Lemma coslice_has_homsets : has_homsets coslice_ob_mor.
Proof.
(* FILL IN HERE *)
Admitted.

End CosliceExercise.
