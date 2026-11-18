(** * Univalent foundations for the working category theorist

    Preliminaries.  No book chapter: this file is the bridge between Rocq as
    you know it and UniMath as the rest of the tutorial uses it.

    UniMath: [Foundations.Preamble], [Foundations.PartA], [Foundations.PartB],
    [Foundations.Propositions], [Foundations.Sets],
    [Foundations.UnivalenceAxiom], [MoreFoundations.Propositions].

    You know category theory on paper and you know Rocq: [Inductive],
    [Definition], [Lemma], [Prop], [eq], and the tactics [intros], [apply],
    [rewrite], [destruct], [induction].  This file introduces everything else
    that the chapters of the tutorial take for granted: the types UniMath is
    built from, its notion of equality, the classification of types into
    propositions and sets, logic inside that classification, and the two
    axioms of univalent foundations.  The companion file
    [Preliminaries/Tactics.v] is a phrase book for the proof language; here
    proofs are short and every tactic that is not one of the five above is
    explained where it first appears. *)

Require Import CTS.Prelude.

(** ** Why a different foundation

    Try to formalize the book's Definition 1.1.1 in ordinary Rocq.  A
    category becomes a record with a [Type] of objects, a [Type] of arrows
    for each pair of objects, identities and composition, and three laws
    stated with Rocq's equality [eq] in [Prop].  Three problems appear as soon
    as you use it.

    - Equality of functions.  In the category of sets the arrows are
      functions, and [eq] on functions is not extensional: [f = g] does not
      follow from [f x = g x] for all [x] unless you add an axiom.  Category
      libraries in plain Rocq therefore equip every hom-type with its own
      equivalence relation (a setoid) and must check that every construction
      respects it.
    - Structures that contain proofs.  An isomorphism is an arrow together
      with a proof; a functor is data together with laws.  To compare two of
      them you need to know that the proofs do not matter, which in [Prop]
      is the proof-irrelevance axiom.
    - Existence.  A universal property says "there exists a unique arrow".
      If that is [exists] in [Prop], you cannot get the arrow out to use it
      in a definition, because [Prop] does not eliminate into [Type].  If it
      is a dependent pair in [Type], then "has products" is no longer a
      property but extra structure, and two proofs of it are different
      things.

    Underneath all three lies a fourth question that set theory answers badly
    for category theory: what does [a = b] mean for two objects?

    UniMath, Voevodsky's library of univalent mathematics, answers these
    questions with one change of perspective.  There is a single kind of
    equality, the identity type, and it is an ordinary type like any other.
    There is no separate sort of propositions.  Instead, a type is called a
    proposition when any two of its elements are equal, and a set when any
    two of its equality types are propositions; these are properties of
    types, defined inside the theory.  With two axioms (function
    extensionality and univalence) the equality of each kind of object comes
    out right: functions are equal when they agree everywhere, proofs of a
    proposition are equal by definition of "proposition", and types are equal
    when they are equivalent.  Existence comes in a truncated form, which is a
    proposition, and an untruncated form, which carries its witness; unique
    existence carries its witness and is still a proposition.

    The rest of this file makes each of these sentences precise. *)

(** ** The [-noinit] world

    UniMath, and every file of this tutorial, is compiled with the flag
    [-noinit]: Rocq's standard prelude is not loaded, so the names [eq],
    [True], [and], [ex] are not in scope, and [nat], [bool], [unit] and [=]
    mean UniMath's definitions.  (The SSReflect tactic module needs a few
    files of Rocq's core library, so some of Rocq's definitions are present
    under qualified names such as [Logic.eq] and [Datatypes.bool].  Nothing
    uses them; [Preliminaries/Tactics.v] shows the one place where they get
    in the way.)  UniMath defines its own basic types in
    [Foundations.Preamble], each as an inductive type in the universe [UU]:
<<
    Inductive empty : UU := .                      notation ∅
    Inductive unit : UU := tt : unit.
    Inductive bool : UU := true | false.
    Inductive coprod (A B : UU) : UU :=            notation A ⨿ B
      | ii1 : A -> coprod A B
      | ii2 : B -> coprod A B.
    Inductive nat : UU := O | S (n : nat).         notation ℕ
>>
    The sort [Prop] still exists in the kernel, but nothing in UniMath uses
    it.  The usual vocabulary is replaced as follows; the right column is
    explained in the sections below.
<<
    Rocq prelude         UniMath
    Type                 UU
    eq, x = y            paths, x = y
    True, False          unit, empty
    A /\ B               A × B    (a type)      P ∧ Q  (for propositions)
    A \/ B               A ⨿ B    (a type)      P ∨ Q  (for propositions)
    exists x, P x        ∑ x, P x (with witness) ∃ x, P x (truncated)
    A <-> B              A <-> B  (a pair of functions)
>>
    Natural numbers are written as usual; the numerals up to 24 are
    notations for [S (S ...)]. *)

Definition the_unit_element : unit := tt.

Definition three_or_true : ℕ ⨿ bool := ii1 3.

(** Rocq's own equality is not in scope under its short name: *)

Fail Check eq.

(** ** Types and functions

    [UU] is UniMath's name for the universe: [Definition UU := Type].  A
    type is a term [X : UU]; UniMath never writes [Type], [Set] or [Prop].

    Dependent function types are written [∏ x : X, P x] (the Rocq notation
    [forall x : X, P x] means the same) and functions [λ x, t] ([fun x => t]).
    When [P] does not depend on [x] the type is written [X → P].  As on
    paper, [∏] is the dependent product: an element is a function whose
    result type may vary with the argument. *)

Definition double : ℕ → ℕ := λ n, n + n.

Definition apply_twice {X : UU} (f : X → X) : X → X := λ x, f (f x).

(** A dependent function: [bool_family] is a family of types indexed by
    [bool], and [bool_section] picks an element in each member. *)

Definition bool_family (b : bool) : UU := match b with true => ℕ | false => unit end.

Definition bool_section : ∏ b : bool, bool_family b :=
  λ b, match b as b' return bool_family b' with true => 0 | false => tt end.

(** Function composition is [funcomp], written [g ∘ f] in the book's order:
    first [f], then [g].  (In the category scope, introduced in
    Part I, the same symbol is accepted for arrows, but there UniMath prefers
    the diagrammatic [f · g].)  The identity function is [idfun X].

    Equations that hold by unfolding definitions and computing are proved by
    [idpath], the reflexivity proof of the next sections.  [exact: t] is
    SSReflect's version of [exact t]; the colon form elaborates [t] against
    the goal more liberally and is the one we use throughout. *)

Lemma funcomp_book {X Y Z : UU} (f : X → Y) (g : Y → Z) (x : X) :
  (g ∘ f) x = g (f x).
Proof. exact: idpath. Qed.

Lemma double_two : double 2 = 4.
Proof. exact: idpath. Qed.

Lemma apply_twice_S : apply_twice S = S ∘ S.
Proof. exact: idpath. Qed.

(** ** Sigma types: pairs whose second component depends on the first

    The type [∑ x : X, P x] has as elements the pairs [x ,, p] of an
    [x : X] and a [p : P x].  Its projections are [pr1] and [pr2].  It is
    UniMath's [total2], declared in [Foundations.Preamble] as
<<
    Record total2 {T : UU} (P : T -> UU) := tpair { pr1 : T; pr2 : P pr1 }.
    Notation "x ,, y" := (tpair _ x y).
>>
    This is the one [Record] of the foundations, and it exists so that the
    rest of the library needs no others: every structure is an iterated
    [total2], and every general lemma about [total2] applies to every
    structure.  Two features of the declaration matter in practice.

    - Projections compute: [pr1 (x ,, p)] is [x] by definition.
    - Primitive projections are switched on, which gives the eta rule: every
      pair [w] is equal, by computation, to [pr1 w ,, pr2 w]. *)

Lemma total2_eta {X : UU} {P : X → UU} (w : ∑ x, P x) : (pr1 w ,, pr2 w) = w.
Proof. exact: idpath. Qed.

(** An element of a Sigma type whose second component is a proof: a number
    together with evidence that it halves 4.  Because [2 + 2] computes to
    [4], the evidence is [idpath 4]. *)

Definition half_of_four : ∑ n : ℕ, n + n = 4 := 2 ,, idpath 4.

(** The cartesian product [X × Y] is the special case where the second
    component does not depend on the first.  Its pairs are built with [,,]
    or [make_dirprod] and taken apart with the same [pr1] and [pr2]. *)

Lemma dirprod_book (X Y : UU) : (X × Y) = (∑ _ : X, Y).
Proof. exact: idpath. Qed.

Definition dirprod_swap {X Y : UU} (w : X × Y) : Y × X := pr2 w ,, pr1 w.

(** Thanks to the eta rule, swapping twice is the identity by computation,
    with no case analysis on [w]. *)

Lemma dirprod_swap_swap {X Y : UU} (w : X × Y) : dirprod_swap (dirprod_swap w) = w.
Proof. exact: idpath. Qed.

(** Sigma types nest to the right: [∑ (x : X) (y : Y x), Z x y] is
    [∑ x : X, ∑ y : Y x, Z x y], its elements are written [x ,, y ,, z], and
    the third component of [w] is [pr2 (pr2 w)].

    *** Structures as nested Sigma types

    Where ordinary Rocq would declare a [Record], UniMath writes a nested
    Sigma type and then, by hand, a constructor [make_X] and one accessor per
    field.  Client code uses only these, never [pr1] and [pr2] directly, so
    that the order of the fields can change without breaking anything and so
    that goals stay readable.  Here is the smallest example, a pointed type:
    a type with a chosen element. *)

Definition pointed_type : UU := ∑ X : UU, X.

Definition make_pointed_type (X : UU) (x : X) : pointed_type := X ,, x.

Definition pointed_carrier (A : pointed_type) : UU := pr1 A.

Definition pointed_point (A : pointed_type) : pointed_carrier A := pr2 A.

Definition nat_pointed : pointed_type := make_pointed_type ℕ 0.

Lemma pointed_point_nat : pointed_point nat_pointed = 0.
Proof. exact: idpath. Qed.

(** A larger structure is built in layers, data first and laws later.
    This is exactly how UniMath builds a category (objects and arrows, then
    identities and composition, then the laws, then the condition that
    arrows form sets), so it is worth seeing on a small case.  The data of a
    magma is a type with a binary operation. *)

Definition magma_data : UU := ∑ X : UU, X → X → X.

Definition make_magma_data (X : UU) (op : X → X → X) : magma_data := X ,, op.

Definition magma_carrier (M : magma_data) : UU := pr1 M.

Definition magma_op {M : magma_data} :
  magma_carrier M → magma_carrier M → magma_carrier M := pr2 M.

Definition nat_plus_magma : magma_data := make_magma_data ℕ add.

(** A law is a type depending on the data.  Associativity: *)

Definition is_assoc (M : magma_data) : UU :=
  ∏ x y z : magma_carrier M, magma_op (magma_op x y) z = magma_op x (magma_op y z).

(** We will package data and laws into semigroups once we can say what it
    means for a law to be a proposition (section "h-levels" below). *)

(** ** Identity types

    The equality [a = b] of UniMath is the inductive family [paths] of
    [Foundations.Preamble]:
<<
    Inductive paths {A : UU} (a : A) : A -> UU := paths_refl : paths a a.
    Notation "a = b" := (paths a b).
    Notation idpath := paths_refl.
>>
    The definition has the same shape as Rocq's [eq]; the difference is
    where it lives.  [paths a b] is a type in [UU], not a proposition in
    [Prop].  Two consequences follow.

    - A path can be used to compute data, not only to prove propositions: the
      eliminator of [paths] targets any type.
    - Nothing says that two paths [p q : a = b] are equal.  UniMath assumes no
      "uniqueness of identity proofs", and with univalence (section "The two
      axioms") the type [bool = bool] has two different elements.  A path is
      therefore a piece of data, and the types whose paths are unique (the
      sets) are a class to be singled out.

    The traditional name for an element of [a = b] is a "path" from [a] to
    [b], after the homotopy interpretation of type theory.

    *** Path induction

    The eliminator of [paths] says: to prove a statement about every [y] and
    every [p : x = y], it suffices to prove it for [y := x] and
    [p := idpath x].  The tactic [induction p] applies it, and so does the
    SSReflect form [case: y / p] used below, which reads "do case analysis on
    [p], generalizing its right endpoint [y]".  Either way the endpoint must
    be a variable that can be generalized; you cannot do path induction on
    [p : 2 + 2 = 4].

    The groupoid operations are defined this way.  Path inversion is [! p]
    ([pathsinv0]) and concatenation is [p @ q] ([pathscomp0]), both in the
    order of the book's arrows: [p : a = b] and [q : b = c] give
    [p @ q : a = c].  Concatenation is defined by induction on its first
    argument, so [idpath a @ q] computes to [q], but [p @ idpath b] does not
    compute to [p]: that one needs a proof. *)

Lemma pathscomp0_idpath_left {X : UU} {a b : X} (q : a = b) : idpath a @ q = q.
Proof. exact: idpath. Qed.

(** [by tac] runs [tac] and fails unless the goal is then closed; at the
    end it tries reflexivity and the assumptions. *)

Lemma pathscomp0rid_by_induction {X : UU} {a b : X} (p : a = b) :
  p @ idpath b = p.
Proof. by case: b / p. Qed.

(** After [case: b / p] the goal is [idpath a @ idpath a = idpath a], which
    computes.  UniMath's name for this lemma is [pathscomp0rid]; the other
    groupoid laws are [pathsinv0l] ([! p @ p = idpath b]), [pathsinv0r]
    ([p @ ! p = idpath a]), [path_assoc] and [pathsinv0inv0]
    ([! (! p) = p]).

    *** Functions act on paths

    A function sends equal arguments to equal results.  For a path
    [e : x = y], [maponpaths f e : f x = f y].  It replaces Rocq's [f_equal]
    and SSReflect's [congr], neither of which works on UniMath's equality. *)

Definition double_paths {n m : ℕ} (e : n = m) : double n = double m :=
  maponpaths double e.

(** [maponpaths] respects concatenation and inversion ([maponpathscomp0],
    [maponpathsinv0]) and composition of functions ([maponpathscomp]).

    *** Transport

    A path [e : x = y] in [X] carries every element of [P x] to an element of
    [P y], for any family [P : X → UU].  This is [transportf P e], and its
    inverse direction is [transportb P e].  Transport is what [rewrite] does
    behind the scenes: rewriting the hypothesis [h] with [e] is transporting
    [h] along [e] in the family "the statement with [x] abstracted". *)

Definition transport_example {n m : ℕ} (e : n = m) (h : n + n = 4) : m + m = 4 :=
  transportf (λ k, k + k = 4) e h.

(** Transport along [idpath] does nothing, by computation. *)

Lemma idpath_transportf_book {X : UU} (P : X → UU) (x : X) (p : P x) :
  transportf P (idpath x) p = p.
Proof. exact: idpath. Qed.

(** *** Equality of pairs

    When are two pairs equal?  For a product, when both components are:
    [pathsdirprod] builds the path and [dirprod_paths] does the same from
    paths between projections. *)

Lemma pathsdirprod_example (n m : ℕ) : (n + 0 ,, m) = (n ,, m + 0).
Proof. exact: (pathsdirprod (natplusr0 n) (! natplusr0 m)). Qed.

(** Here [natplusr0 n : n + 0 = n] is UniMath's lemma; [n + 0] does not
    compute to [n] because addition recurses on its first argument.

    For a Sigma type the second components live in different types [P x]
    and [P y], so they cannot be compared directly.  One first transports
    the second component along the path between the first components:
<<
    total2_paths_f  : ∏ (p : pr1 s = pr1 s'),
                        transportf P p (pr2 s) = pr2 s' → s = s'
    total2_paths2_f : ∏ (p : a1 = a2),
                        transportf P p b1 = b2 → (a1 ,, b1) = (a2 ,, b2)
>>
    In the other direction, [base_paths] gives the path between first
    components and [fiber_paths] the path over it.  When the first
    components agree on the nose, the transport is along [idpath] and
    disappears: *)

Lemma pointed_type_paths_example (n : ℕ) :
  make_pointed_type ℕ (n + 0) = make_pointed_type ℕ n.
Proof. exact: (total2_paths2_f (idpath ℕ) (natplusr0 n)). Qed.

(** Two pointed types with different carriers can be equal only if their
    carriers are, and a path between types is exactly what univalence will
    provide.  The most frequently used special case, where the second
    component is a proof of a proposition and the second path comes for free,
    is [subtypePath]; it is introduced together with propositions below. *)

(** ** Contractible types and equivalences

    A type is contractible if it has an element to which every element is
    equal.  The centre is part of the data. *)

Lemma iscontr_book (T : UU) : iscontr T = ∑ cntr : T, ∏ t : T, t = cntr.
Proof. exact: idpath. Qed.

(** [unit] is contractible ([iscontrunit]).  More interesting is the type of
    all paths starting at a fixed [x]: every pair [y ,, e] is equal to
    [x ,, idpath x].  This fact is the content of path induction, and it is a
    two-line proof by path induction.  [exists t] provides the first
    component of a Sigma type.  [move=> x] is SSReflect's [intros x], and
    [move=> [y e]] introduces a pair and names its two components. *)

Lemma iscontr_paths_from_example {X : UU} (x : X) : iscontr (∑ y : X, x = y).
Proof.
exists (x ,, idpath x).
by move=> [y e]; case: y / e.
Qed.

(** UniMath calls the same type [coconusfromt] and the lemma
    [iscontrcoconusfromt].

    *** Equivalences

    On paper, two sets are "the same" when there is a bijection between
    them.  For types the right notion is an equivalence.  UniMath's definition
    is: [f : X → Y] is an equivalence if each of its fibres is contractible,
    where the fibre over [y] is the type of all [x] with a path [f x = y]. *)

Lemma hfiber_book {X Y : UU} (f : X → Y) (y : Y) : hfiber f y = ∑ x : X, f x = y.
Proof. exact: idpath. Qed.

Lemma isweq_book {X Y : UU} (f : X → Y) : isweq f = ∏ y : Y, iscontr (hfiber f y).
Proof. exact: idpath. Qed.

Lemma weq_book (X Y : UU) : (X ≃ Y) = ∑ f : X → Y, isweq f.
Proof. exact: idpath. Qed.

(** Why not "has a two-sided inverse"?  Because [isweq f] is a proposition
    ([isapropisweq]): an equivalence is a function together with a property,
    so two equivalences are equal as soon as their functions are.  The type
    of two-sided inverses with their two homotopies is not a proposition in
    general.  Still, an inverse is the practical way to build an equivalence:
    [isweq_iso f g] turns two homotopies [∏ x, g (f x) = x] and
    [∏ y, f (g y) = y] into [isweq f], [make_weq f h] packs [f] with a proof
    [h : isweq f], and [weq_iso f g] does both at once.

    An equivalence [w : X ≃ Y] can be applied as a function (a coercion
    inserts [pr1weq]).  Its inverse is [invmap w], with
    [homotinvweqweq w x : invmap w (w x) = x] and
    [homotweqinvweq w y : w (invmap w y) = y]; [invweq] and [weqcomp] invert
    and compose equivalences.

    Worked example: negation [negb] (defined in [Foundations.Preamble]) is
    an equivalence of [bool] with itself.
    [case: b] does case analysis on [b], and [by] closes the two resulting
    goals [negb (negb true) = true] and [negb (negb false) = false] by
    computation. *)

Lemma negb_negb (b : bool) : negb (negb b) = b.
Proof. by case: b. Qed.

Definition negb_weq : bool ≃ bool := weq_iso negb negb negb_negb negb_negb.

(** [negb_weq] is data, defined by a term, so it computes. *)

Lemma negb_weq_true : negb_weq true = false.
Proof. exact: idpath. Qed.

(** Swapping the components of a product is an equivalence; both homotopies
    hold by computation, thanks to the eta rule.  UniMath's version is
    [weqdirprodcomm]. *)

Definition dirprod_swap_weq (X Y : UU) : X × Y ≃ Y × X :=
  weq_iso dirprod_swap dirprod_swap (λ w, idpath w) (λ w, idpath w).

(** ** h-levels: propositions and sets

    Univalent foundations sort types by the complexity of their equality.
    The levels are defined by recursion on a number [n]:
<<
    isofhlevel 0 X       := iscontr X
    isofhlevel (S n) X   := ∏ x x' : X, isofhlevel n (x = x')
>>
    Level 1 types are the propositions: any two elements are equal, and in
    fact the type of paths between them is contractible.  Level 2 types are
    the sets: any two paths between two elements are equal.  (Level 3 types
    are groupoids, and so on, but this tutorial needs only the first three
    levels.) *)

Lemma isaprop_book (X : UU) : isaprop X = ∏ x x' : X, iscontr (x = x').
Proof. exact: idpath. Qed.

Lemma isaset_book (X : UU) : isaset X = ∏ x x' : X, isaprop (x = x').
Proof. exact: idpath. Qed.

(** The definition of [isaprop] is convenient for the theory; in practice
    one uses the equivalent "any two elements are equal".  [proofirrelevance]
    goes from left to right and [invproofirrelevance] back:
<<
    proofirrelevance   : isaprop X → ∏ x y : X, x = y
    invproofirrelevance : (∏ x y : X, x = y) → isaprop X
>>
    This is the univalent version of proof irrelevance.  It is not an axiom
    about a sort: it is a theorem about those types that are propositions.

    *** Remark: what plays the role of [Prop]

    A proposition in the sense of the book's logic is a type that is a
    proposition in this sense.  The type of all of them is
    [hProp := ∑ X : UU, isaprop X].  Its elements are built with
    [make_hProp X h] and can be used as types (a coercion, [hProptoType],
    takes the first component); [propproperty P] is the proof that [P] is a
    proposition.  Likewise [hSet := ∑ X : UU, isaset X], with [make_hSet],
    the coercion [pr1hSet] and [setproperty].  So [hProp] and [hSet] are not
    new sorts but Sigma types, and a set is a type together with a proof
    that it is a set.

    *** Examples

    - [unit] is a proposition ([isapropunit]), and so is [empty]
      ([isapropempty]).
    - [ℕ] is a set ([isasetnat]).  The proof is Hedberg's theorem: a type with
      decidable equality is a set ([isasetifdeceq]).  Likewise [isasetbool].
      The corresponding elements of [hSet] are [natset] and [boolset].
    - [ℕ] is not a proposition: *)

Lemma nat_not_isaprop : ¬ isaprop ℕ.
Proof.
move=> h.
exact: (negpathssx0 0 (proofirrelevance _ h 1 0)).
Qed.

(** Here [¬ X] is [X → ∅], so after [move=> h] the goal is [∅];
    [negpathssx0 n : S n != 0] says that a successor is not zero, and
    [proofirrelevance _ h 1 0 : 1 = 0] is the absurd path.

    - The levels are cumulative: a contractible type is a proposition
      ([isapropifcontr]), a proposition is a set ([isasetaprop]), and in
      general [hlevelntosn].
    - Being contractible, a proposition or a set is itself a proposition
      ([isapropiscontr], [isapropisaprop], [isapropisaset]).  This is why
      [hProp] and [hSet] behave well: two elements are equal as soon as
      their underlying types are.

    *** Closure properties

    These lemmas appear in almost every chapter of the tutorial.
<<
    isapropdirprod  : isaprop X → isaprop Y → isaprop (X × Y)
    isaset_dirprod  : isaset X → isaset Y → isaset (X × Y)
    impred_isaprop  : (∏ t, isaprop (P t)) → isaprop (∏ t, P t)
    impred_isaset   : (∏ t, isaset (P t)) → isaset (∏ t, P t)
    impred          : (∏ t, isofhlevel n (P t)) → isofhlevel n (∏ t, P t)
    isapropimpl     : isaprop Y → isaprop (X → Y)
    isapropneg      : isaprop (¬ X)
    isaset_total2   : isaset X → (∏ x, isaset (P x)) → isaset (∑ x, P x)
    isaproptotal2   : (∏ x, isaprop (P x)) → (∏ x y, P x → P y → x = y)
                        → isaprop (∑ x, P x)
    isapropiscontr  : isaprop (iscontr X)
>>
    The statements about [∏] depend on function extensionality (section
    "The two axioms"): without it there would be no way to show that two
    functions into a proposition are equal. *)

Lemma isaset_nat_bool : isaset (ℕ × bool).
Proof. exact: (isaset_dirprod isasetnat isasetbool). Qed.

(** *** Back to magmas: laws that are propositions

    Associativity of a magma is a family of equations in its carrier.  An
    equation [x = y] is a proposition exactly when the carrier is a set, so
    associativity is a proposition only for magmas on a set.  This is the
    same situation as for categories: an equation between arrows is a
    proposition because a UniMath category requires its hom-types to be
    sets ([has_homsets]).

    [apply: impred_isaprop => x] applies the lemma and introduces the
    variable of the resulting goal [∏ x, isaprop ...]; [apply:] is
    SSReflect's [apply]. *)

Lemma isaprop_is_assoc (M : magma_data) :
  isaset (magma_carrier M) → isaprop (is_assoc M).
Proof.
move=> hM.
apply: impred_isaprop => x; apply: impred_isaprop => y; apply: impred_isaprop => z.
exact: hM.
Qed.

(** A semigroup's laws are therefore: the carrier is a set, and the
    operation is associative. *)

Definition is_semigroup (M : magma_data) : UU := isaset (magma_carrier M) × is_assoc M.

(** To show that [is_semigroup M] is a proposition we cannot use
    [isapropdirprod], because the second factor is a proposition only once
    we know the first.  The way out is the characterization by
    [invproofirrelevance]: take two elements [s] and [t], and use the
    set-ness proof inside [s] to compare the associativity proofs. *)

Lemma isaprop_is_semigroup (M : magma_data) : isaprop (is_semigroup M).
Proof.
apply: invproofirrelevance => s t.
apply: dirprod_paths.
- exact: proofirrelevance (isapropisaset _) _ _.
- exact: proofirrelevance (isaprop_is_assoc M (pr1 s)) _ _.
Qed.

(** The packaged structure, its constructor and accessors: *)

Definition semigroup : UU := ∑ M : magma_data, is_semigroup M.

Definition make_semigroup (M : magma_data) (h : is_semigroup M) : semigroup := M ,, h.

Definition semigroup_magma (G : semigroup) : magma_data := pr1 G.

Definition semigroup_isaset (G : semigroup) : isaset (magma_carrier (semigroup_magma G)) :=
  pr1 (pr2 G).

Definition semigroup_assoc (G : semigroup) : is_assoc (semigroup_magma G) := pr2 (pr2 G).

Definition nat_plus_semigroup : semigroup :=
  make_semigroup nat_plus_magma (isasetnat ,, natplusassoc).

(** *** Subtypes: equality of structures with properties

    A family [B : A → UU] is a predicate ([isPredicate B]) when each [B x]
    is a proposition.  For such a family, two elements of [∑ x, B x] are
    equal as soon as their first components are:
<<
    subtypePath : isPredicate B → pr1 s = pr1 s' → s = s'
>>
    The transport needed by [total2_paths_f] lands in a proposition, so the
    second path exists automatically.  Applied to semigroups: two semigroups
    are equal when their underlying magmas are; the laws never need to be
    compared. *)

Lemma semigroup_eq (G H : semigroup) : semigroup_magma G = semigroup_magma H → G = H.
Proof. move=> e. exact: (subtypePath isaprop_is_semigroup e). Qed.

(** This is the reason for the UniMath rule that every property comes with
    an [isaprop_] lemma.  In Part I the same argument shows that two
    functors with equal data are equal, that two isomorphisms with equal
    arrows are equal, and so on, always through [subtypePath] or a lemma
    built on it. *)

(** ** Logic inside the type theory

    Since a proposition is now a type with a property, the logical
    connectives must be operations that preserve that property.  Most
    ordinary type formers do; two do not.

    *** Conjunction, implication, negation, universal quantification

    - A product of propositions is a proposition ([isapropdirprod]).  On
      [hProp] this is [P ∧ Q] ([hconj]); its elements are pairs.
    - A function type [X → Q] into a proposition [Q] is a proposition
      ([isapropimpl]).  On [hProp] this is [P ⇒ Q] ([himpl]), a notation of
      the scope [logic], so it is written [(P ⇒ Q)%logic] when that scope is
      not open.
    - Negation [¬ X] is [X → ∅], a proposition for every [X]
      ([isapropneg]); [x != y] abbreviates [¬ (x = y)].
    - A dependent product of propositions is a proposition ([impred]).  On
      [hProp] this is [∀ x, P x] ([forall_hProp]).

    We do not open the scope [logic] in this file: in that scope [a = b] is
    reinterpreted as an element of [hProp] for [a b] in an [hSet], which is
    confusing in ordinary statements. *)

Lemma hconj_comm_example (P Q : hProp) : P ∧ Q → Q ∧ P.
Proof. by move=> [p q]; exact: (q ,, p). Qed.

Lemma himpl_trans_example (P Q R : hProp) : ((P ⇒ Q) ⇒ (Q ⇒ R) ⇒ P ⇒ R)%logic.
Proof. by move=> f g p; exact: g (f p). Qed.

(** The equivalence [P <-> Q] of two types is [logeq P Q], the product
    [(P → Q) × (Q → P)].  Being a pair, it is used with [pr1] and [pr2].

    *** Disjunction and existence must be truncated

    The coproduct of two propositions need not be a proposition: [unit ⨿ unit]
    has the two elements [ii1 tt] and [ii2 tt], and they are different
    ([negpathsii1ii2]). *)

Lemma coprod_unit_not_isaprop : ¬ isaprop (unit ⨿ unit).
Proof.
move=> h.
exact: (negpathsii1ii2 tt tt (proofirrelevance _ h _ _)).
Qed.

(** Similarly [∑ n : ℕ, unit] is a copy of [ℕ], so a Sigma type over a family
    of propositions need not be a proposition.  On paper, "[P] or [Q]" and
    "there is an [x] with [P x]" are propositions; to recover this, UniMath
    squashes the type to a proposition.

    The propositional truncation [∥ X ∥] ([ishinh X]) is the proposition "[X]
    has an element", with no information about which.  UniMath defines it
    by its universal property: [X] is merely inhabited if every proposition
    that follows from an element of [X] holds. *)

Lemma ishinh_book (X : UU) : ∥ X ∥ = make_hProp (∏ P : hProp, (X → P) → P) (isapropishinh X).
Proof. exact: idpath. Qed.

(** The introduction rule is [hinhpr : X → ∥ X ∥].  The elimination rules
    say that an element of [∥ X ∥] can be opened only to prove a
    proposition:
<<
    hinhuniv              : (X → P) → ∥ X ∥ → P            for P : hProp
    squash_to_prop        : ∥ X ∥ → isaprop Q → (X → Q) → Q
    factor_through_squash : isaprop Q → (X → Q) → ∥ X ∥ → Q
    hinhfun               : (X → Y) → ∥ X ∥ → ∥ Y ∥
>>
    Disjunction and existence are the truncations of coproduct and Sigma:
<<
    P ∨ Q         :=  ∥ P ⨿ Q ∥                  (hdisj)
    ∃ x, P x      :=  ∥ ∑ x, P x ∥               (hexists)
>>
    To prove a truncated existence, give a witness under [hinhpr]: *)

Lemma exists_half_of_four : ∃ n : ℕ, n + n = 4.
Proof. by apply: hinhpr; exists 2. Qed.

Lemma nat_zero_or_succ (n : ℕ) : (n = 0) ∨ (∃ m, n = S m).
Proof.
apply: hinhpr.
case: n => [|m].
- exact: (ii1 (idpath 0)).
- by apply: ii2; apply: hinhpr; exists m.
Qed.

(** To use a truncated existence, the goal must be a proposition.  Here it
    is a negation.  In [=> -[n e]] the pattern [[n e]] destructs the pair
    produced by [squash_to_prop], and the leading [-] only tells SSReflect
    that the brackets are a pattern and not a list of alternatives.  The
    tactic [rewrite -e] rewrites from right to left. *)

Lemma exists_succ_nonzero (m : ℕ) : (∃ n : ℕ, S n = m) → m != 0.
Proof.
move=> h.
apply: (squash_to_prop h (isapropneg _)) => -[n e].
rewrite -e.
exact: negpathssx0.
Qed.

(** *** Remark: Sigma against exists

    This is the distinction to keep in mind for the whole tutorial.

    - [∑ x, P x] is data.  Its witness [pr1 w] can be used in later
      definitions, and two elements with different witnesses are different.
    - [∃ x, P x] is a proposition.  It records that a witness exists, and it
      can be opened only to prove another proposition.  There is no function
      [∥ X ∥ → X] in general.

    In Part I, a property such as "[h] is principal" (Definition 1.4.2) uses
    [∃], because nothing makes the witness unique, while "[h] is an
    isomorphism" keeps the inverse as data, because inverses are unique and
    the Sigma type is still a proposition.

    *** Unique existence

    "There is a unique [x] with [P x]" is not truncated: it is the statement
    that [∑ x, P x] is contractible.
<<
    ∃! x, P x   :=   iscontr (∑ x, P x)
>>
    This is a proposition ([isapropiscontr]) and nevertheless contains its
    witness: [pr1 (iscontrpr1 h)] is the unique [x], [pr2 (iscontrpr1 h)]
    the proof of [P x].  This is how UniMath states universal properties:
    the book's "there exists a unique arrow such that" is [∃!], and the
    mediating arrow is available as a function.

    The constructor [unique_exists] takes the witness, the proof that it
    satisfies [P], the proof that each [P y] is a proposition, and the
    uniqueness proof. *)

Lemma double_zero_unique (n : ℕ) : n + n = 0 → n = 0.
Proof. by case: n => [|m] // e; case: (negpathssx0 _ e). Qed.

(** In this proof [case: n => [|m]] splits into the cases [0] and [S m] and
    names [m]; the [//] closes the first case by computation; in the second
    case the hypothesis [e : S (m + S m) = 0] is absurd, and
    [case: (negpathssx0 _ e)] does case analysis on the resulting element of
    [∅], which has no cases. *)

Definition unique_double_zero : ∃! n : ℕ, n + n = 0 :=
  @unique_exists ℕ (λ n, n + n = 0) 0 (idpath 0) (λ n, isasetnat _ _) double_zero_unique.

(** The witness can be read off by computation. *)

Lemma unique_double_zero_centre : pr1 (iscontrpr1 unique_double_zero) = 0.
Proof. exact: idpath. Qed.

(** *** Subtypes

    A subset of a type [X], in the book's sense, is a predicate with values
    in propositions: [hsubtype X := X → hProp].  Its elements form the type
    [carrier S := ∑ x, S x].  As an example, the non-zero natural numbers: *)

Definition nonzero : hsubtype ℕ := λ n, hneg (n = 0).

Definition three_nonzero : carrier nonzero := 3 ,, negpathssx0 2.

(** [hneg X] is the negation [¬ X] packed as an element of [hProp].  Equality
    in a subtype is equality of the underlying elements, again by
    [subtypePath]; the subtype of a set is a set ([isaset_carrier_subset]).
    In the proof below the hole [_] stands for the proof of [isPredicate];
    [apply:] turns it into a goal, and [=> n] introduces its variable. *)

Lemma nonzero_eq (a b : carrier nonzero) : pr1 a = pr1 b → a = b.
Proof. move=> e; apply: (subtypePath _ e) => n; exact: propproperty. Qed.

Lemma isaset_nonzero : isaset (carrier nonzero).
Proof. exact: (isaset_carrier_subset natset nonzero). Qed.

(** ** The two axioms

    UniMath declares its axioms in [Foundations.UnivalenceAxiom].  The two
    that matter are function extensionality and univalence; the file states
    a few variants separately so that each use can be tracked, and all of
    them follow from univalence.

    *** Function extensionality

    Two functions that agree everywhere are equal.  A pointwise equality
    [f ~ g] is a homotopy, [∏ x, f x = g x]. *)

Lemma homot_book {X Y : UU} (f g : X → Y) : (f ~ g) = ∏ x : X, f x = g x.
Proof. exact: idpath. Qed.

(** [funextsec] proves [f = g] from [f ~ g] for dependent functions,
    [funextfun] for non-dependent ones, and [toforallpaths] goes back;
    together they form the equivalence [weqtoforallpaths : (f = g) ≃ (f ~ g)].
    Without the axiom the following equation cannot be proved: the two
    functions agree on every [n], but [n + 0] does not compute to [n] for a
    variable [n], so they are not equal by computation. *)

Lemma plus_zero_funext : (λ n : ℕ, n + 0) = idfun ℕ.
Proof. by apply: funextfun => n; exact: natplusr0. Qed.

(** *** Univalence

    Every path between types gives an equivalence: [eqweqmap : X = Y → X ≃ Y]
    is defined by path induction, sending [idpath X] to the identity
    equivalence.  The univalence axiom says that this map is itself an
    equivalence. *)

Lemma univalenceStatement_book :
  univalenceStatement = ∏ X Y : UU, isweq (@eqweqmap X Y).
Proof. exact: idpath. Qed.

(** So [univalence X Y : (X = Y) ≃ (X ≃ Y)], and its inverse
    [weqtopaths : X ≃ Y → X = Y] turns equivalences into paths.  Transport
    along such a path is the equivalence itself.  We prove it in two steps:
    [eqweqmap] is transport, by path induction, and [eqweqmap] undoes
    [weqtopaths], because they are mutually inverse. *)

Lemma eqweqmap_transportf {X Y : UU} (e : X = Y) (x : X) :
  eqweqmap e x = transportf (λ T : UU, T) e x.
Proof. by case: Y / e. Qed.

Lemma eqweqmap_weqtopaths {X Y : UU} (w : X ≃ Y) : eqweqmap (weqtopaths w) = w.
Proof. exact: (homotweqinvweq (univalence X Y) w). Qed.

Lemma transportf_weqtopaths {X Y : UU} (w : X ≃ Y) (x : X) :
  transportf (λ T : UU, T) (weqtopaths w) x = w x.
Proof. by rewrite -eqweqmap_transportf eqweqmap_weqtopaths. Qed.

(** The first consequence: paths between types are not unique, so [UU] is
    not a set.  Negation [negb_weq] gives a path [bool = bool] along which
    transport is negation; if [UU] were a set, that path would equal
    [idpath bool], along which transport is the identity, and [true] would
    equal [false].

    [have e : T by tac] proves an intermediate fact [T] and names it [e];
    [have := t] puts the type of [t] in front of the goal, as the premise of
    an implication; [rewrite e /=] rewrites with [e] and then simplifies. *)

Lemma not_isaset_UU : ¬ isaset UU.
Proof.
move=> hUU.
have e : weqtopaths negb_weq = idpath bool by exact: proofirrelevance (hUU bool bool) _ _.
have := transportf_weqtopaths negb_weq true.
rewrite e /=.
exact: nopathstruetofalse.
Qed.

(** Univalence has more down-to-earth special cases.  For propositions it
    says that logically equivalent propositions are equal
    ([hPropUnivalence]); for sets it says that a path between two sets is
    the same as a bijection between them.

    *** Preview: univalent categories

    In a category, a path [p : a = b] between objects gives an isomorphism
    [idtoiso p : z_iso a b], again by path induction.  UniMath calls a
    category univalent when this map is an equivalence, for all [a] and [b]:
<<
    is_univalent C := ∏ a b : C, isweq (λ p : a = b, idtoiso p)
    univalent_category := ∑ C : category, is_univalent C
>>
    Compare with [univalenceStatement] above: univalence says that [UU] is
    univalent with equivalences as isomorphisms.  The category of sets is
    univalent ([is_univalent_HSET], in
    [CategoryTheory.Categories.HSET.Univalence]) precisely because of the
    univalence axiom for sets.  In a univalent category isomorphic objects
    are equal, so every construction transports along isomorphisms, and
    structure such as chosen binary products is unique, hence a property.

    The book never needs equality of objects, and almost all of this
    tutorial works with plain [category].  The distinction explains,
    however, why UniMath has two notions, and why statements about objects
    are always made up to isomorphism.

    ** Honest remarks: universes

    [UU] is a single name for [Type], and Rocq would normally keep track of
    universe levels to make sure that no type contains itself.  UniMath
    switches this check off for every file that imports it
    ([Unset Universe Checking] in [Foundations.Init]).  Rocq reports this
    honestly: [Print Assumptions] on any of our results says that the type
    hierarchy is collapsed and that the logic is inconsistent, and flags
    every constant as relying on an unsafe hierarchy.

    What this means in practice:

    - The truncation [∥ X ∥] quantifies over all of [hProp], including
      propositions in larger universes.  This impredicative encoding is
      justified by Voevodsky's resizing rules, which Rocq does not check.
    - Size distinctions are not tracked.  The book's small and locally small
      categories, and its metacategory of categories, have no formal
      counterpart here.
    - Nothing in the tutorial exploits the collapse.  The development is
      meant to be valid in a system with a proper universe hierarchy and
      resizing; we inherit UniMath's situation and add no axioms. *)

(** ** Summary

    - [UU] and the type formers [∏], [λ], [∑] with [pr1], [pr2], [,,], and
      [×]; structures as nested Sigma types with [make_] constructors and
      accessors ([pointed_type], [magma_data], [semigroup]).
    - Identity types [x = y] with [idpath], path induction ([case: y / p]),
      [!], [@], [maponpaths], [transportf]; paths in products
      ([pathsdirprod]) and in Sigma types ([total2_paths_f],
      [total2_paths2_f]).
    - Contractible types ([iscontr]), equivalences ([isweq], [weq],
      [weq_iso], [isweq_iso], [make_weq]); [negb_weq].
    - h-levels: [isaprop], [isaset], [hProp], [hSet], with the closure
      lemmas; [isaprop_is_semigroup] and [subtypePath] ([semigroup_eq]).
    - Logic: [∧], [⇒], [¬], [∀]; the truncation [∥ X ∥] with [hinhpr],
      [hinhuniv], [squash_to_prop]; [∨] and [∃] as truncations; [∃!] as
      contractibility with [unique_exists]; [hsubtype] and [carrier].
    - The axioms [funextsec], [funextfun] and [univalence]; [not_isaset_UU].

    ** UniMath pointers

    - [Foundations/Preamble.v]: the basic types and [total2].
    - [Foundations/PartA.v]: paths, transport, homotopies, equivalences.
    - [Foundations/PartB.v]: h-levels and their closure properties.
    - [Foundations/Propositions.v]: [hProp], the truncation, the logic.
    - [Foundations/Sets.v]: [hSet], subtypes, relations, quotients.
    - [Foundations/UnivalenceAxiom.v]: the axioms and their consequences.
    - [CategoryTheory/Core/Univalence.v]: univalent categories.

    The HoTT book (Univalent Foundations Program, "Homotopy Type Theory",
    2013), chapters 1 to 4, covers the same ground with full proofs. *)

(** ** Exercises *)

(** **** Exercise: [pathsinv0_involutive] (recommended)

    Prove by path induction that inverting a path twice gives it back.
    (UniMath: [pathsinv0inv0].) *)

Lemma pathsinv0_involutive {X : UU} {a b : X} (p : a = b) : ! (! p) = p.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [maponpaths_concat] (practice)

    [maponpaths] preserves concatenation.  (UniMath: [maponpathscomp0].) *)

Lemma maponpaths_concat {X Y : UU} (f : X → Y) {a b c : X} (p : a = b) (q : b = c) :
  maponpaths f (p @ q) = maponpaths f p @ maponpaths f q.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [transportf_constant_family] (practice)

    Transport in a family that does not depend on the base point does
    nothing.  (UniMath: [transportf_const].) *)

Lemma transportf_constant_family {X Y : UU} {a b : X} (e : a = b) (y : Y) :
  transportf (λ _ : X, Y) e y = y.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [make_pointed_type_paths] (practice)

    Two pointed types with the same carrier are equal when their points are.
    Either [maponpaths] or [total2_paths2_f] does it. *)

Lemma make_pointed_type_paths (X : UU) (x y : X) :
  x = y → make_pointed_type X x = make_pointed_type X y.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [bool_weq_unit_coprod] (recommended)

    [bool] is equivalent to [unit ⨿ unit].  Use [weq_iso]. *)

Definition bool_weq_unit_coprod : bool ≃ unit ⨿ unit.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [isaset_nat_to_bool] (practice)

    The functions from [ℕ] to [bool] form a set. *)

Lemma isaset_nat_to_bool : isaset (ℕ → bool).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [unit_semigroup] (practice)

    Make [unit], with the only possible operation, into a semigroup. *)

Definition unit_semigroup : semigroup.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [not_hdisj] (practice)

    If neither [P] nor [Q] holds, then [P ∨ Q] does not hold.  Open the
    truncation with [squash_to_prop] or [hinhuniv]. *)

Lemma not_hdisj (P Q : UU) : ¬ P → ¬ Q → ¬ (P ∨ Q).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [exists_not_forall_not] (recommended)

    If some [x] satisfies [P], then not every [x] fails to.  (The converse
    needs classical logic.) *)

Lemma exists_not_forall_not {X : UU} (P : X → UU) : (∃ x, P x) → ¬ (∏ x, ¬ P x).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [unique_predecessor_of_one] (practice)

    There is exactly one [n] with [S n = 1].  Use [unique_exists]; for
    uniqueness, [invmaponpathsS : S n = S m → n = m] is useful. *)

Lemma unique_predecessor_of_one : ∃! n : ℕ, S n = 1.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [zero_plus_funext] (practice)

    Prove the equation of functions below with function extensionality.
    Is it also provable by [idpath]?  Why? *)

Lemma zero_plus_funext : (λ n : ℕ, 0 + n) = (λ n, n + 0).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [not_isaprop_bool_paths] (stretch)

    The type [bool = bool] is not a proposition.  Adapt the proof of
    [not_isaset_UU]. *)

Lemma not_isaprop_bool_paths : ¬ isaprop (bool = bool).
Proof.
(* FILL IN HERE *)
Admitted.
