(** * Exponentials: exponents, Cartesian closed categories, reflexive objects

    Book: §2.3 (exponentials, CCCs, retractions and reflexive objects), with a
    look at §2.4.1 (Scott domains).

    UniMath: [CategoryTheory.Exponentials], [CategoryTheory.Adjunctions.Coreflections],
    [CategoryTheory.Categories.HSET.Structures],
    [CategoryTheory.IdempotentsAndSplitting.Retracts],
    [AlgebraicTheories.ReflexiveObjects], [OrderTheory.DCPOs],
    [CategoryTheory.DisplayedCats.Examples.DCPOStructures]. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Core.Univalence.
Require Import UniMath.CategoryTheory.Adjunctions.Core.
Require Import UniMath.CategoryTheory.Adjunctions.Coreflections.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Exponentials.
Require Import UniMath.CategoryTheory.IdempotentsAndSplitting.Retracts.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Limits.
Require Import UniMath.CategoryTheory.Categories.HSET.Structures.
Require Import UniMath.AlgebraicTheories.ReflexiveObjects.
Require Import UniMath.OrderTheory.Posets.MonotoneFunctions.
Require Import UniMath.OrderTheory.DCPOs.Core.DirectedSets.
Require Import UniMath.OrderTheory.DCPOs.Core.Basics.
Require Import UniMath.OrderTheory.DCPOs.Core.ScottContinuous.
Require Import UniMath.CategoryTheory.DisplayedCats.Examples.DCPOStructures.
Require Import CTS.Prelude.

Local Open Scope cat.

(** ** Introduction

    A Cartesian category can pair arrows but cannot yet speak about arrows as
    data.  Programming with procedures as arguments needs an object [b^a] that
    represents the arrows from [a] to [b], with an evaluation map and a way to
    turn a two-argument arrow into a one-argument arrow with values in [b^a].
    This is currying, the identification of [A × B → C] with [A → (B → C)].
    The book motivates it by the s-m-n theorem of recursion theory: a binary
    function [f] is computable iff there is a total computable [s] with
    [φ_{s(x)}(y) = f(x, y)], so [x ↦ f(x, _)] is itself computable.  The
    categorical counterpart of [s] is the operation [Λ].

    Exponents complete the structure needed to interpret the simply typed
    λ-calculus (book chapter 8, [Part2/Lambda.v]): products interpret pairs,
    exponents interpret functions, [eval] interprets application and [Λ]
    interprets λ-abstraction.  The last part of the chapter puts exponents and
    retractions together into _reflexive objects_ [V] with [V^V < V], the
    models of the type-free λ-calculus, in which every element is also a
    function.

    This chapter is the first in which UniMath's definition is quite far from
    the book's.  The book (Definition 2.3.1) gives an object with [eval], [Λ]
    and two equations; UniMath defines an exponent as a _right adjoint_, a
    notion the book reaches only in chapter 5.  We explain what the adjoint
    definition amounts to without assuming adjunctions, prove the book's
    equations from it, and build it back from the book's data.

    We use the previous chapter, [Part1/Products.v], for products,
    [BinProductOfArrows] (the book's [f × g]) and terminal objects, and
    [Part1/Morphisms.v] for retractions. *)

(** ** 2.3.1 The exponent, as the book defines it

    Definition 2.3.1: in a Cartesian category, the exponent of [a] and [b] is an
    object [b^a] with an arrow [eval : b^a × a → b] and, for every [c], an
    operation [Λ : C[c × a, b] → C[c, b^a]], such that for all
    [f : c × a → b] and [h : c → b^a]

    - (β) [eval ∘ (Λ(f) × id) = f],
    - (η) [Λ(eval ∘ (h × id)) = h].

    In [Set], [b^a] is the set of functions, [eval(f, x) = f(x)], and
    [Λ(f)(c) = λx. f(c, x)].

    *** The argument on the left

    UniMath writes products with the argument on the _left_: evaluation has type
    [a × b^a → b], and [Λ] takes [a × c → b] to [c → b^a].  This is only a
    matter of which side the variable is on, and we follow UniMath throughout.
    (UniMath also offers the book's side, [exp_eval_alt] and [exp_lam_alt].)
    With the argument on the left the book's (β) and (η) read

    - (β) [eval ∘ (id × Λ(f)) = f],
    - (η) [Λ(eval ∘ (id × h)) = h].

    *** What UniMath defines

    Functors are the subject of book chapter 3 (the tutorial's
    [Part1/Functors.v]); here we only need that a functor [F] acts on objects,
    [F c], and on arrows, written [# F h].  For a chosen product structure
    [P : BinProducts C], the functor [a × _] is [constprod_functor1 P a].  On
    objects it sends [c] to [a × c]; on an arrow [h] it gives [id × h], as a
    computation shows. *)

Lemma constprod_functor1_mor {C : category} (P : BinProducts C) (a : C) {c c' : C}
    (h : c --> c') :
  # (constprod_functor1 P a) h = BinProductOfArrows C (P a c') (P a c) (identity a) h.
Proof. exact: idpath. Qed.

(** UniMath calls [a] _exponentiable_ when this functor has a right adjoint,
    and a category has exponentials when every object is exponentiable. *)

Lemma is_exponentiable_unfold {C : category} (P : BinProducts C) (a : C) :
  is_exponentiable P a = is_left_adjoint (constprod_functor1 P a).
Proof. exact: idpath. Qed.

Lemma Exponentials_unfold {C : category} (P : BinProducts C) :
  Exponentials P = ∏ a : C, is_exponentiable P a.
Proof. exact: idpath. Qed.

(** What is a right adjoint?  Book chapter 5 answers in general, and the
    tutorial's chapter on adjunctions, [Part1/Adjunctions.v], matches the
    book's definitions with UniMath's.  For now we only need what
    [is_left_adjoint F] contains.  It is a Σ-type: a functor [G] in the other
    direction (the type of functors from [D] to [C] is [D ⟶ C]), together with
    [are_adjoints F G]. *)

Lemma is_left_adjoint_unfold {C D : category} (F : C ⟶ D) :
  is_left_adjoint F = ∑ G : D ⟶ C, are_adjoints F G.
Proof. exact: idpath. Qed.

(** For [F = a × _], the functor [G] is [b ↦ b^a], and [are_adjoints F G]
    consists of two families of arrows with two equations, the "triangle laws".
    One family is [eval : a × b^a → b], for every [b].  Together with the
    naturality of the two families, the triangle laws amount to (β) and (η).
    So an adjunction packages, uniformly in [b], exactly the book's data, plus
    the action of [b ↦ b^a] on arrows, which the book never needs to mention
    because it is determined by the rest.

    There is a more direct way to see this, which needs no adjunctions at all:
    the book's Definition 2.3.2.

    *** Definition 2.3.2: the exponent by unique existence

    The book: [b^a] with [eval] is an exponent iff for every [f : c × a → b]
    there is exactly one [h : c → b^a] with [eval ∘ (h × id) = f].  UniMath
    calls an arrow [eval : a × e → b] with this property an _exponent
    universal property_, [is_exponent_uvp].  The general notion behind it is
    a universal arrow from a functor to an object (book §5.1), which UniMath
    calls a _coreflection_; the pair [(c, f)] is packaged as one argument.
    With that one difference, the definition is the book's: *)

Lemma is_exponent_uvp_book {C : category} (P : BinProducts C) {a b e : C}
    (ev : P a e --> b) :
  is_exponent_uvp P ev
  = ∏ cf : (∑ c : C, P a c --> b),
      ∃! h : pr1 cf --> e,
        pr2 cf = BinProductOfArrows C (P a e) (P a (pr1 cf)) (identity a) h · ev.
Proof. exact: idpath. Qed.

(** An exponent of [a] and [b] in this sense, [Exponent P a b], is an object
    with an evaluation arrow and its universal property. *)

Lemma Exponent_unfold {C : category} (P : BinProducts C) (a b : C) :
  Exponent P a b = ∑ ev : (∑ e : C, P a e --> b), is_exponent_uvp P (pr2 ev).
Proof. exact: idpath. Qed.

(** UniMath proves, once and for all functors, that a right adjoint is the same
    as a universal arrow for every object ([right_adjoint_weq_coreflections],
    in [CategoryTheory.Adjunctions.Coreflections]).  For exponents: [a] is
    exponentiable iff for every [b] there is an exponent [b^a] in the sense of
    Definition 2.3.2.  The equivalence is data; we only name it. *)

Definition is_exponentiable_weq_Exponents {C : category} (P : BinProducts C) (a : C) :
  is_exponentiable P a ≃ ∏ b : C, Exponent P a b :=
  right_adjoint_weq_coreflections (constprod_functor1 P a).

(** So UniMath's definition is the book's Definition 2.3.2, asked for all [b]
    at once, and the functor [b ↦ b^a] comes for free.

    ** The accessors: [eval], [Λ], (β), (η)

    For [E : is_exponentiable P a] UniMath provides
    - [exp E b], the book's [b^a];
    - [exp_eval E b : P a (exp E b) --> b], the book's [eval];
    - [exp_lam E f : c --> exp E b] for [f : P a c --> b], the book's [Λ(f)];
    - [exp_app E h : P a c --> b] for [h : c --> exp E b], the book's
      [Λ^-1(h)], which is [eval ∘ (id × h)]:
*)

Lemma exp_app_unfold {C : category} {P : BinProducts C} {a : C} (E : is_exponentiable P a)
    {b c : C} (h : c --> exp E b) :
  exp_app E h = BinProductOfArrows C (P a (exp E b)) (P a c) (identity a) h · exp_eval E b.
Proof. exact: idpath. Qed.

(** The equations (β) and (η) are UniMath's [exp_beta] and [exp_eta].  Here
    they are in the book's notation, with [id × h] as [BinProductOfArrows]. *)

Section BookExponent.
Context {C : category} {P : BinProducts C} {a : C} (E : is_exponentiable P a).
Context {b c : C}.

(** [idx h] is [id × h], the product of arrows of Definition 2.2.3 with the
    identity on the argument side.  A [Let] is a local abbreviation that
    disappears when the section is closed. *)

Let idx (c' c'' : C) (h : c' --> c'') : P a c' --> P a c'' :=
  BinProductOfArrows C (P a c'') (P a c') (identity a) h.

(** (β): [eval ∘ (id × Λ(f)) = f]. *)
Lemma book_exponent_beta (f : P a c --> b) :
  exp_eval E b ∘ idx _ _ (exp_lam E f) = f.
Proof. exact: exp_beta. Qed.

(** (η): [Λ(eval ∘ (id × h)) = h]. *)
Lemma book_exponent_eta (h : c --> exp E b) :
  exp_lam E (exp_eval E b ∘ idx _ _ h) = h.
Proof. by rewrite -exp_eta. Qed.

End BookExponent.

(** The book observes that (β) and (η) make [Λ] a bijection
    [C[a × c, b] ≅ C[c, b^a]], with inverse [h ↦ eval ∘ (id × h)].  In UniMath
    the two round trips are [exp_app_lam] and [exp_lam_app], and together they
    form an equivalence. *)

Definition exp_lam_weq {C : category} {P : BinProducts C} {a : C} (E : is_exponentiable P a)
    (b c : C) :
  (P a c --> b) ≃ (c --> exp E b) :=
  weq_iso (exp_lam E) (exp_app E) (exp_app_lam E) (exp_lam_app E).

(** *** Naturality of [Λ], from (β) and (η)

    One more law is used constantly: [Λ(f) ∘ s = Λ(f ∘ (id × s))].  UniMath gets
    it from the adjunction, as [exp_lam_natural].  It also follows from (β) and
    (η) alone, which is a good first exercise in equational reasoning with
    exponents.  The plan: expand the left side by (η), split
    [id × (s · Λ f)] into [(id × s) · (id × Λ f)] (UniMath's
    [BinProductOfArrows_idxcomp]), and contract [(id × Λ f) · eval] by (β).

    The first rewrite needs care, since [exp_eta] could fire anywhere.  The
    contextual pattern [[X in X = _]] restricts it to the whole left-hand side
    (SSReflect's [[LHS]] is not available on UniMath's equality; see
    [docs/ssreflect.md]). *)

Lemma book_exp_lam_natural {C : category} {P : BinProducts C} {a : C}
    (E : is_exponentiable P a) {b c d : C} (f : P a c --> b) (s : d --> c) :
  exp_lam E f ∘ s = exp_lam E (f ∘ BinProductOfArrows C (P a c) (P a d) (identity a) s).
Proof.
rewrite [X in X = _](exp_eta E (s · exp_lam E f)).
by rewrite -BinProductOfArrows_idxcomp assoc' exp_beta.
Qed.

(** A useful special case: [Λ(eval) = id], from (η) with [h = id] and
    [id × id = id] ([BinProductOfArrows_id]). *)

Lemma exp_lam_eval {C : category} {P : BinProducts C} {a : C} (E : is_exponentiable P a)
    (b : C) :
  exp_lam E (exp_eval E b) = identity (exp E b).
Proof.
rewrite [X in _ = X](exp_eta E (identity _)).
by rewrite BinProductOfArrows_id id_left.
Qed.

(** ** From the book's equations to UniMath's exponent

    Conversely, the book's data and equations give an exponentiable object.
    We are given, for every [b], an object [expo b], an evaluation [eval b], and
    an operation [lam b c] satisfying (β) and (η).  For each [b] we check the
    universal property of Definition 2.3.2; UniMath's
    [is_exponentiable_alt_to_is_exponentiable] (built on
    [coreflections_to_is_left_adjoint]) then assembles the right adjoint,
    including its action on arrows. *)

Section EquationalExponent.
Context {C : category} (P : BinProducts C) (a : C).
Context (expo : C → C) (eval : ∏ b : C, P a (expo b) --> b).
Context (lam : ∏ (b c : C), P a c --> b → c --> expo b).
Context (beta : ∏ (b c : C) (f : P a c --> b),
  BinProductOfArrows C (P a (expo b)) (P a c) (identity a) (lam b c f) · eval b = f).
Context (eta : ∏ (b c : C) (h : c --> expo b),
  lam b c (BinProductOfArrows C (P a (expo b)) (P a c) (identity a) h · eval b) = h).

(** Uniqueness is where (η) is used: if [f = (id × h) · eval] then
    [h = Λ((id × h) · eval) = Λ(f)]. *)

Lemma lam_unique_from_equations (b c : C) (f : P a c --> b) (h : c --> expo b) :
  f = BinProductOfArrows C (P a (expo b)) (P a c) (identity a) h · eval b → h = lam b c f.
Proof. by move=> e; rewrite -(eta b c h) -e. Qed.

(** As for products in [Part1/Products.v], the witness [lam b c f] is given as
    a term, so that it stays transparent, and only the propositional parts are
    opaque lemmas.  The argument [cf] is the pair [(c, f)]; [pr1 cf] and
    [pr2 cf] are its components.  As in [Part1/Products.v], the predicate of
    [unique_exists] is passed explicitly.  The universal property is stated as
    [f = (id × h) · eval], the reverse of (β), so the existence proof is
    [! beta ...]: (β) reversed by the path inverse [!]. *)

Definition is_exponent_uvp_from_equations (b : C) : is_exponent_uvp P (eval b) :=
  λ cf,
    @unique_exists _
      (λ h, pr2 cf = BinProductOfArrows C (P a (expo b)) (P a (pr1 cf)) (identity a) h
                     · eval b)
      (lam b (pr1 cf) (pr2 cf)) (! beta b (pr1 cf) (pr2 cf))
      (λ h, homset_property C _ _ _ _)
      (lam_unique_from_equations b (pr1 cf) (pr2 cf)).

Definition Exponent_from_equations (b : C) : Exponent P a b :=
  make_coreflection' (F := constprod_functor1 P a) (expo b) (eval b)
    (is_exponent_uvp_from_equations b).

Definition make_is_exponentiable_from_equations : is_exponentiable P a :=
  is_exponentiable_alt_to_is_exponentiable P a Exponent_from_equations.

(** The result has the given exponent object and evaluation, by computation. *)

Lemma exp_from_equations (b : C) : exp make_is_exponentiable_from_equations b = expo b.
Proof. exact: idpath. Qed.

Lemma exp_eval_from_equations (b : C) :
  exp_eval make_is_exponentiable_from_equations b = eval b.
Proof. exact: idpath. Qed.

(** Its [Λ] is the given [lam].  This is not a computation, because UniMath's
    [exp_lam] goes through the action of the right adjoint on arrows; but
    UniMath's [coreflections_to_are_adjoints_φ_adj] identifies it with the
    mediating arrow of the universal property, and that arrow is unique. *)

Lemma exp_lam_from_equations {b c : C} (f : P a c --> b) :
  exp_lam make_is_exponentiable_from_equations f = lam b c f.
Proof.
rewrite /exp_lam coreflections_to_are_adjoints_φ_adj.
symmetry; apply: (coreflection_arrow_unique (Exponent_from_equations b)
  (make_coreflection_data (F := constprod_functor1 P a) c f)).
exact: (! beta b c f).
Qed.

End EquationalExponent.

(** Note what was _not_ assumed: naturality of [lam] and functoriality of
    [b ↦ b^a].  The first follows from (β) and (η), as [book_exp_lam_natural]
    shows; the second is constructed by UniMath.

    _Univalent remark._  Like products, exponents are unique up to
    isomorphism ([exponentials_unique_up_to_iso]), and in a univalent category
    the type [Exponent P a b] is a proposition ([isaprop_Exponent]).  So in a
    univalent category "has exponents" is a property, while in general
    [Exponentials P] is structure, chosen once and for all.  Note also that
    [Exponentials P] depends on the chosen products [P]: the evaluation map has
    the product [P a (exp E b)] as its source.  UniMath's
    [exponentials_independent] transports exponentials along a change of
    products. *)

(** ** 2.3.3 Cartesian closed categories

    Definition 2.3.3: [C] is Cartesian closed (a CCC) iff it is Cartesian and
    every pair of objects has an exponent.  In the tutorial a CCC is a category
    [C] with three pieces of chosen structure, [T : Terminal C],
    [P : BinProducts C] and [E : Exponentials P], passed as separate arguments.
    This is the form the interpretation of the λ-calculus in [Part2/Lambda.v]
    takes.

    *** [HSET] is a CCC

    UniMath's [Exponentials_HSET] makes [HSET] Cartesian closed. *)

Definition HSET_is_CCC : Terminal HSET × ∑ P : BinProducts HSET, Exponentials P :=
  TerminalHSET ,, BinProductsHSET ,, Exponentials_HSET.

(** The exponent of [X] and [Y] is the set of functions [funset X Y], and
    [eval] and [Λ] are computed on elements exactly as in the book.  An element
    of [P X (exp E Y)] is a pair [(x ,, φ)] of an argument and a function. *)

Lemma HSET_exp (X Y : hSet) : exp (Exponentials_HSET X) Y = funset X Y.
Proof. exact: idpath. Qed.

Lemma HSET_exp_eval (X Y : hSet) (x : X) (φ : X → Y) :
  exp_eval (Exponentials_HSET X) Y (x ,, φ) = φ x.
Proof. exact: idpath. Qed.

Lemma HSET_exp_lam (X Y Z : hSet) (f : HSET⟦BinProductsHSET X Z, Y⟧) (z : Z) (x : X) :
  exp_lam (Exponentials_HSET X) f z x = f (x ,, z).
Proof. exact: idpath. Qed.

(** The book mentions two more examples.  The category [CPO] of complete partial
    orders and continuous maps is a CCC; we return to it in section 2.4 below.
    The category [EN] of numbered sets is not: an exponent [ω^ω] would yield a
    universal function for the total recursive functions, which does not
    exist. *)

(** *** Points of an exponent

    The book: taking [c = t] in Definition 2.3.2, [C[t, b^a] ≅ C[t × a, b] ≅
    C[a, b]].  So the points of [b^a] are exactly the arrows [a → b]; this is the
    sense in which [b^a] "represents" [C[a, b]].  (In a category with enough
    points, [Part1/Products.v], an object is determined by its points, which is
    why the book finds this "particularly significant".)

    In UniMath's convention the middle set is [C[a × t, b]].  The first
    bijection is [exp_lam_weq]; the second composes with the isomorphism
    [a × t ≅ a] whose inverse is [⟨id, !a⟩], written [pt] below.  (The book's
    [!a : a → t] is [TerminalArrow T a]; do not confuse it with UniMath's [!],
    the inverse of a path.)  The two round trips are propositions and are
    proved first. *)

Section GlobalElements.
Context {C : category} (T : Terminal C) {P : BinProducts C} (E : Exponentials P) (a b : C).

Let pt : a --> P a T := BinProductArrow C (P a T) (identity a) (TerminalArrow T a).

(** [terminal_binprod_unit_r_z_aux] says that [pt] and the first projection are
    inverse; its first component is [p1 · pt = id]. *)

Lemma global_element_exp_weq_left (φ : T --> exp (E a) b) :
  exp_lam (E a) (BinProductPr1 C (P a T) · (pt · exp_app (E a) φ)) = φ.
Proof.
by rewrite assoc (pr1 (terminal_binprod_unit_r_z_aux T P a)) id_left exp_lam_app.
Qed.

Lemma global_element_exp_weq_right (g : a --> b) :
  pt · exp_app (E a) (exp_lam (E a) (BinProductPr1 C (P a T) · g)) = g.
Proof. by rewrite exp_app_lam assoc BinProductPr1Commutes id_left. Qed.

Definition global_element_exp_weq : (T --> exp (E a) b) ≃ (a --> b) :=
  weq_iso (λ φ, pt · exp_app (E a) φ) (λ g, exp_lam (E a) (BinProductPr1 C (P a T) · g))
    global_element_exp_weq_left global_element_exp_weq_right.

End GlobalElements.

(** In [HSET] a point of [Y^X] is a function [unit → (X → Y)], and the bijection
    evaluates it at [tt]. *)

Lemma HSET_global_element_exp (X Y : hSet)
    (φ : HSET⟦TerminalHSET, exp (Exponentials_HSET X) Y⟧) (x : X) :
  global_element_exp_weq TerminalHSET Exponentials_HSET X Y φ x = φ tt x.
Proof. exact: idpath. Qed.

(** The book's exercise [a^(b × c) ≅ (a^b)^c] is the stretch exercise
    [curry_z_iso] below. *)

(** ** Retractions and exponents

    Recall from [Part1/Morphisms.v] (book Definition 1.4.2) that [a < b], "[a]
    is a retract of [b]", means there are [i : a → b] and [j : b → a] with
    [j ∘ i = id].  UniMath's [retraction a b] is this data: the _section_
    [retraction_section r : a --> b], the _retraction_
    [retraction_retraction r : b --> a], and the equation
    [retraction_is_retraction r]; [make_retraction] builds one.  Retractions
    compose ([compose_retraction]).

    In [Set] the nonempty subsets are retracts.  Categories with nontrivial
    objects [a] such that [a^a < a] are the subject of the rest of the
    chapter.  In [Set] they cannot exist, by Cantor's theorem; the exercise
    [HSET_reflexive_fixpoint] proves a constructive form of this.

    *** Proposition 2.3.4: retractions lift to exponents

    If [a < a'] via [(in_a, out_a)] and [b < b'] via [(in_b, out_b)], then
    [b^a < b'^a'] via
    - [Λ(in_b ∘ eval ∘ (out_a × id)) : b^a → b'^a'],
    - [Λ(out_b ∘ eval ∘ (in_a × id)) : b'^a' → b^a].

    The first arrow converts the argument back with [out_a], applies the
    function, and converts the result with [in_b]; the second does the
    opposite.  With the argument on the left the products [out_a × id] are
    [BinProductOfArrows ... out_a (identity _)]. *)

Section ExponentRetraction.
Context {C : category} {P : BinProducts C} (E : Exponentials P).
Context {a a' b b' : C} (ra : retraction a a') (rb : retraction b b').

Let in_a := retraction_section ra.
Let out_a := retraction_retraction ra.
Let in_b := retraction_section rb.
Let out_b := retraction_retraction rb.

Definition exp_retraction_section : exp (E a) b --> exp (E a') b' :=
  exp_lam (E a')
    (BinProductOfArrows C (P a (exp (E a) b)) (P a' (exp (E a) b)) out_a (identity _)
     · exp_eval (E a) b · in_b).

Definition exp_retraction_retraction : exp (E a') b' --> exp (E a) b :=
  exp_lam (E a)
    (BinProductOfArrows C (P a' (exp (E a') b')) (P a (exp (E a') b')) in_a (identity _)
     · exp_eval (E a') b' · out_b).

(** The book's proof is a chain of six equations.  Ours follows it.
    - Push the section inside the [Λ] of the retraction, by naturality of [Λ]
      ([exp_lam_natural]).
    - Swap [id × s] past [in_a × id]; both composites equal [in_a × s].  This
      is the one step that is not a single rewrite, so it is stated with
      [have] and proved by functoriality ([BinProductOfArrows_comp]).
    - Contract [(id × Λ g) · eval] to [g] by (β).
    - Cancel [in_a · out_a] and [in_b · out_b], which are identities.
    - Finish with [Λ(eval) = id].

    [have -> : e by tac] proves the equation [e] and immediately rewrites with
    it, left to right. *)

Lemma exp_retraction_is_retraction :
  exp_retraction_section · exp_retraction_retraction = identity _.
Proof.
rewrite /exp_retraction_retraction exp_lam_natural !assoc.
have -> : BinProductOfArrows C (P a (exp (E a') b')) (P a (exp (E a) b)) (identity a)
            exp_retraction_section
          · BinProductOfArrows C (P a' (exp (E a') b')) (P a (exp (E a') b')) in_a
              (identity _)
        = BinProductOfArrows C (P a' (exp (E a) b)) (P a (exp (E a) b)) in_a (identity _)
          · BinProductOfArrows C (P a' (exp (E a') b')) (P a' (exp (E a) b)) (identity a')
              exp_retraction_section.
  by rewrite !BinProductOfArrows_comp !id_left !id_right.
rewrite -(assoc _ _ (exp_eval _ _)) exp_beta !assoc BinProductOfArrows_comp.
rewrite (retraction_is_retraction ra) id_left -(assoc _ in_b) (retraction_is_retraction rb).
by rewrite id_right BinProductOfArrows_id id_left exp_lam_eval.
Qed.

Definition exp_retraction : retraction (exp (E a) b) (exp (E a') b') :=
  make_retraction exp_retraction_section exp_retraction_retraction
    exp_retraction_is_retraction.

End ExponentRetraction.

(** Retractions also lift through products: [a < a'] and [b < b'] give
    [a × b < a' × b'] via [in_a × in_b] and [out_a × out_b].  That proof is
    shorter, and is the exercise [BinProduct_retraction]. *)

(** ** 2.3.5 Reflexive objects

    Definition 2.3.5: an object [V] of a CCC is _reflexive_ iff [V^V < V].  The
    section [V^V → V] turns a function into an element, and the retraction
    [V → V^V] lets every element act as a function.  This is the shape of a
    model of the type-free λ-calculus, where every term can be applied to every
    term (book chapter 9).

    UniMath's [reflexive_object] bundles the category, its terminal object and
    products, the object with its exponential structure, and the retraction.
    For an object of a given CCC we prefer a predicate. *)

Definition is_reflexive {C : category} {P : BinProducts C} (E : Exponentials P)
    (V : C) : UU :=
  retraction (exp (E V) V) V.

(** Our predicate gives UniMath's bundle.  In UniMath's terminology the
    section is [abs] (abstraction) and the retraction is [app]
    (application). *)

Definition reflexive_object_from_is_reflexive {C : category} (T : Terminal C)
    (P : BinProducts C) (E : Exponentials P) (V : C) (R : is_reflexive E V) :
  reflexive_object :=
  make_reflexive_object C T P V (E V) (retraction_section R) (retraction_retraction R)
    (retraction_is_retraction R).

(** _Univalent remark._  [is_reflexive E V] is structure, not a property: a
    reflexive object can be reflexive in many ways, and a model of the
    λ-calculus depends on which retraction is chosen.  Hence a Σ-type with no
    truncation. *)

(** ** 2.3.6 What a reflexive object contains

    Proposition 2.3.6: if [V] is reflexive then [t < V] and [V × V < V].  We fix
    a CCC and a reflexive [V] with section [s : V^V → V] and retraction
    [r : V → V^V]. *)

Section ReflexiveObject.
Context {C : category} (T : Terminal C) {P : BinProducts C} (E : Exponentials P).
Context (V : C) (R : is_reflexive E V).

Let s : exp (E V) V --> V := retraction_section R.
Let r : V --> exp (E V) V := retraction_retraction R.

(** *** [t < V]

    The book: "we must only prove the existence of a morphism from [t] to [V]
    (why?)".  The answer: any composite [t → V → t] is the identity, because
    [t] is terminal.  So the retraction can be [TerminalArrow T V], and the
    section any point of [V]; the book takes [in ∘ Λ(p1)], the abstraction of
    the identity function [λx. x].  With the argument on the left, [p1 : V × t → V] is the
    variable. *)

Definition reflexive_point : T --> V := exp_lam (E V) (BinProductPr1 C (P V T)) · s.

Definition reflexive_terminal_retraction : retraction T V :=
  make_retraction reflexive_point (TerminalArrow T V) (TerminalArrowEq _ _).

(** *** [V × V < V]: a little λ-calculus inside [V]

    The book proves [V × V < V^V] by a long chain of equations and composes
    with [V^V < V].  We take a route that explains what that chain does.  It
    encodes a pair as a Church pair: [⟨x, y⟩ = λz. z x y], with projections
    [p ↦ p (λxy. x)] and [p ↦ p (λxy. y)].  To write these terms we set up,
    inside [C], a tiny λ-calculus whose terms in a context [X] are arrows
    [X --> V]: generalized elements of [V].

    _Application._  [app : V × V → V] applies the second component, viewed as
    a function through [r], to the first (the argument is on the left).  For
    terms [f x : X --> V], [ap f x] is [⟨x, f⟩ · app]. *)

Definition reflexive_app : P V V --> V :=
  BinProductOfArrows C (P V (exp (E V) V)) (P V V) (identity V) r · exp_eval (E V) V.

Definition reflexive_ap {X : C} (f x : X --> V) : X --> V :=
  BinProductArrow C (P V V) x f · reflexive_app.

(** _Abstraction._  A term with one more variable is an arrow
    [t : V × X --> V], the new variable being the first component; [lam t] is
    [Λ(t)] followed by the section [s]. *)

Definition reflexive_lam {X : C} (t : P V X --> V) : X --> V := exp_lam (E V) t · s.

(** _Substitution._  Precomposing a term with [h : Y --> X] substitutes along
    [h]; it commutes with application and abstraction.  These are
    [precompWithBinProductArrow] and [exp_lam_natural]. *)

Lemma reflexive_ap_natural {X Y : C} (h : Y --> X) (f x : X --> V) :
  h · reflexive_ap f x = reflexive_ap (h · f) (h · x).
Proof. by rewrite /reflexive_ap assoc precompWithBinProductArrow. Qed.

Lemma reflexive_lam_natural {X Y : C} (h : Y --> X) (t : P V X --> V) :
  h · reflexive_lam t
  = reflexive_lam (BinProductOfArrows C (P V X) (P V Y) (identity V) h · t).
Proof. by rewrite /reflexive_lam assoc exp_lam_natural. Qed.

(** _β-conversion._  [ap (lam t) x] substitutes [x] for the bound variable:
    it is [⟨x, id⟩ · t].  This is the one place where [s · r = id] is used,
    and it is used together with the categorical (β). *)

Lemma reflexive_beta {X : C} (t : P V X --> V) (x : X --> V) :
  reflexive_ap (reflexive_lam t) x = BinProductArrow C (P V X) x (identity X) · t.
Proof.
rewrite /reflexive_ap /reflexive_app /reflexive_lam assoc postcompWithBinProductArrow.
rewrite id_right assoc' (retraction_is_retraction R) id_right.
rewrite -[X in _ = _ · X](exp_beta (E V) t) assoc postcompWithBinProductArrow.
by rewrite id_right id_left.
Qed.

(** The Church booleans [λxy. x] and [λxy. y] are closed terms, arrows
    [T --> V].  In the context [V × (V × T)] of the body, the inner variable
    [y] is the first projection and the outer variable [x] is the first
    projection of the second. *)

Definition church_true : T --> V :=
  reflexive_lam (reflexive_lam (BinProductPr2 C (P V (P V T)) · BinProductPr1 C (P V T))).

Definition church_false : T --> V :=
  reflexive_lam (reflexive_lam (BinProductPr1 C (P V (P V T)))).

(** Applied to two terms, a doubly abstracted closed term substitutes both.
    The proof is two rounds of: push the substitution [TerminalArrow T X]
    inside the [λ] ([reflexive_lam_natural]), β-reduce ([reflexive_beta]), and
    tidy the pairing ([postcompWithBinProductArrow]). *)

Lemma reflexive_beta2 {X : C} (N : P V (P V T) --> V) (x y : X --> V) :
  reflexive_ap (reflexive_ap (TerminalArrow T X · reflexive_lam (reflexive_lam N)) x) y
  = BinProductArrow C (P V (P V T)) y
      (BinProductArrow C (P V T) x (TerminalArrow T X)) · N.
Proof.
rewrite reflexive_lam_natural reflexive_beta assoc postcompWithBinProductArrow.
rewrite id_right id_left reflexive_lam_natural reflexive_beta assoc.
by rewrite postcompWithBinProductArrow id_right id_left.
Qed.

Lemma church_true_spec {X : C} (x y : X --> V) :
  reflexive_ap (reflexive_ap (TerminalArrow T X · church_true) x) y = x.
Proof.
by rewrite /church_true reflexive_beta2 assoc BinProductPr2Commutes BinProductPr1Commutes.
Qed.

Lemma church_false_spec {X : C} (x y : X --> V) :
  reflexive_ap (reflexive_ap (TerminalArrow T X · church_false) x) y = y.
Proof. by rewrite /church_false reflexive_beta2 BinProductPr1Commutes. Qed.

(** The pairing [⟨x, y⟩ ↦ λz. z x y].  Its context is [V × V], so the body
    lives in [V × (V × V)]: [z] is the first projection, [x] and [y] are the
    two projections of the second component. *)

Definition church_pair : P V V --> V :=
  reflexive_lam
    (reflexive_ap
       (reflexive_ap (BinProductPr1 C (P V (P V V)))
          (BinProductPr2 C (P V (P V V)) · BinProductPr1 C (P V V)))
       (BinProductPr2 C (P V (P V V)) · BinProductPr2 C (P V V))).

(** The unpairing [p ↦ (p true, p false)]: a term in context [V], with
    [identity V] as the variable [p]. *)

Definition church_unpair : V --> P V V :=
  BinProductArrow C (P V V)
    (reflexive_ap (identity V) (TerminalArrow T V · church_true))
    (reflexive_ap (identity V) (TerminalArrow T V · church_false)).

(** Applying a Church pair to a closed term [k] gives [k x y]. *)

Lemma church_pair_ap (k : T --> V) :
  reflexive_ap church_pair (TerminalArrow T (P V V) · k)
  = reflexive_ap (reflexive_ap (TerminalArrow T (P V V) · k) (BinProductPr1 C (P V V)))
      (BinProductPr2 C (P V V)).
Proof.
rewrite /church_pair reflexive_beta !reflexive_ap_natural BinProductPr1Commutes !assoc.
by rewrite BinProductPr2Commutes !id_left.
Qed.

(** Now the retraction.  To see that [church_pair · church_unpair] is the
    identity of [V × V], compare projections.  The first projection is
    [ap pair true]: substitute into [ap] ([reflexive_ap_natural]), note that
    [church_pair · TerminalArrow T V] is [TerminalArrow T (P V V)]
    ([TerminalArrowEq]: arrows into [T] are equal), and compute with
    [church_pair_ap] and [church_true_spec]. *)

Lemma church_pair_unpair : church_pair · church_unpair = identity (P V V).
Proof.
apply: BinProductArrowsEq; rewrite id_left assoc'.
- rewrite BinProductPr1Commutes reflexive_ap_natural id_right assoc.
  rewrite (TerminalArrowEq (church_pair · TerminalArrow T V) (TerminalArrow T _)).
  by rewrite church_pair_ap church_true_spec.
- rewrite BinProductPr2Commutes reflexive_ap_natural id_right assoc.
  rewrite (TerminalArrowEq (church_pair · TerminalArrow T V) (TerminalArrow T _)).
  by rewrite church_pair_ap church_false_spec.
Qed.

Definition reflexive_product_retraction : retraction (P V V) V :=
  make_retraction church_pair church_unpair church_pair_unpair.

End ReflexiveObject.

(** The key idea was to stop computing with [eval], [Λ] and projections
    directly and to derive, once, the three rules of a λ-calculus
    ([reflexive_ap_natural], [reflexive_lam_natural], [reflexive_beta]); the
    rest is the familiar calculation [fst ⟨x, y⟩ = ⟨x, y⟩ true = true x y = x].
    The book's chain of equations in its proof of 2.3.6 is the same
    calculation, written out with all the categorical combinators expanded.
    Chapter 9 of the book (and UniMath's [AlgebraicTheories]) develops this
    correspondence systematically.

    The book's exercises after Proposition 2.3.6 are not formalized here.
    That the retracts of a reflexive object form a CCC is UniMath's
    [AlgebraicTheories.CategoryOfRetracts]; fixpoint operators return with
    book §8.8; the distributivity [(a × c) + (b × c) ≅ (a + b) × c] needs
    coproducts and is a good further exercise in the style of
    [exp_retraction]. *)

(** ** 2.4 Examples of CCCs: Scott domains, at reading level

    Section 2.4.1 of the book introduces Scott domains, the standard models of
    denotational semantics.  The basic notions, Definitions 2.4.1.1
    and 2.4.1.2: a subset [D] of a partial order is _directed_ iff it is
    nonempty and any two elements of [D] have an upper bound in [D]; a partial
    order is _complete_ (a CPO) iff every directed subset has a least upper
    bound; a function between CPOs is _continuous_ iff it is monotone and
    preserves least upper bounds of directed sets.

    UniMath's library [OrderTheory.DCPOs] formalizes directed-complete partial
    orders and Scott continuous maps.  A family is used instead of a subset: a
    directed set is given as [D : I → X].  The definitions show univalent
    foundations at work.  "Nonempty" is the truncation [∥ I ∥], and the upper
    bound is a truncated [∃]: being directed is a property, and no element is
    chosen. *)

Lemma is_directed_book {X : hSet} (PX : PartialOrder X) {I : UU} (D : I → X) :
  is_directed PX D = (∥ I ∥ ∧ ∀ i j : I, ∃ k : I, PX (D i) (D k) × PX (D j) (D k))%logic.
Proof. exact: idpath. Qed.

(** The least upper bound, by contrast, is data: a [lub] is a Σ-type, an
    element with a proof that it is a least upper bound.  No truncation is
    needed, because in a partial order the least upper bound is unique, so the
    Σ-type is already a proposition. *)

Lemma directed_complete_poset_book {X : hSet} (PX : PartialOrder X) :
  directed_complete_poset PX
  = ∏ (I : UU) (D : I → X), is_directed PX D → ∑ x : X, is_least_upperbound PX D x.
Proof. exact: idpath. Qed.

Lemma dcpo_book : dcpo = ∑ X : hSet, dcpo_struct X.
Proof. exact: idpath. Qed.

Lemma scott_continuous_map_book (X Y : dcpo) :
  scott_continuous_map X Y = ∑ f : X → Y, is_scott_continuous X Y f.
Proof. exact: idpath. Qed.

(** UniMath's DCPOs need not have a least element; the book's CPOs do (the
    least upper bound of the empty set), and UniMath calls those [dcppo].

    The category [DCPO] of DCPOs and Scott continuous maps is a univalent
    category and a CCC.  Its exponent is the DCPO of continuous maps ordered
    pointwise, with evaluation and currying computed as in [HSET], which is the
    book's construction for [CPO] after Definition 2.3.3. *)

Definition DCPO_is_CCC : Terminal DCPO × ∑ P : BinProducts DCPO, Exponentials P :=
  Terminal_DCPO ,, BinProducts_DCPO ,, Exponentials_DCPO.

(** The book's Scott domains are the bounded complete, algebraic CPOs.  They
    form a full sub-CCC of [CPO], and the rest of section 2.4.1 (compact
    elements, step functions, effectively given domains) and the coherent
    domains of 2.4.2 are not formalized here.  UniMath has compact elements
    and algebraic DCPOs in [OrderTheory.DCPOs.Core.WayBelow] and
    [OrderTheory.DCPOs.Basis], and fixpoint theorems in
    [OrderTheory.DCPOs.FixpointTheorems], which return in book chapter 8. *)

(** ** Summary

    - UniMath's [is_exponentiable P a] is a right adjoint to [a × _]
      ([is_exponentiable_unfold]); equivalently, an exponent in the sense of
      the book's Definition 2.3.2 for every [b] ([is_exponent_uvp_book],
      [is_exponentiable_weq_Exponents]).  The argument is on the left.
    - The book's (β) and (η): [book_exponent_beta], [book_exponent_eta]; [Λ] is
      a bijection ([exp_lam_weq]) and natural ([book_exp_lam_natural]).
    - From the book's Definition 2.3.1 to UniMath:
      [make_is_exponentiable_from_equations], with the given object,
      evaluation and [Λ] ([exp_from_equations], [exp_eval_from_equations],
      [exp_lam_from_equations]).
    - A CCC is [T], [P], [E] chosen; [HSET_is_CCC], with [eval] and [Λ]
      computing on elements; points of [b^a] are arrows [a → b]
      ([global_element_exp_weq]).
    - Proposition 2.3.4: [exp_retraction].
    - Definition 2.3.5: [is_reflexive], and UniMath's bundle
      [reflexive_object].
    - Proposition 2.3.6: [reflexive_terminal_retraction] and
      [reflexive_product_retraction], via a small λ-calculus of generalized
      elements and Church pairs.
    - Section 2.4 at reading level: directed sets, DCPOs and Scott continuous
      maps in UniMath, and [DCPO_is_CCC].

    ** UniMath pointers

    - [CategoryTheory/Exponentials.v]: all the accessors, their [_alt]
      versions with the argument on the right, preservation of exponentials by
      functors, and the comparison [is_exponent_uvp].
    - [CategoryTheory/Adjunctions/Coreflections.v] and [Reflections.v]:
      universal arrows, the book's §5.1.
    - [CategoryTheory/Categories/HSET/Structures.v]: [HSET] as a CCC.
    - [AlgebraicTheories/ReflexiveObjects.v], [CategoryOfRetracts.v],
      [LambdaCalculus.v]: reflexive objects and the λ-calculus.
    - [CategoryTheory/DisplayedCats/Examples/DCPOStructures.v] and
      [OrderTheory/DCPOs/]: DCPOs as a CCC. *)

(** ** Exercises *)

(** **** Exercise: [exp_lam_unique] (recommended)

    The uniqueness half of Definition 2.3.2 for UniMath's exponent: an arrow
    [h] with [eval ∘ (id × h) = f] is [Λ(f)].  Use (η). *)

Lemma exp_lam_unique {C : category} {P : BinProducts C} {a : C} (E : is_exponentiable P a)
    {b c : C} (f : P a c --> b) (h : c --> exp E b) :
  BinProductOfArrows C (P a (exp E b)) (P a c) (identity a) h · exp_eval E b = f →
  h = exp_lam E f.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [is_exponent_uvp_from_is_exponentiable] (practice)

    The book's exercise after Definition 2.3.2: "by setting [Λ(f) = h], give
    the details of the equivalence".  One direction is
    [make_is_exponentiable_from_equations].  For the other, prove that
    UniMath's evaluation has the universal property of 2.3.2.  Follow
    [is_exponent_uvp_from_equations]; UniMath's own proof is
    [is_exponentiable_to_uvp]. *)

Lemma is_exponent_uvp_from_is_exponentiable {C : category} {P : BinProducts C} {a : C}
    (E : is_exponentiable P a) (b : C) :
  is_exponent_uvp P (exp_eval E b).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [exp_app_natural] (practice)

    The inverse of [Λ] is natural too: [Λ^-1(h ∘ s) = Λ^-1(h) ∘ (id × s)].
    Hint: [exp_app_unfold] and [BinProductOfArrows_idxcomp]. *)

Lemma exp_app_natural {C : category} {P : BinProducts C} {a : C} (E : is_exponentiable P a)
    {b c d : C} (h : c --> exp E b) (s : d --> c) :
  exp_app E (s · h) = BinProductOfArrows C (P a c) (P a d) (identity a) s · exp_app E h.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [BinProduct_retraction] (recommended)

    Retractions lift through products: [a < a'] and [b < b'] give
    [a × b < a' × b'], via [in_a × in_b] and [out_a × out_b].  Give the arrows as
    terms and prove the equation with [BinProductOfArrows_comp] and
    [BinProductOfArrows_id]. *)

Definition BinProduct_retraction {C : category} (P : BinProducts C) {a a' b b' : C}
    (ra : retraction a a') (rb : retraction b b') : retraction (P a b) (P a' b').
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [reflexive_exp_exp] (practice)

    If [V] is reflexive then [(V^V)^V < V].  Use [exp_retraction] with
    [a = a' = V] (the identity retraction is
    [make_retraction (identity V) (identity V) (id_left _)]), and
    [compose_retraction]. *)

Definition reflexive_exp_exp {C : category} {P : BinProducts C} (E : Exponentials P)
    (V : C) (R : is_reflexive E V) :
  retraction (exp (E V) (exp (E V) V)) V.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [HSET_reflexive_fixpoint] (recommended)

    There is no interesting reflexive object in [HSET]: if [V^V < V] then every
    function [V → V] has a fixed point.  This is Lawvere's fixed point theorem,
    the constructive core of Cantor's diagonal argument.  Hint: with [r] the
    retraction and [s] the section, consider [q := s (λ x, f (r x x))] and the
    element [r q q].  [toforallpaths] turns the equation [s · r = id] into
    [r (s φ) = φ]. *)

Lemma HSET_reflexive_fixpoint (V : hSet) (R : is_reflexive Exponentials_HSET V)
    (f : V → V) :
  ∑ v : V, f v = v.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [boolset_not_reflexive] (practice)

    Consequently the two-element set is not reflexive: negation has no fixed
    point.  UniMath: [negb], [nopathstruetofalse], [nopathsfalsetotrue]. *)

Lemma boolset_not_reflexive : ¬ is_reflexive Exponentials_HSET boolset.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [curry_z_iso] (stretch)

    The book's exercise before Proposition 2.3.4: [a^(b × c) ≅ (a^b)^c].  In
    UniMath's convention: the functions from [a × c] to [b] are the functions
    from [c] to functions from [a] to [b].  Define the two arrows with [Λ]
    and [eval], and prove they are inverse.  A good strategy is to prove each
    composite equal to [Λ(eval)] and then use [exp_lam_eval]. *)

Definition curry_z_iso {C : category} {P : BinProducts C} (E : Exponentials P) (a b c : C) :
  z_iso (exp (E (P a c)) b) (exp (E c) (exp (E a) b)).
Proof.
(* FILL IN HERE *)
Admitted.
