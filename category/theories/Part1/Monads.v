(** * Monads: monads, comonads, Eilenberg–Moore algebras, Kleisli categories

    Book §4.2 (Definitions 4.2.1–4.2.4), with §4.3 at reading level.

    UniMath: [CategoryTheory.Monads.Monads], [CategoryTheory.Monads.Comonads],
    [CategoryTheory.Monads.KleisliCategory], [CategoryTheory.Monads.MonadAlgebras],
    [CategoryTheory.Monads.Derivative], [CategoryTheory.Monoidal.Categories]. *)

(** ** Introduction

    A monoid is a set [A] with a multiplication [μ : A × A → A] and a unit
    [η : 1 → A], subject to associativity and the unit laws.  A monad is the
    same pattern one level up: the set [A] is replaced by an endofunctor [T],
    the product [×] by composition of functors, and the two functions by two
    natural transformations [μ : T ∘ T → T] and [η : Id → T].

    Monads matter for computing because of the reading the book sketches at
    the end of section 4.2 (after Moggi): [T(A)] is the object of
    _computations_ that produce values of type [A], possibly with an effect
    such as failure, nondeterminism, or a change of state.  The unit [η]
    turns a value into the computation that just returns it; the
    multiplication [μ] flattens a computation of a computation.  The Kleisli
    category of [T] then has as arrows from [A] to [B] the effectful programs
    [A → T(B)], composed by running one after the other.

    In this chapter we read UniMath's definitions of monad, comonad, algebra
    of a monad and Kleisli category against the book, build the exceptions
    monad on [HSET] by hand, and compute with Kleisli composition.  The
    chapter reuses [plus_functor] and [nat_pred] from [Part1/Algebras.v]. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.NaturalTransformations.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.opp_precat.
Require Import UniMath.CategoryTheory.whiskering.
Require Import UniMath.CategoryTheory.Limits.BinCoproducts.
Require Import UniMath.CategoryTheory.Monads.Monads.
Require Import UniMath.CategoryTheory.Monads.Comonads.
Require Import UniMath.CategoryTheory.Monads.KleisliCategory.
Require Import UniMath.CategoryTheory.Monads.MonadAlgebras.
Require Import UniMath.CategoryTheory.Monads.Derivative.
Require Import UniMath.CategoryTheory.Monoidal.WhiskeredBifunctors.
Require Import UniMath.CategoryTheory.Monoidal.Categories.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Colimits.
Require Import UniMath.Algebra.Monoids.
Require Import CTS.Part1.Algebras.
Require Import CTS.Prelude.

Local Open Scope cat.

Import BifunctorNotations.

(** ** From monoids to monads

    The book describes a monoid [(A, ·, e)] by two functions [μ : A × A → A]
    and [η : 1 → A] and three commuting diagrams:

<<
            id × μ                     η × id          id × η
      A×A×A -------> A×A        1×A -------> A×A <------- A×1
        |             |             \         |         /
 μ × id |             | μ         ≅  \        | μ      /  ≅
        v             v               \       v       /
       A×A  -------> A                 '----> A <----'
               μ
>>

    To lift this to functors, the book uses composition of endofunctors in
    place of [×]: [T²] is [T] composed with itself, and from [μ : T² → T] one
    gets two natural transformations [T³ → T²] by horizontal composition,
    [Tμ] with components [T(μ_c)] and [μT] with components [μ_(T c)].

    In UniMath the composite functor is [T ∙ T] (diagrammatic order, like
    [·] for arrows; for an endofunctor composed with itself the order does
    not matter).  The two horizontal composites appear only through their
    components: [# T (μ T c)] is the book's [(Tμ)_c] and [μ T (T c)] the
    book's [(μT)_c].  As natural transformations they are the whiskerings
    [post_whisker (μ T) T] and [pre_whisker T (μ T)] of
    [CategoryTheory.whiskering]; note that UniMath's "pre" and "post" refer
    to the side on which the functor is composed, so [pre_whisker T α] is the
    book's [αT].  The section [pointfree] of [Monads.v] states the monad laws
    in this whiskered form ([Monad_laws_pointfree]) and proves them equivalent
    to the componentwise form used below. *)

(** ** Definition 4.2.1: monads

    A monad over [C] is a triple [(T, μ, η)] of a functor [T : C → C] and
    natural transformations [μ : T² → T] and [η : Id_C → T] such that

<<
      μ ∘ μT = μ ∘ Tμ          μ ∘ ηT = id_T = μ ∘ Tη
>>

    UniMath builds monads in layers.  The data over a functor [F] is a pair
    of natural transformations, multiplication first. *)

Section MonadDefinitions.
Context {C : category}.

Lemma disp_Monad_data_book (F : C ⟶ C) :
  disp_Monad_data F = ((F ∙ F ⟹ F) × (functor_identity C ⟹ F))%type.
Proof. exact: idpath. Qed.

(** The laws, with the accessors [disp_μ] and [disp_η], are the three
    diagrams read at each object [c].  Written with [∘], they are the book's
    equations: the two unit laws first, then associativity with its two sides
    exchanged. *)

Lemma disp_Monad_laws_book {F : C ⟶ C} (T : disp_Monad_data F) :
  disp_Monad_laws T =
  (((∏ c : C, disp_μ T c ∘ disp_η T (F c) = identity (F c))
    × (∏ c : C, disp_μ T c ∘ # F (disp_η T c) = identity (F c)))
   × (∏ c : C, disp_μ T c ∘ # F (disp_μ T c) = disp_μ T c ∘ disp_μ T (F c)))%type.
Proof. exact: idpath. Qed.

(** A monad is a functor with data and laws.  The functor is an object of
    the functor category [[C, C]], which is why UniMath can organize monads
    as a displayed category over [[C, C]]: [Monad C] is the type of objects of
    the total category [category_Monad C], whose arrows are the monad
    morphisms. *)

Lemma Monad_book : Monad C = ∑ F : C ⟶ C, ∑ T : disp_Monad_data F, disp_Monad_laws T.
Proof. exact: idpath. Qed.

(** The accessors are [μ], [η] and the three laws [Monad_law1],
    [Monad_law2], [Monad_law3]; a monad coerces to its functor.  Here are
    the laws in the book's notation.  The first two are UniMath's laws on the
    nose; the associativity law is UniMath's with its sides exchanged, hence
    the [!] (path inverse). *)

Lemma book_monad_left_unit (T : Monad C) (c : C) : μ T c ∘ η T (T c) = identity (T c).
Proof. exact: Monad_law1. Qed.

Lemma book_monad_right_unit (T : Monad C) (c : C) : μ T c ∘ # T (η T c) = identity (T c).
Proof. exact: Monad_law2. Qed.

Lemma book_monad_assoc (T : Monad C) (c : C) : μ T c ∘ μ T (T c) = μ T c ∘ # T (μ T c).
Proof. exact: (! Monad_law3 c). Qed.

(** UniMath has no constructor taking the pieces one by one, so we add one,
    with the laws in the book's form.  The arguments are named [mu] and [eta]
    to avoid shadowing the accessors. *)

Definition make_Monad_from_laws (F : C ⟶ C)
    (mu : F ∙ F ⟹ F) (eta : functor_identity C ⟹ F)
    (left_unit : ∏ c : C, mu c ∘ eta (F c) = identity (F c))
    (right_unit : ∏ c : C, mu c ∘ # F (eta c) = identity (F c))
    (assoc_law : ∏ c : C, mu c ∘ mu (F c) = mu c ∘ # F (mu c))
  : Monad C :=
  F ,, (mu ,, eta) ,, ((left_unit ,, right_unit) ,, λ c, ! assoc_law c).

End MonadDefinitions.

(** *** Remark: the laws are a proposition

    The three laws are equations between arrows, so together they form a
    proposition ([isaprop_disp_Monad_laws]).  Two monads with the same functor
    and the same [μ] and [η] are therefore equal, whatever proofs of the laws
    were used ([Monad_eq_raw_data] is the library's tool for such
    equalities).  This is the same phenomenon as for algebra morphisms in
    [Part1/Algebras.v]: structure is data, laws are properties.

    The category of monads [category_Monad C] is univalent when [C] is
    ([is_univalent_category_Monad]): isomorphic monads are equal.  Monad
    morphisms ([Monad_Mor]) are not in the book's section 4.2; they are
    natural transformations commuting with [μ] and [η]. *)

(** ** Worked example: the exceptions monad on sets

    Fix a set [E] of exceptions.  A computation of type [X] either raises an
    exception [e : E] or returns a value [x : X], so we take [T(X) = E + X],
    the functor [plus_functor E] of [Part1/Algebras.v].  With [E] the
    one-point set this is the "maybe" monad of partial computations.

    - [η_X : X → E + X] returns a value: it is [ii2].
    - [μ_X : E + (E + X) → E + X] flattens: an exception raised by the outer
      computation or by the inner one is passed on, a value is passed on.  As
      a function defined by cases, it is [ii1] on the left summand and the
      identity on the right summand.

    Each natural transformation is built from its components and a proof of
    naturality, with [make_nat_trans].  Naturality for [η] holds by
    computation ([by []] closes it); for [μ], after extensionality, a case
    analysis on the three possible shapes [ii1 e], [ii2 (ii1 e)],
    [ii2 (ii2 x)] of an element of [E + (E + X)], written with the nested
    intro pattern [-[e|[e|x]]]. *)

Section Exceptions.
Context (E : hSet).

Definition exn_eta_data : nat_trans_data (functor_identity HSET) (plus_functor E) :=
  λ X, ii2.

Lemma exn_eta_is_nat_trans : is_nat_trans _ _ exn_eta_data.
Proof. by []. Qed.

Definition exn_eta : functor_identity HSET ⟹ plus_functor E :=
  make_nat_trans _ _ exn_eta_data exn_eta_is_nat_trans.

Definition exn_mu_data : nat_trans_data (plus_functor E ∙ plus_functor E) (plus_functor E) :=
  λ X, sumofmaps ii1 (idfun _).

Lemma exn_mu_is_nat_trans : is_nat_trans _ _ exn_mu_data.
Proof. by move=> X Y f; apply: funextfun => -[e|[e|x]]. Qed.

Definition exn_mu : plus_functor E ∙ plus_functor E ⟹ plus_functor E :=
  make_nat_trans _ _ exn_mu_data exn_mu_is_nat_trans.

(** The three laws, in the book's form, are again checked by extensionality
    and case analysis: everything computes. *)

Lemma exn_left_unit (X : hSet) : exn_mu X ∘ exn_eta (plus_functor E X) = identity _.
Proof. by apply: funextfun => -[e|x]. Qed.

Lemma exn_right_unit (X : hSet) : exn_mu X ∘ # (plus_functor E) (exn_eta X) = identity _.
Proof. by apply: funextfun => -[e|x]. Qed.

Lemma exn_assoc (X : hSet) :
  exn_mu X ∘ exn_mu (plus_functor E X) = exn_mu X ∘ # (plus_functor E) (exn_mu X).
Proof. by apply: funextfun => -[e|[e|[e|x]]]. Qed.

Definition exn_monad : Monad HSET :=
  make_Monad_from_laws (plus_functor E) exn_mu exn_eta exn_left_unit exn_right_unit exn_assoc.

(** UniMath's version is [maybe_monad o BC] in [Monads/Derivative.v], for any
    object [o] of a category with binary coproducts [BC]: the functor
    [X ↦ o + X], with unit and multiplication defined from the coproduct's
    universal property.  In [HSET], with [o := E], its unit and multiplication
    are ours by computation. *)

Lemma exn_monad_ob_library (X : hSet) :
  exn_monad X = maybe_monad (E : HSET) BinCoproductsHSET X.
Proof. exact: idpath. Qed.

Lemma exn_eta_library (X : hSet) :
  η exn_monad X = η (maybe_monad (E : HSET) BinCoproductsHSET) X.
Proof. exact: idpath. Qed.

Lemma exn_mu_library (X : hSet) :
  μ exn_monad X = μ (maybe_monad (E : HSET) BinCoproductsHSET) X.
Proof. exact: idpath. Qed.

End Exceptions.

(** *** The book's other examples

    - Example 1 (a monoid [M] acting on sets): [T(A) = M × A], with
      [η_A(a) = (1, a)] and [μ_A(m, n, a) = (mn, a)].  The monad laws are the
      monoid laws of [M].  This "writer" monad is the subject of the exercises
      [writer_laws] and [writer_monad].
    - Example 2 (the covariant powerset functor, with singleton and union):
      it models nondeterminism.  In univalent foundations the powerset of a
      set [X] is [X → hProp], and the image of a subset along a function needs
      the truncated existential quantifier; we do not formalize it here.
    - Example 3: in a preorder, a monad is a closure operator.  See the
      exercise [thin_monad_mu_is_z_iso]. *)

(** ** Definition 4.2.2: comonads

    A comonad is the dual notion: a triple [(T, δ, ε)] with [δ : T → T²] and
    [ε : T → Id_C] such that [δT ∘ δ = Tδ ∘ δ] and [εT ∘ δ = id_T = Tε ∘ δ].
    UniMath's [Comonads.v] is the dualization of [Monads.v], written out:
    [disp_Comonad_data], [disp_Comonad_laws], [Comonad], [δ], [ε],
    [Comonad_law1] to [Comonad_law3]. *)

Section ComonadDefinitions.
Context {C : category}.

Lemma disp_Comonad_data_book (F : C ⟶ C) :
  disp_Comonad_data F = ((F ⟹ F ∙ F) × (F ⟹ functor_identity C))%type.
Proof. exact: idpath. Qed.

Lemma disp_Comonad_laws_book {F : C ⟶ C} (T : disp_Comonad_data F) :
  disp_Comonad_laws T =
  (((∏ c : C, disp_ε T (F c) ∘ disp_δ T c = identity (F c))
    × (∏ c : C, # F (disp_ε T c) ∘ disp_δ T c = identity (F c)))
   × (∏ c : C, # F (disp_δ T c) ∘ disp_δ T c = disp_δ T (F c) ∘ disp_δ T c))%type.
Proof. exact: idpath. Qed.

End ComonadDefinitions.

(** *** Comonads by duality

    "By duality" can be made literal.  A monad on [C^op] has a functor
    [C^op → C^op], which [functor_opp] turns into a functor [C → C] (because
    [(C^op)^op] is [C] by computation, see [Part1/Categories.v]).  Its natural
    transformations [μ] and [η] become, by [op_nt], natural transformations
    in the opposite direction, which is exactly the shape of [δ] and [ε].
    The three comonad laws are then the three monad laws read in [C^op]: each
    is proved by the corresponding monad law, without any rewriting.

    In the proof, [split; [split|]] splits the laws [(l1 × l2) × l3] into
    three goals (the second [split] acts on the first of the two pieces only),
    and [@Monad_law1 _ T] gives the monad explicitly, since [Monad_law1]
    takes it as an implicit argument. *)

Section ComonadFromOp.
Context {C : category} (T : Monad (op_cat C)).

Definition op_Monad_functor : C ⟶ C := functor_opp T.

Definition op_Monad_comonad_data : disp_Comonad_data op_Monad_functor :=
  op_nt (μ T) ,, op_nt (η T).

Lemma op_Monad_comonad_laws : disp_Comonad_laws op_Monad_comonad_data.
Proof.
split; [split|].
- exact: (@Monad_law1 _ T).
- exact: (@Monad_law2 _ T).
- exact: (@Monad_law3 _ T).
Qed.

Definition Comonad_from_op_Monad : Comonad C :=
  op_Monad_functor ,, op_Monad_comonad_data ,, op_Monad_comonad_laws.

(** The comultiplication of the comonad is the multiplication of the monad,
    read in [C], and the counit is the unit. *)

Lemma Comonad_from_op_Monad_δ (c : C) : δ Comonad_from_op_Monad c = μ T c.
Proof. exact: idpath. Qed.

Lemma Comonad_from_op_Monad_ε (c : C) : ε Comonad_from_op_Monad c = η T c.
Proof. exact: idpath. Qed.

End ComonadFromOp.

(** The book's exercise 4.2.2 asks for the co-Kleisli category of a comonad
    (arrows [T(A) → B]).  By the same duality it is the opposite of the
    Kleisli category of the monad on [C^op]; UniMath does not provide it
    separately. *)

(** ** Definition 4.2.3: algebras of a monad, the Eilenberg–Moore category

    For a monad [(T, η, μ)], a [T]-algebra [(c, α)] in the sense of
    Definition 4.1.2 is an algebra _of the monad_ when it is compatible with
    [μ] and [η]:

<<
      α ∘ T(α) = α ∘ μ_c          α ∘ η_c = id_c
>>

    Morphisms are those of Definition 4.1.2.  These algebras and morphisms
    form the Eilenberg–Moore category [C^T].  (The book numbers this
    definition "2.3"; it is 4.2.3.)

    UniMath's version is in [Monads/MonadAlgebras.v]: [Algebra_data T] is the
    type of pairs [(c, α)], [Algebra_laws T] the two equations, [Algebra T]
    the Σ-type of both, [is_Algebra_mor] the commuting square, and
    [MonadAlg T] the category.  The laws are the book's, listed in the other
    order and with the sides of the second equation exchanged. *)

Section EilenbergMoore.
Context {C : category} (T : Monad C).

Lemma Algebra_data_book : Algebra_data T = ∑ c : C, T c --> c.
Proof. exact: idpath. Qed.

Lemma Algebra_laws_book (X : Algebra_data T) :
  Algebra_laws T X =
  ((Alg_map T X ∘ η T X = identity X)
   × (Alg_map T X ∘ μ T X = Alg_map T X ∘ # T (Alg_map T X)))%type.
Proof. exact: idpath. Qed.

Lemma is_Algebra_mor_book {X Y : Algebra T} (f : C⟦X, Y⟧) :
  is_Algebra_mor T f = (f ∘ Alg_map T X = Alg_map T Y ∘ # T f).
Proof. exact: idpath. Qed.

End EilenbergMoore.

(** For every object [c], [(T(c), μ_c)] is an algebra, the free algebra on
    [c] ([free_Algebra]); checking its laws from the monad laws is the
    exercise [free_algebra_laws].  For the monoid-action monad of Example 1,
    an algebra [α : M × A → A], written [m * a], satisfies [1 * a = a] and
    [(mn) * a = m * (n * a)]: the algebras are the [M]-sets and the algebra
    morphisms the equivariant maps.

    UniMath proves that the free and forgetful functors between [C] and
    [MonadAlg T] are adjoint ([free_forgetful_are_adjoints]) and that the
    monad of this adjunction is [T] ([Alg_adjunction_monad_eq]).  Those results
    belong to the book's section 5.4; the Eilenberg–Moore category is also
    available as [eilenberg_moore_cat] in [Categories/EilenbergMoore.v]. *)

(** ** Monads as notions of computation

    The book closes section 4.2 with the computational reading of monads.
    Objects are types, and [T(A)] is the type of computations of type [A].
    [η_A : A → T(A)] includes values into computations, and
    [μ_A : T(T(A)) → T(A)] flattens a computation that produces a
    computation.  The book's two examples:

    - Nondeterminism: [T(A)] is the powerset of [A]; a computation is the set
      of its possible results.
    - Side effects on a set [S] of stores: [T(A) = (A × S)^S], a function from
      the initial store to a result and a final store.  [η_A(a)] is
      [λ s, (a, s)]; [μ_A(f)] runs [f] on the initial store, obtaining a
      computation [f'] and a store [s'], then runs [f'] on [s'].  This is the
      state monad.

    The exceptions monad above is a third example: a computation may fail with
    an element of [E].  In each case a _program_ from [A] to [B] with the
    effect in question is an arrow [A → T(B)].  Programs compose through
    [bind]: given [f : A → T(B)] and [g : B → T(C)], [f · bind g] runs [f],
    then feeds each result to [g] and flattens.  UniMath defines
    [bind g := # T g · μ T c], that is, [μ_C ∘ T(g)]. *)

Lemma bind_book {C : category} {T : Monad C} {b c : C} (g : C⟦b, T c⟧) :
  bind g = μ T c ∘ # T g.
Proof. exact: idpath. Qed.

(** In Haskell this [bind] is the operator written [>>=] with its arguments
    flipped, and [η] is [return].  The three laws of [bind] are the next
    definition's category laws. *)

(** ** Definition 4.2.4: the Kleisli category

    The Kleisli category [C_T] of a monad [(T, μ, η)] has the objects of [C];
    its arrows from [A] to [B] are the arrows [A → T(B)] of [C]; the identity
    on [A] is [η_A]; and the composite of [f : A → T(B)] and [g : B → T(C)] is
    [μ_C ∘ T(g) ∘ f].

    UniMath's version is [Kleisli_cat_monad T] in [Monads/KleisliCategory.v],
    and all four clauses hold on the nose.  The composite is written
    [f · bind g], which is [(μ_C ∘ T(g)) ∘ f] with the parentheses as shown. *)

Section KleisliDefinitions.
Context {C : category} (T : Monad C).

Lemma Kleisli_ob_book : ob (Kleisli_cat_monad T) = ob C.
Proof. exact: idpath. Qed.

Lemma Kleisli_mor_book (a b : C) : (Kleisli_cat_monad T)⟦a, b⟧ = C⟦a, T b⟧.
Proof. exact: idpath. Qed.

Lemma Kleisli_id_book (a : C) : @identity (Kleisli_cat_monad T) a = η T a.
Proof. exact: idpath. Qed.

Lemma Kleisli_comp_book {a b c : C} (f : C⟦a, T b⟧) (g : C⟦b, T c⟧) :
  @compose (Kleisli_cat_monad T) a b c f g = (μ T c ∘ # T g) ∘ f.
Proof. exact: idpath. Qed.

End KleisliDefinitions.

(** The category laws of [C_T] are the laws of [bind]: [η_bind]
    ([η · bind f = f], the left identity law), [bind_η]
    ([bind η = identity], used for the right identity law) and [bind_bind]
    (associativity).  UniMath derives them from the three monad laws and uses
    them to prove [Kleisli_precat_monad_is_precat].  Its homsets are those of
    [C], so they are sets.

    The functor [Left_Kleisli_functor T : C ⟶ Kleisli_cat_monad T] is the
    identity on objects and sends [f : a --> b] to [f · η T b]: a pure function
    is a program with no effect.  [Right_Kleisli_functor] goes back, sending
    [A] to [T(A)] and a program [f] to [bind f].  They are adjoint, which is
    the book's section 5.4.

    *** Worked example: composing partial programs

    In the Kleisli category of the maybe monad ([exn_monad unitset]), an arrow
    from [nat] to [nat] is a function [nat → 1 + nat], a partial function.  The
    predecessor [nat_pred] of [Part1/Algebras.v], obtained there from
    Lambek's lemma, is such a partial function: it fails at [0].  Its Kleisli
    composite with itself subtracts two, failing at [0] and [1].  Rocq
    computes the Kleisli composite: *)

Definition kleisli_minus_two
  : (Kleisli_cat_monad (exn_monad unitset))⟦(natset : HSET), (natset : HSET)⟧ :=
  @compose (Kleisli_cat_monad (exn_monad unitset)) natset natset natset nat_pred nat_pred.

Lemma kleisli_minus_two_5 : kleisli_minus_two 5 = ii2 3.
Proof. exact: idpath. Qed.

Lemma kleisli_minus_two_1 : kleisli_minus_two 1 = ii1 tt.
Proof. exact: idpath. Qed.

(** This is the content of the book's exercise 4.2.1 for this monad: the
    Kleisli category of the maybe monad on [HSET] is the category of sets and
    partial functions, with "undefined" represented by [ii1 tt].

    *** Remark: the Kleisli category need not be univalent

    UniMath's [Kleisli_cat_monad T] is a [category], not a
    [univalent_category], even when [C] is univalent.  Univalence asks that
    [idtoiso], which turns an equality of objects into an isomorphism, be an
    equivalence.  The Kleisli category has the same objects as [C], hence the
    same equalities between them, but it can have more isomorphisms.  For the
    monoid-action monad of a nontrivial group [G], every [g ≠ 1] gives a
    Kleisli isomorphism [x ↦ (g, x)] from [A] to [A], with inverse
    [x ↦ (g⁻¹, x)].  It is not of the form [x ↦ (1, σ x)] for a bijection
    [σ], which is all that [idtoiso] can produce from an equality [A = A] in
    [HSET].  On paper this distinction does not arise; in univalent
    foundations it decides which constructions are invariant under
    isomorphism.  The Eilenberg–Moore category, by contrast, is univalent
    when [C] is ([is_univalent_eilenberg_moore_cat] in
    [Categories/EilenbergMoore.v]). *)

(** ** Section 4.3 at reading level: monoidal categories

    Section 4.3 makes explicit what sections 4.1–4.2 used silently: that
    [(A × A) × A] and [A × (A × A)] were identified, and likewise [(T∘T)∘T]
    and [T∘(T∘T)].  A monoidal category is a category with an abstract
    "product" for which such identifications are given as data.

    *** Definition 4.3.1 in the book

    A monoidal category is a category [C] with a bifunctor
    [⊗ : C × C → C], an object [e], and natural isomorphisms

<<
      α_(a,b,c) : a ⊗ (b ⊗ c) → (a ⊗ b) ⊗ c
      λ_a : e ⊗ a → a
      ρ_a : a ⊗ e → a
>>

    such that the pentagon (two ways of reassociating
    [a ⊗ (b ⊗ (c ⊗ d))] into [((a ⊗ b) ⊗ c) ⊗ d] agree) and the triangle
    ([(ρ ⊗ id) ∘ α = id ⊗ λ] on [a ⊗ (e ⊗ c)]) commute.  Definition 4.3.2 adds
    a symmetry [γ_(a,b) : a ⊗ b → b ⊗ a], Definition 4.3.3 defines monoids in
    a monoidal category, 4.3.4 comonoids, and 4.3.5 monoidal closed
    categories, where [a ⊗ b → c] corresponds naturally to [a → (b ⇒ c)].

    *** The two forms in UniMath

    UniMath's main definition, [monoidal C] in [Monoidal/Categories.v], is
    _whiskered_.  Instead of a functor [C × C → C] it takes a
    [bifunctor_data] ([Monoidal/WhiskeredBifunctors.v]): the action on pairs
    of objects, and two "whiskering" operations [a ⊗^{T}_{l} g] and
    [f ⊗^{T}_{r} b] that tensor an arrow with an object on either side.  The
    action [f ⊗ g] on two arrows is then a derived notion, and functoriality
    in both variables plus the interchange law form [is_bifunctor].  This
    form makes proofs about specific monoidal categories shorter, because
    one never has to handle arrows of the product category.

    The unitors and the associator are data with explicit inverses, and the
    pentagon and triangle are equations.  Note the direction of the
    associator, opposite to the book's: *)

Lemma associator_data_unfold {C : category} (T : tensor_data C) :
  associator_data T = ∏ x y z : C, C⟦(x ⊗_{T} y) ⊗_{T} z, x ⊗_{T} (y ⊗_{T} z)⟧.
Proof. exact: idpath. Qed.

(** The book's form, with a functor [C ⊠ C ⟶ C] from the product category,
    is [monoidal_cat] in
    [Monoidal/AlternativeDefinitions/MonoidalCategoriesTensored.v] (not
    imported here: its notations and the name [monoidal_cat] collide with
    the whiskered file).  The two are related by an equivalence of types,
    through an intermediate reordered definition, in
    [Monoidal/AlternativeDefinitions/EquivalenceWhiskeredNonCurriedMonoidalCategories.v]
    ([moncats0_equiv_uncurried]).

    *** Example: Cartesian categories

    The book's first example is that every Cartesian category is symmetric
    monoidal, with [⊗] the chosen product and [e] the terminal object.  In
    UniMath this is [cartesian_monoidal] in [Monoidal/Examples/CartesianMonoidal.v],
    built from [BinProducts C] and [Terminal C]; [SET_cartesian_monoidal] is
    the instance for [HSET], [symmetric_cartesian_monoidalcat] adds the
    symmetry, and [sym_mon_closed_cartesian_cat] shows that a Cartesian closed
    category is symmetric monoidal closed.  Conversely,
    [Monoidal/Structure/Cartesian.v] characterizes the monoidal categories
    whose tensor is a product ([is_cartesian]).  The symmetric and closed
    structures of Definitions 4.3.2 and 4.3.5 are [symmetric]
    ([Monoidal/Structure/Symmetric.v]) and [monoidal_leftclosed],
    [sym_mon_closed_cat] ([Monoidal/Structure/Closed.v]).

    *** Monads are monoids

    The book's Example 2 after Definition 4.3.3 is the conceptual summary of
    this chapter: in the monoidal category of endofunctors of [C], with
    composition as tensor, the monoids are exactly the monads.  UniMath
    proves this in [Monoidal/Examples/MonadsAsMonoidsElementary.v]
    ([monoid_to_monad_CAT], [monad_to_monoid_CAT]), with monoids in a monoidal
    category defined in [Monoidal/CategoriesOfMonoids.v].

    *** Pointers for sections 4.4 and 5.5

    Linear logic and its categorical models are in [Semantics/LinearLogic]:
    [LinearCategory.v] (linear categories, the models of the book's section
    5.5), [LafontCategory.v], [LinearNonLinear.v], and [RelationalModel.v]
    (the relational model, a relative of the coherent spaces of 4.3–4.4). *)

(** ** Summary

    - Monads (4.2.1): UniMath's [disp_Monad_data], [disp_Monad_laws],
      [Monad], [μ], [η], [Monad_law1]–[Monad_law3], read against the book
      ([disp_Monad_laws_book]); the laws in the book's form
      ([book_monad_assoc]); a constructor from the book's data
      ([make_Monad_from_laws]).
    - The exceptions monad on [HSET], built by hand ([exn_monad]) and
      compared with UniMath's [maybe_monad].
    - Comonads (4.2.2): [Comonad], [δ], [ε]; every monad on [C^op] gives a
      comonad on [C] with no proof effort ([Comonad_from_op_Monad]).
    - Algebras of a monad and the Eilenberg–Moore category (4.2.3): [Algebra],
      [MonadAlg], read against the book ([Algebra_laws_book]).
    - The Kleisli category (4.2.4): [Kleisli_cat_monad], read clause by clause
      ([Kleisli_comp_book]); [bind]; Kleisli composition of partial
      functions computed ([kleisli_minus_two_5]).
    - Monoidal categories (4.3) at reading level: the book's bifunctor form and
      UniMath's whiskered form.

    ** UniMath pointers

    - [CategoryTheory/Monads/Monads.v]: monads, monad morphisms, [bind],
      monads from adjunctions ([Monad_from_adjunction]).
    - [CategoryTheory/Monads/KTriples.v], [KTriplesEquiv.v]: monads presented
      by [η] and [bind] (Kleisli triples), and their equivalence with monads.
    - [CategoryTheory/Monads/MonadAlgebras.v],
      [CategoryTheory/Categories/EilenbergMoore.v]: algebras of a monad.
    - [CategoryTheory/Monads/Comonads.v], [ComonadCoalgebras.v].
    - [CategoryTheory/Monads/RelativeMonads.v]: monads on a functor, used for
      the syntax of λ-calculi.
    - [CategoryTheory/Monoidal/]: monoidal categories, as above. *)

(** ** Exercises *)

(** The first two exercises concern the book's Example 1, the monad
    [T(X) = M × X] of a monoid [M] (from UniMath's [Algebra.Monoids]: the
    multiplication is [op], the unit [unel M], the laws [lunax], [runax] and
    [assocax]).  Its unit and multiplication, on elements, are the following
    functions. *)

Definition writer_eta (M : monoid) (X : hSet) : X → setdirprod M X :=
  λ x, unel M ,, x.

Definition writer_mu (M : monoid) (X : hSet)
  : setdirprod M (setdirprod M X) → setdirprod M X :=
  λ p, op (pr1 p) (pr12 p) ,, pr22 p.

(** **** Exercise: [writer_laws] (recommended)

    Prove the three monad laws of Example 1, on elements: left unit, right
    unit (applying [T] to [η] maps [(m, x)] to [(m, η x)]), and associativity
    (applying [T] to [μ] acts on the second component).  Each reduces to one
    monoid law. *)

Lemma writer_laws (M : monoid) (X : hSet) :
  (∏ p : setdirprod M X, writer_mu M X (writer_eta M (setdirprod M X) p) = p)
  × (∏ (m : M) (x : X), writer_mu M X (m ,, writer_eta M X x) = (m ,, x))
  × (∏ (m n k : M) (x : X),
       writer_mu M X (writer_mu M (setdirprod M X) (m ,, n ,, k ,, x))
       = writer_mu M X (m ,, writer_mu M X (n ,, k ,, x))).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [writer_monad] (stretch)

    Assemble the monad of Example 1 on [HSET]: build the functor
    [X ↦ M × X] in layers (as [plus_functor] in [Part1/Algebras.v]), the two
    natural transformations from [writer_eta] and [writer_mu], and use
    [make_Monad_from_laws]. *)

Definition writer_monad (M : monoid) : Monad HSET.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [free_algebra_laws] (recommended)

    The book shows after Definition 4.2.3 that [(T(c), μ_c)] is an algebra of
    the monad.  Prove the two laws.  (UniMath: [free_Algebra].) *)

Lemma free_algebra_laws {C : category} (T : Monad C) (c : C) :
  Algebra_laws T (tpair (λ x : C, T x --> x) (T c) (μ T c)).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [thin_monad_mu_is_z_iso] (practice)

    Example 3 of the book: in a preorder, a monad is a closure operator, since
    [T(T a) ≤ T a ≤ T(T a)].  Generalize: in any category with at most one
    arrow between two objects, every component of [μ] is an isomorphism. *)

Lemma thin_monad_mu_is_z_iso {C : category} (thin : ∏ (a b : C) (f g : a --> b), f = g)
    (T : Monad C) (a : C) :
  is_z_isomorphism (μ T a).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [kleisli_pure_comp] (practice)

    Pure arrows compose in the Kleisli category as they do in [C]: this is
    the functoriality of [Left_Kleisli_functor].  First use [cbn] or [change]
    to expose the composite as [(f · η T b) · bind (g · η T c)]; then
    [η_bind] does the work. *)

Lemma kleisli_pure_comp {C : category} (T : Monad C) {a b c : C}
    (f : C⟦a, b⟧) (g : C⟦b, c⟧) :
  @compose (Kleisli_cat_monad T) a b c (f · η T b) (g · η T c) = (f · g) · η T c.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [book_bind_assoc] (practice)

    Reprove UniMath's [bind_bind], the associativity of Kleisli composition,
    from the monad laws.  Unfold [bind]; you will need [functor_comp],
    [nat_trans_ax] for [μ T] (naturality of [μ] at [g]), and [Monad_law3]. *)

Lemma book_bind_assoc {C : category} {T : Monad C} {a b c : C}
    (f : C⟦a, T b⟧) (g : C⟦b, T c⟧) :
  bind f · bind g = bind (f · bind g).
Proof.
(* FILL IN HERE *)
Admitted.
