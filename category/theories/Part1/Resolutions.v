(** * Adjunctions and monads: resolutions

    Book §5.4, with a pointer for §5.5.

    UniMath: [CategoryTheory.Monads.Monads], [CategoryTheory.Monads.Comonads],
    [CategoryTheory.Monads.MonadAlgebras], [CategoryTheory.Categories.EilenbergMoore],
    [CategoryTheory.Monads.KleisliCategory]. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.NaturalTransformations.
Require Import UniMath.CategoryTheory.Adjunctions.Core.
Require Import UniMath.CategoryTheory.Monads.Monads.
Require Import UniMath.CategoryTheory.Monads.Comonads.
Require Import UniMath.CategoryTheory.Monads.MonadAlgebras.
Require Import UniMath.CategoryTheory.Monads.KleisliCategory.
Require Import UniMath.CategoryTheory.Categories.EilenbergMoore.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Exponentials.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Limits.
Require Import UniMath.CategoryTheory.Categories.HSET.Structures.
Require Import CTS.Prelude.

Local Open Scope cat.

(** ** Introduction

    A monad [(T, η, μ)] on [C] (book section 4.2) is an endofunctor with a
    unit [η : Id ⟹ T] and a multiplication [μ : T T ⟹ T] satisfying the unit
    and associativity laws.  In programming, [T c] is the type of
    computations returning a [c] with some effect (state, lists of results,
    exceptions), [η] is "return", and the Kleisli extension
    [bind f = μ ∘ T f] sequences computations.

    This chapter relates monads and adjunctions:

    - every adjunction [F ⊣ G] gives a monad [G F] (Proposition 5.4.1);
    - every monad arises in this way, in general in many ways: such a way is
      a _resolution_ of the monad (Definition 5.4.2);
    - among the resolutions there are two canonical ones: the Eilenberg–Moore
      category of algebras (5.4.3) and the Kleisli category (5.4.5), and
      they are terminal and initial among all resolutions (5.4.4, 5.4.6).

    The adjunction side was the subject of [Part1/Adjunctions.v]; we use its
    conventions ([L : C ⟶ D] left adjoint, [R : D ⟶ C] right adjoint, unit
    [η : Id ⟹ L ∙ R], counit [ε : R ∙ L ⟹ Id], composition written
    diagrammatically as [f · g], with the book's [g ∘ f] accepted as input)
    but repeat nothing from it.  When we quote the book, its [F] and [G] are
    our [L] and [R].  The monad side is the chapter on section
    4.2; here is the minimum we need.

    UniMath's [Monad C] has a coercion to [C ⟶ C], and accessors [η T] and
    [μ T] for unit and multiplication.  The laws are [Monad_law1]
    ([η (T c) · μ c = id]), [Monad_law2] ([#T (η c) · μ c = id]) and
    [Monad_law3] ([#T (μ c) · μ c = μ (T c) · μ c]).  The Kleisli extension
    is [bind]: *)

Lemma bind_book {C : category} {T : Monad C} {a b : C} (f : a --> T b) :
  bind f = μ T b ∘ #T f.
Proof. exact: idpath. Qed.

(** One warning about names: [η], [μ], [δ] and [ε] are UniMath's accessors
    for monads and comonads.  We never use them as names of variables; the
    unit and counit of an adjunction [H] are written
    [unit_from_are_adjoints H] and [counit_from_are_adjoints H]. *)

(** * 5.4.1 The monad of an adjunction

    Proposition 5.4.1: if [(F, G, η, ε)] is an adjunction, then
    [(G F, η, G ε F)] is a monad and [(F G, F η G, ε)] is a comonad.

    UniMath builds the monad as [Monad_from_adjunction H] and the comonad as
    [Comonad_from_adjunction H].  The components are what the book says, by
    computation. *)

Section MonadOfAdjunction.
Context {C D : category} {L : C ⟶ D} {R : D ⟶ C} (H : are_adjoints L R).

Let T : Monad C := Monad_from_adjunction H.
Let unit := unit_from_are_adjoints H.
Let counit := counit_from_are_adjoints H.

Lemma Monad_from_adjunction_on_objects (c : C) : T c = R (L c).
Proof. exact: idpath. Qed.

Lemma Monad_from_adjunction_on_arrows {c c' : C} (f : c --> c') : #T f = #R (#L f).
Proof. exact: idpath. Qed.

Lemma Monad_from_adjunction_η (c : C) : η T c = unit c.
Proof. exact: idpath. Qed.

Lemma Monad_from_adjunction_μ (c : C) : μ T c = #R (counit (L c)).
Proof. exact: idpath. Qed.

(** The laws.  The book proves them from the triangle identities and the
    naturality of [ε]; UniMath's proof is [Monad_laws_from_adjunction].  We
    redo the first and the third.

    The first unit law, [μ ∘ η T = id], is the second triangle identity at
    [L c], and nothing else. *)

Lemma book_adjunction_monad_law1 (c : C) : μ T c ∘ η T (T c) = identity (T c).
Proof. exact: (triangle_id_right_ad H (L c)). Qed.

(** For associativity the book first proves [ε ∘ ε F G = ε ∘ F G ε], which
    is the naturality square of [ε] at the arrow [ε] itself.  Then
    [μ ∘ μ T] and [μ ∘ T μ] are [G] applied to the two sides.  In the proof,
    [-!functor_comp] folds each side into a single [#R] of a composite, and
    [maponpaths] strips the common [#R], leaving exactly the square. *)

Lemma book_adjunction_monad_law3 (c : C) :
  μ T c ∘ #T (μ T c) = μ T c ∘ μ T (T c).
Proof.
rewrite /= -!functor_comp.
apply: maponpaths.
exact: (nat_trans_ax counit _ _ (counit (L c))).
Qed.

(** The comonad is [F G], which UniMath writes [R ∙ L]; it lives on [D].
    Its counit is the counit [ε] of the adjunction and its comultiplication
    is [δ = F η G]. *)

Lemma Comonad_from_adjunction_δ (d : D) :
  δ (Comonad_from_adjunction H) d = #L (unit (R d)).
Proof. exact: idpath. Qed.

Lemma Comonad_from_adjunction_ε (d : D) : ε (Comonad_from_adjunction H) d = counit d.
Proof. exact: idpath. Qed.

(** The second unit law is the exercise [book_adjunction_monad_law2]; one
    comonad law is the exercise [book_adjunction_comonad_coassoc]. *)

End MonadOfAdjunction.

(** ** Example: the state monad

    Take the adjunction [A × _ ⊣ (_)^A] of the exponential in [HSET], for a
    set [A] of states.  Its monad sends [X] to [(A × X)^A], the functions
    [A → A × X]: a computation that reads a state and returns a new state
    with a result.  This is
    the state monad of functional programming, and the adjunction computes
    its operations: [return x] keeps the state, and [μ] runs the outer
    computation, then the inner one on the new state. *)

Section StateMonad.
Context (A : hSet).

Let State : Monad HSET := Monad_from_adjunction (pr2 (Exponentials_HSET A)).

Lemma State_on_objects (X : hSet) :
  (State X : hSet) = (exp (Exponentials_HSET A) (BinProductsHSET A X) : hSet).
Proof. exact: idpath. Qed.

Lemma State_return (X : hSet) (x : X) (s : A) : (η State X : HSET⟦X, State X⟧) x s = (s ,, x).
Proof. exact: idpath. Qed.

Lemma State_join (X : hSet) (m : pr1hSet (State (State X))) (s : A) :
  (μ State X : HSET⟦_, _⟧) m s = pr2 (m s) (pr1 (m s)).
Proof. exact: idpath. Qed.

End StateMonad.

(** The free monoid adjunction of [Part1/Adjunctions.v] gives, in the same
    way, the list monad, whose unit is the one-element list and whose
    multiplication flattens a list of lists. *)

(** * 5.4.2 Resolutions

    Definition 5.4.2: a resolution of a monad [(T, η, μ)] on [C] is a
    category [D] and an adjunction [(F, G, η, ε)] from [C] to [D] with
    [T = G F] and [μ = G ε F].  A morphism between two resolutions is a
    functor [H : D → D'] with [F' = H ∘ F], [G = G' ∘ H] and [H ε = ε' H].

    The book's conditions say that the monad of the adjunction is [T].
    UniMath has a type of monads, so we can say exactly this: the monad
    [Monad_from_adjunction] of the adjunction is equal to [T].  UniMath
    lacks the notion, so we add it, as a [∑]-type with a constructor and
    accessors. *)

Definition resolution {C : category} (T : Monad C) : UU :=
  ∑ (D : category) (L : C ⟶ D) (R : D ⟶ C) (H : are_adjoints L R),
    Monad_from_adjunction H = T.

Definition make_resolution {C : category} {T : Monad C} (D : category)
    (L : C ⟶ D) (R : D ⟶ C) (H : are_adjoints L R) (e : Monad_from_adjunction H = T) :
  resolution T :=
  D ,, L ,, R ,, H ,, e.

(** The accessors use UniMath's abbreviations for iterated projections:
    [pr12 r] is [pr1 (pr2 r)], [pr122 r] is [pr1 (pr2 (pr2 r))], and so on. *)

Section ResolutionAccessors.
Context {C : category} {T : Monad C} (r : resolution T).

Definition resolution_category : category := pr1 r.

Definition resolution_left : C ⟶ resolution_category := pr12 r.

Definition resolution_right : resolution_category ⟶ C := pr122 r.

Definition resolution_are_adjoints : are_adjoints resolution_left resolution_right :=
  pr1 (pr222 r).

Definition resolution_monad_eq : Monad_from_adjunction resolution_are_adjoints = T :=
  pr2 (pr222 r).

End ResolutionAccessors.

(** Every adjunction is a resolution of its own monad, trivially. *)

Definition adjunction_resolution {C D : category} {L : C ⟶ D} {R : D ⟶ C}
    (H : are_adjoints L R) : resolution (Monad_from_adjunction H) :=
  make_resolution D L R H (idpath _).

(** *** Remark: why there is no category of resolutions here

    The last component of a resolution is an equality in the type
    [Monad C].  A monad is a [∑]-type whose first component is a functor, so
    this equality contains an equality of functors, and that contains an
    equality of object maps [ob C → ob C].  In univalent foundations
    [ob C] is not a set in general, so such equalities need not be unique:
    [Monad_from_adjunction H = T] is _structure_, not a property.  (The
    library proofs below are [Defined], and the equalities they produce are
    built from [functor_eq] and [Monad_eq_raw_data].)

    The book's morphisms of resolutions have the same problem one level up:
    "[F' = H ∘ F]" is an equality of functors, so the morphisms between two
    resolutions do not form a set, and resolutions with these morphisms do
    not form a category in UniMath's sense (a [category] has sets of
    arrows).  The univalent remedy is to ask for natural isomorphisms
    instead of equalities, which leads to a bicategory; that is beyond this
    chapter.  So we do not build "the category of resolutions".  Instead we
    construct the two comparison functors of Propositions 5.4.4 and 5.4.6,
    and prove their defining equations pointwise, as equations between
    arrows, where they are propositions. *)

(** * 5.4.3 The Eilenberg–Moore resolution

    A [T]-algebra (book Definition 4.2.3) is an object [c] with an arrow
    [α : T c → c] such that [α ∘ η_c = id] and [α ∘ μ_c = α ∘ T α].
    UniMath's [Algebra T] is the [∑]-type of the data [Algebra_data T] and
    the laws [Algebra_laws]; the accessors are [Alg_carrier] (a coercion),
    [Alg_map], [Algebra_idlaw] and [Algebra_multlaw]. *)

Section EilenbergMoore.
Context {C : category} (T : Monad C).

Lemma Algebra_data_book : Algebra_data T = ∑ c : C, T c --> c.
Proof. exact: idpath. Qed.

Lemma Algebra_laws_book (X : Algebra_data T) :
  Algebra_laws T X
  = ((Alg_map T X ∘ η T X = identity X)
     × (Alg_map T X ∘ μ T X = Alg_map T X ∘ #T (Alg_map T X))).
Proof. exact: idpath. Qed.

(** A morphism of algebras is an arrow commuting with the structure maps.
    The category of algebras is [MonadAlg T]; its arrows are [∑]-types of an
    arrow and a proof, so two of them are equal when the arrows are:
    [Algebra_mor_eq]. *)

Lemma is_Algebra_mor_book {X Y : Algebra T} (f : X --> Y) :
  is_Algebra_mor T f = (f ∘ Alg_map T X = Alg_map T Y ∘ #T f).
Proof. exact: idpath. Qed.

(** Proposition 5.4.3.  The forgetful functor [U^T] sends [(c, α)] to [c];
    the free functor [F^T] sends [c] to the free algebra [(T c, μ_c)] and
    [f] to [T f]; the counit at [(c, α)] is [α] itself.  UniMath:
    [forget_Alg], [free_Alg], [free_Algebra], [free_forgetful_are_adjoints]. *)

Lemma free_Algebra_carrier (c : C) : Alg_carrier T (free_Algebra T c) = T c.
Proof. exact: idpath. Qed.

Lemma free_Algebra_map (c : C) : Alg_map T (free_Algebra T c) = μ T c.
Proof. exact: idpath. Qed.

Lemma free_forgetful_unit (c : C) :
  unit_from_are_adjoints (free_forgetful_are_adjoints T) c = η T c.
Proof. exact: idpath. Qed.

Lemma free_forgetful_counit (X : Algebra T) :
  mor_from_Algebra_mor T (counit_from_are_adjoints (free_forgetful_are_adjoints T) X)
  = Alg_map T X.
Proof. exact: idpath. Qed.

(** The book checks the two triangle identities: at an algebra [(c, α)] the
    first reads [α ∘ η_c = id], the unit law of the algebra, and at [c] the
    second reads [μ_c ∘ T η_c = id], the second unit law of the monad.
    UniMath's proof of [free_forgetful_are_adjoints] discharges them with
    [Algebra_idlaw] and [Monad_law2], the same two facts.

    The monad of this adjunction is [T] again; the library proves it as
    [Alg_adjunction_monad_eq].  So we have a resolution. *)

Definition eilenberg_moore_resolution : resolution T :=
  make_resolution (MonadAlg T) (free_Alg T) (forget_Alg T)
    (free_forgetful_are_adjoints T) (Alg_adjunction_monad_eq T).

End EilenbergMoore.

(** *** Remark: two Eilenberg–Moore categories

    UniMath has a second construction, [eilenberg_moore_cat] in
    [CategoryTheory.Categories.EilenbergMoore], built as a full subcategory
    of a category of dialgebras.  It has the same objects and arrows, but
    the construction from reusable parts makes univalence easy:
    [is_univalent_eilenberg_moore_cat] says that the category of algebras is
    univalent when [C] is.  Its universal property
    [functor_to_eilenberg_moore_cat] is the comparison functor below, in the
    general form "a functor into [C] with an action of [T]". *)

(** * 5.4.4 The comparison functor into Eilenberg–Moore

    Proposition 5.4.4: the Eilenberg–Moore resolution is terminal.  Given an
    adjunction [(F, G, η, ε)] from [C] to [D] whose monad is [T = G F], the
    comparison functor [K : D → C^T] is

    - [K(d) = (G d, G ε_d)],
    - [K(f) = G f].

    We build it by hand, layer by layer: the algebra, its laws, the action
    on arrows with its law, the functor laws.  Here [T] is the monad of the
    adjunction itself, which is the case [adjunction_resolution]. *)

Section ComparisonEM.
Context {C D : category} {L : C ⟶ D} {R : D ⟶ C} (H : are_adjoints L R).

Let T : Monad C := Monad_from_adjunction H.
Let counit := counit_from_are_adjoints H.

(** The structure map [G ε_d : G F G d → G d] is an arrow [T (G d) → G d].
    We give the dependent pair with [tpair] and its type family, because the
    type of [#R (counit d)] is only convertible, not syntactically equal, to
    [T (R d) --> R d]. *)

Definition em_comparison_algebra (d : D) : Algebra_data T :=
  tpair (λ X : C, T X --> X) (R d) (#R (counit d)).

(** The unit law is the second triangle identity, and the multiplication law
    is [G] applied to the naturality square of [ε] at [ε_d]. *)

Lemma em_comparison_algebra_laws (d : D) : Algebra_laws T (em_comparison_algebra d).
Proof.
split.
- exact: (triangle_id_right_ad H d).
- rewrite /= -!functor_comp; apply: maponpaths.
  exact: (! nat_trans_ax counit _ _ (counit d)).
Qed.

Definition em_comparison_ob (d : D) : Algebra T :=
  em_comparison_algebra d ,, em_comparison_algebra_laws d.

Lemma em_comparison_mor_law {d d' : D} (f : d --> d') :
  is_Algebra_mor T (X := em_comparison_ob d) (Y := em_comparison_ob d') (#R f).
Proof.
rewrite /is_Algebra_mor /= -!functor_comp; apply: maponpaths.
exact: (! nat_trans_ax counit _ _ f).
Qed.

(** In [make_functor_data (C' := MonadAlg T) ...] the implicit argument
    [C'], the target category, is given by name; Rocq could not guess it
    from the object map alone. *)

Definition em_comparison_data : functor_data D (MonadAlg T) :=
  make_functor_data (C' := MonadAlg T) em_comparison_ob
    (λ d d' f, #R f ,, em_comparison_mor_law f).

(** The functor laws hold because they hold for [R]: an equation between
    algebra morphisms reduces to one between their underlying arrows by
    [Algebra_mor_eq]. *)

Lemma em_comparison_is_functor : is_functor em_comparison_data.
Proof.
split.
- move=> d; apply: (Algebra_mor_eq T); exact: functor_id.
- move=> d d' d'' f g; apply: (Algebra_mor_eq T); exact: functor_comp.
Qed.

Definition em_comparison : D ⟶ MonadAlg T :=
  make_functor em_comparison_data em_comparison_is_functor.

(** Now the three equations of a morphism of resolutions.

    [G = U^T ∘ K] holds as an equality of functors, and even by computation
    on the underlying data: [functor_eq] reduces an equality of functors to
    one of their data (object map and arrow map), given that the target has
    hom-sets, and the data agree on the nose.  In the proof, the tactical
    [first] applies [exact: homset_property] to the first of the two goals
    that [apply: functor_eq] creates. *)

Lemma em_comparison_forget : em_comparison ∙ forget_Alg T = R.
Proof.
apply: functor_eq; first exact: homset_property.
exact: idpath.
Qed.

(** [F^T = K ∘ F] holds pointwise.  On objects, [K (F c)] and the free
    algebra [(T c, μ_c)] have the same carrier and the same structure map by
    computation; they differ only in the proofs of the algebra laws, and
    those are propositions.  [subtypePath] is the lemma that turns this into
    an equality: two elements of a [∑]-type over a family of propositions
    are equal when their first components are.  Here is univalent
    foundations doing the bookkeeping the book leaves implicit. *)

Lemma em_comparison_free (c : C) : em_comparison (L c) = free_Algebra T c.
Proof.
apply: subtypePath; last exact: idpath.
move=> X; apply: isapropdirprod; exact: homset_property.
Qed.

Lemma em_comparison_free_mor {c c' : C} (f : c --> c') :
  mor_from_Algebra_mor T (#em_comparison (#L f)) = #T f.
Proof. exact: idpath. Qed.

(** [K ε = ε^T K]: at [d], the comparison functor sends [ε_d] to [G ε_d],
    which is the structure map of [K d], the counit of the Eilenberg–Moore
    adjunction at [K d]. *)

Lemma em_comparison_counit (d : D) :
  mor_from_Algebra_mor T (#em_comparison (counit d))
  = mor_from_Algebra_mor T
      (counit_from_are_adjoints (free_forgetful_are_adjoints T) (em_comparison d)).
Proof. exact: idpath. Qed.

End ComparisonEM.

(** *** What is not formalized: uniqueness

    The book's uniqueness argument shows that any morphism of resolutions
    [K'] agrees with [K]: on arrows because [U^T] is faithful and
    [U^T K' = G], on objects because an algebra is determined by its carrier
    and structure map.  Stated in UniMath, the hypotheses [U^T ∘ K' = G] and
    [K' ε = ε^T K'] are equalities of functors and of natural
    transformations over them, and the conclusion [K' = K] is again an
    equality of functors; the proof is all transport along those
    equalities.  For the reason explained in the remark on resolutions we do
    not formalize it.  The library's form of the universal property is
    [functor_to_eilenberg_moore_cat] together with the natural isomorphism
    [functor_to_eilenberg_moore_cat_pr_nat_z_iso]. *)

(** * 5.4.5 The Kleisli resolution

    The Kleisli category [C_T] (book Definition 4.2.4) has the objects of
    [C], arrows [c → c'] the arrows [c → T c'] of [C], identities [η_c], and
    composition [g ∘_T f = μ ∘ T g ∘ f], that is [f · bind g].  UniMath:
    [Kleisli_cat_monad]. *)

Section Kleisli.
Context {C : category} (T : Monad C).

Lemma Kleisli_arrows_book (a b : C) : Kleisli_cat_monad T ⟦a, b⟧ = (a --> T b).
Proof. exact: idpath. Qed.

Lemma Kleisli_identity_book (a : C) : identity (C := Kleisli_cat_monad T) a = η T a.
Proof. exact: idpath. Qed.

Lemma Kleisli_compose_book {a b c : C} (f : a --> T b) (g : b --> T c) :
  @compose (Kleisli_cat_monad T) a b c f g = f · bind g.
Proof. exact: idpath. Qed.

(** Proposition 5.4.5.  The functors are [F_T(c) = c], [F_T(f) = η ∘ f] and
    [U_T(c) = T c], [U_T(h) = μ ∘ T h]: UniMath's [Left_Kleisli_functor] and
    [Right_Kleisli_functor]. *)

Lemma Left_Kleisli_functor_on_arrows {a b : C} (f : a --> b) :
  #(Left_Kleisli_functor T) f = η T b ∘ f.
Proof. exact: idpath. Qed.

Lemma Right_Kleisli_functor_on_arrows {a b : C} (h : Kleisli_cat_monad T ⟦a, b⟧) :
  #(Right_Kleisli_functor T) h = bind h.
Proof. exact: idpath. Qed.

(** The book verifies the triangle identities by computation.  UniMath
    proves the adjunction through Definition 5.3.1 instead, and the reason
    is pretty: an arrow [F_T a → b] in [C_T] _is_ an arrow [a → T b = U_T b]
    in [C].  The natural bijection of hom-sets is the identity
    ([Kleisli_homset_iso], built from [idweq]), and only its naturality
    needs a proof.  Unit and counit are then [η_c] and [id_{T c}], as the
    book defines them. *)

Lemma Kleisli_hom_weq_is_identity {a b : C} (f : Kleisli_cat_monad T ⟦a, b⟧) :
  hom_weq (Kleisli_homset_iso T) f = f.
Proof. exact: idpath. Qed.

Lemma Kleisli_unit (c : C) :
  unit_from_are_adjoints (Kleisli_functors_are_adjoints T) c = η T c.
Proof. exact: idpath. Qed.

Lemma Kleisli_counit (c : C) :
  counit_from_are_adjoints (Kleisli_functors_are_adjoints T) c = identity (T c).
Proof. exact: idpath. Qed.

(** The monad of the Kleisli adjunction is [T]: [Kleisli_adjunction_monad_eq].
    So we have the second resolution. *)

Definition kleisli_resolution : resolution T :=
  make_resolution (Kleisli_cat_monad T) (Left_Kleisli_functor T) (Right_Kleisli_functor T)
    (Kleisli_functors_are_adjoints T) (Kleisli_adjunction_monad_eq T).

(** The key step of the uniqueness half of Proposition 5.4.6 below is a
    fact about [C_T] alone: every Kleisli arrow [f : c → c'] factors as
    [F_T f] followed by the counit [ε^T_{c'} = id_{T c'}].  Unfolded in [C]
    it says [μ ∘ η_T ∘ f = f], the first unit law. *)

Lemma kleisli_factorization {c c' : C} (f : Kleisli_cat_monad T ⟦c, c'⟧) :
  f = #(Left_Kleisli_functor T) f
      · counit_from_are_adjoints (Kleisli_functors_are_adjoints T) c'.
Proof.
change (f = (f : C ⟦c, T c'⟧) · η T (T c') · bind (identity (T c'))).
by rewrite bind_identity assoc' (Monad_law1 (T := T)) id_right.
Qed.

(** The proof starts with [change], which replaces the goal by a
    convertible one: here the Kleisli composite and the left Kleisli functor
    written out as arrows of [C].  [rewrite] matches terms syntactically, so
    it needs the unfolded form, and [change] provides it without leaving
    the realm of computation. *)

(** Hence a functor out of [C_T] is determined on arrows by what it does on
    the image of [F_T] and on the counit. *)

Lemma functor_on_kleisli_arrow {D : category} (K : Kleisli_cat_monad T ⟶ D)
    {c c' : C} (f : Kleisli_cat_monad T ⟦c, c'⟧) :
  #K f
  = #K (#(Left_Kleisli_functor T) f)
    · #K (counit_from_are_adjoints (Kleisli_functors_are_adjoints T) c').
Proof. by rewrite -functor_comp -kleisli_factorization. Qed.

End Kleisli.

(** * 5.4.6 The comparison functor out of Kleisli

    Proposition 5.4.6: the Kleisli resolution is initial.  For an adjunction
    [(F, G, η, ε)] with monad [T], the comparison [K : C_T → D] is

    - [K(c) = F c],
    - [K(f) = ε_{F c'} ∘ F(f)] for [f : c → T c'].

    UniMath's universal property of the Kleisli category,
    [functor_from_kleisli_cat_monad], builds a functor out of [C_T] from a
    functor [C ⟶ D], here [L], and a natural transformation
    [γ : T ∙ L ⟹ L] compatible with [η] and [μ].  For the comparison, [γ] is
    [ε L], whose naturality is that of [ε] at arrows [#L f]; its two
    compatibility conditions are the first triangle identity and the
    naturality of [ε]. *)

Section ComparisonKleisli.
Context {C D : category} {L : C ⟶ D} {R : D ⟶ C} (H : are_adjoints L R).

Let T : Monad C := Monad_from_adjunction H.
Let counit := counit_from_are_adjoints H.

Definition kleisli_comparison_action : (T : C ⟶ C) ∙ L ⟹ L.
Proof.
use make_nat_trans.
- exact: (λ c, counit (L c)).
- move=> c c' f; exact: (nat_trans_ax counit _ _ (#L f)).
Defined.

Definition kleisli_comparison : Kleisli_cat_monad T ⟶ D :=
  functor_from_kleisli_cat_monad T L kleisli_comparison_action
    (triangle_id_left_ad H)
    (λ c, ! nat_trans_ax counit _ _ (counit (L c))).

Lemma kleisli_comparison_on_objects (c : C) : kleisli_comparison c = L c.
Proof. exact: idpath. Qed.

Lemma kleisli_comparison_on_arrows {c c' : C} (f : Kleisli_cat_monad T ⟦c, c'⟧) :
  #kleisli_comparison f = counit (L c') ∘ #L f.
Proof. exact: idpath. Qed.

(** The three equations of a morphism of resolutions, pointwise.
    [K ∘ F_T = F] on objects is [kleisli_comparison_on_objects]; on arrows it
    is the exercise [kleisli_comparison_left].  [U_T = G ∘ K]: on objects
    [G (F c) = T c] by computation, and on arrows it is [functor_comp]. *)

Lemma kleisli_comparison_right {c c' : C} (f : Kleisli_cat_monad T ⟦c, c'⟧) :
  #R (#kleisli_comparison f) = #(Right_Kleisli_functor T) f.
Proof. exact: functor_comp. Qed.

(** [K ε^T = ε K]: the counit of the Kleisli adjunction is [id_{T c}], and
    [K] sends it to [ε_{F c} ∘ F(id) = ε_{F c}]. *)

Lemma kleisli_comparison_counit (c : C) :
  #kleisli_comparison (counit_from_are_adjoints (Kleisli_functors_are_adjoints T) c)
  = counit (kleisli_comparison c).
Proof. by rewrite kleisli_comparison_on_arrows /= functor_id id_left. Qed.

(** With [functor_on_kleisli_arrow] these equations determine [K] on arrows,
    which is the book's uniqueness argument; as for Eilenberg–Moore, the
    statement of uniqueness as an equality of functors is not formalized.
    The library also proves that natural transformations out of [C_T] are
    determined by their restriction along [F_T]:
    [nat_trans_from_kleisli_cat_monad] and
    [nat_trans_from_kleisli_cat_monad_unique]. *)

End ComparisonKleisli.

(** ** From Kleisli to Eilenberg–Moore

    The book ends the section by checking that the comparison from the
    initial to the terminal resolution is the same whether computed by
    5.4.4 or by 5.4.6: it sends [c] to the free algebra [(T c, μ_c)] and a
    Kleisli arrow [f] to [μ ∘ T f = bind f].  We build this functor
    directly.  Once it is shown to be fully faithful (the exercise
    [kleisli_to_em_fully_faithful], the book's first exercise), it says that
    Kleisli arrows are exactly the algebra morphisms between free algebras:
    up to equivalence, the Kleisli category is the full subcategory of free
    algebras, which is the book's second exercise. *)

Section KleisliToEM.
Context {C : category} (T : Monad C).

(** [bind f] is a morphism of free algebras: [μ ∘ T (bind f)] and
    [bind f ∘ μ] agree, by naturality of [μ] and associativity. *)

Lemma bind_is_Algebra_mor {c c' : C} (f : c --> T c') :
  is_Algebra_mor T (X := free_Algebra T c) (Y := free_Algebra T c') (bind f).
Proof.
rewrite /is_Algebra_mor /= /bind functor_comp !assoc' (Monad_law3 (T := T)) !assoc.
apply: maponpaths_2.
exact: (! nat_trans_ax (μ T) _ _ f).
Qed.

Definition kleisli_to_em_data : functor_data (Kleisli_cat_monad T) (MonadAlg T) :=
  make_functor_data (C := Kleisli_cat_monad T) (C' := MonadAlg T) (free_Algebra T)
    (λ c c' f, bind (T := T) (f : C ⟦c, T c'⟧) ,, bind_is_Algebra_mor f).

Lemma kleisli_to_em_is_functor : is_functor kleisli_to_em_data.
Proof.
split.
- move=> c; apply: (Algebra_mor_eq T); exact: bind_η.
- move=> c c' c'' f g; apply: (Algebra_mor_eq T).
  exact: (! bind_bind (T := T) (f : C ⟦c, T c'⟧) (g : C ⟦c', T c''⟧)).
Qed.

Definition kleisli_to_em : Kleisli_cat_monad T ⟶ MonadAlg T :=
  make_functor kleisli_to_em_data kleisli_to_em_is_functor.

Lemma kleisli_to_em_on_arrows {c c' : C} (f : Kleisli_cat_monad T ⟦c, c'⟧) :
  mor_from_Algebra_mor T (#kleisli_to_em f) = μ T c' ∘ #T f.
Proof. exact: idpath. Qed.

End KleisliToEM.

(** * 5.5 More on linear logic: a pointer

    Section 5.5 uses this section's results to give the exponential [!] of
    linear logic its categorical meaning: a comonad on a symmetric monoidal
    closed category, arising from an adjunction with a Cartesian category.
    UniMath's [Semantics.LinearLogic] develops exactly this: linear
    categories ([LinearCategory.v]), Lafont categories ([LafontCategory.v]),
    linear/non-linear models ([LinearNonLinear.v]), and the passage from a
    linear category to an adjunction with the co-Eilenberg–Moore category
    ([LinearCategoryEilenbergMooreAdjunction.v]).  It is the subject of the
    chapter on linear logic, [Part1/Linear.v]. *)

(** ** Summary

    - The monad of an adjunction is [Monad_from_adjunction]: [T = G F],
      [η] the unit, [μ = G ε F]; the comonad is [Comonad_from_adjunction].
      We reproved two monad laws ([book_adjunction_monad_law1],
      [book_adjunction_monad_law3]).  For [A × _ ⊣ (_)^A] in [HSET] it is the
      state monad.
    - A resolution of [T] ([resolution], new) is an adjunction whose monad
      is equal to [T].  Equality of monads is structure, which is why the
      category of resolutions is not built.
    - The Eilenberg–Moore resolution ([eilenberg_moore_resolution]) from
      [free_Alg ⊣ forget_Alg], and the comparison functor [em_comparison] with
      its equations [em_comparison_forget], [em_comparison_free],
      [em_comparison_counit].
    - The Kleisli resolution ([kleisli_resolution]), whose hom-bijection is
      the identity, the factorization [kleisli_factorization], and the
      comparison functor [kleisli_comparison] with its equations.
    - The functor [kleisli_to_em] from Kleisli arrows to morphisms of free
      algebras.

    ** UniMath pointers

    - [CategoryTheory.Monads.Monads]: the category of monads
      [category_Monad], monad morphisms, [Monad_eq_raw_data].
    - [CategoryTheory.Monads.MonadAlgebras]: liftings of monads along
      distributive laws.
    - [CategoryTheory.Categories.EilenbergMoore] and
      [CategoryTheory.Categories.CoEilenbergMoore]: univalence and universal
      properties of the categories of (co)algebras.
    - [CategoryTheory.Monads.KleisliCategory]: the universal property of the
      Kleisli category for functors and natural transformations.
    - [Bicategories.Morphisms.Monadic]: monadic adjunctions in a bicategory,
      where the comparison functors live naturally. *)

(** * Exercises *)

(** **** Exercise: [book_adjunction_monad_law2] (recommended)

    The second unit law of the monad of an adjunction, [μ ∘ T η = id].  In
    the book: [G ε F ∘ G F η = G(ε F ∘ F η) = G(id)].  Fold the composite
    with [-functor_comp], then use [triangle_id_left_ad] and [functor_id]. *)

Lemma book_adjunction_monad_law2 {C D : category} {L : C ⟶ D} {R : D ⟶ C}
    (H : are_adjoints L R) (c : C) :
  μ (Monad_from_adjunction H) c ∘ #(Monad_from_adjunction H) (η (Monad_from_adjunction H) c)
  = identity _.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [book_adjunction_comonad_coassoc] (recommended)

    The rest of Proposition 5.4.1 "is an exercise in duality".  Prove the
    coassociativity of the comonad [F G]: [F G δ ∘ δ = δ F G ∘ δ].  After
    folding with [-functor_comp] and stripping [#L] with [maponpaths], what
    is left is a naturality square of the unit.  Compare with
    [Comonad_laws_from_adjunction]. *)

Lemma book_adjunction_comonad_coassoc {C D : category} {L : C ⟶ D} {R : D ⟶ C}
    (H : are_adjoints L R) (d : D) :
  δ (Comonad_from_adjunction H) d · #(Comonad_from_adjunction H) (δ (Comonad_from_adjunction H) d)
  = δ (Comonad_from_adjunction H) d · δ (Comonad_from_adjunction H) _.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [bind_as_transpose] (practice)

    For the monad of an adjunction, the Kleisli extension of [f : c → G F c']
    is [G] applied to the transpose of [f]: [bind f = G(ϕ⁻¹ f)].  This is
    the bridge between monadic programming and adjunctions.  (Hint: unfold
    [φ_adj_inv].) *)

Lemma bind_as_transpose {C D : category} {L : C ⟶ D} {R : D ⟶ C} (H : are_adjoints L R)
    {c c' : C} (f : c --> Monad_from_adjunction H c') :
  bind (T := Monad_from_adjunction H) f = #R (φ_adj_inv H f).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [kleisli_comparison_left] (practice)

    The remaining equation of Proposition 5.4.6, [K ∘ F_T = F] on arrows:
    [ε_{F c'} ∘ F(η_{c'} ∘ f) = F f].  Use [functor_comp], [assoc'] and the
    first triangle identity. *)

Lemma kleisli_comparison_left {C D : category} {L : C ⟶ D} {R : D ⟶ C}
    (H : are_adjoints L R) {c c' : C} (f : c --> c') :
  #(kleisli_comparison H) (#(Left_Kleisli_functor (Monad_from_adjunction H)) f) = #L f.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [em_comparison_kleisli_structure] (practice)

    The book's final check: the Eilenberg–Moore comparison of the Kleisli
    resolution sends [c] to the free algebra.  Show that the structure map
    of [em_comparison (Kleisli_functors_are_adjoints T) c] is [μ_c].  (Hint:
    it is [bind] of an identity; see [bind_identity].) *)

Lemma em_comparison_kleisli_structure {C : category} (T : Monad C) (c : C) :
  Alg_map _ (em_comparison (Kleisli_functors_are_adjoints T) c : Algebra _) = μ T c.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [kleisli_to_em_fully_faithful] (stretch)

    Exercise 1 at the end of section 5.4: the comparison functor
    [C_T → C^T] is full and faithful.  [fully_faithful K] says that every
    [#K : C_T⟦c, c'⟧ → C^T⟦K c, K c'⟧] is an equivalence.  The inverse sends
    an algebra morphism [g] to [g ∘ η_c].  One round trip is [η_bind]; for
    the other, compare underlying arrows with [Algebra_mor_eq], and use
    [Algebra_mor_commutes] and [Monad_law2]. *)

Lemma kleisli_to_em_fully_faithful {C : category} (T : Monad C) :
  fully_faithful (kleisli_to_em T).
Proof.
(* FILL IN HERE *)
Admitted.
