(** * The typed lambda calculus and its meaning in a CCC

    Book: §8.1 (lambda notation), §8.2 (the calculus [λβηπt]), §8.3 (the
    Curry-Howard correspondence, as prose), and Definition 8.7.5 of §8.7
    (the categorical interpretation).

    UniMath: [CategoryTheory.Limits.Terminal], [CategoryTheory.Limits.BinProducts],
    [CategoryTheory.Exponentials], [CategoryTheory.Categories.HSET.Structures];
    for comparison, [AlgebraicTheories.LambdaCalculus] and
    [SubstitutionSystems.STLC_alt].

    Part I of the book built Cartesian closed categories.  Part II starts
    by explaining what they are for: a CCC is exactly the structure needed
    to give a meaning to the simply typed lambda calculus, the core of every
    typed functional programming language.  Types become objects, a term
    with free variables becomes an arrow out of the object of its context,
    and the two constructs that make the calculus a calculus of functions,
    abstraction and application, become the transposition [exp_lam] and
    the evaluation [exp_eval] of the exponential.  The same picture, read
    through the Curry-Howard correspondence, says that a CCC is a model of
    the positive fragment of intuitionistic logic.

    This chapter has three parts.

    - The syntax of the calculus, with renaming, substitution and the
      conversion relation of §8.2, written as intrinsically typed terms
      in the style of PLFA's chapter DeBruijn.
    - The interpretation of Definition 8.7.5 in an arbitrary CCC, with
      examples computed in the category of sets [HSET].
    - The Curry-Howard reading of §8.3, in prose.

    The next chapter, [Part2/Soundness.v], proves that the interpretation
    turns substitution into composition (the Substitution Lemma 8.7.6) and
    that convertible terms have equal meanings. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Exponentials.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Limits.
Require Import UniMath.CategoryTheory.Categories.HSET.Structures.
Require Import CTS.Prelude.

Local Open Scope cat.

(** ** 8.1 Lambda notation

    The book opens with the observation that [f(x) = 5*x + 3] does not
    define [f] but only [f(x)]: an expression with a formal parameter.
    Lambda abstraction turns the expression into the function itself,
    [λx. 5*x + 3], and application is the inverse step, governed by the
    rule of beta reduction
<<
      (λx.M) N  →  [N/x] M
>>
    where [[N/x] M] substitutes [N] for [x] in [M].  Everything in this
    chapter is about these two operations: we define them precisely, say
    when two terms are equal, and give every term a meaning in a category
    in such a way that the rule holds.

    The lambda calculus can be untyped, as in Church's original system and
    in LISP, or typed.  Chapter 9 of the book treats the untyped calculus;
    here every term has a type, and the types are those of §8.2. *)

(** ** 8.2 The typed lambda calculus with explicit pairs

    *** Types

    The book builds the collection [Tp] of types over a set [At] of atomic
    types by two rules: [A → B] and [A × B] are types when [A] and [B] are.
    The name of the calculus, [λβηπt], also records a terminal type [t],
    which the list of formation rules of §8.2 omits; we include it as
    [Unit], with a single constant [tunit] and an eta rule saying that
    every term of type [Unit] equals [tunit].  It is interpreted by the
    terminal object, and it makes the correspondence with CCCs exact: a
    CCC has a terminal object, products and exponentials, and the types
    have unit, product and arrow.

    In Rocq, the collection [Tp] is an inductive type.  The atoms are an
    arbitrary type [At], a parameter of the whole development.

    *** A deliberate departure from UniMath

    UniMath does not define syntax by [Inductive].  Its library rules
    exclude inductive types other than the few in [Foundations], for two
    reasons: an inductive type is not automatically a set in univalent
    foundations (that needs a proof), and the quotients that turn terms
    into terms-up-to-conversion are not inductive types at all.  So
    UniMath either constructs syntax as the initial algebra of a signature
    ([SubstitutionSystems.STLC_alt] does this for the simply typed
    calculus) or axiomatizes it.  The header of
    [AlgebraicTheories.LambdaCalculus] explains the second choice for the
    untyped calculus: it assumes a type [L : nat → hSet] of terms with
    variables, application, abstraction, substitution and an induction
    principle, all as hypotheses, so that "the" lambda calculus is a
    section variable [(L : lambda_calculus)].

    For a tutorial on semantics, both routes hide exactly what we want to
    show: the terms themselves, and recursion over them.  So we follow
    PLFA and define types, contexts, variables, terms and the conversion
    relation as inductive families.  This is the only place in the
    tutorial where [Inductive] is used, and nothing mathematical (no
    category, no structure) is ever an inductive type.  All inductive
    definitions live in [UU]; the compiler flag [-indices-matter] makes
    Rocq account for the indices of a family when it computes its
    universe, as univalent foundations require. *)

Section Syntax.
Context (At : UU).

Inductive ty : UU :=
  | Atom : At → ty
  | Unit : ty
  | Prod : ty → ty → ty
  | Arr : ty → ty → ty.

(** *** Contexts and variables: de Bruijn indices

    The book uses named variables: [λx:A. M], with a denumerable supply of
    variables of each type, and it needs side conditions to make names
    behave.  Substitution must avoid capture (clause 4 of the book's
    definition demands [y ∉ FV(M)]), terms that differ by a renaming of
    bound variables must be identified (the rule [(α)]), and the eta rule
    needs [x ∉ FV(M)].

    De Bruijn's idea removes all three.  A variable is not a name but a
    position: "the variable bound by the nearest enclosing binder", "the
    one before it", and so on.  A context is then just a list of types,
    newest last, and a variable of type [A] in context [G] is a proof that
    [A] occurs in [G], counted from the newest end. *)

Inductive ctx : UU :=
  | emp : ctx
  | ext : ctx → ty → ctx.

(** [vz] (zero) is the newest variable; [vs x] (successor) is the
    variable [x] of the shorter context, seen in a context with one more
    variable. *)
Inductive var : ctx → ty → UU :=
  | vz : ∏ G A, var (ext G A) A
  | vs : ∏ G A B, var G A → var (ext G B) A.

(** *** Terms

    The terms are intrinsically typed: [tm G A] is the type of terms of
    type [A] in context [G].  The six formation rules of the book become
    six constructors, plus [tunit].  The type of each constructor is the
    typing rule: [tlam] takes a body in the context extended by [A] and
    returns a term of type [Arr A B]; [tapp] takes a function and an
    argument of matching types.  There are no ill-typed terms, so no
    separate typing judgement, and the book's "well typed term" is simply
    an element of [tm G A].

    Since [tlam] needs no variable name, it also needs no type annotation:
    the book's [λx:A. M] is [tlam M], with [A] read off from the type of
    [M]'s context. *)

Inductive tm : ctx → ty → UU :=
  | tvar : ∏ G A, var G A → tm G A
  | tunit : ∏ G, tm G Unit
  | tpair : ∏ G A B, tm G A → tm G B → tm G (Prod A B)
  | tfst : ∏ G A B, tm G (Prod A B) → tm G A
  | tsnd : ∏ G A B, tm G (Prod A B) → tm G B
  | tlam : ∏ G A B, tm (ext G A) B → tm G (Arr A B)
  | tapp : ∏ G A B, tm G (Arr A B) → tm G A → tm G B.

End Syntax.

(** The [Arguments] declarations make the atoms, contexts and types
    implicit, so that terms can be written as in the book. *)

Arguments Atom {At} _.
Arguments Unit {At}.
Arguments Prod {At} _ _.
Arguments Arr {At} _ _.
Arguments emp {At}.
Arguments ext {At} _ _.
Arguments var {At} _ _.
Arguments tm {At} _ _.
Arguments vz {At G A}.
Arguments vs {At G A B} _.
Arguments tvar {At G A} _.
Arguments tunit {At G}.
Arguments tpair {At G A B} _ _.
Arguments tfst {At G A B} _.
Arguments tsnd {At G A B} _.
Arguments tlam {At G A B} _.
Arguments tapp {At G A B} _ _.

(** Remark (univalent foundations).  In UniMath, equality of two terms is
    the identity type [t = u], like every other equality.  For ordinary
    inductive types such as these, equality of elements behaves as one
    expects (two terms are equal when they are built the same way), and
    with decidable equality on [At] one can prove that [ty At] and each
    [tm G A] are sets, by Hedberg's theorem [isasetifdeceq].  We do not
    need this in Part II's first chapters, because the semantic equations
    we prove are equations between arrows, which are propositions by
    [homset_property].  It becomes necessary when terms are made into the
    arrows of a category (the term model of chapter 9); an exercise below
    proves it for types. *)

(** *** Matching on a variable in an extended context

    Before we can define anything on variables we must solve a small
    technical problem.  Suppose [x : var (ext G B) A].  On paper, [x] is
    either [vz] (and then [A] is [B]) or [vs y] with [y : var G A].  But a
    plain [match x with vz => ... | vs y => ... end] is rejected: Rocq's
    [match] on an inductive family must work for arbitrary values of the
    indices, and here the index [ext G B] is not a variable.

    The standard remedy is to make the return type of the [match] a
    function of the index.  We match on [x] at an arbitrary context [GB],
    and compute the return type by a second [match] on [GB]: for [emp]
    (impossible, there are no variables in the empty context) we return
    [unit]; for [ext G' B'] we return the statement we want, abstracted
    over everything that mentions [G'] and [B'].  When [GB] is [ext G B],
    this computed type is the one we want.

    We do this once and for all, in the most general (dependent) form, and
    never again: [var_ext_rect] is the induction principle for variables
    of an extended context.  It is data (a function), so it is a
    [Definition] ending in [Defined], and it computes:
    [var_ext_rect Q qz qs _ vz] reduces to [qz], and
    [var_ext_rect Q qz qs _ (vs y)] to [qs _ y]. *)

Section VarCase.
Context {At : UU}.

Definition var_ext_rect {G : ctx At} {B : ty At} (Q : ∏ A, var (ext G B) A → UU)
    (qz : Q B vz) (qs : ∏ A (y : var G A), Q A (vs y)) :
    ∏ A (x : var (ext G B) A), Q A x.
Proof.
move=> A x.
refine (match x in var GB A' return
          (match GB return ∏ A'', var GB A'' → UU with
           | emp => λ _ _, unit
           | ext G' B' => λ A'' x',
               ∏ Q' : ∏ A0, var (ext G' B') A0 → UU,
               Q' B' vz → (∏ A0 (y : var G' A0), Q' A0 (vs y)) → Q' A'' x'
           end) A' x
        with
        | vz => λ Q' qz' _, qz'
        | vs y => λ Q' _ qs', qs' _ y
        end Q qz qs).
Defined.

(** The non-dependent instance is the one used to define functions on
    variables: give the value at [vz] and the values at [vs y]. *)
Definition var_case {G : ctx At} {B : ty At} {P : ty At → UU}
    (z : P B) (s : ∏ A, var G A → P A) : ∏ A, var (ext G B) A → P A :=
  var_ext_rect (λ A _, P A) z s.

(** Its two computation rules are equations, that is, elements of
    identity types.  Recall from [Preliminaries/UnivalentFoundations.v]
    that [a = b] is the identity type [paths a b] and that its canonical
    element is [idpath a : a = a].  Rocq accepts [idpath] as a proof of
    [a = b] whenever [a] and [b] compute to the same term, so
    [exact: idpath] is the way to say "this holds by computation". *)

Lemma var_case_vz {G : ctx At} {B : ty At} {P : ty At → UU}
    (z : P B) (s : ∏ A, var G A → P A) : var_case z s B vz = z.
Proof. exact: idpath. Qed.

Lemma var_case_vs {G : ctx At} {A B : ty At} {P : ty At → UU}
    (z : P B) (s : ∏ A, var G A → P A) (y : var G A) : var_case z s A (vs y) = s A y.
Proof. exact: idpath. Qed.

End VarCase.

(** In a proof, [apply: var_ext_rect] turns a goal of the form
    [∏ A (x : var (ext G B) A), Q A x] into the two cases [Q B vz] and
    [∏ A y, Q A (vs y)].  Rocq's own [destruct] can sometimes do the same
    job, but it silently forgets how the indices were related, so we
    prefer the explicit principle. *)

(** *** Example programs: iterators

    The book's examples are the Church numerals.  For a type [σ], the type
    of [σ]-iterators is [N σ = (σ → σ) → (σ → σ)], and the numeral
    [n] is [λx. λy. x (x (... (x y)))], with [n] applications.

    We first define [napp n f y], the term [f (f (... (f y)))], by
    recursion on UniMath's natural numbers (an ordinary [Fixpoint] on
    [nat] is allowed: [nat] is one of the inductive types of
    [Foundations]).  It is polymorphic in the context [G], so the numerals
    can be used in any context.  Inside the two binders of a numeral, [y]
    is the newest variable [vz] and [x] is [vs vz]. *)

Section Iterators.
Context {At : UU} (s : ty At).

Definition Nat_ty : ty At := Arr (Arr s s) (Arr s s).

Fixpoint napp {G : ctx At} (n : nat) (f : tm G (Arr s s)) (y : tm G s) : tm G s :=
  match n with
  | 0 => y
  | S n => tapp f (napp n f y)
  end.

Definition church {G : ctx At} (n : nat) : tm G Nat_ty :=
  tlam (tlam (napp n (tvar (vs vz)) (tvar vz))).

(** [succ σ = λn. λx. λy. x (n x y)].  Under three binders, [y] is [vz],
    [x] is [vs vz], and [n] is [vs (vs vz)]. *)
Definition succ_tm {G : ctx At} : tm G (Arr Nat_ty Nat_ty) :=
  tlam (tlam (tlam
    (tapp (tvar (vs vz)) (tapp (tapp (tvar (vs (vs vz))) (tvar (vs vz))) (tvar vz))))).

(** [add σ = λz. λf. λy. fst z f (snd z f y)], on pairs of numerals. *)
Definition add_tm {G : ctx At} : tm G (Arr (Prod Nat_ty Nat_ty) Nat_ty) :=
  tlam (tlam (tlam
    (tapp (tapp (tfst (tvar (vs (vs vz)))) (tvar (vs vz)))
          (tapp (tapp (tsnd (tvar (vs (vs vz)))) (tvar (vs vz))) (tvar vz))))).

(** [mult σ = λz. λf. λy. fst z (snd z f) y]. *)
Definition mult_tm {G : ctx At} : tm G (Arr (Prod Nat_ty Nat_ty) Nat_ty) :=
  tlam (tlam (tlam
    (tapp (tapp (tfst (tvar (vs (vs vz)))) (tapp (tsnd (tvar (vs (vs vz)))) (tvar (vs vz))))
          (tvar vz)))).

(** [test0 σ = λz. λn. n (λy. snd z) (fst z)]: given a pair [<M, N>] and a
    numeral, return [M] if the numeral is zero and [N] otherwise.  Inside
    the inner [λy], the variable [z] is two binders away. *)
Definition test0_tm {G : ctx At} : tm G (Arr (Prod s s) (Arr Nat_ty s)) :=
  tlam (tlam
    (tapp (tapp (tvar vz) (tlam (tsnd (tvar (vs (vs vz)))))) (tfst (tvar (vs vz))))).

(** The numeral [2] unfolds to the expected term: [napp] computes by
    recursion on the numeral [2], so [idpath] checks the equation. *)
Lemma church_two {G : ctx At} :
  church (G := G) 2 = tlam (tlam (tapp (tvar (vs vz)) (tapp (tvar (vs vz)) (tvar vz)))).
Proof. exact: idpath. Qed.

End Iterators.

(** ** Renaming

    Substitution in the book is defined by cases, with the capture problem
    handled by a side condition and alpha conversion.  With de Bruijn
    indices the problem changes shape: when a term is moved under a
    binder, its free variables must be shifted by one, because one more
    variable now sits between them and their binders.  Shifting is a
    special case of renaming, so we define renaming first and substitution
    second, exactly as PLFA does.

    A renaming from [G] to [D] sends each variable of [G] to a variable of
    [D] of the same type.  It is a function, so it is written as a
    dependent function type, not as a new structure.

    Remark (univalent foundations).  Two renamings that agree on every
    variable are equal, by function extensionality, an axiom of UniMath
    ([Preliminaries/UnivalentFoundations.v]).  We never need it: lemmas
    about renamings are stated pointwise, and the semantic lemmas of
    [Part2/Soundness.v] use no axiom at all. *)

Section Renaming.
Context {At : UU}.

Definition ren (G D : ctx At) : UU := ∏ A, var G A → var D A.

(** To push a renaming under a binder, extend it: the new variable [vz]
    goes to [vz], and an old variable [vs x] goes to [vs] of its image.
    (PLFA calls this operation [ext]; our name for context extension is
    already [ext], so we call it [ren_ext].) *)
Definition ren_ext {G D : ctx At} (ρ : ren G D) (B : ty At) : ren (ext G B) (ext D B) :=
  var_case (P := λ A, var (ext D B) A) vz (λ A x, vs (ρ A x)).

(** Renaming a term is structural recursion on the term.  A detail of
    dependent pattern matching shows up here: the term [t] has type
    [tm G A], and in each branch of the [match] the context is a new
    variable [G1] (for [tlam], it is the context of the body minus its
    newest variable).  The renaming [ρ : ren G D] has to be seen at that
    new context, so the [match] returns a function of the renaming and is
    applied to [ρ] at the end ([end ρ]).  This "convoy pattern" is the
    price of intrinsically typed syntax; we pay it once per recursive
    definition. *)
Fixpoint rename {G D : ctx At} (ρ : ren G D) {A : ty At} (t : tm G A) {struct t} :
    tm D A :=
  match t in tm G1 A1 return ren G1 D → tm D A1 with
  | tvar x => λ ρ, tvar (ρ _ x)
  | tunit => λ _, tunit
  | tpair t u => λ ρ, tpair (rename ρ t) (rename ρ u)
  | tfst t => λ ρ, tfst (rename ρ t)
  | tsnd t => λ ρ, tsnd (rename ρ t)
  | tlam t => λ ρ, tlam (rename (ren_ext ρ _) t)
  | tapp t u => λ ρ, tapp (rename ρ t) (rename ρ u)
  end ρ.

(** Weakening adds an unused variable to the context: it is renaming by
    [vs].  On paper this is the remark "if [y ∉ FV(N)] then [N] is also a
    term in the larger context"; here it is an explicit operation. *)
Definition wk_ren {G : ctx At} {B : ty At} : ren G (ext G B) := λ A x, vs x.

Definition weaken {G : ctx At} {B A : ty At} (t : tm G A) : tm (ext G B) A :=
  rename wk_ren t.

End Renaming.

(** ** Substitution

    A substitution from [G] to [D] sends each variable of [G] to a term in
    [D]; it is the book's simultaneous substitution [[M/x] N] with all the
    variables of [G] in [x].  Pushing it under a binder ([exts], PLFA's
    name) maps [vz] to [vz] and weakens the image of every other
    variable: this weakening is what the book's side condition
    [y ∉ FV(M)] was protecting. *)

Section Substitution.
Context {At : UU}.

Definition sub (G D : ctx At) : UU := ∏ A, var G A → tm D A.

Definition exts {G D : ctx At} (σ : sub G D) (B : ty At) : sub (ext G B) (ext D B) :=
  var_case (P := λ A, tm (ext D B) A) (tvar vz) (λ A x, weaken (σ A x)).

Fixpoint subst {G D : ctx At} (σ : sub G D) {A : ty At} (t : tm G A) {struct t} :
    tm D A :=
  match t in tm G1 A1 return sub G1 D → tm D A1 with
  | tvar x => λ σ, σ _ x
  | tunit => λ _, tunit
  | tpair t u => λ σ, tpair (subst σ t) (subst σ u)
  | tfst t => λ σ, tfst (subst σ t)
  | tsnd t => λ σ, tsnd (subst σ t)
  | tlam t => λ σ, tlam (subst (exts σ _) t)
  | tapp t u => λ σ, tapp (subst σ t) (subst σ u)
  end σ.

(** Single substitution [[u/x] t], for [x] the newest variable of [t]'s
    context: [vz] goes to [u], and every other variable [vs x] goes back to
    [tvar x], one position lower, because the binder of the substituted
    variable has disappeared. *)
Definition sub1 {G : ctx At} {B : ty At} (u : tm G B) : sub (ext G B) G :=
  var_case (P := λ A, tm G A) u (λ A x, tvar x).

Definition subst1 {G : ctx At} {A B : ty At} (u : tm G B) (t : tm (ext G B) A) : tm G A :=
  subst (sub1 u) t.

End Substitution.

(** Substitution computes.  Applying [succ σ] to [0σ] and contracting the
    outer redex gives, by computation alone, the term the book writes as
    [λx. λy. x (0σ x y)]: the numeral [0σ], which was closed, has been
    carried under two binders by two weakenings, which leave it unchanged
    because it has no free variables. *)

Lemma subst1_succ_zero {At : UU} (s : ty At) {G : ctx At} :
  subst1 (church s 0) (tlam (tlam (tapp (tvar (vs vz))
      (tapp (tapp (tvar (vs (vs vz))) (tvar (vs vz))) (tvar vz)))))
  = tlam (tlam (tapp (tvar (vs vz))
      (tapp (tapp (church s (G := ext (ext G _) _) 0) (tvar (vs vz))) (tvar vz)))).
Proof. exact: idpath. Qed.

(** ** The equational theory: beta, eta, and congruence

    The book takes as equality of terms the least congruence containing
    the axioms [(α)], [(→β)], [(→η)], [(×β1)], [(×β2)] and [(×η)].  With
    de Bruijn terms, [(α)] is not needed: terms that differ only in the
    names of bound variables are already the same term.  The other axioms
    become constructors of an inductive family [conv t u], "[t] and [u] are
    convertible", together with reflexivity, symmetry, transitivity, and one
    congruence rule per term former.  The congruence rule for [tlam] is the
    rule called [(ξ)] in §8.7: equal bodies give equal abstractions.

    Two side conditions disappear in the translation.

    - [(→β)] [(λx:A.M) N = [N/x] M] uses our [subst1], which needs no
      freshness condition: de Bruijn substitution cannot capture.
    - [(→η)] [λx:A.(M x) = M], if [x ∉ FV(M)].  "[x] is not free in [M]"
      means that [M] lives in the shorter context and is weakened to be
      applied to the newest variable: [tlam (tapp (weaken t) (tvar vz))].

    For the unit type we add [(tη)]: every term of type [Unit] is
    convertible to [tunit].

    The book also gives the reduction relation obtained by orienting the
    axioms from left to right, the operational semantics of the calculus.
    We do not need it: soundness is a statement about the equational
    theory, and reduction is contained in it.

    Remark (univalent foundations).  [conv t u] is a type of derivations,
    not a proposition: two different derivations of the same conversion
    are different elements.  The relation "[t] and [u] are convertible" in
    the book's sense is its propositional truncation [∥ conv t u ∥], the
    proposition "there is a derivation", which forgets which one
    ([Preliminaries/UnivalentFoundations.v]).  Nothing is lost by
    working with the untruncated family, because every consequence we draw
    from a conversion is an equation between arrows, a proposition, and a
    proof of a proposition can be extracted from the truncation (an
    exercise in [Part2/Soundness.v] does it). *)

Section Conversion.
Context {At : UU}.

Inductive conv : ∏ (G : ctx At) (A : ty At), tm G A → tm G A → UU :=
  | conv_refl : ∏ G A (t : tm G A), conv G A t t
  | conv_sym : ∏ G A (t u : tm G A), conv G A t u → conv G A u t
  | conv_trans : ∏ G A (t u v : tm G A), conv G A t u → conv G A u v → conv G A t v
  | conv_pair : ∏ G A B (t t' : tm G A) (u u' : tm G B),
      conv G A t t' → conv G B u u' → conv G (Prod A B) (tpair t u) (tpair t' u')
  | conv_fst : ∏ G A B (t t' : tm G (Prod A B)),
      conv G (Prod A B) t t' → conv G A (tfst t) (tfst t')
  | conv_snd : ∏ G A B (t t' : tm G (Prod A B)),
      conv G (Prod A B) t t' → conv G B (tsnd t) (tsnd t')
  | conv_lam : ∏ G A B (t t' : tm (ext G A) B),
      conv (ext G A) B t t' → conv G (Arr A B) (tlam t) (tlam t')
  | conv_app : ∏ G A B (t t' : tm G (Arr A B)) (u u' : tm G A),
      conv G (Arr A B) t t' → conv G A u u' → conv G B (tapp t u) (tapp t' u')
  | conv_beta : ∏ G A B (t : tm (ext G A) B) (u : tm G A),
      conv G B (tapp (tlam t) u) (subst1 u t)
  | conv_beta_fst : ∏ G A B (t : tm G A) (u : tm G B), conv G A (tfst (tpair t u)) t
  | conv_beta_snd : ∏ G A B (t : tm G A) (u : tm G B), conv G B (tsnd (tpair t u)) u
  | conv_eta : ∏ G A B (t : tm G (Arr A B)),
      conv G (Arr A B) (tlam (tapp (weaken t) (tvar vz))) t
  | conv_eta_pair : ∏ G A B (t : tm G (Prod A B)),
      conv G (Prod A B) (tpair (tfst t) (tsnd t)) t
  | conv_eta_unit : ∏ G (t : tm G Unit), conv G Unit t tunit.

End Conversion.

Arguments conv {At G A} _ _.
Arguments conv_refl {At G A} _.
Arguments conv_sym {At G A t u} _.
Arguments conv_trans {At G A t u v} _ _.
Arguments conv_pair {At G A B t t' u u'} _ _.
Arguments conv_fst {At G A B t t'} _.
Arguments conv_snd {At G A B t t'} _.
Arguments conv_lam {At G A B t t'} _.
Arguments conv_app {At G A B t t' u u'} _ _.
Arguments conv_beta {At G A B} _ _.
Arguments conv_beta_fst {At G A B} _ _.
Arguments conv_beta_snd {At G A B} _ _.
Arguments conv_eta {At G A B} _.
Arguments conv_eta_pair {At G A B} _.
Arguments conv_eta_unit {At G} _.

(** *** Example: [succ σ 0σ = 1σ]

    The book's first computation.  Each step of the paper calculation is
    one constructor: [conv_trans] chains steps, [conv_beta] contracts a
    redex, and the congruence rules [conv_lam] and [conv_app] go under
    binders and into applications.

    One SSReflect idiom is new here.  [apply: conv_trans] leaves two
    goals, the first step and the rest; [first exact: conv_beta] closes
    the first and keeps us in the second.  Rocq accepts [conv_beta] for a
    goal whose right-hand side is still to be found because [apply:]
    unifies up to computation: [subst1] is unfolded as far as needed. *)

Lemma succ_zero_conv {At : UU} (s : ty At) {G : ctx At} :
  conv (tapp (succ_tm s) (church s 0)) (church s (G := G) 1).
Proof.
apply: conv_trans; first exact: conv_beta.
apply: conv_lam; apply: conv_lam.
apply: conv_app; first exact: conv_refl.
(* the remaining goal: [0σ x y] is convertible to [y] *)
apply: conv_trans.
{ apply: conv_app; [exact: conv_beta | exact: conv_refl]. }
apply: conv_trans; first exact: conv_beta.
exact: conv_refl.
Qed.

(** The key step is the second [conv_trans]: the inner redex [0σ x] sits
    in function position, so [conv_app] with [conv_beta] on the left
    contracts it while leaving the argument [y] alone. *)

(** ** Definition 8.7.5: the categorical interpretation

    Let [C] be a CCC and [I] a map from atomic types to objects.  The book
    interprets

    - a type by an object: atoms by [I], [σ → τ] by the exponent [τ^σ],
      [σ × τ] by the product;
    - a term [M] of type [σ] with free variables among
      [x1:σ1, ..., xn:σn] by an arrow [t × A1 × ... × An → A], where the
      [Ai] interpret the [σi] and [A] interprets [σ]: variables are
      projections, application is [eval ∘ <M, N>], abstraction is [Λ],
      pairs are pairing, [fst] and [snd] are composition with the
      projections.

    In UniMath a CCC is not a property of [C] but three pieces of chosen
    structure: [T : Terminal C], [P : BinProducts C] and
    [E : Exponentials P] ([Part1/Exponentials.v]).  The interpretation is
    a function of these choices.  Since our syntax is not UniMath's, the
    interpretation is a notion we add, written with UniMath's operations
    [TerminalArrow], [BinProductArrow], [BinProductPr1], [BinProductPr2],
    [exp_lam] and [exp_eval].

    Remark (univalent foundations).  The book says "a CCC" and then uses
    [Λ], [eval] and the projections as if they were given; the property
    "has a terminal object, products and exponents" gives them only up to
    isomorphism.  The chosen form is what makes the interpretation a
    function at all.  In a univalent category the two readings carry the
    same information: there, isomorphic objects are equal, so the type of
    terminal objects (and likewise of products, and of exponentials) is a
    proposition, and mere existence determines the structure.  [HSET] is
    univalent, but we still pass the structure explicitly: it is what
    [sem_tm] computes with.

    *** The order of the context

    The book reads [x1:σ1, ..., xn:σn] as [t × A1 × ... × An], with the
    newest variable on the right.  UniMath's exponentials put the argument
    on the left: [exp_eval (E a) b : a × b^a → b], and [exp_lam] turns an
    arrow [a × c → b] into [c → b^a] ([Part1/Exponentials.v]).  To
    interpret [λx:A. M] with [exp_lam] and no reshuffling, the meaning of
    [M] must be an arrow out of [A × (meaning of the context)].  So we put
    the newest variable on the left:

    - the empty context means [T];
    - the context [G, x:A] means [A × G].

    The context [x1:σ1, ..., xn:σn] is therefore
    [An × (... × (A1 × T))].  The newest variable is the first projection,
    the one before it is the second projection followed by the first, and
    so on.  The price is that application reads [exp_eval ∘ <N, M>], the
    argument first. *)

Section Semantics.
Context {At : UU} {C : category}.
Context (T : Terminal C) (P : BinProducts C) (E : Exponentials P).
Context (I : At → C).

Fixpoint sem_ty (A : ty At) : C :=
  match A with
  | Atom x => I x
  | Unit => T
  | Prod A B => P (sem_ty A) (sem_ty B)
  | Arr A B => exp (E (sem_ty A)) (sem_ty B)
  end.

Fixpoint sem_ctx (G : ctx At) : C :=
  match G with
  | emp => T
  | ext G A => P (sem_ty A) (sem_ctx G)
  end.

(** A variable is a projection: [vz] is the first projection, and [vs x]
    is the second projection followed by the meaning of [x] in the
    shorter context.  Here no convoy is needed: Rocq infers the return
    type of the [match] from the declared type, which mentions the indices
    only through [sem_ctx] and [sem_ty]. *)
Fixpoint sem_var {G : ctx At} {A : ty At} (x : var G A) : sem_ctx G --> sem_ty A :=
  match x with
  | vz => BinProductPr1 C _
  | vs x => BinProductPr2 C _ · sem_var x
  end.

(** The clauses for terms follow the book's list, with the argument of
    application on the left of the pair. *)
Fixpoint sem_tm {G : ctx At} {A : ty At} (t : tm G A) : sem_ctx G --> sem_ty A :=
  match t with
  | tvar x => sem_var x
  | tunit => TerminalArrow T _
  | tpair t u => BinProductArrow C _ (sem_tm t) (sem_tm u)
  | tfst t => sem_tm t · BinProductPr1 C _
  | tsnd t => sem_tm t · BinProductPr2 C _
  | tlam t => exp_lam (E _) (sem_tm t)
  | tapp t u => BinProductArrow C _ (sem_tm u) (sem_tm t) · exp_eval (E _) _
  end.

(** Each clause unfolds by computation, so the book's equations are
    definitional.  Two of them, in the book's notation
    ([[MN] = eval ∘ <[M], [N]>] and [[λx.M] = Λ([M])]) read: *)

Lemma sem_tapp_book {G : ctx At} {A B : ty At} (t : tm G (Arr A B)) (u : tm G A) :
  sem_tm (tapp t u) = exp_eval (E _) _ ∘ BinProductArrow C _ (sem_tm u) (sem_tm t).
Proof. exact: idpath. Qed.

Lemma sem_tlam_book {G : ctx At} {A B : ty At} (t : tm (ext G A) B) :
  sem_tm (tlam t) = exp_lam (E _) (sem_tm t).
Proof. exact: idpath. Qed.

(** Two closed combinators in an arbitrary CCC.  The identity
    [λx. x] means the transpose of the first projection
    [A × T → A]; the constant combinator [K = λx. λy. x] means a double
    transpose of "second projection, then first projection", which picks
    [x] out of [B × (A × T)]. *)

Lemma sem_identity {A : ty At} :
  sem_tm (tlam (G := emp) (tvar vz)) = exp_lam (E (sem_ty A)) (BinProductPr1 C _).
Proof. exact: idpath. Qed.

Lemma sem_K {A B : ty At} :
  sem_tm (G := emp) (A := Arr A (Arr B A)) (tlam (tlam (tvar (vs vz))))
  = exp_lam (E _) (exp_lam (E _) (BinProductPr2 C _ · BinProductPr1 C _)).
Proof. exact: idpath. Qed.

End Semantics.

(** ** Examples in the category of sets

    In [HSET] everything computes.  The terminal object is [unit], the
    product of two sets is their Cartesian product, and the exponential is
    the set of functions, with [exp_lam] currying and [exp_eval] applying.
    All of these are defined in UniMath by transparent terms (a
    [Definition], or a proof ending in [Defined]), so [sem_tm] applied to a
    concrete term reduces to an ordinary function, and equations about it
    are often proved by [idpath].

    Remark (univalent foundations).  The objects of [HSET] are [hSet]s:
    types together with a proof that they are sets.  This is what makes
    [HSET] a category in UniMath's sense (its arrows form sets).  The
    universe [UU] of all types is only a precategory, so it could not
    serve as a model here.  We interpret the one atomic type by a set
    [X : hSet]. *)

Section ExamplesHSET.
Context (X : hSet).

Let I (_ : unit) : HSET := X.
Let o : ty unit := Atom tt.

Definition semH {G : ctx unit} {A : ty unit} (t : tm G A) :=
  sem_tm TerminalHSET BinProductsHSET Exponentials_HSET I t.

(** The example of the spine: [λp. <snd p, fst p>] means swapping. *)

Definition swap_tm : tm emp (Arr (Prod o o) (Prod o o)) :=
  tlam (tpair (tsnd (tvar vz)) (tfst (tvar vz))).

Definition swap_sem : HSET⟦TerminalHSET, _⟧ := semH swap_tm.

Lemma swap_sem_computes (p : X × X) : swap_sem tt p = (pr2 p ,, pr1 p).
Proof. exact: idpath. Qed.

(** Iterators mean iteration.  An element of the context object of
    [G] is a tuple of values, newest first; [semH t γ] is the value of [t]
    in the environment [γ].  The meaning of [napp n f y] is UniMath's
    [iteration] of the meaning of [f], applied to the meaning of [y].

    In the statement, [pr1hSet X] is the underlying type of the set [X].
    The annotation [(T := pr1hSet X)] fixes the implicit type argument of
    [iteration]: the type of [semH f γ] is a function type [X → X] only
    after computation, and Rocq does not compute types when it guesses
    implicit arguments. *)

Lemma semH_napp {G : ctx unit} (n : nat) (f : tm G (Arr o o)) (y : tm G o)
    (γ : pr1hSet (sem_ctx TerminalHSET BinProductsHSET Exponentials_HSET I G)) :
  semH (napp o n f y) γ = iteration (T := pr1hSet X) (semH f γ) n (semH y γ).
Proof.
elim: n => [|n IH] //=.
by rewrite -IH.
Qed.

(** [elim: n => [|n IH]] is induction on [n], with the hypothesis for the
    successor case named [IH].  The switch [//=] then simplifies both
    goals by computation and closes those that have become trivial: the
    base case is [y]'s meaning on both sides.  In the successor case both
    sides have become the meaning of [f] applied to something, and
    [rewrite -IH] (right to left) turns the [iteration] on the right into
    the meaning of [napp o n f y], after which the two sides agree. *)

(** Consequently the numeral [n] means the functional
    [λ f y, f (f (... (f y)))]. *)
Lemma semH_church (n : nat) (f : pr1hSet X → pr1hSet X) (y : pr1hSet X) :
  semH (church o (G := emp) n) tt f y = iteration f n y.
Proof. exact: (semH_napp (G := ext (ext emp (Arr o o)) o) n _ _ (y ,, f ,, tt)). Qed.

(** And [succ σ] means "one more application", for every [n]. *)
Lemma semH_succ (n : nat) (f : pr1hSet X → pr1hSet X) (y : pr1hSet X) :
  semH (tapp (succ_tm o) (church o (G := emp) n)) tt f y
  = semH (church o (G := emp) (S n)) tt f y.
Proof.
rewrite semH_church.
exact: (maponpaths f (semH_church n f y)).
Qed.

(** The [rewrite] acts on the right-hand side only, turning it into
    [iteration f (S n) y], which computes to [f (iteration f n y)].  The
    left-hand side computes to [f] applied to the meaning of [n σ f y]; so
    applying [f] to both sides of [semH_church] ([maponpaths f]) gives the
    goal up to computation, and [exact:] accepts it. *)

End ExamplesHSET.

(** ** 8.3 Formulae as types: the Curry-Howard correspondence

    Section 8.3 of the book reads the calculus as a logic.  We record the
    correspondence in prose; the sequent calculus itself, with its
    structural rules and cut elimination (§8.3 to §8.6), is the subject
    of a later chapter.

    - Propositions are types.  An atomic proposition is an atomic type,
      the conjunction [A ∧ B] is the product [A × B], the implication
      [A ⊃ B] is the arrow [A → B], and truth is [Unit].  This is the
      "positive" fragment of intuitionistic logic: conjunction and
      implication, without disjunction, falsity or negation.
    - Proofs are terms.  A term [M : B] in context [x1:A1, ..., xn:An] is a
      proof of [B] from the hypotheses [A1, ..., An]; the variables are
      "generic proofs" of the hypotheses.  The book's sequent
      [x1:A1, ..., xn:An ⊢ M : B] is our [M : tm G B], with [G] the list
      [A1, ..., An].
    - Each rule of natural deduction is a term former.  Implication
      introduction (assume [A], prove [B], conclude [A ⊃ B]) is [tlam];
      implication elimination (modus ponens) is [tapp]; conjunction
      introduction and the two eliminations are [tpair], [tfst], [tsnd].
    - Normalization of proofs is reduction of terms.  A proof that
      introduces a connective and immediately eliminates it (a "detour")
      is a beta-redex, and removing the detour is beta reduction.  The
      eta rules say that a proof of [A ⊃ B] or [A ∧ B] can always be put in
      introduced form.

    Because [Inductive] families are themselves types, the correspondence
    is also visible in this file: [var G A] is the statement "[A] is one of
    the hypotheses [G]" and its elements are proofs of it; [tm G A] is
    the type of natural-deduction proofs of [A] from [G].

    Why a CCC is at once a model of both.  The interpretation [sem_tm]
    sends a proof of [B] from [A1, ..., An] to an arrow
    [An × ... × A1 × T → B].  Read on the logical side, an arrow
    [a --> b] in a CCC is "a proof of [b] from [a]", products are
    conjunctions, exponentials are implications, and the terminal object
    is truth: the universal properties are exactly the introduction and
    elimination rules, with the beta and eta laws of Part I as the
    equations between proofs.  In a CCC that is a preorder (a Heyting
    algebra without joins, such as the open sets of a space) all proofs of
    the same sequent are identified and one recovers provability; in
    [HSET] the meaning of a proof is a function that transforms evidence
    for the hypotheses into evidence for the conclusion, which is the
    Brouwer-Heyting-Kolmogorov reading.  Soundness of the interpretation,
    proved in [Part2/Soundness.v], says that convertible proofs have the
    same meaning. *)

(** ** Summary

    - The simply typed calculus with unit, products and arrows, as
      intrinsically typed de Bruijn terms: [ty], [ctx], [var], [tm].
    - The eliminator [var_ext_rect] (and its non-dependent form
      [var_case]) for variables of an extended context.
    - Example programs from §8.2: [church], [succ_tm], [add_tm], [mult_tm],
      [test0_tm].
    - Renaming [rename], weakening [weaken], substitution [subst] and
      single substitution [subst1], in the style of PLFA.
    - The equational theory [conv] of §8.2, with the worked example
      [succ_zero_conv].
    - The interpretation [sem_ty], [sem_ctx], [sem_var], [sem_tm] of
      Definition 8.7.5 in any CCC, with the newest variable on the left.
    - Computations in [HSET]: [swap_sem_computes], [semH_church],
      [semH_succ].

    ** UniMath pointers

    - [CategoryTheory/Exponentials.v]: [exp_lam], [exp_eval], and the laws
      [exp_beta], [exp_eta], [exp_lam_natural] used in the next chapter.
    - [CategoryTheory/Categories/HSET/Structures.v]: [Exponentials_HSET].
    - [SubstitutionSystems/STLC_alt.v]: the simply typed calculus as the
      initial algebra of a multisorted signature, UniMath's own approach to
      typed syntax.
    - [AlgebraicTheories/LambdaCalculus.v]: the untyped calculus,
      axiomatized; chapter 9 of the book uses it. *)

(** ** Exercises *)

(** **** Exercise: [sem_church_zero] (recommended)

    Predict, before reading the right-hand side, the meaning of the
    numeral [0σ = λx. λy. y] in an arbitrary CCC, and check it.  Which
    projection picks [y] out of the context object of [ext (ext emp _) _]? *)

Lemma sem_church_zero {At : UU} {C : category} (T : Terminal C) (P : BinProducts C)
    (E : Exponentials P) (I : At → C) (s : ty At) :
  sem_tm T P E I (church s (G := emp) 0)
  = exp_lam (E _) (exp_lam (E _) (BinProductPr1 C _)).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [add_one_one_conv] (practice)

    The book's computation [addσ <1σ, 1σ> = 2σ], as a conversion.  Follow
    the book's chain of equalities; each step is a [conv_beta],
    [conv_beta_fst] or [conv_beta_snd] under some congruence rules. *)

Lemma add_one_one_conv {At : UU} (s : ty At) {G : ctx At} :
  conv (tapp (add_tm s) (tpair (church s 1) (church s 1))) (church s (G := G) 2).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [semH_add] (recommended)

    In [HSET], [addσ] adds.  You will need a lemma saying that
    [iteration f (m + n) y = iteration f m (iteration f n y)], proved by
    induction on [m] (UniMath's [m + n] computes by recursion on [m]). *)

Lemma semH_add (X : hSet) (m n : nat) (f : pr1hSet X → pr1hSet X) (y : pr1hSet X) :
  semH X (tapp (add_tm (Atom tt)) (tpair (church _ m) (church _ (G := emp) n))) tt f y
  = iteration f (m + n) y.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [semH_test0] (practice)

    In [HSET], [test0σ] returns the first component of the pair on the
    numeral [0] and the second on every successor.  State both cases as
    one lemma about the closed term [test0_tm] applied to meanings. *)

Lemma semH_test0 (X : hSet) (a b : pr1hSet X) (n : nat) :
  semH X (test0_tm (Atom tt) (G := emp)) tt (a ,, b) (semH X (church (Atom tt) (G := emp) 0) tt) = a
  × semH X (test0_tm (Atom tt) (G := emp)) tt (a ,, b)
      (semH X (church (Atom tt) (G := emp) (S n)) tt) = b.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [rename_ext] (practice)

    Renaming respects pointwise equality of renamings.  Proceed by
    induction on [t], generalizing [D], [ρ] and [ρ'].  The case [tlam]
    needs the hypothesis for [ren_ext ρ] and [ren_ext ρ']: prove it with
    [apply: var_ext_rect]. *)

Lemma rename_ext {At : UU} {G D : ctx At} (ρ ρ' : ren G D)
    (e : ∏ A (x : var G A), ρ A x = ρ' A x) {A : ty At} (t : tm G A) :
  rename ρ t = rename ρ' t.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [rename_id] (recommended)

    Renaming by the identity does nothing.  The proof is by induction on
    [t]; in the case [tlam], [ren_ext] of the identity is not the identity
    by computation, only pointwise, so use the previous exercise
    [rename_ext] together with [apply: var_ext_rect]. *)

Lemma rename_id {At : UU} {G : ctx At} {A : ty At} (t : tm G A) :
  rename (λ B x, x) t = t.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [church_succ_conv] (stretch)

    Generalize [succ_zero_conv] to every numeral.  You will need to know
    what renaming and single substitution do to [napp n f y] and to
    [church n]: both commute with them, by induction on [n]. *)

Lemma church_succ_conv {At : UU} (s : ty At) {G : ctx At} (n : nat) :
  conv (tapp (succ_tm s) (church s n)) (church s (G := G) (S n)).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [isaset_ty] (stretch)

    Types form a set when atoms have decidable equality.  Prove that
    [ty At] has decidable equality and use [isasetifdeceq].  You cannot use
    [discriminate] or [injection] (they are about Rocq's [eq]); instead,
    separate constructors and extract components with functions out of
    [ty At], transported along the path by [maponpaths]. *)

Lemma isaset_ty {At : UU} (dA : isdeceq At) : isaset (ty At).
Proof.
(* FILL IN HERE *)
Admitted.
