(** * Syntax: first-order logic with fixed points

    Start reading the fixed-point logic tutorial here. It needs the
    first file of the μ-calculus tutorial, [ModalMuCalculus.FixedPoints],
    for least and greatest fixed points of monotone operators on sets.

    ** What first-order logic cannot say

    Take a structure with one binary relation [E], a directed graph.
    "There is an [E]-path from [u] to [v]" is not expressible by a
    first-order formula, while paths can be as long as we like. Over
    arbitrary structures this follows from the compactness theorem. Over
    finite structures it follows from Ehrenfeucht–Fraïssé games or from
    Gaifman's locality theorem. (Quantifier depth alone does not confine
    a formula to a neighbourhood of [u] and [v]: the depth-one sentence
    [∃z. E(z, z)] sees a loop anywhere in the graph. Gaifman's theorem
    says what locality does hold.)

    Yet the path relation has a short _inductive definition_. It is the
    least relation [R] such that

<<
      R(x, y)   ⟸   E(x, y)  ∨  ∃z. E(x, z) ∧ R(z, y)
>>

    _Least fixed-point logic_, FO(LFP), adds exactly this to first-order
    logic. If [φ(R, y₁, …, yₖ)] is a formula with a free [k]-ary relation
    variable [R], then

<<
      [lfp_{R, y₁…yₖ} φ](x₁, …, xₖ)
>>

    is a formula. It says that the tuple [(x₁, …, xₖ)] is in the least
    relation [R] with [φ(R, ȳ) ⟺ R(ȳ)]. The transitive closure of [E] is

<<
      TC(u, v)  :=  [lfp_{R, x y}  E(x, y) ∨ ∃z. E(x, z) ∧ R(z, y)](u, v)
>>

    The least fixed point exists by the Knaster–Tarski theorem, provided
    that [φ] is _monotone_ in [R]. We make sure of this syntactically.
    Formulas are in _negation normal form_: negation is applied only to
    atomic formulas [p(x̄)] and [x = y], never to a relation variable.
    So every relation variable occurs _positively_, and the semantics
    ([Semantics.v]) proves that every formula is monotone in it. The
    negation of a formula without free relation variables is still
    definable, by De Morgan's laws ([neg] below), with the greatest fixed
    point [gfp] as the dual of [lfp]. A free relation variable cannot be
    negated in the same environment: by monotonicity no formula denotes
    the complement of an arbitrary [R].

    ** Why this logic matters

    Fixed-point logic was studied by Moschovakis (1974) for inductive
    definability over arbitrary structures. Immerman (1982) and Vardi
    (1982) proved that on _finite ordered_ structures, FO(LFP) defines
    exactly the properties that can be decided in polynomial time. This is
    one of the central results of descriptive complexity theory: a
    complexity class is described by a logic, with no machines in sight.
    One direction is easy to see for a fixed formula. On a finite
    structure with [n] elements, the iteration for a [k]-ary least fixed
    point grows strictly until it stops, so it stops after at most [nᵏ]
    rounds. Each round evaluates the body with the current candidate
    relation. The body may itself contain fixed points, so its cost is
    bounded by induction on the formula; for a fixed formula this gives
    a polynomial in [n]. (Combined complexity, with the formula part of
    the input, is a different question.) We do not formalize these
    results.

    ** Why there is no proof system here

    The earlier tutorials pair a calculus [⊢] with a semantics [⊨] and
    prove completeness. Here this is impossible. With a least fixed
    point, one sentence can say "every element is reached from [0] by
    finitely many successor steps". Together with a few first-order
    axioms, it describes the natural numbers with [0], successor,
    addition and multiplication up to isomorphism. Then an arithmetic
    sentence [ψ] is true exactly when "axioms → [ψ]" is valid. Truth in
    arithmetic is not recursively enumerable (Gödel, Tarski), so neither
    are the valid sentences of FO(LFP), and no effective calculus proves
    exactly the valid formulas. The tutorial therefore studies
    _semantics_ and _expressiveness_ only.

    The files are meant to be read in order:

    - [Syntax.v] (this file): formulas, negation and renaming;
    - [Semantics.v]: structures, the satisfaction relation, monotonicity,
      the fixed-point rules, and negation duality;
    - [Examples.v]: transitive closure, the well-founded part of a
      relation, infinite paths, and the stages of an induction;
    - [MuTranslation.v]: the modal μ-calculus is the fragment of FO(LFP)
      reached by its standard translation.

    ** Two sorts of de Bruijn indices

    As in [ClassicalFirstOrderLogic], a variable is a number: the number
    of binders between it and its own binder. There are two sorts of
    variables, and each has its own indices.

    - _Individual variables_ range over elements. [∀'] and [∃'] bind the
      individual variable [0].
    - _Relation variables_ range over relations. Only [lfp] and [gfp]
      bind them.

    The fixed-point operator binds both sorts at once: one relation
    variable [R] and [k] individual variables [y₁ … yₖ]. We write

<<
      [lfp_{R, y₁…yₖ} φ](x₁, …, xₖ)      as      lfp[k] φ ⟨[x₁; …; xₖ]⟩
>>

    Inside [φ]:

    - relation variable [0] is the new relation [R], and relation
      variable [r+1] is the outer relation variable [r];
    - individual variables [0, …, k-1] are the parameters [y₁, …, yₖ],
      and individual variable [k+i] is the outer individual variable [i].

    The arguments [x₁ … xₖ] are outside the binder, in the outer scope.
    For instance, with [E] the relation symbol [0], the formula [TC(u,v)]
    with [u] and [v] the free variables [0] and [1] becomes

<<
      lfp[2] (E⟨[0; 1]⟩ ∨ ∃' (E⟨[1; 0]⟩ ∧ $0⟨[0; 2]⟩)) ⟨[0; 1]⟩
>>

    Here [x], [y] are [0], [1] inside the fixed point. Under [∃'], the new
    [z] is [0], so [x], [y] become [1], [2]. The atom [$0⟨[0; 2]⟩] is
    [R(z, y)]. *)

From stdpp Require Export prelude.

(** ** Formulas

    Relation symbols [p] and relation variables [r] are applied to a list
    of individual variables. As in [ClassicalFirstOrderLogic], there is no
    arity discipline: any symbol takes any number of arguments. There are
    no function symbols, so the arguments are variables, not terms. This
    is the usual setting of descriptive complexity, where structures are
    relational.

    There is no implication and no general negation. For formulas with no
    free relation variables both are definable with [neg] below. For an
    open formula, [neg] is negation only after the relation variables are
    complemented ([Semantics.den_neg]). Only the atoms [p(x̄)] and [x = y]
    have negated forms. The missing case [¬R(x̄)] for a relation variable
    is the positivity condition. *)
Inductive form : Type :=
| FPred (p : nat) (xs : list nat)          (* p(x₁, …, xₙ)                      *)
| FNPred (p : nat) (xs : list nat)         (* ¬p(x₁, …, xₙ)                     *)
| FEq (x y : nat)                          (* x = y                              *)
| FNEq (x y : nat)                         (* x ≠ y                              *)
| FRVar (r : nat) (xs : list nat)          (* R(x₁, …, xₙ)  for relation var r  *)
| FTop                                     (* ⊤                                  *)
| FBot                                     (* ⊥                                  *)
| FAnd (φ ψ : form)                        (* φ ∧ ψ                              *)
| FOr (φ ψ : form)                         (* φ ∨ ψ                              *)
| FAll (φ : form)                          (* ∀x. φ      binds individual var 0  *)
| FEx (φ : form)                           (* ∃x. φ      binds individual var 0  *)
| FLfp (k : nat) (φ : form) (xs : list nat)  (* [lfp_{R,y₁…yₖ} φ](x̄)           *)
| FGfp (k : nat) (φ : form) (xs : list nat). (* [gfp_{R,y₁…yₖ} φ](x̄)           *)

(** ** Notations

    The notations live in [fpl_scope], bound to [form].

<<
      notation              meaning
      p⟨[x; y]⟩             relation symbol p applied to x, y
      ∼p⟨[x; y]⟩            its negation
      x ≐ y,  x ≭ y         equality and disequality of individual variables
      $r⟨[x; y]⟩            relation variable r applied to x, y
      ⊤  ⊥  ∧  ∨            as usual
      ∀' φ,  ∃' φ           quantifiers, binding individual variable 0
      lfp[k] φ ⟨xs⟩         [lfp_{R,y₁…yₖ} φ](xs)
      gfp[k] φ ⟨xs⟩         [gfp_{R,y₁…yₖ} φ](xs)
>>

    The quantifiers bind more tightly than [∧] and [∨], so [∀' φ ∧ ψ]
    is [(∀' φ) ∧ ψ]. The body of a fixed point must be in parentheses
    unless it is [⊤], [⊥] or a single identifier. Even an atom needs
    them: write [lfp[k] ($0⟨[0]⟩) ⟨xs⟩] and [lfp[k] (φ ∨ ψ) ⟨xs⟩]. We avoid
    [≠] for disequality, because stdpp uses it for Rocq's own
    disequality.

    The classical propositional tutorial has a prefix [∼ x] for the
    algebraic pseudo-complement. In a file that imports it (directly or
    through classical first-order logic) together with this library,
    the parser reads [∼p⟨xs⟩] with that notation and rejects it. Write
    [FNPred p xs] there instead. *)
Declare Scope fpl_scope.
Delimit Scope fpl_scope with fpl.
Bind Scope fpl_scope with form.

Notation "p ⟨ xs ⟩" := (FPred p xs)
  (at level 1, no associativity, format "p ⟨ xs ⟩") : fpl_scope.
Notation "∼ p ⟨ xs ⟩" := (FNPred p xs)
  (at level 1, p at level 0, no associativity, format "∼ p ⟨ xs ⟩") : fpl_scope.
Notation "x ≐ y" := (FEq x y) (at level 70, no associativity) : fpl_scope.
Notation "x ≭ y" := (FNEq x y) (at level 70, no associativity) : fpl_scope.
Notation "$ r ⟨ xs ⟩" := (FRVar r xs)
  (at level 1, r at level 0, no associativity, format "$ r ⟨ xs ⟩") : fpl_scope.
Notation "⊤" := FTop : fpl_scope.
Notation "⊥" := FBot : fpl_scope.
Infix "∧" := FAnd : fpl_scope.
Infix "∨" := FOr : fpl_scope.
Notation "∀' φ" := (FAll φ) (at level 75, right associativity, format "∀'  φ") : fpl_scope.
Notation "∃' φ" := (FEx φ) (at level 75, right associativity, format "∃'  φ") : fpl_scope.
Notation "'lfp[' k ] φ ⟨ xs ⟩" := (FLfp k φ xs)
  (at level 1, φ at level 0, format "lfp[ k ]  φ  ⟨ xs ⟩") : fpl_scope.
Notation "'gfp[' k ] φ ⟨ xs ⟩" := (FGfp k φ xs)
  (at level 1, φ at level 0, format "gfp[ k ]  φ  ⟨ xs ⟩") : fpl_scope.

Local Open Scope fpl_scope.

(** The transitive closure formula of the introduction, with [E] the
    relation symbol [0] and [u], [v] the free variables [0], [1]. The
    parser reads it as intended: *)
Example tc_formula_parses :
  lfp[2] (0⟨[0; 1]⟩ ∨ ∃' (0⟨[1; 0]⟩ ∧ $0⟨[0; 2]⟩)) ⟨[0; 1]⟩
  = FLfp 2 (FOr (FPred 0 [0; 1]) (FEx (FAnd (FPred 0 [1; 0]) (FRVar 0 [0; 2])))) [0; 1].
Proof. reflexivity. Qed.

(** The quantifier binds tighter than [∨], and [∧] tighter than [∨]. *)
Example precedence_parses :
  (∀' ∼0⟨[0; 1]⟩ ∨ 1 ≭ 2 ∧ ⊤) = FOr (FAll (FNPred 0 [0; 1])) (FAnd (FNEq 1 2) FTop).
Proof. reflexivity. Qed.

(** ** Negation

    The negation of a formula pushes [¬] down to the atoms with De
    Morgan's laws. Quantifiers swap, and so do the two fixed points:

<<
      ¬ [lfp_{R,ȳ} φ](x̄)   ≡   [gfp_{R,ȳ} ¬φ[¬R/R]](x̄)
>>

    The substitution [¬R/R] would put a negation in front of [R]. It
    cancels the negation that [neg] would push onto [R] itself. So [neg]
    leaves relation variables alone. In the semantics, [neg φ] is the
    negation of [φ] _once every relation variable is complemented_
    ([Semantics.den_neg]). For a formula with no free relation variables
    this is plain negation. *)
Fixpoint neg (φ : form) : form :=
  match φ with
  | p⟨xs⟩ => ∼p⟨xs⟩
  | ∼p⟨xs⟩ => p⟨xs⟩
  | x ≐ y => x ≭ y
  | x ≭ y => x ≐ y
  | $r⟨xs⟩ => $r⟨xs⟩
  | ⊤ => ⊥
  | ⊥ => ⊤
  | φ ∧ ψ => neg φ ∨ neg ψ
  | φ ∨ ψ => neg φ ∧ neg ψ
  | ∀' φ => ∃' neg φ
  | ∃' φ => ∀' neg φ
  | lfp[k] φ ⟨xs⟩ => gfp[k] (neg φ) ⟨xs⟩
  | gfp[k] φ ⟨xs⟩ => lfp[k] (neg φ) ⟨xs⟩
  end.

(** Negation is an involution, already as an operation on syntax. *)
Lemma neg_involutive φ : neg (neg φ) = φ.
Proof. induction φ; cbn; congruence. Qed.

(** ** Renaming individual variables

    A _renaming_ [ξ : nat → nat] sends each individual variable to
    another one. Applying it to a formula has to respect binders. Under a
    binder of [k] individual variables, the bound variables [0 … k-1]
    stay put and a free variable [k+i] becomes [k + ξ i]. This is
    [upn k ξ]. Quantifiers bind one variable, fixed points bind [k].

    No formula in this tutorial is built with [ren]. Renaming is used to
    state and prove that a formula depends only on some of its
    variables: [Semantics.den_ren] says that renaming the formula is the
    same as renaming the environment, and [MuTranslation.ST_ren] uses it
    to show that a translated μ-calculus formula only looks at the
    current state. *)
Definition upn (k : nat) (ξ : nat -> nat) : nat -> nat :=
  λ n, if decide (n < k) then n else k + ξ (n - k).

Fixpoint ren (ξ : nat -> nat) (φ : form) : form :=
  match φ with
  | p⟨xs⟩ => p⟨ξ <$> xs⟩
  | ∼p⟨xs⟩ => ∼p⟨ξ <$> xs⟩
  | x ≐ y => ξ x ≐ ξ y
  | x ≭ y => ξ x ≭ ξ y
  | $r⟨xs⟩ => $r⟨ξ <$> xs⟩
  | ⊤ => ⊤
  | ⊥ => ⊥
  | φ ∧ ψ => ren ξ φ ∧ ren ξ ψ
  | φ ∨ ψ => ren ξ φ ∨ ren ξ ψ
  | ∀' φ => ∀' ren (upn 1 ξ) φ
  | ∃' φ => ∃' ren (upn 1 ξ) φ
  | lfp[k] φ ⟨xs⟩ => lfp[k] (ren (upn k ξ) φ) ⟨ξ <$> xs⟩
  | gfp[k] φ ⟨xs⟩ => gfp[k] (ren (upn k ξ) φ) ⟨ξ <$> xs⟩
  end.

(** For example, renaming [0 ↦ 5] in the transitive closure formula
    only changes the outer argument [0]. Inside the binder, the outer
    variables are numbered from [2] on, and none of them is used. *)
Example ren_tc :
  ren (λ n, if decide (n = 0) then 5 else n)
    (lfp[2] (0⟨[0; 1]⟩ ∨ ∃' (0⟨[1; 0]⟩ ∧ $0⟨[0; 2]⟩)) ⟨[0; 1]⟩)
  = lfp[2] (0⟨[0; 1]⟩ ∨ ∃' (0⟨[1; 0]⟩ ∧ $0⟨[0; 2]⟩)) ⟨[5; 1]⟩.
Proof. reflexivity. Qed.

(** Renaming commutes with negation. *)
Lemma ren_neg ξ φ : ren ξ (neg φ) = neg (ren ξ φ).
Proof. revert ξ. induction φ; intros ξ; cbn; congruence. Qed.
