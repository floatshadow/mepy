(** * Syntax: terms, formulas and substitution

    Start reading the first-order tutorial here. It continues the
    propositional ones ([IntuitionisticPropositionalLogic] and
    [ClassicalPropositionalLogic]) and keeps their style: one formula on
    each side of [⊢], and an algebra whose laws are the rules.

    First-order logic adds _terms_, _quantifiers_ and _equality_. Each
    addition is easy to state. What makes the logic harder is
    _substitution_: [∀x. A] means that [A[t/x]] holds for every term [t].
    This file sets up the syntax and a small theory of substitution, so
    that the later files never have to think about variable capture.

    ** Two views of first-order logic

    A first-order judgement has a _context_ of free variables:

<<
      Γ ∣ A ⊢ B        "for all values of the variables in Γ, A implies B"
>>

    For each context [Γ], the formulas over [Γ] form a Boolean algebra
    [𝒫(Γ)], exactly as in classical propositional logic. Quantifiers move
    between contexts. [∃] and [∀] are the two _adjoints_ of weakening
    [wk : 𝒫(Γ) → 𝒫(Γ+1)], which adds an unused variable:

<<
      Γ ∣ ∃A ⊢ C   ⟺   Γ+1 ∣ A ⊢ wk C        (∃ ⊣ wk)
      Γ ∣ C ⊢ ∀A   ⟺   Γ+1 ∣ wk C ⊢ A        (wk ⊣ ∀)
>>

    This is Lawvere's view of quantifiers (1969). The family of algebras
    [𝒫(Γ)] is a _hyperdoctrine_.

    The other view puts all variables [x₀, x₁, x₂, …] in scope at once.
    Then all formulas form a single Boolean algebra with extra operations:

    - [cᵢ a], _cylindrification_, means [∃xᵢ. a];
    - [dᵢⱼ], the _diagonal_, means [xᵢ = xⱼ].

    Such algebras are Tarski's _cylindric algebras_ (1950s). They have
    infinitely many dimensions, one for each variable. Cylindrification is
    the composite [wk ∘ ∃]: quantify a variable away, and then regard the
    result as a formula over all variables again. In the language of
    category theory, it is the _monad_ of the adjunction [∃ ⊣ wk].

    The files are meant to be read in order:

    - [Syntax.v] (this file): terms, formulas and substitution;
    - [Entails.v]: the calculus [Γ ∣ A ⊢ B], and the two adjunctions;
    - [Cylindric.v]: the interface of cylindric algebras, its laws, and
      the cylindric algebras of sets of assignments;
    - [Lindenbaum.v]: the formulas form a cylindric algebra;
    - [Structures.v]: Tarski's semantics, soundness, and why satisfaction
      is a homomorphism of cylindric algebras;
    - [Completeness.v]: Gödel's completeness theorem by Henkin's method,
      and representability of the Lindenbaum algebra.

    ** Variables are de Bruijn indices

    A bound variable is written as a number: the number of quantifiers
    between it and its binder. So [∀x. ∃y. x = y] becomes [∀' ∃' $1 ≐ $0].
    Free variables are the numbers that point past every binder. This has
    two advantages.

    - There is no renaming. Two formulas that differ only in the names of
      bound variables are equal.
    - The variables in scope form an initial segment [0, 1, …, Γ-1]. A
      context is just a number [Γ], and the cylindric algebra has the
      dimensions [0, 1, 2, …]. ([Entails.v] uses [Γ] as bookkeeping and
      does not reject formulas with larger free variables.)

    The price is that substitution must shift indices when it goes under a
    binder. The lemmas in this file take care of that once and for all.

    ** The signature

    Function and relation symbols are numbered by [nat], and each takes a
    list of arguments of any length. A structure interprets each symbol as
    an operation on lists ([Structures.v]), so no arity discipline is
    needed. Every countable signature can be numbered this way. Constants
    are function symbols applied to the empty list. *)

From stdpp Require Export prelude countable.

(** ** Terms

    A term is a variable or a function symbol applied to a list of terms. *)
Inductive term : Type :=
| Var (x : nat)
| Func (f : nat) (ts : list term).

(** Terms contain lists of terms. Rocq's automatic induction principle
    does not see the terms inside the list, so we prove a better one. In
    the [Func] case, the hypothesis holds for every argument. *)
Lemma term_ind' (P : term -> Prop) :
  (∀ x, P (Var x)) ->
  (∀ f ts, Forall P ts -> P (Func f ts)) ->
  ∀ t, P t.
Proof.
  intros HV HF. fix IH 1. intros [x | f ts]; [apply HV |].
  apply HF. induction ts as [| t ts IHts]; constructor; [apply IH | exact IHts].
Qed.

(** ** Formulas

    Equality [s ≐ t] is a built-in atomic formula. The quantifiers bind
    the variable [0] of their body. *)
Inductive form : Type :=
| FPred (p : nat) (ts : list term)   (* p(t₁, …, tₙ)                *)
| FEq (s t : term)                    (* s ≐ t                         *)
| FBot                                (* ⊥                             *)
| FTop                                (* ⊤                             *)
| FAnd (A B : form)                   (* A ∧ B                         *)
| FOr (A B : form)                    (* A ∨ B                         *)
| FImp (A B : form)                   (* A ⟶ B                         *)
| FAll (A : form)                     (* ∀' A   binds $0 in A          *)
| FEx (A : form).                     (* ∃' A   binds $0 in A          *)

(** ** Notations

    The connectives are those of the propositional tutorials, in a new
    scope [fol_scope] bound to [term] and [form]. The quantifiers bind
    as tightly as [¬], so [∀' A ∧ B] is [(∀' A) ∧ B]. Use parentheses
    for a larger scope: [∀' (A ∧ B)]. *)
Declare Scope fol_scope.
Delimit Scope fol_scope with fol.
Bind Scope fol_scope with term form.

Notation "$ x" := (Var x) (at level 1, format "$ x") : fol_scope.
Notation "⊥" := FBot : fol_scope.
Notation "⊤" := FTop : fol_scope.
Notation "¬ A" := (FImp A FBot) : fol_scope.
Infix "∧" := FAnd : fol_scope.
Infix "∨" := FOr : fol_scope.
Infix "⟶" := FImp (at level 90, right associativity) : fol_scope.
Notation "s ≐ t" := (FEq s t) (at level 70, no associativity) : fol_scope.
Notation "∀' A" := (FAll A) (at level 75, right associativity, format "∀'  A") : fol_scope.
Notation "∃' A" := (FEx A) (at level 75, right associativity, format "∃'  A") : fol_scope.

Local Open Scope fol_scope.

(** "Every element has a successor that differs from it":
    [∀x. ∃y. ¬(x = y)]. *)
Check (∀' ∃' ¬ $1 ≐ $0).

(** ** Substitutions

    A _substitution_ [σ] maps every variable to a term. Three
    substitutions are basic:

    - [Var] is the identity;
    - [t .: σ] maps [0] to [t] and [x+1] to [σ x]. Writing [t/] for
      [t .: Var] gives "substitute [t] for [0], and move the other
      variables down by one";
    - [↑] maps [x] to [x+1]. It makes room for a new variable [0].

    [σ >> τ] applies [σ] first and then [τ]. *)
Definition sub := nat -> term.

Definition scons {X} (x : X) (f : nat -> X) : nat -> X :=
  λ n, match n with 0 => x | S m => f m end.
Notation "x .: f" := (scons x f) (at level 55, right associativity).

Fixpoint tsubst (σ : sub) (t : term) : term :=
  match t with
  | Var x => σ x
  | Func f ts => Func f (tsubst σ <$> ts)
  end.
Notation "t .[ σ ]ₜ" := (tsubst σ t)
  (at level 2, σ at level 200, left associativity, format "t .[ σ ]ₜ").
Notation "σ >> τ" := (λ x, (σ x).[τ]ₜ) (at level 50, left associativity).

(** [↑] is the substitution [x ↦ x + 1]. Use it standalone, as in
    [A.[↑]]. Applied to an argument it parses differently: stdpp has a
    prefix notation [↑ x] for upward closure, so [(↑ 0)] elaborates to
    [up_close 0] with an unresolved [UpClose] instance, while [((↑) 0)]
    is [shift 0]. Write [shift i] for the applied form. *)
Definition shift : sub := λ x, Var (S x).
Notation "↑" := shift.

(** When a substitution goes under a binder, the new variable [0] must
    stay [0], and the old variables move up by one. *)
Definition up (σ : sub) : sub := $0 .: σ >> ↑.
Notation "⇑ σ" := (up σ) (at level 1, format "⇑ σ").

Fixpoint fsubst (σ : sub) (A : form) : form :=
  match A with
  | FPred p ts => FPred p (tsubst σ <$> ts)
  | s ≐ t => s.[σ]ₜ ≐ t.[σ]ₜ
  | ⊥ => ⊥
  | ⊤ => ⊤
  | A ∧ B => fsubst σ A ∧ fsubst σ B
  | A ∨ B => fsubst σ A ∨ fsubst σ B
  | A ⟶ B => fsubst σ A ⟶ fsubst σ B
  | ∀' A => ∀' fsubst (⇑σ) A
  | ∃' A => ∃' fsubst (⇑σ) A
  end.
Notation "A .[ σ ]" := (fsubst σ A)
  (at level 2, σ at level 200, left associativity, format "A .[ σ ]").
Notation "A .[ t /]" := (fsubst (t .: Var) A)
  (at level 2, t at level 200, left associativity, format "A .[ t /]").

(** For example, instantiating [∃' $0 ≐ $1] with [t] gives
    [∃' $0 ≐ t.[↑]ₜ]: the term [t] moves under the binder, so its own
    variables are shifted and cannot be captured. *)
Example subst_under_binder t : (∃' $0 ≐ $1).[t/] = ∃' $0 ≐ t.[↑]ₜ.
Proof. reflexivity. Qed.

(** ** The substitution lemmas

    The whole theory rests on two facts, each proved first for terms and
    then for formulas:

    - _extensionality_: substitutions that agree on every variable act
      the same way;
    - _composition_: substituting [σ] and then [τ] is substituting
      [σ >> τ].

    Both are stated pointwise. This avoids the axiom of functional
    extensionality. Terms have no binders, so the term lemmas are plain
    inductions. *)
Section Lemmas.
  Implicit Types (σ τ : sub) (t : term) (A : form).

  Lemma tsubst_ext σ τ t : (∀ x, σ x = τ x) -> t.[σ]ₜ = t.[τ]ₜ.
  Proof.
    intros Hστ. induction t as [x | f ts IH] using term_ind'; cbn; [done |].
    f_equal. induction IH; cbn; f_equal; done.
  Qed.

  Lemma tsubst_id t : t.[Var]ₜ = t.
  Proof.
    induction t as [x | f ts IH] using term_ind'; cbn; [done |].
    f_equal. induction IH; cbn; f_equal; done.
  Qed.

  Lemma tsubst_comp σ τ t : t.[σ]ₜ.[τ]ₜ = t.[σ >> τ]ₜ.
  Proof.
    induction t as [x | f ts IH] using term_ind'; cbn; [done |].
    f_equal. rewrite <- list_fmap_compose. induction IH; cbn; f_equal; done.
  Qed.

  (** The three facts about [⇑] that the binder cases need. *)
  Lemma up_ext σ τ : (∀ x, σ x = τ x) -> ∀ x, ⇑σ x = ⇑τ x.
  Proof. intros Hστ [| x]; cbn; [done | by rewrite Hστ]. Qed.

  Lemma up_id x : ⇑Var x = $x.
  Proof. by destruct x. Qed.

  Lemma up_comp σ τ x : (⇑σ >> ⇑τ) x = ⇑(σ >> τ) x.
  Proof.
    destruct x as [| x]; [done |]. cbn. rewrite !tsubst_comp.
    by apply tsubst_ext.
  Qed.

  Lemma fsubst_ext σ τ A : (∀ x, σ x = τ x) -> A.[σ] = A.[τ].
  Proof.
    revert σ τ. induction A; intros σ τ Hστ; cbn; f_equal;
      try (apply list_fmap_ext; intros; by apply tsubst_ext);
      try (by apply tsubst_ext); auto using up_ext.
  Qed.

  Lemma fsubst_id A : A.[Var] = A.
  Proof.
    induction A; cbn; f_equal; try apply tsubst_id; try done;
      try (rewrite <- (list_fmap_id ts) at 2; apply list_fmap_ext;
           intros; apply tsubst_id);
      (rewrite <- IHA at 2; apply fsubst_ext, up_id).
  Qed.

  Lemma fsubst_ext_id σ A : (∀ x, σ x = $x) -> A.[σ] = A.
  Proof. intros Hσ. rewrite <- (fsubst_id A) at 2. by apply fsubst_ext. Qed.

  Lemma fsubst_comp σ τ A : A.[σ].[τ] = A.[σ >> τ].
  Proof.
    revert σ τ. induction A; intros σ τ; cbn; f_equal;
      try (rewrite <- list_fmap_compose; apply list_fmap_ext; intros;
           apply tsubst_comp);
      try apply tsubst_comp; auto;
      (rewrite IHA; apply fsubst_ext, up_comp).
  Qed.

  (** Substituting after instantiation, and instantiating after
      substituting under a binder, agree. This is the equation behind
      every quantifier rule. *)
  Lemma inst_subst A t σ : A.[t/].[σ] = A.[⇑σ].[t.[σ]ₜ/].
  Proof.
    rewrite !fsubst_comp. apply fsubst_ext. intros [| x]; cbn; [done |].
    rewrite tsubst_comp. symmetry. apply tsubst_id.
  Qed.

  (** A weakened formula ignores the new variable, so it commutes with
      substitutions that are lifted under a binder. *)
  Lemma shift_up A σ : A.[↑].[⇑σ] = A.[σ].[↑].
  Proof. rewrite !fsubst_comp. by apply fsubst_ext. Qed.

  (** Weakening and then instantiating changes nothing. *)
  Lemma tshift_inst t s : t.[↑]ₜ.[s .: Var]ₜ = t.
  Proof.
    rewrite tsubst_comp. rewrite <- (tsubst_id t) at 2. by apply tsubst_ext.
  Qed.

  Lemma shift_inst A t : A.[↑].[t/] = A.
  Proof.
    rewrite fsubst_comp. rewrite <- (fsubst_id A) at 2. by apply fsubst_ext.
  Qed.

  (** Lifting [↑] under a binder and instantiating with [$0] changes
      nothing either. This is the "unit" of the quantifier adjunctions. *)
  Lemma up_shift_inst A : A.[⇑↑].[$0/] = A.
  Proof.
    rewrite fsubst_comp. rewrite <- (fsubst_id A) at 2.
    apply fsubst_ext. by intros [| x].
  Qed.
End Lemmas.

(** ** Fresh variables

    [tfresh t] and [ffresh A] are strict upper bounds on the free
    variables: every free variable [x] satisfies [x < ffresh A]. Any
    [k ≥ ffresh A] is therefore _fresh_ for [A]. Under a binder the bound
    is decremented, because the variable [0] of the body is bound. *)
Fixpoint tfresh (t : term) : nat :=
  match t with
  | Var x => S x
  | Func _ ts => foldr max 0 (tfresh <$> ts)
  end.

Fixpoint ffresh (A : form) : nat :=
  match A with
  | FPred _ ts => foldr max 0 (tfresh <$> ts)
  | s ≐ t => tfresh s `max` tfresh t
  | ⊥ | ⊤ => 0
  | A ∧ B | A ∨ B | A ⟶ B => ffresh A `max` ffresh B
  | ∀' A | ∃' A => pred (ffresh A)
  end.

(** A substitution only matters on the free variables. *)
Lemma tsubst_fresh_ext σ τ t :
  (∀ x, x < tfresh t -> σ x = τ x) -> t.[σ]ₜ = t.[τ]ₜ.
Proof.
  induction t as [x | f ts IH] using term_ind'; cbn; intros Hστ; [apply Hστ; lia |].
  f_equal. revert Hστ.
  induction IH as [| t ts Ht _ IHts]; intros Hστ; cbn in *; [done |].
  f_equal; [apply Ht | apply IHts]; intros x Hx; apply Hστ; lia.
Qed.

Lemma tsubst_fresh_ext_list σ τ ts :
  (∀ x, x < foldr max 0 (tfresh <$> ts) -> σ x = τ x) ->
  tsubst σ <$> ts = tsubst τ <$> ts.
Proof.
  induction ts as [| t ts IH]; intros Hστ; cbn in *; [done |].
  f_equal; [apply tsubst_fresh_ext | apply IH]; intros x Hx; apply Hστ; lia.
Qed.

Lemma fsubst_fresh_ext σ τ A :
  (∀ x, x < ffresh A -> σ x = τ x) -> A.[σ] = A.[τ].
Proof.
  revert σ τ. induction A; intros σ τ Hστ; cbn in *; f_equal;
    try (apply tsubst_fresh_ext_list || apply tsubst_fresh_ext);
    try (apply IHA1 || apply IHA2); try apply IHA;
    try (intros x Hx; apply Hστ; lia).
  all: intros [| x] Hx; cbn; [done |]; rewrite Hστ by lia; done.
Qed.

(** ** Decidable equality and countability

    The completeness proof enumerates all formulas, as in
    [IntuitionisticPropositionalLogic.Canonical]. stdpp derives both
    [EqDecision] and [Countable] from an encoding into its generic trees
    [gen_tree] with a left inverse. A variable is a leaf. A function
    symbol is a node labelled by the symbol. A formula is a node whose
    label says which connective it is. *)
Fixpoint term_to_tree (t : term) : gen_tree nat :=
  match t with
  | Var x => GenLeaf x
  | Func f ts => GenNode f (term_to_tree <$> ts)
  end.

Fixpoint tree_to_term (g : gen_tree nat) : term :=
  match g with
  | GenLeaf x => Var x
  | GenNode f gs => Func f (tree_to_term <$> gs)
  end.

Lemma term_tree t : tree_to_term (term_to_tree t) = t.
Proof.
  induction t as [x | f ts IH] using term_ind'; cbn; [done |].
  f_equal. rewrite <- list_fmap_compose. induction IH; cbn; f_equal; done.
Qed.

Fixpoint form_to_tree (A : form) : gen_tree nat :=
  match A with
  | FPred p ts => GenNode 0 (GenLeaf p :: (term_to_tree <$> ts))
  | s ≐ t => GenNode 1 [term_to_tree s; term_to_tree t]
  | ⊥ => GenNode 2 []
  | ⊤ => GenNode 3 []
  | A ∧ B => GenNode 4 [form_to_tree A; form_to_tree B]
  | A ∨ B => GenNode 5 [form_to_tree A; form_to_tree B]
  | A ⟶ B => GenNode 6 [form_to_tree A; form_to_tree B]
  | ∀' A => GenNode 7 [form_to_tree A]
  | ∃' A => GenNode 8 [form_to_tree A]
  end.

Fixpoint tree_to_form (g : gen_tree nat) : form :=
  match g with
  | GenNode 0 (GenLeaf p :: gs) => FPred p (tree_to_term <$> gs)
  | GenNode 1 [g1; g2] => tree_to_term g1 ≐ tree_to_term g2
  | GenNode 3 [] => ⊤
  | GenNode 4 [g1; g2] => tree_to_form g1 ∧ tree_to_form g2
  | GenNode 5 [g1; g2] => tree_to_form g1 ∨ tree_to_form g2
  | GenNode 6 [g1; g2] => tree_to_form g1 ⟶ tree_to_form g2
  | GenNode 7 [g] => ∀' tree_to_form g
  | GenNode 8 [g] => ∃' tree_to_form g
  | _ => ⊥
  end.

Lemma form_tree A : tree_to_form (form_to_tree A) = A.
Proof.
  induction A; cbn; rewrite ?term_tree, ?IHA, ?IHA1, ?IHA2; try done.
  f_equal. rewrite <- list_fmap_compose. rewrite <- (list_fmap_id ts) at 2.
  apply list_fmap_ext. intros. apply term_tree.
Qed.

#[export] Instance term_eq_dec : EqDecision term.
Proof.
  intros s t. destruct (decide (term_to_tree s = term_to_tree t)) as [H | H].
  - left. by rewrite <- (term_tree s), <- (term_tree t), H.
  - right. by intros ->.
Defined.

#[export] Instance form_eq_dec : EqDecision form.
Proof.
  intros A B. destruct (decide (form_to_tree A = form_to_tree B)) as [H | H].
  - left. by rewrite <- (form_tree A), <- (form_tree B), H.
  - right. by intros ->.
Defined.

#[export] Instance term_countable : Countable term :=
  inj_countable' term_to_tree tree_to_term term_tree.

#[export] Instance form_countable : Countable form :=
  inj_countable' form_to_tree tree_to_form form_tree.
