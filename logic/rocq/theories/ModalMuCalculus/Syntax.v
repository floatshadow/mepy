(** * Syntax: the modal μ-calculus in negation normal form

    Modal logic talks about _transition systems_: states connected by
    labelled transitions. The formula [□{a} φ] holds in a state when [φ]
    holds after every [a]-transition, and [◇{a} φ] when [φ] holds after
    some [a]-transition. Each modality looks exactly one step ahead.
    Many properties of interest look arbitrarily far ahead:

<<
      "a state satisfying p is reachable"
      "p holds in every reachable state"
      "every path is finite"
      "there is an infinite path on which p holds infinitely often"
>>

    The _modal μ-calculus_ of Kozen (1983) adds to modal logic the two
    fixed-point operators of [FixedPoints.v]. If [φ(X)] is a formula with
    a set variable [X], then [μX. φ(X)] denotes the least set of states
    [X] with [φ(X) = X], and [νX. φ(X)] the greatest one. The four
    properties above become

<<
      μX. p ∨ ◇X             least X containing p-states and closed under "◇"
      νX. p ∧ □X             greatest X inside p-states, closed under successors
      μX. □X                 states from which every path ends
      νX. μY. (p ∧ ◇X) ∨ ◇Y  some path visits p infinitely often
>>

    A least fixed point is the least set closed under its defining
    operator. For reachability [μX. p ∨ ◇X] this means reaching [p] in
    _finitely many_ steps. With [□] the steps need not be uniformly
    bounded: a state may satisfy [μX. □X] because every path from it
    ends, while the paths have no common bound on their length. Such a
    state lies in no finite approximant; the countermodel is
    [Semantics.omega_approximants], and its iteration only stabilizes at
    the ordinal [ω+1].

    A greatest fixed point is the largest set [S] with [S ⊆ F(S)].
    Whether that set persists along transitions depends on the body. For
    [νX. p ∧ □X], [S ⊆ F(S)] means [S ⊆ ⟦p⟧] and [S ⊆ □S]: every
    successor of a state in [S] is again in [S], so [p] is an invariant
    ([Temporal.den_AG]). For [νX. ◇X] it gives infinite paths. In
    general there is no such persistence: [νX. p] is the set of
    [p]-states, and so is [νX. p ∨ ◇X] on two states [s → t] with [p]
    true only at [s], since [t] has no successor. Nesting the two
    operators, as in the last example, expresses fairness properties. The μ-calculus contains the
    temporal logics CTL and CTL*. It is exactly the part of monadic
    second-order logic that cannot distinguish bisimilar states (Janin
    and Walukiewicz, 1996). It is also a logic that model checkers can
    compute with: on a finite system with decidable transitions and
    labels, a fixed point is reached by iteration.

    The files are meant to be read in order:

    - [FixedPoints.v]: sets as predicates, the Knaster–Tarski theorem,
      induction and coinduction, duality and approximants;
    - [Syntax.v] (this file): formulas, negation and substitution;
    - [Semantics.v]: labelled transition systems, the meaning of a
      formula as a set of states, and the semantic substitution,
      unfolding and negation theorems;
    - [Kozen.v]: Kozen's proof system and its soundness;
    - [Temporal.v]: examples: reachability, invariants,
      well-foundedness and infinite paths;
    - [Bisimulation.v]: formulas cannot distinguish bisimilar states.

    ** Negation normal form

    We take a formula to be in _negation normal form_: negation is
    allowed only in front of an atomic proposition. In exchange, every
    connective comes together with its De Morgan dual:

<<
      p   ¬p     ⊤   ⊥     φ ∧ ψ   φ ∨ ψ     □{a} φ   ◇{a} φ     μX. φ   νX. φ
>>

    Why this choice? A fixed point [μX. φ(X)] only makes sense when
    [φ(X)] is _monotone_ in [X]: a larger [X] gives a larger [φ(X)]. If
    negation could be applied to any formula, [μX. ¬X] would be a
    formula, and the operator [X ↦ ∁X] has no fixed point at all. The
    usual remedy is a side condition: every bound variable must occur
    under an even number of negations. In negation normal form there is
    nothing to check. Variables never occur under a negation, every
    connective is monotone, so every formula denotes a monotone
    operator ([Semantics.v] proves this by induction). The grammar
    itself is the positivity condition.

    Negation is still available, as a _defined_ operation [neg] that
    pushes [¬] down to the atoms with the De Morgan laws. Because the
    language is closed under duals, [neg] never gets stuck. [Semantics.v]
    shows that [neg φ] means the complement of [φ] when [φ] is closed.

    ** Fixpoint variables are de Bruijn indices

    As in [ClassicalFirstOrderLogic], a bound variable is a number: the
    number of fixed-point operators between it and its binder. [μ'] and
    [ν'] bind the variable [0] of their body. So [μX. p ∨ ◇X] is written
    [μ' (#p ∨ ◇{a} $0)], and [νX. μY. (p ∧ ◇X) ∨ ◇Y] is written
    [ν' μ' ((#p ∧ ◇{a} $1) ∨ ◇{a} $0)].

    Unlike in first-order logic, the variables stand for _formulas_, and
    formulas contain binders. Substituting [μ' φ] for a variable under
    another [μ'] must shift the free variables of [μ' φ]. We therefore
    define substitution in two stages, in the style of Autosubst:
    first _renamings_ ([nat → nat]), then _substitutions_ ([nat → form])
    that use renamings to go under binders. The usual lemmas follow, all
    stated pointwise, without functional extensionality.

    Atomic propositions [p] and actions [a] are numbered by [nat]. *)

From stdpp Require Export prelude.
From ModalMuCalculus Require Export FixedPoints.

(** ** Formulas *)
Inductive form : Type :=
| MProp (p : nat)                     (* p             atomic proposition    *)
| MNProp (p : nat)                    (* ¬p            its negation          *)
| MVar (x : nat)                      (* X             fixpoint variable     *)
| MTop                                (* ⊤                                   *)
| MBot                                (* ⊥                                   *)
| MAnd (φ ψ : form)                   (* φ ∧ ψ                               *)
| MOr (φ ψ : form)                    (* φ ∨ ψ                               *)
| MBox (a : nat) (φ : form)           (* □{a} φ        all a-successors      *)
| MDia (a : nat) (φ : form)           (* ◇{a} φ        some a-successor      *)
| MMu (φ : form)                      (* μ' φ          binds $0 in φ         *)
| MNu (φ : form).                     (* ν' φ          binds $0 in φ         *)

#[export] Instance form_eq_dec : EqDecision form.
Proof. solve_decision. Defined.

(** ** Notations

    The notations live in the scope [mu_scope], bound to [form].

    - [#p] is the proposition [p] and [¬#p] its negation (one token,
      no space). [$x] is the fixpoint variable [x].
    - [⊤ ⊥ ∧ ∨] have their usual levels: [∧] binds tighter than [∨].
    - [□{a} φ], [◇{a} φ], [μ' φ] and [ν' φ] are prefix operators that
      bind as tightly as [¬]. So [μ' #p ∨ ◇{a} $0] is
      [(μ' #p) ∨ ◇{a} $0]. Write [μ' (#p ∨ ◇{a} $0)] for the larger body.
      Unlike the textbook [μX. …], the body does not extend as far
      right as possible. This follows the quantifiers [∀'] and [∃'] of
      [ClassicalFirstOrderLogic].
    - [¬ φ] is the _defined_ negation [neg φ] below. [¬ #p] and [¬#p]
      are different terms, but [neg (#p)] computes to [¬#p].

    [μ'] and [ν'] are keywords once this file is loaded, so they cannot
    be used as identifiers. *)
Declare Scope mu_scope.
Delimit Scope mu_scope with mu.
Bind Scope mu_scope with form.

Notation "# p" := (MProp p) (at level 1, format "# p") : mu_scope.
Notation "¬# p" := (MNProp p) (at level 1, format "¬# p") : mu_scope.
Notation "$ x" := (MVar x) (at level 1, format "$ x") : mu_scope.
Notation "⊤" := MTop : mu_scope.
Notation "⊥" := MBot : mu_scope.
Infix "∧" := MAnd : mu_scope.
Infix "∨" := MOr : mu_scope.
Notation "□{ a } φ" := (MBox a φ)
  (at level 75, right associativity, format "□{ a }  φ") : mu_scope.
Notation "◇{ a } φ" := (MDia a φ)
  (at level 75, right associativity, format "◇{ a }  φ") : mu_scope.
Notation "'μ'' φ" := (MMu φ)
  (at level 75, right associativity, format "'μ''  φ") : mu_scope.
Notation "'ν'' φ" := (MNu φ)
  (at level 75, right associativity, format "'ν''  φ") : mu_scope.

Local Open Scope mu_scope.

(** ** Examples

    Fix an action [0] and a proposition [1]. *)

(** "A state satisfying [1] is reachable" (EF p in CTL). *)
Check (μ' (#1 ∨ ◇{0} $0)).
(** "[1] holds in every reachable state" (AG p in CTL). *)
Check (ν' (#1 ∧ □{0} $0)).
(** "Every path is finite": the [0]-transitions are well-founded. *)
Check (μ' □{0} $0).
(** "Some path is infinite". *)
Check (ν' ◇{0} $0).
(** "Some path visits [1] infinitely often". The inner [$1] is the
    outer variable [X], the inner [$0] is [Y]. *)
Check (ν' μ' ((#1 ∧ ◇{0} $1) ∨ ◇{0} $0)).

(** ** Negation

    [neg φ] swaps every connective with its dual and every [#p] with
    [¬#p]. It leaves fixpoint variables alone: [neg ($x) = $x].

    This looks wrong at first sight, since [¬X] is not [X]. But the
    variable is bound by a fixed point that [neg] has also dualised,
    and the classical law

<<
      ¬ μX. φ(X)   =   νX. ¬φ(¬X)
>>

    contains _two_ negations around [X]. They cancel. So the right
    reading is: [neg φ] is the negation of [φ] when [φ] is closed, and
    for an open [φ] its free variables are to be read as complemented.
    [Semantics.v] proves exactly this. *)
Fixpoint neg (φ : form) : form :=
  match φ with
  | #p => ¬#p
  | ¬#p => #p
  | $x => $x
  | ⊤ => ⊥
  | ⊥ => ⊤
  | φ ∧ ψ => neg φ ∨ neg ψ
  | φ ∨ ψ => neg φ ∧ neg ψ
  | □{a} φ => ◇{a} neg φ
  | ◇{a} φ => □{a} neg φ
  | μ' φ => ν' neg φ
  | ν' φ => μ' neg φ
  end.

Notation "¬ φ" := (neg φ) : mu_scope.

(** The negation of "[1] is reachable" is "[¬1] holds everywhere". *)
Example neg_EF : neg (μ' (#1 ∨ ◇{0} $0)) = ν' (¬#1 ∧ □{0} $0).
Proof. reflexivity. Qed.

(** Negation is an involution, syntactically. *)
Lemma neg_involutive φ : neg (neg φ) = φ.
Proof. induction φ; cbn [neg]; congruence. Qed.

(** ** Renamings

    A renaming [ξ : nat → nat] moves variables to variables. [x .: f]
    maps [0] to [x] and [n+1] to [f n]. When a renaming goes under a
    binder, it becomes [upren ξ]: the bound variable [0] stays [0], and
    the old variable [x], now called [x+1], goes to [ξ x + 1]. *)
Definition scons {X} (x : X) (f : nat -> X) : nat -> X :=
  λ n, match n with 0 => x | S m => f m end.
Notation "x .: f" := (scons x f) (at level 55, right associativity) : mu_scope.

Definition upren (ξ : nat -> nat) : nat -> nat := 0 .: (λ x, S (ξ x)).

Fixpoint fren (ξ : nat -> nat) (φ : form) : form :=
  match φ with
  | #p => #p
  | ¬#p => ¬#p
  | $x => $(ξ x)
  | ⊤ => ⊤
  | ⊥ => ⊥
  | φ ∧ ψ => fren ξ φ ∧ fren ξ ψ
  | φ ∨ ψ => fren ξ φ ∨ fren ξ ψ
  | □{a} φ => □{a} fren ξ φ
  | ◇{a} φ => ◇{a} fren ξ φ
  | μ' φ => μ' fren (upren ξ) φ
  | ν' φ => ν' fren (upren ξ) φ
  end.

(** [fren S φ] _weakens_ [φ]: it makes room for a new variable [0] that
    [φ] does not use. *)

(** ** Substitutions

    A substitution [σ : nat → form] replaces every variable by a
    formula. Under a binder it becomes [up σ]: the bound variable stays
    [$0], and the formula [σ x] is weakened, because it now lives under
    one more binder. Without the weakening, the free variables of [σ x]
    would be captured. *)
Definition up (σ : nat -> form) : nat -> form := $0 .: (λ x, fren S (σ x)).

Fixpoint fsubst (σ : nat -> form) (φ : form) : form :=
  match φ with
  | #p => #p
  | ¬#p => ¬#p
  | $x => σ x
  | ⊤ => ⊤
  | ⊥ => ⊥
  | φ ∧ ψ => fsubst σ φ ∧ fsubst σ ψ
  | φ ∨ ψ => fsubst σ φ ∨ fsubst σ ψ
  | □{a} φ => □{a} fsubst σ φ
  | ◇{a} φ => ◇{a} fsubst σ φ
  | μ' φ => μ' fsubst (up σ) φ
  | ν' φ => ν' fsubst (up σ) φ
  end.

(** [φ.[σ]] applies [σ]. [φ.[ψ/]] _instantiates_ the variable [0] with
    [ψ] and moves the other free variables down by one. This is the
    operation in the unfolding law [μX. φ(X) = φ(μX. φ(X))], written
    [μ' φ ≡ φ.[μ' φ/]]. *)
Notation "φ .[ σ ]" := (fsubst σ φ)
  (at level 2, σ at level 200, left associativity, format "φ .[ σ ]") : mu_scope.
Notation "φ .[ ψ /]" := (fsubst (ψ .: MVar) φ)
  (at level 2, ψ at level 200, left associativity, format "φ .[ ψ /]") : mu_scope.

(** Unfolding "some path is infinite" once gives "some successor has
    an infinite path". *)
Example unfold_example : (◇{0} $0).[ν' ◇{0} $0/] = ◇{0} ν' ◇{0} $0.
Proof. reflexivity. Qed.

(** Substituting under a binder shifts the substituted formula. Here
    the free variable [$3] of the substituted formula becomes [$4]
    under [μ'], so it is not captured. *)
Example subst_under_binder : (μ' ($0 ∧ $1)).[$3/] = μ' ($0 ∧ $4).
Proof. reflexivity. Qed.

(** ** Renaming lemmas

    Each lemma is first proved for the lifted map ([upren] or [up]) and
    then for formulas, by induction. Equalities between maps are always
    pointwise. *)
Section Renaming.
  Implicit Types (ξ ζ : nat -> nat) (φ : form).

  Lemma upren_ext ξ ζ : (∀ x, ξ x = ζ x) -> ∀ x, upren ξ x = upren ζ x.
  Proof. intros H [| x]; cbn; [done | by rewrite H]. Qed.

  Lemma fren_ext ξ ζ φ : (∀ x, ξ x = ζ x) -> fren ξ φ = fren ζ φ.
  Proof.
    revert ξ ζ. induction φ; intros ξ ζ H; cbn [fren]; f_equal; auto using upren_ext.
  Qed.

  Lemma fren_id φ : fren (λ x, x) φ = φ.
  Proof.
    induction φ; cbn [fren]; f_equal; try done;
      (rewrite <- IHφ at 2; apply fren_ext; by intros [| x]).
  Qed.

  Lemma upren_comp ξ ζ x : upren ξ (upren ζ x) = upren (λ y, ξ (ζ y)) x.
  Proof. by destruct x. Qed.

  (** Renaming twice is renaming once with the composite. *)
  Lemma fren_fren ξ ζ φ : fren ξ (fren ζ φ) = fren (λ x, ξ (ζ x)) φ.
  Proof.
    revert ξ ζ. induction φ; intros ξ ζ; cbn [fren]; f_equal; try done;
      (rewrite IHφ; apply fren_ext, upren_comp).
  Qed.
End Renaming.

(** ** Substitution lemmas

    The standard set: extensionality, identity, renaming as a special
    case of substitution, and the four ways of composing a renaming or
    a substitution with another one. *)
Section Substitution.
  Implicit Types (ξ : nat -> nat) (σ τ : nat -> form) (φ ψ : form).

  Lemma up_ext σ τ : (∀ x, σ x = τ x) -> ∀ x, up σ x = up τ x.
  Proof. intros H [| x]; cbn; [done | by rewrite H]. Qed.

  Lemma fsubst_ext σ τ φ : (∀ x, σ x = τ x) -> φ.[σ] = φ.[τ].
  Proof.
    revert σ τ. induction φ; intros σ τ H; cbn [fsubst]; f_equal; auto using up_ext.
  Qed.

  Lemma up_id x : up MVar x = $x.
  Proof. by destruct x. Qed.

  Lemma fsubst_id φ : φ.[MVar] = φ.
  Proof.
    induction φ; cbn [fsubst]; f_equal; try done;
      (rewrite <- IHφ at 2; apply fsubst_ext, up_id).
  Qed.

  Lemma fsubst_ext_id σ φ : (∀ x, σ x = $x) -> φ.[σ] = φ.
  Proof. intros H. rewrite <- (fsubst_id φ) at 2. by apply fsubst_ext. Qed.

  (** A renaming is the substitution of variables for variables. *)
  Lemma fren_fsubst_eq ξ φ : fren ξ φ = φ.[λ x, $(ξ x)].
  Proof.
    revert ξ. induction φ; intros ξ; cbn [fren fsubst]; f_equal; try done;
      (rewrite IHφ; apply fsubst_ext; by intros [| x]).
  Qed.

  (** Substitution after renaming. *)
  Lemma fsubst_fren σ ξ φ : (fren ξ φ).[σ] = φ.[λ x, σ (ξ x)].
  Proof.
    revert σ ξ. induction φ; intros σ ξ; cbn [fren fsubst]; f_equal; try done;
      (rewrite IHφ; apply fsubst_ext; by intros [| x]).
  Qed.

  (** Renaming after substitution. *)
  Lemma fren_fsubst ξ σ φ : fren ξ (φ.[σ]) = φ.[λ x, fren ξ (σ x)].
  Proof.
    revert ξ σ. induction φ; intros ξ σ; cbn [fren fsubst]; f_equal; try done;
      (rewrite IHφ; apply fsubst_ext; intros [| x]; [done |]; cbn;
       rewrite 2!fren_fren; by apply fren_ext).
  Qed.

  (** Substitution after substitution. *)
  Lemma fsubst_fsubst τ σ φ : φ.[σ].[τ] = φ.[λ x, (σ x).[τ]].
  Proof.
    revert τ σ. induction φ; intros τ σ; cbn [fsubst]; f_equal; try done;
      (rewrite IHφ; apply fsubst_ext; intros [| x]; [done |]; cbn;
       rewrite fsubst_fren, fren_fsubst; by apply fsubst_ext).
  Qed.

  (** Some consequences for instantiation. Weakening and then
      instantiating changes nothing. *)
  Lemma fren_S_inst φ ψ : (fren S φ).[ψ/] = φ.
  Proof. rewrite fsubst_fren. by apply fsubst_ext_id. Qed.

  (** Instantiation commutes with renamings and substitutions, provided
      they are lifted under the binder. These are the equations that
      carry a fixed-point rule through a substitution. *)
  Lemma fren_inst ξ φ ψ : fren ξ (φ.[ψ/]) = (fren (upren ξ) φ).[fren ξ ψ/].
  Proof.
    rewrite fren_fsubst, fsubst_fren. apply fsubst_ext. by intros [| x].
  Qed.

  Lemma fsubst_inst σ φ ψ : φ.[ψ/].[σ] = φ.[up σ].[ψ.[σ]/].
  Proof.
    rewrite !fsubst_fsubst. apply fsubst_ext. intros [| x]; cbn; [done |].
    by rewrite fren_S_inst.
  Qed.
End Substitution.

(** ** Negation and substitution

    [neg] commutes with renamings. With a substitution [σ], it also
    negates the substituted formulas. *)
Section NegSubst.
  Implicit Types (ξ : nat -> nat) (σ : nat -> form) (φ ψ : form).

  Lemma neg_fren ξ φ : neg (fren ξ φ) = fren ξ (neg φ).
  Proof. revert ξ. induction φ; intros ξ; cbn [neg fren]; f_equal; auto. Qed.

  Lemma neg_fsubst σ φ : neg (φ.[σ]) = (neg φ).[λ x, neg (σ x)].
  Proof.
    revert σ. induction φ; intros σ; cbn [neg fsubst]; f_equal; try done;
      (rewrite IHφ; apply fsubst_ext; intros [| x]; [done |]; apply neg_fren).
  Qed.

  Lemma neg_inst φ ψ : neg (φ.[ψ/]) = (neg φ).[neg ψ/].
  Proof. rewrite neg_fsubst. apply fsubst_ext. by intros [| x]. Qed.
End NegSubst.

(** ** Free variables and closed formulas

    [fbound n φ] says that every free variable of [φ] is below [n]. Under
    a binder the bound rises by one, because the body may use the bound
    variable [0]. A formula is _closed_ when it has no free variable.
    Closed formulas are the ones that make sense on their own; their
    meaning will not depend on an environment. *)
Fixpoint fbound (n : nat) (φ : form) : Prop :=
  match φ with
  | #_ | ¬#_ | ⊤ | ⊥ => True
  | $x => x < n
  | φ ∧ ψ | φ ∨ ψ => fbound n φ ∧ fbound n ψ
  | □{_} φ | ◇{_} φ => fbound n φ
  | μ' φ | ν' φ => fbound (S n) φ
  end.

Definition closed (φ : form) : Prop := fbound 0 φ.

#[export] Instance fbound_dec n φ : Decision (fbound n φ).
Proof.
  revert n. induction φ; intros n; cbn [fbound].
  all: first [ apply IHφ
             | apply and_dec; [apply IHφ1 | apply IHφ2]
             | apply _ ].
Defined.

#[export] Instance closed_dec φ : Decision (closed φ) := fbound_dec 0 φ.

(** The decision procedure can check closedness by computation. *)
Example closed_example : closed (ν' μ' ((#1 ∧ ◇{0} $1) ∨ ◇{0} $0)).
Proof. apply (bool_decide_unpack _). by vm_compute. Qed.

Section Bound.
  Implicit Types (ξ ζ : nat -> nat) (σ τ : nat -> form) (φ ψ : form).

  Lemma fbound_mono n m φ : n ≤ m -> fbound n φ -> fbound m φ.
  Proof.
    revert n m. induction φ; intros n m Hnm; cbn [fbound]; try done.
    - lia.
    - intros [? ?]. split; eauto.
    - intros [? ?]. split; eauto.
    - eauto.
    - eauto.
    - apply IHφ. lia.
    - apply IHφ. lia.
  Qed.

  Lemma fbound_neg n φ : fbound n (neg φ) ↔ fbound n φ.
  Proof.
    revert n. induction φ; intros n; cbn [neg fbound]; try done;
      try (by rewrite IHφ1, IHφ2); apply IHφ.
  Qed.

  Lemma closed_neg φ : closed (neg φ) ↔ closed φ.
  Proof. apply fbound_neg. Qed.

  (** A renaming or a substitution only matters on the free variables. *)
  Lemma fren_fbound_ext n ξ ζ φ :
    (∀ x, x < n -> ξ x = ζ x) -> fbound n φ -> fren ξ φ = fren ζ φ.
  Proof.
    revert n ξ ζ. induction φ; intros n ξ ζ H Hb; cbn [fbound] in Hb; cbn [fren];
      f_equal; try done; try (by apply H);
      try (destruct Hb; by eauto);
      try (by eapply IHφ; eauto);
      (eapply IHφ; [| exact Hb]; intros [| x] Hx; cbn; [done |];
       f_equal; apply H; lia).
  Qed.

  Lemma fsubst_fbound_ext n σ τ φ :
    (∀ x, x < n -> σ x = τ x) -> fbound n φ -> φ.[σ] = φ.[τ].
  Proof.
    revert n σ τ. induction φ; intros n σ τ H Hb; cbn [fbound] in Hb; cbn [fsubst];
      f_equal; try done; try (by apply H);
      try (destruct Hb; by eauto);
      try (by eapply IHφ; eauto);
      (eapply IHφ; [| exact Hb]; intros [| x] Hx; cbn; [done |];
       f_equal; apply H; lia).
  Qed.

  (** Closed formulas are unaffected by renaming and substitution. *)
  Lemma closed_fren ξ φ : closed φ -> fren ξ φ = φ.
  Proof.
    intros Hc. rewrite <- (fren_id φ) at 2.
    apply (fren_fbound_ext 0); [lia | done].
  Qed.

  Lemma closed_fsubst σ φ : closed φ -> φ.[σ] = φ.
  Proof.
    intros Hc. rewrite <- (fsubst_id φ) at 2.
    apply (fsubst_fbound_ext 0); [lia | done].
  Qed.

  (** Renaming and substitution preserve bounds. *)
  Lemma fbound_fren n m ξ φ :
    (∀ x, x < n -> ξ x < m) -> fbound n φ -> fbound m (fren ξ φ).
  Proof.
    revert n m ξ. induction φ; intros n m ξ H Hb; cbn [fbound] in Hb; cbn [fren fbound];
      try done; try (by apply H);
      try (destruct Hb; split; by eauto);
      try (by eapply IHφ; eauto);
      (eapply IHφ; [| exact Hb]; intros [| x] Hx; cbn; [lia |];
       specialize (H x); lia).
  Qed.

  Lemma fbound_fsubst n m σ φ :
    (∀ x, x < n -> fbound m (σ x)) -> fbound n φ -> fbound m (φ.[σ]).
  Proof.
    revert n m σ. induction φ; intros n m σ H Hb; cbn [fbound] in Hb; cbn [fsubst fbound];
      try done; try (by apply H);
      try (destruct Hb; split; by eauto);
      try (by eapply IHφ; eauto);
      (eapply IHφ; [| exact Hb]; intros [| x] Hx; cbn [up scons fbound]; [lia |];
       apply (fbound_fren m); [lia | apply H; lia]).
  Qed.

  Lemma fbound_inst n φ ψ : fbound (S n) φ -> fbound n ψ -> fbound n (φ.[ψ/]).
  Proof.
    intros Hφ Hψ. apply (fbound_fsubst (S n)); [| done].
    intros [| x] Hx; cbn [scons fbound]; [done | lia].
  Qed.

  (** Unfolding a closed fixed point gives a closed formula. *)
  Lemma closed_unfold_mu φ : closed (μ' φ) -> closed (φ.[μ' φ/]).
  Proof. intros H. by apply fbound_inst. Qed.

  Lemma closed_unfold_nu φ : closed (ν' φ) -> closed (φ.[ν' φ/]).
  Proof. intros H. by apply fbound_inst. Qed.
End Bound.
