(** * Semantics: formulas as sets of states

    A formula of the μ-calculus is interpreted in a _labelled transition
    system_ (LTS): a set of states, a transition relation for each
    action [a], and a valuation saying which atomic propositions hold in
    which state. The meaning of a formula is the set of states where it
    holds.

    A formula with free fixpoint variables needs an _environment_ [ρ]
    that gives a set of states to each variable. The meaning [⟦φ⟧ρ] is
    defined by recursion on [φ]:

<<
      ⟦p⟧ρ        =  the states where p holds
      ⟦¬p⟧ρ       =  the states where p does not hold
      ⟦X⟧ρ        =  ρ(X)
      ⟦φ ∧ ψ⟧ρ    =  ⟦φ⟧ρ ∩ ⟦ψ⟧ρ                  (and ⊤, ⊥, ∨ likewise)
      ⟦□{a} φ⟧ρ   =  { s | every a-successor of s is in ⟦φ⟧ρ }
      ⟦◇{a} φ⟧ρ   =  { s | some a-successor of s is in ⟦φ⟧ρ }
      ⟦μX. φ⟧ρ    =  lfp (T ↦ ⟦φ⟧ρ[X := T])
      ⟦νX. φ⟧ρ    =  gfp (T ↦ ⟦φ⟧ρ[X := T])
>>

    The fixed points are those of [FixedPoints.v]. They are defined for
    any operator, but they only behave as fixed points when the
    operator is monotone. The first theorem, [den_mono], shows that it
    always is: this is where negation normal form pays off.

    The rest of the file connects the syntax of [Syntax.v] with the
    semantics:

    - _substitution_: the meaning of [φ.[σ]] is the meaning of [φ] in
      the environment that maps [x] to the meaning of [σ x];
    - _unfolding_: [μ' φ] and its unfolding [φ.[μ' φ/]] have the same
      meaning, and so do [ν' φ] and [φ.[ν' φ/]];
    - _induction and coinduction_ at the level of formulas;
    - _negation_: [neg φ] means the complement of [φ] when [φ] is
      closed. This needs classical logic;
    - _approximants_: [μ' φ] is approached from below by finite
      iterations, but in general it is not reached by them.

    Equality of sets is always [≡], extensional equality. *)

From ModalMuCalculus Require Export Syntax.
From Stdlib Require Import Classical_Prop.

Local Open Scope mu_scope.

(** ** Labelled transition systems

    [trans a s t] means that [s] has an [a]-transition to [t].
    [val p s] means that the atomic proposition [p] holds in [s]. The
    model is left implicit in [trans] and [val]: Rocq finds it from the
    type [state M] of the states. A concrete state, such as [None] or
    [0], has the type of the carrier, not [state M], and Rocq cannot
    find [M] from it. Such a state needs an ascription, as in
    [(None : state omega_lts)] below, or the model given explicitly, as
    in [@trans omega_lts]. *)
Record lts : Type := Lts {
  state : Type;
  trans : nat -> state -> state -> Prop;
  val : nat -> state -> Prop
}.
Arguments trans {_} _ _ _.
Arguments val {_} _ _.

(** An environment gives a set of states to every fixpoint variable. *)
Notation env M := (nat -> state M -> Prop).

(** ** The meaning of a formula

    The recursive call in the [μ'] case is on the body [φ], with the
    extended environment [T .: ρ]. This is structural recursion, even
    though the call happens inside the operator passed to [lfp].

    The scope [mu_scope] is open, so [∧], [∨] and [¬] would be read as
    formula connectives. The ascriptions [: Prop] make Rocq read them
    as the connectives of [Prop]. *)
Fixpoint den {M : lts} (ρ : env M) (φ : form) : state M -> Prop :=
  match φ with
  | #p => val p
  | ¬#p => λ s, (¬ val p s : Prop)
  | $x => ρ x
  | ⊤ => pfull
  | ⊥ => pempty
  | φ ∧ ψ => λ s, (den ρ φ s ∧ den ρ ψ s : Prop)
  | φ ∨ ψ => λ s, (den ρ φ s ∨ den ρ ψ s : Prop)
  | □{a} φ => λ s, ∀ t, trans a s t -> den ρ φ t
  | ◇{a} φ => λ s, ∃ t, (trans a s t ∧ den ρ φ t : Prop)
  | μ' φ => lfp (λ T, den (T .: ρ) φ)
  | ν' φ => gfp (λ T, den (T .: ρ) φ)
  end.

Notation "⟦ φ ⟧ ρ" := (den ρ φ)
  (at level 1, φ at level 200, ρ at level 1, format "⟦ φ ⟧ ρ") : mu_scope.

(** A closed formula is _satisfied_ by a state [s] when [s] is in its
    meaning under the empty environment. Any other environment would do
    as well ([sat_den]). [sat] accepts open formulas too, and then reads
    every free variable as the empty set: [s ⊨ $0] is [False], although
    [$0] holds everywhere under the environment [λ _ _, True]. Use [den]
    with an explicit environment for open formulas. Note that
    [¬ (s ⊨ φ)] needs the parentheses. *)
Definition sat {M : lts} (s : state M) (φ : form) : Prop := ⟦φ⟧(λ _, pempty) s.

Notation "s ⊨ φ" := (sat s φ) (at level 92, no associativity) : mu_scope.

(** ** Positivity

    Enlarging the sets of the environment enlarges the meaning. The
    proof is a plain induction: every clause of [den] is monotone in
    the sets it uses, including [lfp] and [gfp] ([lfp_mono],
    [gfp_mono]). In a syntax with an unrestricted negation the [¬φ]
    case would fail, and a positivity side condition would be needed. *)
Section Monotone.
  Context {M : lts}.
  Implicit Types (ρ : env M) (T U : state M -> Prop).

  Theorem den_mono ρ ρ' φ : (∀ x, ρ x ⊆ ρ' x) -> ⟦φ⟧ρ ⊆ ⟦φ⟧ρ'.
  Proof.
    revert ρ ρ'. induction φ as [p | p | x | | | φ1 IH1 φ2 IH2 | φ1 IH1 φ2 IH2
                                 | a φ IH | a φ IH | φ IH | φ IH];
      intros ρ ρ' H; cbn [den].
    - done.
    - done.
    - apply H.
    - done.
    - done.
    - intros s [H1 H2]. split; [by apply (IH1 ρ ρ') | by apply (IH2 ρ ρ')].
    - intros s [H1 | H2]; [left; by apply (IH1 ρ ρ') | right; by apply (IH2 ρ ρ')].
    - intros s Hs t Ht. apply (IH ρ ρ'); [done |]. by apply Hs.
    - intros s [t [Ht Hs]]. exists t. split; [done |]. by apply (IH ρ ρ').
    - apply lfp_mono. intros T. apply IH. intros [| x]; [done | apply H].
    - apply gfp_mono. intros T. apply IH. intros [| x]; [done | apply H].
  Qed.

  (** So the operator of every fixed point is monotone, and the
      Knaster–Tarski theorems of [FixedPoints.v] apply to it. *)
  Corollary den_monotone ρ φ : monotone (λ T, ⟦φ⟧(T .: ρ)).
  Proof. intros T U HTU. apply den_mono. intros [| x]; [done | done]. Qed.

  (** Extensionally equal environments give equal meanings. *)
  Corollary den_ext ρ ρ' φ : (∀ x, ρ x ≡ ρ' x) -> ⟦φ⟧ρ ≡ ⟦φ⟧ρ'.
  Proof.
    intros H. apply pred_equiv_subseteq.
    split; apply den_mono; intros x s Hs; by apply (H x s).
  Qed.
End Monotone.

(** ** Closed formulas

    The meaning of [φ] only depends on the sets given to its free
    variables. In particular a closed formula does not depend on the
    environment at all. *)
Section Closed.
  Context {M : lts}.
  Implicit Types (ρ : env M).

  Lemma den_fbound_mono n ρ ρ' φ :
    (∀ x, x < n -> ρ x ⊆ ρ' x) -> fbound n φ -> ⟦φ⟧ρ ⊆ ⟦φ⟧ρ'.
  Proof.
    revert n ρ ρ'. induction φ as [p | p | x | | | φ1 IH1 φ2 IH2 | φ1 IH1 φ2 IH2
                                   | a φ IH | a φ IH | φ IH | φ IH];
      intros n ρ ρ' H Hb; cbn [fbound] in Hb; cbn [den].
    - done.
    - done.
    - by apply H.
    - done.
    - done.
    - destruct Hb as [Hb1 Hb2].
      intros s [H1 H2]. split; [by apply (IH1 n ρ ρ') | by apply (IH2 n ρ ρ')].
    - destruct Hb as [Hb1 Hb2].
      intros s [H1 | H2]; [left; by apply (IH1 n ρ ρ') | right; by apply (IH2 n ρ ρ')].
    - intros s Hs t Ht. apply (IH n ρ ρ'); [done | done |]. by apply Hs.
    - intros s [t [Ht Hs]]. exists t. split; [done |]. by apply (IH n ρ ρ').
    - apply lfp_mono. intros T. apply (IH (S n)); [| done].
      intros [| x] Hx; [done |]. apply H. lia.
    - apply gfp_mono. intros T. apply (IH (S n)); [| done].
      intros [| x] Hx; [done |]. apply H. lia.
  Qed.

  Lemma den_fbound_ext n ρ ρ' φ :
    (∀ x, x < n -> ρ x ≡ ρ' x) -> fbound n φ -> ⟦φ⟧ρ ≡ ⟦φ⟧ρ'.
  Proof.
    intros H Hb. apply pred_equiv_subseteq.
    split; apply (den_fbound_mono n); try done;
      intros x Hx s Hs; by apply (H x Hx s).
  Qed.

  Theorem den_closed ρ ρ' φ : closed φ -> ⟦φ⟧ρ ≡ ⟦φ⟧ρ'.
  Proof. intros Hc. apply (den_fbound_ext 0); [lia | done]. Qed.

  Corollary sat_den ρ φ (s : state M) : closed φ -> s ⊨ φ ↔ ⟦φ⟧ρ s.
  Proof. intros Hc. apply (den_closed _ _ _ Hc s). Qed.
End Closed.

(** ** Renaming and substitution

    Syntactic substitution is semantic composition. Renaming [φ] by [ξ]
    is the same as looking up variables through [ξ]:

<<
      ⟦fren ξ φ⟧ρ  ≡  ⟦φ⟧(ρ ∘ ξ)
      ⟦φ.[σ]⟧ρ     ≡  ⟦φ⟧(x ↦ ⟦σ x⟧ρ)
>>

    Both are proved by induction on [φ], for all [ρ] at once. The only
    real work is in the binder cases, where the environment is extended
    by a set [T] and the renaming or substitution is lifted. *)
Section Substitution.
  Context {M : lts}.
  Implicit Types (ρ : env M) (ξ : nat -> nat) (σ : nat -> form).

  Theorem den_fren ρ ξ φ : ⟦fren ξ φ⟧ρ ≡ ⟦φ⟧(λ x, ρ (ξ x)).
  Proof.
    revert ρ ξ. induction φ as [p | p | x | | | φ1 IH1 φ2 IH2 | φ1 IH1 φ2 IH2
                                 | a φ IH | a φ IH | φ IH | φ IH];
      intros ρ ξ; cbn [fren den].
    - done.
    - done.
    - done.
    - done.
    - done.
    - intros s. cbn. by rewrite (IH1 ρ ξ s), (IH2 ρ ξ s).
    - intros s. cbn. by rewrite (IH1 ρ ξ s), (IH2 ρ ξ s).
    - intros s. split; intros Hs t Ht; apply (IH ρ ξ t); by apply Hs.
    - intros s. split; intros [t [Ht Hs]]; exists t; split; try done; by apply (IH ρ ξ t).
    - apply lfp_equiv. intros T. etrans; [apply IH |].
      apply den_ext. by intros [| x].
    - apply gfp_equiv. intros T. etrans; [apply IH |].
      apply den_ext. by intros [| x].
  Qed.

  Theorem den_fsubst ρ σ φ : ⟦φ.[σ]⟧ρ ≡ ⟦φ⟧(λ x, ⟦σ x⟧ρ).
  Proof.
    revert ρ σ. induction φ as [p | p | x | | | φ1 IH1 φ2 IH2 | φ1 IH1 φ2 IH2
                                 | a φ IH | a φ IH | φ IH | φ IH];
      intros ρ σ; cbn [fsubst den].
    - done.
    - done.
    - done.
    - done.
    - done.
    - intros s. cbn. by rewrite (IH1 ρ σ s), (IH2 ρ σ s).
    - intros s. cbn. by rewrite (IH1 ρ σ s), (IH2 ρ σ s).
    - intros s. split; intros Hs t Ht; apply (IH ρ σ t); by apply Hs.
    - intros s. split; intros [t [Ht Hs]]; exists t; split; try done; by apply (IH ρ σ t).
    - (* the weakened formula [fren S (σ x)] ignores the new set [T] *)
      apply lfp_equiv. intros T. etrans; [apply IH |].
      apply den_ext. intros [| x]; [done |]. cbn [up scons].
      etrans; [apply den_fren |]. by apply den_ext.
    - apply gfp_equiv. intros T. etrans; [apply IH |].
      apply den_ext. intros [| x]; [done |]. cbn [up scons].
      etrans; [apply den_fren |]. by apply den_ext.
  Qed.

  (** Instantiation [φ.[ψ/]] means: interpret the variable [0] of [φ]
      as the meaning of [ψ]. *)
  Corollary den_inst ρ φ ψ : ⟦φ.[ψ/]⟧ρ ≡ ⟦φ⟧(⟦ψ⟧ρ .: ρ).
  Proof. etrans; [apply den_fsubst |]. apply den_ext. by intros [| x]. Qed.
End Substitution.

(** ** Unfolding, induction and coinduction

    The Knaster–Tarski theorems, read through [den_inst], become laws
    about formulas. The fixed-point equation is the _unfolding_ law:

<<
      μX. φ(X)  ≡  φ(μX. φ(X))          ν X. φ(X)  ≡  φ(νX. φ(X))
>>

    Induction says that [μ' φ] implies every [ψ] that is closed under
    [φ]; coinduction says that every [ψ] that reproduces itself through
    [φ] implies [ν' φ]:

<<
       φ(ψ) ⊆ ψ                        ψ ⊆ φ(ψ)
     ------------ (Park)             ------------ (coinduction)
     μX. φ(X) ⊆ ψ                    ψ ⊆ νX. φ(X)
>>

    These four laws are the fixed-point rules of Kozen's proof system
    ([Kozen.v]). *)
Section Unfolding.
  Context {M : lts}.
  Implicit Types (ρ : env M).

  Theorem den_mu_unfold ρ φ : ⟦μ' φ⟧ρ ≡ ⟦φ.[μ' φ/]⟧ρ.
  Proof.
    symmetry. etrans; [apply den_inst |].
    apply (lfp_fixed (λ T, ⟦φ⟧(T .: ρ))), den_monotone.
  Qed.

  Theorem den_nu_unfold ρ φ : ⟦ν' φ⟧ρ ≡ ⟦φ.[ν' φ/]⟧ρ.
  Proof.
    symmetry. etrans; [apply den_inst |].
    apply (gfp_fixed (λ T, ⟦φ⟧(T .: ρ))), den_monotone.
  Qed.

  (** Neither rule needs monotonicity. *)
  Theorem den_mu_ind ρ φ ψ : ⟦φ.[ψ/]⟧ρ ⊆ ⟦ψ⟧ρ -> ⟦μ' φ⟧ρ ⊆ ⟦ψ⟧ρ.
  Proof.
    intros H. apply lfp_ind. intros s Hs. apply H. by apply (den_inst ρ φ ψ s).
  Qed.

  Theorem den_nu_coind ρ φ ψ : ⟦ψ⟧ρ ⊆ ⟦φ.[ψ/]⟧ρ -> ⟦ψ⟧ρ ⊆ ⟦ν' φ⟧ρ.
  Proof.
    intros H. apply gfp_coind. intros s Hs. apply (den_inst ρ φ ψ s). by apply H.
  Qed.
End Unfolding.

(** ** Negation

    Complementing a set twice gives the set back, classically. *)
Lemma pcompl_pcompl {X} (T : X -> Prop) : pcompl (pcompl T) ≡ T.
Proof. intros x. split; [apply NNPP | intros Hx Hn; by apply Hn]. Qed.

(** The defined negation [neg] of [Syntax.v] is the semantic complement,
    provided the free variables are complemented too:

<<
      ⟦neg φ⟧(∁ ∘ ρ)  ≡  ∁ ⟦φ⟧ρ
>>

    Most cases are De Morgan laws. Two of them are classical:
    [¬(A ∧ B) → ¬A ∨ ¬B] and [¬∀ → ∃¬]. The fixed-point cases are
    [lfp_compl] and [gfp_compl] of [FixedPoints.v]: the complement of a
    least fixed point is the greatest fixed point of the dual operator
    [T ↦ ∁ ⟦φ⟧(∁T .: ρ)]. By induction this dual operator is
    [T ↦ ⟦neg φ⟧(∁∁T .: ∁ ∘ ρ)], and [∁∁T ≡ T]. This is why [neg]
    leaves variables alone. *)
Theorem den_neg {M : lts} (ρ : env M) φ :
  ⟦neg φ⟧(λ x, pcompl (ρ x)) ≡ pcompl (⟦φ⟧ρ).
Proof.
  revert ρ. induction φ as [p | p | x | | | φ1 IH1 φ2 IH2 | φ1 IH1 φ2 IH2
                               | a φ IH | a φ IH | φ IH | φ IH];
    intros ρ; cbn [neg den].
  - done.
  - (* ¬¬p is p *)
    apply (symmetry (pcompl_pcompl (val p))).
  - done.
  - intros s. unfold pcompl, pempty, pfull. tauto.
  - intros s. unfold pcompl, pempty, pfull. tauto.
  - intros s. rewrite (IH1 ρ s), (IH2 ρ s). unfold pcompl.
    split; [intros [Hn | Hn] [H1 H2]; auto | apply not_and_or].
  - intros s. rewrite (IH1 ρ s), (IH2 ρ s). unfold pcompl. tauto.
  - (* "some successor fails φ" is "not every successor satisfies φ" *)
    intros s. split.
    + intros [t [Ht Hn]] Hall. apply (IH ρ t) in Hn. by apply Hn, Hall.
    + intros Hn. apply NNPP. intros Hno. apply Hn. intros t Ht.
      apply NNPP. intros Hφ. apply Hno. exists t. split; [done |].
      by apply (IH ρ t).
  - intros s. split.
    + intros Hall [t [Ht Hφ]]. exact (proj1 (IH ρ t) (Hall t Ht) Hφ).
    + intros Hn t Ht. apply (IH ρ t). intros Hφ. apply Hn. by exists t.
  - (* ∁ lfp F ≡ gfp (dual F) *)
    symmetry. etrans; [apply (lfp_compl (λ T, ⟦φ⟧(T .: ρ))), den_monotone |].
    apply gfp_equiv. intros T. unfold dual.
    etrans; [symmetry; apply (IH (pcompl T .: ρ)) |].
    apply den_ext. intros [| x]; [apply pcompl_pcompl | done].
  - (* ∁ gfp F ≡ lfp (dual F) *)
    symmetry. etrans; [apply (gfp_compl (λ T, ⟦φ⟧(T .: ρ))), den_monotone |].
    apply lfp_equiv. intros T. unfold dual.
    etrans; [symmetry; apply (IH (pcompl T .: ρ)) |].
    apply den_ext. intros [| x]; [apply pcompl_pcompl | done].
Qed.

(** For a closed formula the environment does not matter, so [neg] is
    exactly classical negation. *)
Corollary sat_neg {M : lts} (s : state M) φ : closed φ -> s ⊨ neg φ ↔ ¬ (s ⊨ φ).
Proof.
  intros Hc. unfold sat.
  rewrite (den_closed (λ _, pempty) (λ _, pcompl pempty) (neg φ)
             (proj2 (closed_neg φ) Hc) s).
  apply (den_neg (λ _, pempty) φ s).
Qed.

(** ** Approximants

    By [FixedPoints.v], the iterates [∅, F ∅, F (F ∅), …] of the
    operator [F T = ⟦φ⟧(T .: ρ)] lie below [⟦μ' φ⟧ρ], and the
    co-iterates [full, F full, …] lie above [⟦ν' φ⟧ρ]. When the
    iteration becomes stable, it has reached the fixed point
    ([approx_stable], [den_mu_stable] take stability as a hypothesis).
    In classical set semantics, on a finite LTS this always happens,
    after at most as many steps as there are states, and this is how
    model checkers evaluate fixed points. We do not prove this here.

    The bound is a classical statement, because labels and transitions
    are arbitrary propositions. Take one state, whose atom [0] and
    self-loop both hold exactly when [P : Prop] holds, and the body
    [#0 ∨ □X]. Round two always contains the state, while round one
    does so exactly when [P ∨ ¬P]. A constructive proof that one round
    suffices would decide every [P] ([one_state_bound_em] below). For
    an executable checker with a
    finite enumeration of states, decidable labels, transitions and
    environments, the bound is constructive. *)
Section Approximants.
  Context {M : lts}.
  Implicit Types (ρ : env M).

  Lemma approx_den_mu ρ φ n : approx (λ T, ⟦φ⟧(T .: ρ)) n ⊆ ⟦μ' φ⟧ρ.
  Proof. apply (approx_lfp (λ T, ⟦φ⟧(T .: ρ))), den_monotone. Qed.

  Lemma den_nu_coapprox ρ φ n : ⟦ν' φ⟧ρ ⊆ coapprox (λ T, ⟦φ⟧(T .: ρ)) n.
  Proof. apply (gfp_coapprox (λ T, ⟦φ⟧(T .: ρ))), den_monotone. Qed.

  Lemma den_mu_stable ρ φ n :
    approx (λ T, ⟦φ⟧(T .: ρ)) (S n) ⊆ approx (λ T, ⟦φ⟧(T .: ρ)) n ->
    ⟦μ' φ⟧ρ ≡ approx (λ T, ⟦φ⟧(T .: ρ)) n.
  Proof. apply (approx_stable (λ T, ⟦φ⟧(T .: ρ))), den_monotone. Qed.

  Lemma den_nu_stable ρ φ n :
    coapprox (λ T, ⟦φ⟧(T .: ρ)) n ⊆ coapprox (λ T, ⟦φ⟧(T .: ρ)) (S n) ->
    ⟦ν' φ⟧ρ ≡ coapprox (λ T, ⟦φ⟧(T .: ρ)) n.
  Proof. apply (coapprox_stable (λ T, ⟦φ⟧(T .: ρ))), den_monotone. Qed.
End Approximants.

(** The one-state example from the introduction of this section: a
    general proof that its iteration is stable after one round would
    give excluded middle. *)
Definition one_state_lts (P : Prop) : lts :=
  {| state := unit; trans _ _ _ := P; val _ _ := P |}.

Example one_state_bound_em :
  (∀ P, approx (λ T, @den (one_state_lts P) (T .: (λ _, pempty)) (#0 ∨ □{0} $0)) 2
        ⊆ approx (λ T, @den (one_state_lts P) (T .: (λ _, pempty)) (#0 ∨ □{0} $0)) 1) ->
  ∀ P : Prop, P ∨ ¬ P.
Proof.
  intros bound P.
  destruct (bound P tt) as [Hp | Hbox].
  - right. intros [] Hp. left. exact Hp.
  - left. exact Hp.
  - right. exact (Hbox tt).
Qed.

(** On an infinite LTS the finite iterates may never reach the least
    fixed point. Consider the states [Some 0, Some 1, …] and one more
    state [None], with transitions

<<
      None ──→ Some n   for every n          Some (n+1) ──→ Some n
>>

    Every path is finite, so [μ' □{0} $0] ("every path is finite") holds
    everywhere. The [k]-th iterate contains the states from which every
    path has fewer than [k] steps. [Some n] enters at stage [n+1], but
    [None] has paths of every length and enters at no finite stage. It
    enters at stage [ω+1]: the approximants must in general be indexed
    by ordinals, not by natural numbers. *)
Definition omega_lts : lts := {|
  state := option nat;
  trans _ s t :=
    match s, t with
    | None, Some _ => True
    | Some (S n), Some m => m = n
    | _, _ => False
    end;
  val _ _ := False
|}.

Section Omega.
  Let F : (state omega_lts -> Prop) -> state omega_lts -> Prop :=
    λ T, ⟦□{0} $0⟧(T .: λ _, pempty).

  (** The state [Some m] is in the [k]-th iterate only if [m < k]. *)
  Lemma omega_approx k m : approx F k (Some m) -> m < k.
  Proof.
    revert m. induction k as [| k IH]; intros m Hk; cbn in Hk; [done |].
    destruct m as [| m]; [lia |].
    enough (m < k) by lia. apply IH, Hk. done.
  Qed.

  Lemma omega_None_not_approx k : ¬ approx F k None.
  Proof.
    intros Hk. destruct k as [| k]; cbn in Hk; [done |].
    specialize (Hk (Some k) I). apply omega_approx in Hk. lia.
  Qed.

  Lemma omega_None_sat : (None : state omega_lts) ⊨ μ' □{0} $0.
  Proof.
    (* [None] is in the fixed point because all its successors are *)
    apply (lfp_fold F (den_monotone _ _)).
    intros [m |] []. apply (approx_den_mu (λ _, pempty) (□{0} $0) (S m)).
    (* [Some m] is in the iterate [S m], by induction on [m] *)
    induction m as [| m IH]; cbn.
    - intros t [].
    - intros [t |] Ht; [| done]. cbn in Ht. subst t. exact IH.
  Qed.

  (** [None] satisfies the least fixed point, but no approximant. *)
  Example omega_approximants :
    ((None : state omega_lts) ⊨ μ' □{0} $0) ∧ ∀ k, ¬ approx F k None.
  Proof. split; [apply omega_None_sat | apply omega_None_not_approx]. Qed.
End Omega.
