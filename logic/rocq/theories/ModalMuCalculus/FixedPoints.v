(** * FixedPoints: the Knaster–Tarski theorem for sets

    Start reading the μ-calculus tutorial here. The logics of this
    tutorial and of [FixedPointLogic] add to their connectives two
    _fixed-point operators_:

<<
      μ X. φ(X)      the least set X with φ(X) = X
      ν X. φ(X)      the greatest set X with φ(X) = X
>>

    This file develops the mathematics behind them, once, for sets
    represented as predicates [S : X → Prop]. Sets ordered by inclusion
    form a complete lattice. Knaster and Tarski's theorem (1955) says that
    every monotone operator [F] on a complete lattice has a least and a
    greatest fixed point, given by

<<
      lfp F  =  ⋂ { S | F S ⊆ S }        (the intersection of all prefixed points)
      gfp F  =  ⋃ { S | S ⊆ F S }        (the union of all postfixed points)
>>

    Both formulas are plain definitions below. Monotonicity is needed
    only to show that they are fixed points. The two halves of the
    theorem become the two reasoning principles used throughout:

    - _induction_ ([lfp_ind]): if [F S ⊆ S], then [lfp F ⊆ S];
    - _coinduction_ ([gfp_coind]): if [S ⊆ F S], then [S ⊆ gfp F].

    The last sections relate the two fixed points by complementation,
    which needs classical logic, and approximate [lfp F] from below by
    the iterates [∅, F ∅, F (F ∅), …]. *)

From stdpp Require Export prelude.
From Stdlib Require Import Classical_Prop.

(** ** Sets as predicates

    A set of elements of [X] is a predicate [X → Prop]. Inclusion [⊆]
    and extensional equality [≡] use stdpp's notation classes. Two sets
    with the same elements are [≡], but need not be [=]: proving [=]
    would need functional and propositional extensionality. *)
Section Sets.
  Context {X : Type}.
  Implicit Types S T : X -> Prop.

  #[export] Instance pred_subseteq : SubsetEq (X -> Prop) := λ S T, ∀ x, S x -> T x.
  #[export] Instance pred_equiv : Equiv (X -> Prop) := λ S T, ∀ x, S x ↔ T x.

  #[export] Instance pred_subseteq_preorder : PreOrder (⊆@{X -> Prop}).
  Proof. split; [intros S x; done | intros S T U HST HTU x Hx; auto]. Qed.

  #[export] Instance pred_equiv_equivalence : Equivalence (≡@{X -> Prop}).
  Proof.
    split.
    - intros S x. done.
    - intros S T H x. symmetry. apply H.
    - intros S T U H1 H2 x. etrans; [apply H1 | apply H2].
  Qed.

  Lemma pred_equiv_subseteq S T : S ≡ T ↔ S ⊆ T ∧ T ⊆ S.
  Proof. split; [intros H; split; intros x; apply H | intros [H1 H2] x; split; auto]. Qed.

  #[export] Instance pred_subseteq_proper :
    Proper ((≡) ==> (≡) ==> iff) (⊆@{X -> Prop}).
  Proof.
    intros S S' HS T T' HT. split; intros H x Hx; apply HT, H, HS, Hx.
  Qed.

  (** The empty set, the full set, and the complement. *)
  Definition pempty : X -> Prop := λ _, False.
  Definition pfull : X -> Prop := λ _, True.
  Definition pcompl S : X -> Prop := λ x, ¬ S x.
End Sets.

(** ** Monotone operators *)
Definition monotone {X} (F : (X -> Prop) -> (X -> Prop)) : Prop :=
  ∀ S T, S ⊆ T -> F S ⊆ F T.

(** A monotone operator respects [≡]. *)
Lemma monotone_equiv {X} (F : (X -> Prop) -> (X -> Prop)) S T :
  monotone F -> S ≡ T -> F S ≡ F T.
Proof.
  intros HF HST. apply pred_equiv_subseteq.
  apply pred_equiv_subseteq in HST as [H1 H2]. split; by apply HF.
Qed.

(** ** The least fixed point

    [lfp F] contains [x] when every prefixed point [S] ([F S ⊆ S])
    contains [x]. *)
Definition lfp {X} (F : (X -> Prop) -> (X -> Prop)) : X -> Prop :=
  λ x, ∀ S, F S ⊆ S -> S x.

Section Lfp.
  Context {X : Type} (F : (X -> Prop) -> (X -> Prop)).
  Implicit Types S T : X -> Prop.

  (** Induction (Park's rule). This needs no monotonicity. *)
  Lemma lfp_ind S : F S ⊆ S -> lfp F ⊆ S.
  Proof. intros HS x Hx. by apply Hx. Qed.

  Lemma lfp_fold : monotone F -> F (lfp F) ⊆ lfp F.
  Proof.
    intros HF x Hx S HS. apply HS. revert x Hx. apply HF.
    intros y Hy. by apply Hy.
  Qed.

  Lemma lfp_unfold : monotone F -> lfp F ⊆ F (lfp F).
  Proof.
    intros HF. apply lfp_ind. apply HF, lfp_fold, HF.
  Qed.

  (** Knaster–Tarski: [lfp F] is a fixed point, and it is below every
      prefixed point, hence below every fixed point. *)
  Theorem lfp_fixed : monotone F -> F (lfp F) ≡ lfp F.
  Proof. intros HF. apply pred_equiv_subseteq. split; [by apply lfp_fold | by apply lfp_unfold]. Qed.

  Theorem lfp_least S : F S ≡ S -> lfp F ⊆ S.
  Proof. intros HS. apply lfp_ind. by apply pred_equiv_subseteq in HS as [? _]. Qed.
End Lfp.

(** ** The greatest fixed point

    [gfp F] contains [x] when some postfixed point [S] ([S ⊆ F S])
    contains [x]. *)
Definition gfp {X} (F : (X -> Prop) -> (X -> Prop)) : X -> Prop :=
  λ x, ∃ S, S ⊆ F S ∧ S x.

Section Gfp.
  Context {X : Type} (F : (X -> Prop) -> (X -> Prop)).
  Implicit Types S T : X -> Prop.

  (** Coinduction. This needs no monotonicity. *)
  Lemma gfp_coind S : S ⊆ F S -> S ⊆ gfp F.
  Proof. intros HS x Hx. by exists S. Qed.

  Lemma gfp_unfold : monotone F -> gfp F ⊆ F (gfp F).
  Proof.
    intros HF x [S [HS Hx]]. apply (HF S (gfp F)); [by apply gfp_coind | by apply HS].
  Qed.

  Lemma gfp_fold : monotone F -> F (gfp F) ⊆ gfp F.
  Proof. intros HF. apply gfp_coind. apply HF, gfp_unfold, HF. Qed.

  Theorem gfp_fixed : monotone F -> F (gfp F) ≡ gfp F.
  Proof. intros HF. apply pred_equiv_subseteq. split; [by apply gfp_fold | by apply gfp_unfold]. Qed.

  Theorem gfp_greatest S : F S ≡ S -> S ⊆ gfp F.
  Proof. intros HS. apply gfp_coind. by apply pred_equiv_subseteq in HS as [_ ?]. Qed.
End Gfp.

(** ** Fixed points are monotone in the operator *)
Lemma lfp_mono {X} (F G : (X -> Prop) -> (X -> Prop)) :
  (∀ S, F S ⊆ G S) -> lfp F ⊆ lfp G.
Proof. intros HFG x Hx S HS. apply Hx. etrans; [apply HFG | exact HS]. Qed.

Lemma gfp_mono {X} (F G : (X -> Prop) -> (X -> Prop)) :
  (∀ S, F S ⊆ G S) -> gfp F ⊆ gfp G.
Proof. intros HFG x [S [HS Hx]]. exists S. split; [etrans; [exact HS | apply HFG] | done]. Qed.

Lemma lfp_equiv {X} (F G : (X -> Prop) -> (X -> Prop)) :
  (∀ S, F S ≡ G S) -> lfp F ≡ lfp G.
Proof.
  intros HFG. apply pred_equiv_subseteq. split; apply lfp_mono; intros S x; apply HFG.
Qed.

Lemma gfp_equiv {X} (F G : (X -> Prop) -> (X -> Prop)) :
  (∀ S, F S ≡ G S) -> gfp F ≡ gfp G.
Proof.
  intros HFG. apply pred_equiv_subseteq. split; apply gfp_mono; intros S x; apply HFG.
Qed.

(** ** Duality

    The _dual_ of [F] is [S ↦ ∁ F (∁ S)]. Complementation turns prefixed
    points of [F] into postfixed points of its dual, so the complement of
    the least fixed point is the greatest fixed point of the dual. This
    is the semantic reason why [¬ μX. φ(X)] is [νX. ¬φ(¬X)]. The proof
    is classical: double complements cancel only with excluded middle. *)
Definition dual {X} (F : (X -> Prop) -> (X -> Prop)) : (X -> Prop) -> (X -> Prop) :=
  λ S, pcompl (F (pcompl S)).

Lemma dual_monotone {X} (F : (X -> Prop) -> (X -> Prop)) : monotone F -> monotone (dual F).
Proof.
  intros HF S T HST x Hx HFx. apply Hx. clear Hx. revert x HFx. apply HF.
  intros y Hy HSy. by apply Hy, HST.
Qed.

Theorem lfp_compl {X} (F : (X -> Prop) -> (X -> Prop)) :
  monotone F -> pcompl (lfp F) ≡ gfp (dual F).
Proof.
  intros HF. apply pred_equiv_subseteq. split.
  - (* ∁ lfp F is a postfixed point of the dual *)
    apply gfp_coind. intros x Hx HFx. apply Hx, lfp_fold; [done |]. clear Hx.
    revert x HFx. apply HF. intros y Hy. apply NNPP. exact Hy.
  - (* every postfixed point of the dual misses lfp F *)
    intros x [S [HS Hx]] Hlfp. revert Hx. apply (Hlfp (pcompl S)).
    intros y Hy HSy. by apply (HS y HSy).
Qed.

Theorem gfp_compl {X} (F : (X -> Prop) -> (X -> Prop)) :
  monotone F -> pcompl (gfp F) ≡ lfp (dual F).
Proof.
  intros HF. apply pred_equiv_subseteq. split.
  - (* every prefixed point of the dual contains ∁ gfp F *)
    intros x Hx S HS. apply NNPP. intros HSx. apply Hx.
    exists (pcompl S). split; [| done].
    intros y Hy. apply NNPP. intros HFy. by apply Hy, HS.
  - (* lfp of the dual misses gfp F *)
    apply lfp_ind. intros x Hx Hgfp. apply Hx. apply gfp_unfold in Hgfp; [| done].
    clear Hx. revert x Hgfp. apply HF. intros y Hy Hny. by apply Hny.
Qed.

(** ** Approximants

    [approx F n] applies [F] to the empty set [n] times. For monotone [F]
    the iterates form an increasing chain below [lfp F]. If the chain
    stops growing, it has reached [lfp F]. In classical set theory, on a
    finite set of [k] elements this happens after at most [k] steps,
    which is how fixed points are computed in model checking. We do not
    prove this bound here. Constructively it needs more than finiteness
    of [X], because a predicate [X -> Prop] on even a one-element set can
    be any proposition: the bound holds for decidable predicates, as in
    an executable checker. *)
Fixpoint approx {X} (F : (X -> Prop) -> (X -> Prop)) (n : nat) : X -> Prop :=
  match n with
  | 0 => pempty
  | S n => F (approx F n)
  end.

Section Approximants.
  Context {X : Type} (F : (X -> Prop) -> (X -> Prop)) (HF : monotone F).

  Lemma approx_chain n : approx F n ⊆ approx F (S n).
  Proof.
    induction n as [| n IH]; [by intros x ? |]. cbn. by apply HF.
  Qed.

  Lemma approx_lfp n : approx F n ⊆ lfp F.
  Proof.
    induction n as [| n IH]; [by intros x ? |]. cbn.
    etrans; [by apply HF | by apply lfp_fold].
  Qed.

  (** A stable iterate is the least fixed point. *)
  Theorem approx_stable n : approx F (S n) ⊆ approx F n -> lfp F ≡ approx F n.
  Proof.
    intros Hst. apply pred_equiv_subseteq. split; [by apply lfp_ind | apply approx_lfp].
  Qed.
End Approximants.

(** The dual approximants start from the full set and decrease towards
    [gfp F]. *)
Fixpoint coapprox {X} (F : (X -> Prop) -> (X -> Prop)) (n : nat) : X -> Prop :=
  match n with
  | 0 => pfull
  | S n => F (coapprox F n)
  end.

Section CoApproximants.
  Context {X : Type} (F : (X -> Prop) -> (X -> Prop)) (HF : monotone F).

  Lemma coapprox_chain n : coapprox F (S n) ⊆ coapprox F n.
  Proof.
    induction n as [| n IH]; [by intros x ? |]. cbn. by apply HF.
  Qed.

  Lemma gfp_coapprox n : gfp F ⊆ coapprox F n.
  Proof.
    induction n as [| n IH]; [by intros x ? |]. cbn.
    etrans; [by apply gfp_unfold | by apply HF].
  Qed.

  Theorem coapprox_stable n : coapprox F n ⊆ coapprox F (S n) -> gfp F ≡ coapprox F n.
  Proof.
    intros Hst. apply pred_equiv_subseteq. split; [apply gfp_coapprox | by apply gfp_coind].
  Qed.
End CoApproximants.
