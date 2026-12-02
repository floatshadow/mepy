(** * Kozen: an axiomatization of the μ-calculus

    [Semantics.v] gives each formula a meaning, a set of states. This
    file gives a _proof system_: rules that derive [ψ] from [φ] without
    looking at any model. The axioms are those Kozen proposed in the
    paper that introduced the modal μ-calculus (1983). Kozen wrote them
    as equations, with a negation that applies to any formula. Here they
    are adapted to negation normal form and, as in the other tutorials
    of this repository, to a judgement with exactly one formula on each
    side:

<<
      φ ⊢ ψ          "ψ follows from φ"
>>

    ** The algebraic reading

    Fix a labelled transition system. Its sets of states, ordered by
    inclusion, form a _complete Boolean algebra_. The modalities are
    _operators_ on this algebra: [□{a}] preserves finite intersections,
    [◇{a}] preserves finite unions. Such a structure is called a Boolean
    algebra with operators. The fixed-point formulas [μ' φ] and [ν' φ]
    denote the least and greatest fixed points that exist by the
    Knaster–Tarski theorem of [FixedPoints.v].

    Every rule below states one law of this algebra, read as an
    inequality [⊆]:

<<
      ⊢ is a preorder                      ax, cut
      ⊤ and ⊥ are top and bottom           topI, botE
      ∧ and ∨ are meet and join            andI, andE1, andE2, orI1, orI2, orE
      the lattice is distributive          distr
      □{a} preserves ⊤ and ∧               box_mono, box_top, box_and
      ◇{a} preserves ⊥ and ∨               dia_mono, dia_bot, dia_or
      □ and ◇ interact                     box_dia, box_or
      neg is a complement                  compl_bot, compl_top
      μ' is the least prefixed point       mu_fold, mu_ind
      ν' is the greatest postfixed point   nu_unfold, nu_coind
>>

    The fixed-point rules are the four laws of [Semantics.v]:

<<
      ------------------ μ-fold          φ.[ψ/] ⊢ ψ
      φ.[μ' φ/] ⊢ μ' φ                  ------------ μ-ind (Park)
                                          μ' φ ⊢ ψ

      -------------------- ν-unfold      ψ ⊢ φ.[ψ/]
      ν' φ ⊢ φ.[ν' φ/]                  ------------ ν-coind
                                          ψ ⊢ ν' φ
>>

    Only one half of each fixed-point equation is an axiom. The other
    half, [μ' φ ⊢ φ.[μ' φ/]], is derivable from folding and Park
    induction, exactly as in the proof of the Knaster–Tarski theorem.
    The last sections of this file carry out that derivation. It needs
    a lemma that is interesting on its own: derivations are closed
    under substitution.

    ** Three points specific to this calculus

    _Distributivity._ In [IntuitionisticPropositionalLogic] the law
    [φ ∧ (ψ ∨ χ) ⊢ (φ ∧ ψ) ∨ (φ ∧ χ)] is derived using implication.
    The μ-calculus in negation normal form has no implication, so the
    law must be an axiom.

    _Two interaction laws._ With a full negation, [□{a} φ] can be
    defined as [¬◇{a}¬φ], and the two modalities need no axiom linking
    them. In negation normal form both are primitive, so the link must
    be stated. Dunn (1995), in his study of positive modal logic, found
    two laws that do this:

<<
      □{a} φ ∧ ◇{a} ψ  ⊢  ◇{a} (φ ∧ ψ)          box_dia
      □{a} (φ ∨ ψ)  ⊢  □{a} φ ∨ ◇{a} ψ          box_or
>>

    The complement rules below express the same duality, but only for
    closed formulas, so they cannot replace these two laws when [φ] or
    [ψ] has free variables.

    _Complements need closed formulas._ [neg φ] is the complement of
    [φ] only when [φ] is closed ([Semantics.v]). For a free variable,
    [neg ($0) = $0], so the open instances of the complement laws would
    say [$0 ∧ $0 ⊢ ⊥] and [⊤ ⊢ $0 ∨ $0]. Both are false when [$0]
    denotes the full set, respectively the empty set. The rules
    [compl_bot] and [compl_top] therefore require [closed φ]. The
    examples [compl_bot_open] and [compl_top_open] below check the
    counterexamples with the soundness theorem. Closedness is decidable
    ([closed_dec]), so the side condition can be checked by computation.

    ** Soundness and completeness

    The main theorem, [soundness], says that every derivable [φ ⊢ ψ]
    holds in every model, for every environment. The converse,
    _completeness_, was left open by Kozen, who proved it only for a
    restricted class of formulas. Walukiewicz (2000) proved it for
    Kozen's original system, with full negation, by a long argument
    through automata and games. That proof is not formalized here.
    Nor do we prove that the adaptation in this file derives as much as
    Kozen's system: we only prove that it is sound.

    ** Plan

    - the rules, and the preorder [⊢];
    - soundness, and two consequences: the system is consistent, and
      the side condition [closed φ] cannot be dropped;
    - derived rules: monotonicity of every connective, small modal
      laws, contraposition for closed formulas;
    - substitution: derivations are closed under renaming and
      substitution, and [⊢] is monotone in the substituted formulas;
    - the derived unfolding [μ' φ ⊢ φ.[μ' φ/]] and folding
      [φ.[ν' φ/] ⊢ ν' φ];
    - duality: for closed instances, both rules for [ν'] are derivable
      from the rules for [μ'];
    - examples: reachability and invariants. *)

From ModalMuCalculus Require Export Semantics.
From Stdlib Require Import Classical_Prop.

Local Open Scope mu_scope.

Reserved Notation "φ ⊢ ψ" (at level 92, no associativity).

(** ** The rules

    The propositional rules are those of
    [IntuitionisticPropositionalLogic.Entails], without implication.
    The modal and fixed-point rules are axioms, except the monotonicity
    rules of the modalities and the two fixed-point rules [mu_ind] and
    [nu_coind], which have a premise.

    Formulas may contain free variables. A derivation of [φ ⊢ ψ] with
    free variables then means: [ψ] follows from [φ] whatever sets the
    variables denote. *)
Inductive entails : form -> form -> Prop :=
(* identity and composition *)
| ax φ :
    φ ⊢ φ
| cut φ ψ χ :
    φ ⊢ ψ ->
    ψ ⊢ χ ->
    φ ⊢ χ
(* the lattice *)
| topI φ :
    φ ⊢ ⊤
| botE φ :
    ⊥ ⊢ φ
| andI χ φ ψ :
    χ ⊢ φ ->
    χ ⊢ ψ ->
    χ ⊢ φ ∧ ψ
| andE1 φ ψ :
    φ ∧ ψ ⊢ φ
| andE2 φ ψ :
    φ ∧ ψ ⊢ ψ
| orI1 φ ψ :
    φ ⊢ φ ∨ ψ
| orI2 φ ψ :
    ψ ⊢ φ ∨ ψ
| orE φ ψ χ :
    φ ⊢ χ ->
    ψ ⊢ χ ->
    φ ∨ ψ ⊢ χ
| distr φ ψ χ :
    φ ∧ (ψ ∨ χ) ⊢ (φ ∧ ψ) ∨ (φ ∧ χ)
(* the modalities *)
| box_mono a φ ψ :
    φ ⊢ ψ ->
    □{a} φ ⊢ □{a} ψ
| dia_mono a φ ψ :
    φ ⊢ ψ ->
    ◇{a} φ ⊢ ◇{a} ψ
| box_top a :
    ⊤ ⊢ □{a} ⊤
| box_and a φ ψ :
    □{a} φ ∧ □{a} ψ ⊢ □{a} (φ ∧ ψ)
| dia_bot a :
    ◇{a} ⊥ ⊢ ⊥
| dia_or a φ ψ :
    ◇{a} (φ ∨ ψ) ⊢ ◇{a} φ ∨ ◇{a} ψ
| box_dia a φ ψ :
    □{a} φ ∧ ◇{a} ψ ⊢ ◇{a} (φ ∧ ψ)
| box_or a φ ψ :
    □{a} (φ ∨ ψ) ⊢ □{a} φ ∨ ◇{a} ψ
(* complements, for closed formulas only *)
| compl_bot φ :
    closed φ ->
    φ ∧ neg φ ⊢ ⊥
| compl_top φ :
    closed φ ->
    ⊤ ⊢ φ ∨ neg φ
(* fixed points *)
| mu_fold φ :
    φ.[μ' φ/] ⊢ μ' φ
| mu_ind φ ψ :
    φ.[ψ/] ⊢ ψ ->
    μ' φ ⊢ ψ
| nu_unfold φ :
    ν' φ ⊢ φ.[ν' φ/]
| nu_coind φ ψ :
    ψ ⊢ φ.[ψ/] ->
    ψ ⊢ ν' φ
where "φ ⊢ ψ" := (entails φ ψ) : mu_scope.

Notation "φ ⊬ ψ" := (not (φ ⊢ ψ)) (at level 92, no associativity) : mu_scope.

(** The axiom K of modal logic, [□(φ → ψ) → □φ → □ψ], mentions
    implication. Without implication, its content is that [□{a}] is
    monotone and preserves [⊤] and [∧]: the rules [box_mono], [box_top]
    and [box_and]. The interaction laws say more. [box_dia]: if every
    successor satisfies [φ] and some successor satisfies [ψ], then that
    successor satisfies both. [box_or]: if every successor satisfies
    [φ] or [ψ], then either all of them satisfy [φ], or one of them
    fails [φ] and so satisfies [ψ]. *)

(** ** [⊢] is a preorder

    As in the other tutorials, this unlocks the tactics
    [reflexivity], [etrans] and [rewrite] for [⊢]. *)
#[export] Instance entails_preorder : PreOrder entails.
Proof. split; [intros φ; apply ax | intros φ ψ χ; apply cut]. Qed.

#[export] Instance entails_rewrite : RewriteRelation entails := {}.

(** ** Soundness

    Every rule is a law about sets, and [Semantics.v] has already
    proved the hard ones. The complement rules use the following
    consequence of [den_neg]: the meaning of [neg φ] is the complement
    of the meaning of [φ] in _every_ environment, when [φ] is closed. *)
Lemma den_neg_closed {M : lts} (ρ : env M) φ :
  closed φ -> ⟦neg φ⟧ρ ≡ pcompl (⟦φ⟧ρ).
Proof.
  intros Hc. etrans.
  - apply den_closed. by apply closed_neg.
  - apply (den_neg ρ φ).
Qed.

(** The statement quantifies over all models and all environments.
    The environment gives a meaning to the free variables. For closed
    formulas it does not matter ([den_closed]), and soundness becomes a
    statement about satisfaction ([sat_soundness]).

    The proof is an induction on the derivation, with one case per
    rule. Three rules use classical logic. The complement rules use it
    through [den_neg], and [compl_top] also through excluded middle,
    since a state must be shown to lie in a set or in its complement.
    [box_or] uses excluded middle to decide whether some successor
    satisfies [ψ]. *)
Theorem soundness φ ψ : φ ⊢ ψ -> ∀ (M : lts) (ρ : env M), ⟦φ⟧ρ ⊆ ⟦ψ⟧ρ.
Proof.
  induction 1 as [φ | φ ψ χ _ IH1 _ IH2 | φ | φ | χ φ ψ _ IH1 _ IH2
                 | φ ψ | φ ψ | φ ψ | φ ψ | φ ψ χ _ IH1 _ IH2 | φ ψ χ
                 | a φ ψ _ IH | a φ ψ _ IH | a | a φ ψ | a | a φ ψ | a φ ψ | a φ ψ
                 | φ Hc | φ Hc | φ | φ ψ _ IH | φ | φ ψ _ IH];
    intros M ρ; cbn [den].
  - (* ax *) done.
  - (* cut *) etrans; [apply IH1 | apply IH2].
  - (* topI *) intros s _. done.
  - (* botE *) intros s [].
  - (* andI *) intros s Hs. split; [by apply IH1 | by apply IH2].
  - (* andE1 *) intros s [H1 _]. done.
  - (* andE2 *) intros s [_ H2]. done.
  - (* orI1 *) intros s Hs. by left.
  - (* orI2 *) intros s Hs. by right.
  - (* orE *) intros s [Hs | Hs]; [by apply IH1 | by apply IH2].
  - (* distr *) intros s [H1 [H2 | H3]]; [left | right]; done.
  - (* box_mono *) intros s Hs t Ht. apply IH. by apply Hs.
  - (* dia_mono *) intros s [t [Ht Hs]]. exists t. split; [done |]. by apply IH.
  - (* box_top *) intros s _ t _. done.
  - (* box_and *) intros s [H1 H2] t Ht. split; [by apply H1 | by apply H2].
  - (* dia_bot *) intros s [t [_ []]].
  - (* dia_or *)
    intros s [t [Ht [Hs | Hs]]]; [left | right]; exists t; done.
  - (* box_dia *)
    intros s [H1 [t [Ht H2]]]. exists t. split; [done |]. split; [by apply H1 | done].
  - (* box_or: classically, some successor satisfies ψ, or none does *)
    intros s Hs. destruct (classic (∃ t, trans a s t ∧ ⟦ψ⟧ρ t)%type) as [H | H].
    + by right.
    + left. intros t Ht. destruct (Hs t Ht) as [Hφ | Hψ]; [done |].
      exfalso. apply H. by exists t.
  - (* compl_bot: a state cannot be in a set and in its complement *)
    intros s [H1 H2]. apply (den_neg_closed ρ φ Hc s) in H2. by apply H2.
  - (* compl_top: classically, a state is in a set or in its complement *)
    intros s _. destruct (classic (⟦φ⟧ρ s)) as [H | H]; [by left |].
    right. by apply (den_neg_closed ρ φ Hc s).
  - (* mu_fold *) intros s Hs. by apply (den_mu_unfold ρ φ s).
  - (* mu_ind *) apply den_mu_ind, IH.
  - (* nu_unfold *) intros s Hs. by apply (den_nu_unfold ρ φ s).
  - (* nu_coind *) apply den_nu_coind, IH.
Qed.

(** For satisfaction, soundness reads: a derivable consequence of a
    true formula is true. *)
Corollary sat_soundness φ ψ : φ ⊢ ψ -> ∀ (M : lts) (s : state M), s ⊨ φ -> s ⊨ ψ.
Proof. intros H M s. apply (soundness φ ψ H M). Qed.

(** A model with one state and no transitions. *)
Definition unit_lts : lts := {|
  state := unit;
  trans _ _ _ := False;
  val _ _ := False
|}.

(** The system is _consistent_: [⊥] does not follow from [⊤]. *)
Corollary consistency : ⊤ ⊬ ⊥.
Proof.
  intros H. apply (soundness _ _ H unit_lts (λ _, pempty) (tt : state unit_lts)). done.
Qed.

(** The side condition [closed φ] of the complement rules cannot be
    dropped. Interpret the free variable [$0] by the full set: then
    [$0 ∧ neg $0], which is [$0 ∧ $0], holds everywhere. Interpret it by
    the empty set: then [$0 ∨ neg $0] holds nowhere. *)
Example compl_bot_open : $0 ∧ neg ($0) ⊬ ⊥.
Proof.
  intros H.
  apply (soundness _ _ H unit_lts (λ _, pfull) (tt : state unit_lts)). done.
Qed.

Example compl_top_open : ⊤ ⊬ $0 ∨ neg ($0).
Proof.
  intros H.
  by destruct (soundness _ _ H unit_lts (λ _, pempty) (tt : state unit_lts) I).
Qed.

(** ** Derived rules: monotonicity

    Every connective is monotone. For [∧] and [∨] this follows from the
    universal properties. For [μ'] and [ν'] it needs substitution
    ([mu_mono] below). *)
Lemma and_mono φ φ' ψ ψ' : φ ⊢ φ' -> ψ ⊢ ψ' -> φ ∧ ψ ⊢ φ' ∧ ψ'.
Proof.
  intros H1 H2. apply andI.
  - etrans; [apply andE1 | exact H1].
  - etrans; [apply andE2 | exact H2].
Qed.

Lemma or_mono φ φ' ψ ψ' : φ ⊢ φ' -> ψ ⊢ ψ' -> φ ∨ ψ ⊢ φ' ∨ ψ'.
Proof.
  intros H1 H2. apply orE.
  - etrans; [exact H1 | apply orI1].
  - etrans; [exact H2 | apply orI2].
Qed.

#[export] Instance MAnd_proper : Proper (entails ==> entails ==> entails) MAnd.
Proof. intros φ φ' H1 ψ ψ' H2. by apply and_mono. Qed.

#[export] Instance MOr_proper : Proper (entails ==> entails ==> entails) MOr.
Proof. intros φ φ' H1 ψ ψ' H2. by apply or_mono. Qed.

#[export] Instance MBox_proper a : Proper (entails ==> entails) (MBox a).
Proof. intros φ ψ H. by apply box_mono. Qed.

#[export] Instance MDia_proper a : Proper (entails ==> entails) (MDia a).
Proof. intros φ ψ H. by apply dia_mono. Qed.

(** ** Small laws

    A few laws of the lattice and of the modalities. Most of them are
    one rule applied to axioms. A longer law is proved by a chain of
    [cut]s, written with [etrans], as in [box_bot_dia]. *)
Lemma entails_and_comm φ ψ : φ ∧ ψ ⊢ ψ ∧ φ.
Proof. apply andI; [apply andE2 | apply andE1]. Qed.

Lemma entails_or_comm φ ψ : φ ∨ ψ ⊢ ψ ∨ φ.
Proof. apply orE; [apply orI2 | apply orI1]. Qed.

Lemma and_top φ : φ ⊢ φ ∧ ⊤.
Proof. apply andI; [reflexivity | apply topI]. Qed.

(** [□{a}] is monotone, so it maps [φ] below [φ ∨ ψ]. *)
Lemma box_or_l a φ ψ : □{a} φ ⊢ □{a} (φ ∨ ψ).
Proof. apply box_mono, orI1. Qed.

Lemma dia_and_l a φ ψ : ◇{a} (φ ∧ ψ) ⊢ ◇{a} φ.
Proof. apply dia_mono, andE1. Qed.

(** The converses of [box_and] and [dia_or] follow from monotonicity
    alone. So [□{a}] preserves [∧] and [◇{a}] preserves [∨] up to
    [⊢] in both directions. *)
Lemma box_and_inv a φ ψ : □{a} (φ ∧ ψ) ⊢ □{a} φ ∧ □{a} ψ.
Proof. apply andI; apply box_mono; [apply andE1 | apply andE2]. Qed.

Lemma dia_or_inv a φ ψ : ◇{a} φ ∨ ◇{a} ψ ⊢ ◇{a} (φ ∨ ψ).
Proof. apply orE; apply dia_mono; [apply orI1 | apply orI2]. Qed.

(** "Every successor satisfies [⊥]" means "there is no successor".
    Such a state satisfies no [◇{a} φ]. This uses [box_dia]. *)
Lemma box_bot_dia a φ : □{a} ⊥ ∧ ◇{a} φ ⊢ ⊥.
Proof.
  etrans; [apply box_dia |].
  etrans; [apply dia_mono, andE1 | apply dia_bot].
Qed.

(** ** Complements of closed formulas

    For closed formulas, [neg] is a complement, and the usual Boolean
    reasoning becomes available. The first law is the duality of the
    modalities: [◇{a} φ] and [□{a} (neg φ)] exclude each other. *)
Lemma dia_box_neg a φ : closed φ -> ◇{a} φ ∧ □{a} (neg φ) ⊢ ⊥.
Proof.
  intros Hc.
  etrans; [apply entails_and_comm |].
  etrans; [apply box_dia |].
  etrans; [apply dia_mono | apply dia_bot].
  etrans; [apply entails_and_comm | by apply compl_bot].
Qed.

(** _Contraposition_. The proof is a case distinction on [φ ∨ neg φ],
    carried out with [distr] because there is no implication:

<<
      neg ψ  ⊢  neg ψ ∧ (φ ∨ neg φ)                        compl_top
             ⊢  (neg ψ ∧ φ) ∨ (neg ψ ∧ neg φ)              distr
             ⊢  neg φ          since neg ψ ∧ φ ⊢ neg ψ ∧ ψ ⊢ ⊥
>>
*)
Lemma contrapose φ ψ : closed φ -> closed ψ -> φ ⊢ ψ -> neg ψ ⊢ neg φ.
Proof.
  intros Hφ Hψ H.
  etrans; [apply and_top |].
  etrans; [apply and_mono; [reflexivity | exact (compl_top φ Hφ)] |].
  etrans; [apply distr |].
  apply orE; [| apply andE2].
  etrans; [apply and_mono; [reflexivity | exact H] |].
  etrans; [apply entails_and_comm |].
  etrans; [by apply compl_bot | apply botE].
Qed.

(** Since [neg] is an involution on formulas, the converse holds too. *)
Lemma contrapose_iff φ ψ : closed φ -> closed ψ -> φ ⊢ ψ ↔ neg ψ ⊢ neg φ.
Proof.
  intros Hφ Hψ. split; [by apply contrapose |].
  intros H. rewrite <- (neg_involutive φ), <- (neg_involutive ψ).
  apply contrapose; [by apply closed_neg | by apply closed_neg | exact H].
Qed.

(** ** Substitution

    A derivation stays a derivation when the same substitution is
    applied to both sides. The proof is an induction over the
    derivation: every rule instance is mapped to an instance of the
    same rule.

    - The complement rules only apply to closed formulas, which a
      substitution does not change ([closed_fsubst]).
    - The fixed-point rules are mapped to themselves, by the
      commutation law [fsubst_inst] of [Syntax.v]:
      [φ.[ψ/].[σ] = φ.[up σ].[ψ.[σ]/]]. For example, [mu_fold] for [φ],
      after [σ], is [mu_fold] for [φ.[up σ]]. *)
Theorem entails_fsubst σ φ ψ : φ ⊢ ψ -> φ.[σ] ⊢ ψ.[σ].
Proof.
  intros H. revert σ.
  induction H as [φ | φ ψ χ _ IH1 _ IH2 | φ | φ | χ φ ψ _ IH1 _ IH2
                 | φ ψ | φ ψ | φ ψ | φ ψ | φ ψ χ _ IH1 _ IH2 | φ ψ χ
                 | a φ ψ _ IH | a φ ψ _ IH | a | a φ ψ | a | a φ ψ | a φ ψ | a φ ψ
                 | φ Hc | φ Hc | φ | φ ψ _ IH | φ | φ ψ _ IH];
    intros σ; cbn [fsubst].
  - apply ax.
  - etrans; [apply IH1 | apply IH2].
  - apply topI.
  - apply botE.
  - apply andI; [apply IH1 | apply IH2].
  - apply andE1.
  - apply andE2.
  - apply orI1.
  - apply orI2.
  - apply orE; [apply IH1 | apply IH2].
  - apply distr.
  - apply box_mono, IH.
  - apply dia_mono, IH.
  - apply box_top.
  - apply box_and.
  - apply dia_bot.
  - apply dia_or.
  - apply box_dia.
  - apply box_or.
  - rewrite (closed_fsubst σ φ Hc), (closed_fsubst σ (neg φ)) by by apply closed_neg.
    by apply compl_bot.
  - rewrite (closed_fsubst σ φ Hc), (closed_fsubst σ (neg φ)) by by apply closed_neg.
    by apply compl_top.
  - rewrite fsubst_inst. apply (mu_fold (φ.[up σ])).
  - apply mu_ind. rewrite <- fsubst_inst. apply IH.
  - rewrite fsubst_inst. apply (nu_unfold (φ.[up σ])).
  - apply nu_coind. rewrite <- fsubst_inst. apply IH.
Qed.

(** A renaming is a substitution by variables ([fren_fsubst_eq]), so
    derivations are closed under renaming as well. In particular they
    are closed under weakening [fren S]. *)
Corollary entails_fren ξ φ ψ : φ ⊢ ψ -> fren ξ φ ⊢ fren ξ ψ.
Proof.
  intros H. rewrite (fren_fsubst_eq ξ φ), (fren_fsubst_eq ξ ψ).
  by apply entails_fsubst.
Qed.

(** Instantiation is a special case. *)
Corollary entails_inst χ φ ψ : φ ⊢ ψ -> φ.[χ/] ⊢ ψ.[χ/].
Proof. apply entails_fsubst. Qed.

(** ** Monotonicity of the fixed points

    If [φ ⊢ ψ], then [μ' φ ⊢ μ' ψ]. By Park induction it suffices that
    [μ' ψ] is a prefixed point of [φ], and indeed

<<
      φ.[μ' ψ/]  ⊢  ψ.[μ' ψ/]  ⊢  μ' ψ          entails_inst, mu_fold
>>

    Note that [φ ⊢ ψ] is a statement about open formulas: it holds for
    every value of the bound variable [$0]. *)
Lemma mu_mono φ ψ : φ ⊢ ψ -> μ' φ ⊢ μ' ψ.
Proof.
  intros H. apply mu_ind.
  etrans; [apply entails_inst, H | apply mu_fold].
Qed.

Lemma nu_mono φ ψ : φ ⊢ ψ -> ν' φ ⊢ ν' ψ.
Proof.
  intros H. apply nu_coind.
  etrans; [apply nu_unfold | apply entails_inst, H].
Qed.

#[export] Instance MMu_proper : Proper (entails ==> entails) MMu.
Proof. intros φ ψ H. by apply mu_mono. Qed.

#[export] Instance MNu_proper : Proper (entails ==> entails) MNu.
Proof. intros φ ψ H. by apply nu_mono. Qed.

(** With these instances, [rewrite] works under every connective. If
    [H : φ ⊢ ψ], then [rewrite H] replaces [φ] by [ψ] on the left of
    [⊢], and [rewrite <- H] replaces [ψ] by [φ] on the right. The
    second use needs the same facts stated for the reversed relation
    [flip entails]; Rocq does not derive them by itself. *)
#[export] Instance MAnd_flip_proper :
  Proper (flip entails ==> flip entails ==> flip entails) MAnd.
Proof. intros φ φ' H1 ψ ψ' H2. by apply and_mono. Qed.

#[export] Instance MOr_flip_proper :
  Proper (flip entails ==> flip entails ==> flip entails) MOr.
Proof. intros φ φ' H1 ψ ψ' H2. by apply or_mono. Qed.

#[export] Instance MBox_flip_proper a : Proper (flip entails ==> flip entails) (MBox a).
Proof. intros φ ψ H. by apply box_mono. Qed.

#[export] Instance MDia_flip_proper a : Proper (flip entails ==> flip entails) (MDia a).
Proof. intros φ ψ H. by apply dia_mono. Qed.

#[export] Instance MMu_flip_proper : Proper (flip entails ==> flip entails) MMu.
Proof. intros φ ψ H. by apply mu_mono. Qed.

#[export] Instance MNu_flip_proper : Proper (flip entails ==> flip entails) MNu.
Proof. intros φ ψ H. by apply nu_mono. Qed.

Example rewrite_left φ ψ χ : φ ⊢ ψ -> μ' (◇{0} φ ∨ $0) ∧ χ ⊢ μ' (◇{0} ψ ∨ $0) ∧ χ.
Proof. intros H. rewrite H. reflexivity. Qed.

Example rewrite_right φ ψ χ : φ ⊢ ψ -> μ' (◇{0} φ ∨ $0) ∧ χ ⊢ μ' (◇{0} ψ ∨ $0) ∧ χ.
Proof. intros H. rewrite <- H. reflexivity. Qed.

(** ** Monotonicity in the substituted formulas

    A formula is monotone in its free variables: replacing each
    variable [x] by a weaker formula gives a weaker formula. This is the
    syntactic counterpart of [den_mono], and the proof is again an
    induction on [φ]. Under a binder the substitution becomes [up σ],
    which weakens the substituted formulas with [fren S]. The
    hypothesis survives thanks to [entails_fren]. *)
Theorem fsubst_mono σ τ φ : (∀ x, σ x ⊢ τ x) -> φ.[σ] ⊢ φ.[τ].
Proof.
  revert σ τ.
  induction φ as [p | p | x | | | φ1 IH1 φ2 IH2 | φ1 IH1 φ2 IH2
                 | a φ IH | a φ IH | φ IH | φ IH];
    intros σ τ H; cbn [fsubst].
  - reflexivity.
  - reflexivity.
  - apply H.
  - reflexivity.
  - reflexivity.
  - apply and_mono; [by apply IH1 | by apply IH2].
  - apply or_mono; [by apply IH1 | by apply IH2].
  - apply box_mono. by apply IH.
  - apply dia_mono. by apply IH.
  - apply mu_mono, IH. intros [| x]; cbn [up scons]; [reflexivity |].
    apply entails_fren, H.
  - apply nu_mono, IH. intros [| x]; cbn [up scons]; [reflexivity |].
    apply entails_fren, H.
Qed.

Corollary inst_mono φ ψ χ : ψ ⊢ χ -> φ.[ψ/] ⊢ φ.[χ/].
Proof.
  intros H. apply fsubst_mono. intros [| x]; cbn [scons]; [exact H | reflexivity].
Qed.

(** ** Unfolding is derivable

    The missing half of the fixed-point equation for [μ']. The proof is
    the Knaster–Tarski argument of [lfp_unfold], done in the calculus.
    Write [F(X)] for [φ.[X/]]. By Park induction, [μ' φ ⊢ F(μ' φ)]
    follows from [F(F(μ' φ)) ⊢ F(μ' φ)], and that follows from the
    axiom [F(μ' φ) ⊢ μ' φ] by monotonicity of [F] ([inst_mono]). *)
Theorem mu_unfold φ : μ' φ ⊢ φ.[μ' φ/].
Proof. apply mu_ind, inst_mono, mu_fold. Qed.

Theorem nu_fold φ : φ.[ν' φ/] ⊢ ν' φ.
Proof. apply nu_coind, inst_mono, nu_unfold. Qed.

(** The least fixed point lies below the greatest one: [ν' φ] is a
    fixed point, hence a prefixed point. *)
Lemma mu_nu φ : μ' φ ⊢ ν' φ.
Proof. apply mu_ind, nu_fold. Qed.

(** Two extreme cases. The least fixed point of the identity
    [X ↦ X] is [⊥], and its greatest fixed point is [⊤]. *)
Example mu_id : μ' $0 ⊢ ⊥.
Proof. apply mu_ind. cbn. reflexivity. Qed.

Example nu_id : ⊤ ⊢ ν' $0.
Proof. apply nu_coind. cbn. reflexivity. Qed.

(** ** Duality of the fixed-point rules

    For closed instances, both rules for [ν'] can be derived from the
    rules for [μ'] by contraposition. Recall that
    [neg (ν' φ) = μ' (neg φ)] and, by [neg_inst],
    [neg (φ.[ψ/]) = (neg φ).[neg ψ/]]. So [mu_fold] for [neg φ] is
    the contraposition of [nu_unfold] for [φ]. *)
Lemma nu_unfold_from_mu φ : closed (ν' φ) -> ν' φ ⊢ φ.[ν' φ/].
Proof.
  intros Hc. apply contrapose_iff; [done | by apply closed_unfold_nu |].
  rewrite neg_inst. cbn [neg]. apply mu_fold.
Qed.

(** In the same way, coinduction for [φ] is the contraposition of Park
    induction for [neg φ]:

<<
      ψ ⊢ φ.[ψ/]                         premise of ν-coind
      (neg φ).[neg ψ/] ⊢ neg ψ           contraposition, neg_inst
      μ' (neg φ) ⊢ neg ψ                 μ-ind
      ψ ⊢ ν' φ                           contraposition back
>>

    The proof uses neither [nu_unfold] nor [nu_coind]. *)
Lemma nu_coind_from_mu φ ψ :
  closed (ν' φ) -> closed ψ -> ψ ⊢ φ.[ψ/] -> ψ ⊢ ν' φ.
Proof.
  intros Hc Hψ H.
  apply contrapose_iff; [done | done |]. cbn [neg].
  apply mu_ind. rewrite <- neg_inst.
  apply contrapose; [done | by apply fbound_inst | exact H].
Qed.

(** This does not make the rules for [ν'] superfluous. Both lemmas need
    closed formulas, because contraposition does. A derivation of a
    closed sequent may still use the [ν'] rules on open formulas, for
    example under a binder through [nu_mono] or [fsubst_mono], and
    there contraposition is not available. *)

(** ** Examples: reachability and invariants

    Fix an action [a] and a proposition [p]. [EF a p] says that a state
    satisfying [p] is reachable by [a]-steps; [AG a p] says that [p]
    holds in every state reachable by [a]-steps. [Temporal.v] studies
    these formulas in models, for any formula in place of [p]. Here they
    only serve as examples of derivations. They live in a module, so
    that their names do not clash with those of [Temporal.v]. *)
Module ExampleDerivations.
Definition EF (a p : nat) : form := μ' (#p ∨ ◇{a} $0).
Definition AG (a p : nat) : form := ν' (#p ∧ □{a} $0).

(** The two are dual: the negation of "[p] is reachable" is "[¬p]
    holds everywhere". *)
Example neg_EF a p : neg (EF a p) = ν' (¬#p ∧ □{a} $0).
Proof. reflexivity. Qed.

(** Both formulas are closed, so the complement rules apply to them. *)
Lemma EF_closed a p : closed (EF a p).
Proof. cbn. split; [done | lia]. Qed.

Lemma AG_closed a p : closed (AG a p).
Proof. cbn. split; [done | lia]. Qed.

(** The introduction rules of [EF] are the two halves of [mu_fold]. *)
Lemma EF_now a p : #p ⊢ EF a p.
Proof. etrans; [| apply mu_fold]. cbn. apply orI1. Qed.

Lemma EF_step a p : ◇{a} EF a p ⊢ EF a p.
Proof. etrans; [| apply mu_fold]. cbn. apply orI2. Qed.

(** Its elimination rule is Park induction: a formula that holds in
    [p]-states and is preserved backwards along [a]-steps follows from
    [EF a p]. *)
Lemma EF_ind a p ψ : #p ⊢ ψ -> ◇{a} ψ ⊢ ψ -> EF a p ⊢ ψ.
Proof. intros H1 H2. apply mu_ind. cbn. by apply orE. Qed.

(** Dually, the elimination rules of [AG] are the halves of
    [nu_unfold], and its introduction rule is coinduction: an
    _invariant_ [ψ] that implies [p] and is preserved forwards along
    [a]-steps implies [AG a p]. *)
Lemma AG_now a p : AG a p ⊢ #p.
Proof. etrans; [apply nu_unfold |]. cbn. apply andE1. Qed.

Lemma AG_step a p : AG a p ⊢ □{a} AG a p.
Proof. etrans; [apply nu_unfold |]. cbn. apply andE2. Qed.

Lemma AG_coind a p ψ : ψ ⊢ #p -> ψ ⊢ □{a} ψ -> ψ ⊢ AG a p.
Proof. intros H1 H2. apply nu_coind. cbn. by apply andI. Qed.

(** A derivation that combines the two. If [p] holds everywhere and
    [q] is reachable, then a state satisfying [p ∧ q] is reachable. The
    formula [EF_and a p q] says the latter.

    The proof is an induction on [EF a q], but the induction needs
    [AG a p] as a side hypothesis, and Park's rule has no room for one.
    Without implication, the side hypothesis moves to the right, as its
    complement. Induction proves

<<
      EF a q  ⊢  neg (AG a p) ∨ EF_and a p q
>>

    where [neg (AG a p)] says "a [¬p]-state is reachable". Then
    [compl_bot] excludes the case [AG a p ∧ neg (AG a p)]. This works
    because [AG a p] is closed. *)
Definition EF_and (a p q : nat) : form := μ' ((#p ∧ #q) ∨ ◇{a} $0).

Lemma AG_EF a p q : AG a p ∧ EF a q ⊢ EF_and a p q.
Proof.
  (* the induction, with the side hypothesis as a complement *)
  assert (Hind : EF a q ⊢ neg (AG a p) ∨ EF_and a p q).
  { apply EF_ind.
    - (* in a q-state: either p fails, or p ∧ q holds now *)
      etrans; [apply and_top |].
      etrans; [apply and_mono; [reflexivity | apply compl_top, AG_closed] |].
      etrans; [apply distr |].
      apply orE.
      + etrans; [| apply orI2].
        etrans; [| apply mu_fold]. cbn. etrans; [| apply orI1].
        apply andI; [etrans; [apply andE2 | apply AG_now] | apply andE1].
      + etrans; [apply andE2 | apply orI1].
    - (* a step back: both disjuncts are preserved by ◇ *)
      etrans; [apply dia_or |]. apply or_mono.
      + etrans; [| apply mu_fold]. cbn. apply orI2.
      + etrans; [| apply mu_fold]. cbn. apply orI2. }
  etrans; [apply and_mono; [reflexivity | exact Hind] |].
  etrans; [apply distr |]. apply orE; [| apply andE2].
  etrans; [apply compl_bot, AG_closed | apply botE].
Qed.

(** The derivation is sound, so the semantic statement follows for
    every model. *)
Corollary AG_EF_sat a p q (M : lts) (s : state M) :
  s ⊨ AG a p -> s ⊨ EF a q -> s ⊨ EF_and a p q.
Proof.
  intros H1 H2. apply (sat_soundness _ _ (AG_EF a p q) M s). by split.
Qed.
End ExampleDerivations.
