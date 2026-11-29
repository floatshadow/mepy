(** * Glivenko: classical logic inside intuitionistic logic

    Classical logic proves more than intuitionistic logic, but not
    _differently_ more. Glivenko's theorem (1929) says that a classical
    proof is an intuitionistic proof of a double negation:

<<
      A ⊢c B    ⟺    ¬¬A ⊢ ¬¬B
>>

    So every classical theorem [A] gives the intuitionistic theorem
    [¬¬A], and on negated formulas the two logics agree.

    The proof is by induction on the classical derivation. Each classical
    rule is replayed "under [¬¬]". This works because [¬¬] behaves well
    in intuitionistic logic:

    - it is monotone ([nn_mono]) and idempotent ([nn_idem]);
    - it commutes with [∧] and [⟶] ([nn_and], [nn_imp_intro],
      [nn_imp_elim]);
    - and it validates the classical axiom by construction:
      [¬¬(¬¬A) ⊢ ¬¬A].

    Algebraically, [x ↦ ∼∼x] is a _nucleus_ on a Heyting algebra, and its
    fixed points [{x | ∼∼x = x}], the _regular_ elements, form a Boolean
    algebra. Glivenko's theorem is essentially that fact for the
    Lindenbaum algebra. *)

From ClassicalPropositionalLogic Require Export Entails.

Local Open Scope ipl_scope.

(** ** Double negation in intuitionistic logic

    These are all intuitionistic derivations, with [⊢]. *)
Lemma nn_mono A B : A ⊢ B -> ¬¬A ⊢ ¬¬B.
Proof. intros H. apply imp_mono; [apply imp_mono |]; done. Qed.

Lemma nn_idem A : ¬¬¬¬A ⊢ ¬¬A.
Proof. apply triple_neg. Qed.

Lemma nn_bot : ¬¬⊥ ⊢ ⊥.
Proof. apply (mp _ (¬⊥)); [reflexivity |]. apply impI. hyp. Qed.

(** To refute [¬(A ∧ B)] from [¬¬A] and [¬¬B]: refute [¬A] by refuting
    [¬B] under [A]. *)
Lemma nn_and A B : ¬¬A ∧ ¬¬B ⊢ ¬¬(A ∧ B).
Proof.
  apply impI. apply (mp _ (¬A)); [hyp |]. apply impI.
  apply (mp _ (¬B)); [hyp |]. apply impI.
  apply (mp _ (A ∧ B)); [hyp | apply andI; hyp].
Qed.

Lemma nn_imp_elim A B : ¬¬(A ⟶ B) ∧ ¬¬A ⊢ ¬¬B.
Proof.
  apply impI. apply (mp _ (¬(A ⟶ B))); [hyp |]. apply impI.
  apply (mp _ (¬A)); [hyp |]. apply impI.
  apply (mp _ B); [hyp |]. apply (mp _ A); hyp.
Qed.

(** The converse direction for implication. Assume [¬(A ⟶ B)]. Then
    [¬B] holds, since [B] would give [A ⟶ B]. And [¬¬A] holds, since
    [¬A] would give [A ⟶ B] too. Now [¬¬A ⟶ ¬¬B] gives [¬¬B], which
    contradicts [¬B]. *)
Lemma nn_imp_intro A B : ¬¬A ⟶ ¬¬B ⊢ ¬¬(A ⟶ B).
Proof.
  apply impI.
  set (E := (¬¬A ⟶ ¬¬B) ∧ ¬(A ⟶ B)).
  assert (HnB : E ⊢ ¬B).
  { apply impI. apply (mp _ (A ⟶ B)); [hyp |]. apply impI. hyp. }
  assert (HnnA : E ⊢ ¬¬A).
  { apply impI. apply (mp _ (A ⟶ B)); [hyp |]. apply impI, botE'.
    apply (mp _ A); hyp. }
  apply (mp _ (¬B)); [| exact HnB].
  apply (mp _ (¬¬A)); [hyp | exact HnnA].
Qed.

(** ** Glivenko's theorem *)
Theorem glivenko_1 A B : A ⊢c B -> ¬¬A ⊢ ¬¬B.
Proof.
  induction 1.
  - (* ax *)  reflexivity.
  - (* cut *) by etrans.
  - (* ⊤I *)  apply nn_mono, topI.
  - (* ⊥E *)  apply nn_mono, botE.
  - (* ∧I *)  etrans; [apply andI; [exact IHcentails1 | exact IHcentails2] | apply nn_and].
  - (* ∧E₁ *) apply nn_mono, andE1.
  - (* ∧E₂ *) apply nn_mono, andE2.
  - (* ∨I₁ *) apply nn_mono, orI1.
  - (* ∨I₂ *) apply nn_mono, orI2.
  - (* ∨E: both cases land in ¬¬C, and ¬¬¬¬C ⊢ ¬¬C *)
    etrans; [| apply nn_idem]. apply nn_mono, orE.
    + etrans; [apply dni | eassumption].
    + etrans; [apply dni | eassumption].
  - (* ⟶I *)
    etrans; [| apply nn_imp_intro]. apply impI.
    etrans; [apply nn_and | eassumption].
  - (* ⟶E *)
    etrans; [| apply nn_imp_elim].
    etrans; [apply andI; [apply nn_mono, andE1 | apply nn_mono, andE2] |].
    by apply and_mono.
  - (* DNE: under ¬¬ the classical axiom is ¬¬¬¬A ⊢ ¬¬A *)
    apply nn_idem.
Qed.

Theorem glivenko_2 A B : ¬¬A ⊢ ¬¬B -> A ⊢c B.
Proof.
  intros H. etrans; [apply ipl_to_cpl, dni |].
  etrans; [apply ipl_to_cpl, H | apply cdne].
Qed.

Corollary glivenko A B : A ⊢c B ↔ ¬¬A ⊢ ¬¬B.
Proof. split; [apply glivenko_1 | apply glivenko_2]. Qed.

(** ** Consequences

    A formula is a classical theorem exactly when its double negation is
    an intuitionistic theorem. *)
Corollary glivenko_theorems A : ⊢c A ↔ ⊢ ¬¬A.
Proof.
  rewrite glivenko. split; intros H.
  - etrans; [apply dni | exact H].
  - etrans; [apply topI | exact H].
Qed.

(** On negations, classical and intuitionistic provability coincide.
    Classical logic adds nothing to what can be _refuted_. *)
Corollary negations_agree A : ⊢c ¬A ↔ ⊢ ¬A.
Proof.
  rewrite glivenko_theorems. split; intros H.
  - etrans; [exact H | apply triple_neg].
  - etrans; [exact H | apply dni].
Qed.

(** Classical logic is consistent if intuitionistic logic is. The proof
    is purely syntactic, unlike [cpl_consistency] in [TruthTables.v]. *)
Corollary consistency_from_ipl : (⊤ ⊬ ⊥) -> ⊬c ⊥.
Proof.
  intros Hipl Hcpl. apply Hipl.
  etrans; [| apply nn_bot]. by apply glivenko_theorems.
Qed.

(** For example, the intuitionistic theorem [¬¬(peirce A B)] comes for
    free from the classical proof of Peirce's law. *)
Example not_not_peirce A B : ⊢ ¬¬ peirce A B.
Proof. apply glivenko_theorems, cpeirce. Qed.
