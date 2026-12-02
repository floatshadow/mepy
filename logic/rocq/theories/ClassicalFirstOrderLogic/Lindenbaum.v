(** * Lindenbaum: the formulas form a cylindric algebra

    In the propositional tutorials, the formulas ordered by [⊢] form the
    _Lindenbaum algebra_: the free Heyting or Boolean algebra. This file
    does the same for first-order logic. The formulas, ordered by
    provability, form a cylindric algebra with these operations:

<<
      𝖼[i] A    :=   ∃' A.[cylsub i]        "∃xᵢ. A"
      𝖽[i,j]    :=   $i ≐ $j
>>

    Here [cylsub i] moves variable [i] to the binder position [0] and
    shifts the other variables up by one, so that they keep their meaning
    under the new [∃']. For [i = 0] this is just the substitution [⇑↑],
    and

<<
      𝖼[0] A   =   (∃' A).[↑]          ([cyl_zero])
>>

    So cylindrification is weakening after existential quantification.
    It is the composite of the two adjoint functors of [Entails.ex_adj],
    which makes it a monad on the poset of formulas, that is, a closure
    operator.

    This algebra has all variables in scope at once. Its order is
    provability in _any_ context. By [Entails.ctx_change], this is the
    same as provability in every context. *)

From ClassicalFirstOrderLogic Require Export Entails Cylindric.

Local Open Scope fol_scope.

Definition lentails (A B : form) : Prop := ∀ Γ, Γ ∣ A ⊢ B.

Lemma lentails_iff Γ A B : lentails A B ↔ Γ ∣ A ⊢ B.
Proof. split; [done | intros H Δ; by apply (ctx_change Γ)]. Qed.

(** ** Cylindrification and diagonals as formulas *)
Definition cylsub (i : nat) : sub := λ x, if decide (x = i) then $0 else $(S x).
Definition fcyl (i : nat) (A : form) : form := ∃' A.[cylsub i].
Definition fdiag (i j : nat) : form := $i ≐ $j.

(** Every equation between substitutions in this file is checked
    variable by variable, by cases on which variables are equal. *)
Ltac sub_ext :=
  rewrite ?fsubst_comp;
  first [apply fsubst_ext_id | apply fsubst_ext]; intros ?;
  unfold cylsub; cbn; repeat (case_decide; cbn); try done; try congruence.

Lemma cyl_zero A : fcyl 0 A = (∃' A).[↑].
Proof. unfold fcyl. cbn [fsubst]. f_equal. apply fsubst_ext. by intros [| x]. Qed.

(** A cylinder [𝖼[i] B] does not mention [i]: moving [i] to the binder
    position changes it as a plain weakening would. *)
Lemma fcyl_indep i B : (fcyl i B).[cylsub i] = (fcyl i B).[↑].
Proof. unfold fcyl. cbn [fsubst]. f_equal. sub_ext. Qed.

(** _Finite support_. A formula depends only on the coordinates below
    [ffresh A]. Above that bound, moving [i] to the binder position is a
    plain weakening, so [𝖼[i] A] gives back [A] by [∃E]. The reverse
    [A ⊑ 𝖼[i] A] holds for every [i] (C2). This is the sense in which
    the Lindenbaum algebra is _locally finite_. *)
Lemma fcyl_fresh A i : ffresh A ≤ i -> lentails (fcyl i A) A.
Proof.
  intros Hi Γ. unfold fcyl. apply exE.
  assert (E : A.[cylsub i] = A.[↑]).
  { apply fsubst_fresh_ext. intros x Hx.
    unfold cylsub. case_decide; [lia | reflexivity]. }
  rewrite E. apply ax.
Qed.

(** For [i ≠ j], [𝖼[i] (𝖽[i,j] ⊓ A)] is the replacement of the variable
    [xᵢ] by the variable [xⱼ] in [A]. This is Tarski's way of expressing
    substitution in the algebra. The condition matters: for [i = j] the
    diagonal [𝖽[i,i]] is [⊤], so the expression is [𝖼[i] A], whereas
    [isub i i] is the identity. Only variables can be substituted this
    way. Substituting a compound term such as a function application is
    the syntactic operation [fsubst]. *)
Definition isub (i j : nat) : sub := λ x, if decide (x = i) then $j else $x.

Lemma fcyl_diag_subst Γ i j A :
  i ≠ j -> Γ ∣ fcyl i (fdiag i j ∧ A) ⊢ A.[isub i j].
Proof.
  intros Hij. unfold fcyl, fdiag. cbn [fsubst]. apply exE.
  set (ρ' := λ x, if decide (x = i) then $0 else $(S (S x))).
  pose proof (eqE (S Γ) A.[ρ'] ($0) ($(S j))) as H.
  replace (A.[ρ'].[$0/]) with (A.[cylsub i]) in H by (unfold ρ', isub; sub_ext).
  replace (A.[ρ'].[$(S j)/]) with (A.[isub i j].[↑]) in H by (unfold ρ', isub; sub_ext).
  etrans; [| exact H]. apply and_mono; [| done].
  unfold cylsub. cbn. repeat case_decide; try congruence. done.
Qed.

Lemma fcyl_diag_subst_inv Γ i j A :
  i ≠ j -> Γ ∣ A.[isub i j] ⊢ fcyl i (fdiag i j ∧ A).
Proof.
  intros Hij. unfold fcyl, fdiag. apply (exI' _ _ _ ($j)). cbn [fsubst].
  apply andI.
  - unfold cylsub. cbn. repeat case_decide; try congruence. apply eqI.
  - replace (A.[cylsub i].[$j/]) with (A.[isub i j]) by (unfold isub; sub_ext).
    done.
Qed.

(** Quantifiers commute: swapping the two innermost variables turns
    [∃x∃y. B] into [∃y∃x. B]. *)
Lemma ex_swap Γ B : Γ ∣ ∃' ∃' B ⊢ ∃' ∃' B.[$1 .: $0 .: (λ x, $(S (S x)))].
Proof.
  apply ex_adj, ex_adj. apply (exI' _ _ _ ($0)). cbn [fsubst].
  apply (exI' _ _ _ ($1)).
  match goal with |- _ ∣ _ ⊢ ?C => replace C with B; [done |] end.
  symmetry. rewrite !fsubst_comp. apply fsubst_ext_id. by intros [| [| x]].
Qed.

(** ** The Lindenbaum algebra *)
#[local] Instance lind_sqsubseteq : SqSubsetEq form := lentails.
#[local] Instance lind_top : Top form := FTop.
#[local] Instance lind_bottom : Bottom form := FBot.
#[local] Instance lind_meet : Meet form := FAnd.
#[local] Instance lind_join : Join form := FOr.
#[local] Instance lind_himpl : HImpl form := FImp.
#[local] Instance lind_cyl : Cyl form := fcyl.
#[local] Instance lind_diag : Diag form := fdiag.

Lemma lind_le A B : A ⊑ B ↔ 0 ∣ A ⊢ B.
Proof. apply lentails_iff. Qed.

Lemma lind_le_any A B : A ⊑ B ↔ ∀ Γ, Γ ∣ A ⊢ B.
Proof. done. Qed.

Ltac lind_unfold :=
  unfold top, lind_top, bottom, lind_bottom, meet, lind_meet, join, lind_join,
    himpl, lind_himpl, cyl, lind_cyl, diag, lind_diag.

#[local] Instance lind_heyting : Heyting form.
Proof.
  split; intros; rewrite ?lind_le; lind_unfold.
  - split; [intros A Γ; apply ax | intros A B C H1 H2 Γ; etrans; [apply H1 | apply H2]].
  - apply topI.
  - apply botE.
  - apply and_spec.
  - apply or_spec.
  - apply imp_spec.
Qed.

#[local] Instance lind_boolean : BooleanAlgebra form.
Proof. split; [apply _ |]. intros A. rewrite lind_le. lind_unfold. taut. Qed.

Theorem lind_cylindric : Cylindric form.
Proof.
  split; [apply _ | ..]; lind_unfold.
  - (* monotone *)
    intros i A B HAB Γ. apply ex_mono. apply (subst_entails 0), (HAB 0).
  - (* C1 *) intros i Γ. apply exE, botE.
  - (* C2 *)
    intros i A Γ. apply (exI' _ _ _ ($i)).
    replace (A.[cylsub i].[$i/]) with A by (symmetry; sub_ext). done.
  - (* C3 *)
    intros i A B.
    change (fcyl i (A ∧ fcyl i B)) with (∃' (A.[cylsub i] ∧ (fcyl i B).[cylsub i])).
    rewrite fcyl_indep. split; intros Γ; [apply frobenius_inv | apply frobenius].
  - (* C4 *)
    intros i j A Γ. destruct (decide (i = j)) as [-> | Hij]; [done |].
    unfold fcyl. cbn [fsubst]. etrans; [apply ex_swap |].
    match goal with
    | |- _ ∣ ∃' ∃' ?C ⊢ _ => replace C with (A.[cylsub i].[⇑(cylsub j)]); [done |]
    end.
    sub_ext.
  - (* C5 *) intros i Γ. apply eqI.
  - (* C6 *)
    intros i j k Hki Hkj. split; intros Γ; unfold fcyl, fdiag; cbn; unfold cylsub;
      repeat case_decide; try congruence.
    + apply (exI' _ _ _ ($i)). cbn. apply andI; [apply eqI | done].
    + apply exE. cbn. apply eq_trans.
  - (* C7 *)
    intros i j A Hij Γ.
    etrans; [apply and_mono; apply fcyl_diag_subst; done |].
    cbn [fsubst]. apply (mp _ _ A.[isub i j]); hyp.
Qed.
