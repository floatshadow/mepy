(** * Semantics: soundness and completeness for Boolean algebras

    The algebraic semantics of [IntuitionisticPropositionalLogic.Semantics]
    applies unchanged. The interpretation [⟦A⟧v] is the same function.
    Only the class of algebras changes:

<<
      A ⊨ B    :=   ⟦A⟧v ⊑ ⟦B⟧v  in every Heyting algebra   (IPL)
      A ⊨b B   :=   ⟦A⟧v ⊑ ⟦B⟧v  in every Boolean algebra   (CPL)
>>

    The proofs follow the intuitionistic ones. Soundness gains one case,
    for [cdne], which is the law [dne_law]. Completeness again uses the
    formulas themselves: ordered by [⊢c], they form a Boolean algebra. *)

From IntuitionisticPropositionalLogic Require Export Semantics.
From IntuitionisticPropositionalLogic Require Import Lindenbaum.
From ClassicalPropositionalLogic Require Export Entails Boolean.

Local Open Scope ipl_scope.

Definition bvalid (A B : form) : Prop :=
  ∀ (H : Type) `(BooleanAlgebra H) (v : nat -> H), valid_in v A B.

Notation "A ⊨b B" := (bvalid A B) (at level 92, no associativity).

(** ** Soundness *)
Theorem boolean_soundness A B : A ⊢c B -> A ⊨b B.
Proof.
  intros D H ?????? HB v. unfold valid_in.
  induction D; cbn [interp].
  - (* ax *)  reflexivity.
  - (* cut *) by etrans.
  - (* ⊤I *)  apply top_greatest.
  - (* ⊥E *)  apply bot_least.
  - (* ∧I *)  by apply meet_glb.
  - (* ∧E₁ *) apply meet_l.
  - (* ∧E₂ *) apply meet_r.
  - (* ∨I₁ *) apply join_l.
  - (* ∨I₂ *) apply join_r.
  - (* ∨E *)  by apply join_lub.
  - (* ⟶I *)  by apply impl_intro.
  - (* ⟶E *)  by apply impl_elim.
  - (* DNE *) apply dne_law.
Qed.

(** Every Boolean algebra is a Heyting algebra, so intuitionistic proofs
    are sound for Boolean algebras too. The converse fails: excluded
    middle is valid in every Boolean algebra, but not intuitionistically
    provable. Boolean algebras are too few to be complete for IPL. *)
Corollary ipl_boolean_sound A B : A ⊢ B -> A ⊨b B.
Proof. intros D H ?????? HB v. by apply soundness. Qed.

Corollary ipl_boolean_incomplete :
  (⊤ ⊨b excluded_middle $0) ∧ (⊬ excluded_middle $0).
Proof.
  split; [apply boolean_soundness, lem | apply ipl_strictly_weaker].
Qed.

(** ** The classical Lindenbaum algebra

    The same construction as [IntuitionisticPropositionalLogic.Lindenbaum],
    with [⊢c] as the order. The instances are local, as before. *)
#[local] Instance cform_sqsubseteq : SqSubsetEq form := centails.
#[local] Instance cform_top : Top form := FTop.
#[local] Instance cform_bottom : Bottom form := FBot.
#[local] Instance cform_meet : Meet form := FAnd.
#[local] Instance cform_join : Join form := FOr.
#[local] Instance cform_himpl : HImpl form := FImp.

#[local] Instance clindenbaum_heyting : Heyting form.
Proof.
  split.
  - exact centails_preorder.
  - exact ctopI.
  - exact cbotE.
  - intros. apply cand_spec.
  - intros. apply cor_spec.
  - intros. apply cimp_spec.
Qed.

(** The one new law, excluded middle, is the classical theorem [lem]. *)
#[local] Instance clindenbaum : BooleanAlgebra form.
Proof. split; [apply _ |]. intros A. exact (lem A). Qed.

Lemma cinterp_FVar A : ⟦A⟧FVar = A.
Proof. induction A; cbn [interp]; rewrite ?IHA1, ?IHA2; reflexivity. Qed.

Theorem boolean_completeness A B : A ⊨b B -> A ⊢c B.
Proof.
  intros Hvalid. specialize (Hvalid form _ _ _ _ _ _ _ FVar).
  unfold valid_in in Hvalid. by rewrite !cinterp_FVar in Hvalid.
Qed.

Corollary boolean_sound_complete A B : A ⊢c B ↔ A ⊨b B.
Proof. split; [apply boolean_soundness | apply boolean_completeness]. Qed.

(** ** The free Boolean algebra

    As in the intuitionistic case, [⟦·⟧v] is the unique homomorphism from
    the classical Lindenbaum algebra to a Boolean algebra [H] that sends
    [$p] to [v p]. The source is [form] ordered by [⊢c], through the
    instances above. [heyting_hom] is the record of
    [IntuitionisticPropositionalLogic.Lindenbaum]. A Boolean algebra has
    no extra operation to preserve: [∼x] is [x ⇨ ⊥], so a homomorphism
    preserves complements because it preserves [⇨] and [⊥]. *)
Section FreeBoolean.
Local Open Scope heyting_scope.

Theorem cinterp_hom `{BooleanAlgebra H} (v : nat -> H) : heyting_hom (interp v).
Proof.
  split; [| intros; reflexivity ..].
  intros A B D. exact (boolean_soundness A B D H _ _ _ _ _ _ _ v).
Qed.

Theorem cinterp_unique `{BooleanAlgebra H} (v : nat -> H) (f : form -> H) :
  heyting_hom f -> (∀ p, f ($p)%ipl ≃ v p) -> ∀ A, f A ≃ ⟦A⟧v.
Proof.
  intros Hf Hv A. induction A as [p | | | A IHA B IHB | A IHA B IHB | A IHA B IHB];
    cbn [interp].
  - apply Hv.
  - apply (hom_bot f Hf).
  - apply (hom_top f Hf).
  - etrans; [apply (hom_meet f Hf A B) |]. by rewrite IHA, IHB.
  - etrans; [apply (hom_join f Hf A B) |]. by rewrite IHA, IHB.
  - etrans; [apply (hom_impl f Hf A B) |]. by rewrite IHA, IHB.
Qed.
End FreeBoolean.
