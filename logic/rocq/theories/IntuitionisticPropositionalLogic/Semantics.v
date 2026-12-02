(** * Semantics: interpreting formulas in a Heyting algebra

    A formula is interpreted in a Heyting algebra [H] once each
    propositional variable has a value. Each connective then becomes the
    matching operation of [H]:

<<
      ⟦$p⟧v     = v p
      ⟦⊥⟧v      = ⊥          ⟦⊤⟧v      = ⊤
      ⟦A ∧ B⟧v  = ⟦A⟧v ⊓ ⟦B⟧v
      ⟦A ∨ B⟧v  = ⟦A⟧v ⊔ ⟦B⟧v
      ⟦A ⟶ B⟧v  = ⟦A⟧v ⇨ ⟦B⟧v
>>

    A sequent [A ⊢ B] is _valid_ when [⟦A⟧v ⊑ ⟦B⟧v] in every Heyting
    algebra, under every valuation. This file proves _soundness_:
    derivable sequents are valid. Completeness, the converse, is the
    subject of [Lindenbaum.v]. *)

From IntuitionisticPropositionalLogic Require Export Entails Heyting.

Local Open Scope ipl_scope.
Local Open Scope heyting_scope.

(** ** Interpretation

    [interp] is written once against the operations of the [Heyting]
    interface, so it works for every instance: [Prop], the Lindenbaum
    algebra, the up-sets of a Kripke frame, and so on. It only needs the
    operations [⊤ ⊥ ⊓ ⊔ ⇨], not the laws. Keeping the laws out means that
    [⟦A⟧v] does not depend on which _proof_ of [Heyting H] is in scope. *)
Fixpoint interp {H} `{Top H, Bottom H, Meet H, Join H, HImpl H}
    (v : nat -> H) (A : form) : H :=
  match A with
  | FVar p   => v p
  | FBot     => ⊥
  | FTop     => ⊤
  | FAnd A B => interp v A ⊓ interp v B
  | FOr A B  => interp v A ⊔ interp v B
  | FImp A B => interp v A ⇨ interp v B
  end.

Notation "⟦ A ⟧ v" := (interp v A)
  (at level 1, A at level 200, v at level 1, format "⟦ A ⟧ v") : ipl_scope.

(** ** Validity

    [valid_in v A B] is validity in one algebra under one valuation.
    [A ⊨ B] quantifies over all Heyting algebras [H] and all valuations.
    The backtick binder [`(Heyting H)] also quantifies over the
    operations [⊑ ⊤ ⊥ ⊓ ⊔ ⇨] of [H]. *)
Definition valid_in `{Heyting H} (v : nat -> H) (A B : form) : Prop :=
  ⟦A⟧v ⊑ ⟦B⟧v.

Definition valid (A B : form) : Prop :=
  ∀ (H : Type) `(Heyting H) (v : nat -> H), valid_in v A B.

Notation "A ⊨ B" := (valid A B) (at level 92, no associativity) : ipl_scope.

(** ** Soundness

    The proof is by induction on the derivation. Each rule of
    [Entails.v] was chosen to be one law of the [Heyting] interface, so
    every case is a single lemma from [Heyting.v]. *)
Theorem soundness A B : A ⊢ B -> A ⊨ B.
Proof.
  intros D H ?????? HH v. unfold valid_in.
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
Qed.

(** Interderivable formulas denote equal elements. *)
Corollary interp_interderivable `{Heyting H} (v : nat -> H) A B :
  A ⊣⊢ B -> ⟦A⟧v ≃ ⟦B⟧v.
Proof. intros [D1 D2]. split; by apply soundness. Qed.

(** Soundness for contexts: [Γ ⊢* A] is valid when the meet of the
    hypotheses is below the conclusion. *)
Corollary soundness_ctx `{Heyting H} (v : nat -> H) Γ A :
  Γ ⊢* A -> ⟦⋀Γ⟧v ⊑ ⟦A⟧v.
Proof. intros D. by apply soundness. Qed.

(** ** The model [Prop]

    In the Heyting algebra [Prop], [⟦A⟧v] reads [A] as a Rocq
    proposition, with [⟶] as Rocq's [→]. Soundness then turns every
    derivation of [A ⊢ B] into a Rocq function from proofs of [⟦A⟧v] to
    proofs of [⟦B⟧v]. This is the BHK reading of [Formula.v], made
    formal. *)
Corollary soundness_prop (v : nat -> Prop) A B : A ⊢ B -> ⟦A⟧v -> ⟦B⟧v.
Proof. intros D. exact (soundness A B D Prop _ _ _ _ _ _ _ v). Qed.

(** Consistency: [⊤ ⊢ ⊥] is not derivable, because [True → False] is
    false. *)
Theorem consistency : ⊤ ⊬ ⊥.
Proof. intros D. exact (soundness_prop (λ _, True) _ _ D I). Qed.

(** [Prop] refutes some sequents: the valuation [λ _, False] shows
    [⊬ $0]. It cannot refute excluded middle, however. To show
    [⊬ A ∨ ¬A] we would need a valuation with [¬(⟦A⟧v ∨ ¬⟦A⟧v)] in Rocq,
    and that is refutable: [Prop] satisfies excluded middle "up to double
    negation". Refuting classical principles needs Heyting algebras that
    are visibly not Boolean. [Kripke.v] builds them. *)
Lemma prop_no_lem_countermodel (P : Prop) : ¬ ¬ (P ∨ ¬ P).
Proof. tauto. Qed.
