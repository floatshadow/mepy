(** * Lindenbaum: the formulas form a Heyting algebra

    Completeness asks the converse of soundness: if [A ⊨ B], that is
    [⟦A⟧v ⊑ ⟦B⟧v] in every Heyting algebra, is [A ⊢ B] derivable?

    The answer uses a trick due to Lindenbaum and Tarski. The formulas
    themselves form a Heyting algebra, the _Lindenbaum algebra_:

<<
      carrier   form
      order     A ⊑ B   :=   A ⊢ B
      equality  A ≃ B   =    A ⊣⊢ B
      ops       ⊤ ⊥ ⊓ ⊔ ⇨   :=   the constructors ⊤ ⊥ ∧ ∨ ⟶
>>

    Its laws are exactly the universal properties [and_spec], [or_spec],
    [imp_spec] of [Entails.v]. If [A ⊨ B], then [A ⊨ B] holds in
    particular in this algebra, with the valuation sending [$p] to [$p].
    That valuation interprets every formula as _itself_, so [A ⊢ B].

    Completeness is therefore almost free. The price is that it says
    nothing about _concrete_ models. It only says that the semantics
    contains the syntax. [Canonical.v] proves a much more informative
    completeness theorem for Kripke models.

    The textbook construction quotients [form] by [⊣⊢] to get a partial
    order. Our [Heyting] interface only needs a preorder ([Heyting.v]),
    so [form] can be used as it is. *)

From IntuitionisticPropositionalLogic Require Export Semantics.

Local Open Scope ipl_scope.
Local Open Scope heyting_scope.

(** ** The instance

    The instances are [#[local]]: outside this file, [⊑] on formulas
    should not silently mean [⊢]. *)
#[local] Instance form_sqsubseteq : SqSubsetEq form := entails.
#[local] Instance form_top : Top form := FTop.
#[local] Instance form_bottom : Bottom form := FBot.
#[local] Instance form_meet : Meet form := FAnd.
#[local] Instance form_join : Join form := FOr.
#[local] Instance form_himpl : HImpl form := FImp.

(** Each field is one lemma of [Entails.v]. *)
#[local] Instance lindenbaum : Heyting form.
Proof.
  split.
  - exact entails_preorder.
  - exact topI.
  - exact botE.
  - intros. apply and_spec.
  - intros. apply or_spec.
  - intros. apply imp_spec.
Qed.

(** ** Completeness

    Interpreting a formula in the Lindenbaum algebra with the valuation
    [FVar] (which sends [p] to [$p]) gives back the formula itself, on the
    nose. *)
Lemma interp_FVar A : ⟦A⟧FVar = A.
Proof. induction A; cbn [interp]; rewrite ?IHA1, ?IHA2; reflexivity. Qed.

Theorem completeness A B : A ⊨ B -> A ⊢ B.
Proof.
  intros Hvalid. specialize (Hvalid form _ _ _ _ _ _ _ FVar).
  unfold valid_in in Hvalid. by rewrite !interp_FVar in Hvalid.
Qed.

Corollary soundness_completeness A B : A ⊢ B ↔ A ⊨ B.
Proof. split; [apply soundness | apply completeness]. Qed.

(** ** The free Heyting algebra

    The Lindenbaum algebra is also _free_ on the variables: for any
    Heyting algebra [H] and valuation [v : nat → H], [⟦·⟧v] is the unique
    homomorphism [form → H] sending [$p] to [v p]. Algebraically,
    "[A ⊢ B] is derivable" means "[A ⊑ B] holds in the free Heyting
    algebra".

    A _homomorphism_ is a monotone map that preserves every operation, up
    to [≃]. *)
Record heyting_hom `{Heyting L} `{Heyting M} (f : L -> M) : Prop := {
  hom_mono x y : x ⊑ y -> f x ⊑ f y;
  hom_top : f ⊤ ≃ ⊤;
  hom_bot : f ⊥ ≃ ⊥;
  hom_meet x y : f (x ⊓ y) ≃ f x ⊓ f y;
  hom_join x y : f (x ⊔ y) ≃ f x ⊔ f y;
  hom_impl x y : f (x ⇨ y) ≃ f x ⇨ f y;
}.

(** [⟦·⟧v] is a homomorphism. Monotonicity is soundness. Preservation of
    the operations holds by definition of [interp]. *)
Theorem interp_hom `{Heyting H} (v : nat -> H) : heyting_hom (interp v).
Proof.
  split; [| intros; reflexivity ..].
  intros A B D. by apply soundness.
Qed.

(** Any homomorphism that agrees with [v] on the variables agrees with
    [⟦·⟧v] everywhere. *)
Theorem interp_unique `{Heyting H} (v : nat -> H) (f : form -> H) :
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
