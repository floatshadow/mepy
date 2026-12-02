(** * Structures: Tarski's semantics

    A _structure_ [M] is a nonempty set of values [dom M] with an
    interpretation of every function and relation symbol. An
    _assignment_ [ρ : ℕ → dom M] gives every variable a value.
    Satisfaction [ρ ⊨ A] is defined by recursion on [A], with the
    quantifiers ranging over the values:

<<
      ρ ⊨ ∀' A    :=   for every d : dom M,   (d .: ρ) ⊨ A
      ρ ⊨ ∃' A    :=   for some  d : dom M,   (d .: ρ) ⊨ A
>>

    The bound variable [0] gets the value [d], and the other variables
    move up by one. This is the semantic counterpart of [⇑].

    Classical first-order logic is about _nonempty_ domains, and the
    calculus relies on it: [0 ∣ ⊤ ⊢ ∃' ⊤] is provable, with [$0] as the
    witness. A structure carries an element of its domain as the stdpp
    instance [Inhabited (dom M)]. In this signature the field is not
    strictly needed: every number is a function symbol of every arity,
    so [fn M 0 []] is already an element. [Inhabited] makes the
    convention explicit and supplies a convenient default
    ([valid_in_consistent] below uses it). In a signature that does admit
    empty domains, an empty domain has no assignments at all and
    satisfies every sequent vacuously, even [⊤ ⊢ ⊥]. Allowing empty
    domains here would therefore also require changing the treatment of
    nullary function symbols.

    This file proves soundness and then relates the two semantics. The
    meaning of a formula in [M] is the set of assignments that satisfy
    it. That is an element of the cylindric set algebra of
    [Cylindric.v], and the map [A ↦ ⟦A⟧ M] preserves every operation:

<<
      ⟦∃xᵢ. A⟧ = 𝖼[i] ⟦A⟧        ⟦xᵢ ≐ xⱼ⟧ = 𝖽[i,j]        ⟦A ∧ B⟧ = ⟦A⟧ ⊓ ⟦B⟧   …
>>

    Together with soundness, this makes [⟦·⟧ M] a homomorphism of
    cylindric algebras from the Lindenbaum algebra to the set algebra of
    [M]. Gödel's completeness theorem says that these homomorphisms,
    taken over all structures, separate any two formulas that are not
    provably equivalent. In algebraic terms, the Lindenbaum algebra is
    _representable_. *)

From ClassicalFirstOrderLogic Require Export Lindenbaum.
From Stdlib Require Import Classical_Prop.

Local Open Scope fol_scope.

(** ** Structures and satisfaction

    In a file that also imports propositional semantics, [(ρ ⊨ A)%fol]
    selects first-order satisfaction. Write [¬ (ρ ⊨ A)] to negate the
    judgement in Rocq. *)
Record structure : Type := {
  dom : Type;
  dom_inhabited :: Inhabited dom;  (* the domain is nonempty *)
  fn : nat -> list dom -> dom;     (* function symbols, any number of arguments *)
  rl : nat -> list dom -> Prop;    (* relation symbols, any number of arguments *)
}.

Section Satisfaction.
  Context {M : structure}.
  Implicit Types (ρ : nat -> dom M) (σ : sub) (t : term) (A : form).

  Fixpoint teval ρ t : dom M :=
    match t with
    | Var x => ρ x
    | Func f ts => fn M f (teval ρ <$> ts)
    end.

  Fixpoint sat ρ A : Prop :=
    match A with
    | FPred p ts => rl M p (teval ρ <$> ts)
    | s ≐ t => teval ρ s = teval ρ t
    | ⊥ => False
    | ⊤ => True
    | A ∧ B => sat ρ A ∧ sat ρ B
    | A ∨ B => sat ρ A ∨ sat ρ B
    | A ⟶ B => sat ρ A → sat ρ B
    | ∀' A => ∀ d : dom M, sat (d .: ρ) A
    | ∃' A => ∃ d : dom M, sat (d .: ρ) A
    end.
End Satisfaction.

Notation "ρ ⊨ A" := (sat ρ A) (at level 92, no associativity) : fol_scope.

(** ** Validity of a sequent

    A sequent holds in [M] when every assignment that satisfies [A]
    satisfies [B]:

<<
      M ⊨ (Γ ∣ A ⊢ B)   ⟺   ∀ ρ : ℕ → dom M,   ρ ⊨ A  ⟹  ρ ⊨ B
>>

    The assignments are total, with one value for each of the countably
    many variables. They are the points of the ω-dimensional space
    [(dom M)ᵚ] of the cylindric set algebra, not tuples in [(dom M)ᴳ].
    For formulas whose free variables are below [Γ], only the first [Γ]
    values matter ([sat_fresh_ext] below). Since domains are nonempty,
    every tuple extends to a total assignment, and the two readings
    agree.

    [Γ ∣ A ⊨[M] B] is validity in [M], and [Γ ∣ A ⊨cl B] is validity in
    every (classical, Tarskian) structure. The context plays no role in
    either, just as it plays none in provability ([Entails.ctx_change]).
    It is kept so that [⊢] and [⊨] look alike. *)
Definition valid_in (M : structure) (Γ : nat) (A B : form) : Prop :=
  ∀ ρ : nat -> dom M, ρ ⊨ A -> ρ ⊨ B.
Notation "Γ ∣ A ⊨[ M ] B" := (valid_in M Γ A B)
  (at level 92, A at level 91, B at level 91, no associativity).

Definition valid (Γ : nat) (A B : form) : Prop := ∀ M : structure, Γ ∣ A ⊨[M] B.
Notation "Γ ∣ A ⊨cl B" := (valid Γ A B)
  (at level 92, A at level 91, B at level 91, no associativity).

(** Every structure has an assignment, the constant one. So no structure
    validates [⊤ ⊢ ⊥]. This is where the nonempty domain is used. *)
Definition const_assignment (M : structure) : nat -> dom M := λ _, inhabitant.

Lemma valid_in_consistent M Γ : ¬ (Γ ∣ ⊤ ⊨[M] ⊥).
Proof. intros H. exact (H (const_assignment M) I). Qed.

(** ** The substitution lemma

    Substituting into a formula and then evaluating is the same as
    evaluating under the substituted assignment. The proof mirrors the
    syntactic lemmas of [Syntax.v]: extensionality first, then the
    equation, with the binder cases handled by [scons]. *)
Section SubstLemma.
  Context {M : structure}.
  Implicit Types (ρ : nat -> dom M) (σ : sub) (t : term) (A : form).

  Lemma teval_ext ρ ρ' t : (∀ x, ρ x = ρ' x) -> teval ρ t = teval ρ' t.
  Proof.
    intros Hρ. induction t as [x | f ts IH] using term_ind'; cbn; [done |].
    f_equal. induction IH; cbn; f_equal; done.
  Qed.

  Lemma teval_subst ρ σ t : teval ρ t.[σ]ₜ = teval (λ x, teval ρ (σ x)) t.
  Proof.
    induction t as [x | f ts IH] using term_ind'; cbn; [done |].
    f_equal. rewrite <- list_fmap_compose. induction IH; cbn; f_equal; done.
  Qed.

  Lemma scons_ext {X} (x : X) (f g : nat -> X) :
    (∀ n, f n = g n) -> ∀ n, (x .: f) n = (x .: g) n.
  Proof. intros Hfg [| n]; cbn; auto. Qed.

  Lemma sat_ext ρ ρ' A : (∀ x, ρ x = ρ' x) -> ρ ⊨ A ↔ ρ' ⊨ A.
  Proof.
    revert ρ ρ'. induction A; intros ρ ρ' Hρ; cbn.
    - by rewrite (list_fmap_ext _ _ ts (λ _ t _, teval_ext ρ ρ' t Hρ)).
    - by rewrite !(teval_ext ρ ρ') by done.
    - done.
    - done.
    - by rewrite IHA1, IHA2.
    - by rewrite IHA1, IHA2.
    - by rewrite IHA1, IHA2.
    - by setoid_rewrite (IHA _ _ (scons_ext _ ρ ρ' Hρ)).
    - by setoid_rewrite (IHA _ _ (scons_ext _ ρ ρ' Hρ)).
  Qed.

  Lemma sat_subst ρ σ A : ρ ⊨ A.[σ] ↔ (λ x, teval ρ (σ x)) ⊨ A.
  Proof.
    revert ρ σ. induction A; intros ρ σ; cbn.
    - rewrite <- list_fmap_compose. f_equiv. apply list_fmap_ext.
      intros. apply teval_subst.
    - by rewrite !teval_subst.
    - done.
    - done.
    - by rewrite IHA1, IHA2.
    - by rewrite IHA1, IHA2.
    - by rewrite IHA1, IHA2.
    - (* the bound variable keeps its value; the others are shifted *)
      apply forall_proper. intros d. rewrite IHA. apply sat_ext.
      intros [| x]; cbn; [done |]. rewrite teval_subst. by apply teval_ext.
    - apply exist_proper. intros d. rewrite IHA. apply sat_ext.
      intros [| x]; cbn; [done |]. rewrite teval_subst. by apply teval_ext.
  Qed.

  (** Only the free variables matter. *)
  Lemma teval_fresh_ext ρ ρ' t :
    (∀ x, x < tfresh t -> ρ x = ρ' x) -> teval ρ t = teval ρ' t.
  Proof.
    induction t as [x | f ts IH] using term_ind'; cbn; intros Hρ; [apply Hρ; lia |].
    f_equal. revert Hρ.
    induction IH as [| t ts Ht _ IHts]; intros Hρ; cbn in *; [done |].
    f_equal; [apply Ht | apply IHts]; intros x Hx; apply Hρ; lia.
  Qed.

  Lemma teval_fresh_ext_list ρ ρ' ts :
    (∀ x, x < foldr max 0 (tfresh <$> ts) -> ρ x = ρ' x) ->
    teval ρ <$> ts = teval ρ' <$> ts.
  Proof.
    induction ts as [| t ts IH]; intros Hρ; cbn in *; [done |].
    f_equal; [apply teval_fresh_ext | apply IH]; intros x Hx; apply Hρ; lia.
  Qed.

  Lemma sat_fresh_ext ρ ρ' A :
    (∀ x, x < ffresh A -> ρ x = ρ' x) -> ρ ⊨ A ↔ ρ' ⊨ A.
  Proof.
    revert ρ ρ'. induction A; intros ρ ρ' Hρ; cbn in *.
    - by rewrite (teval_fresh_ext_list ρ ρ').
    - rewrite (teval_fresh_ext ρ ρ' s), (teval_fresh_ext ρ ρ' t)
        by (intros; apply Hρ; lia). done.
    - done.
    - done.
    - rewrite (IHA1 ρ ρ'), (IHA2 ρ ρ') by (intros; apply Hρ; lia). done.
    - rewrite (IHA1 ρ ρ'), (IHA2 ρ ρ') by (intros; apply Hρ; lia). done.
    - rewrite (IHA1 ρ ρ'), (IHA2 ρ ρ') by (intros; apply Hρ; lia). done.
    - apply forall_proper. intros d. apply IHA.
      intros [| x] Hx; cbn; [done |]. apply Hρ; lia.
    - apply exist_proper. intros d. apply IHA.
      intros [| x] Hx; cbn; [done |]. apply Hρ; lia.
  Qed.

  Lemma sat_inst ρ t A : ρ ⊨ A.[t/] ↔ (teval ρ t .: ρ) ⊨ A.
  Proof. rewrite sat_subst. apply sat_ext. by intros [| x]. Qed.

  Lemma sat_shift ρ d A : (d .: ρ) ⊨ A.[↑] ↔ ρ ⊨ A.
  Proof. rewrite sat_subst. by apply sat_ext. Qed.
End SubstLemma.

(** ** Soundness

    Each rule is checked by unfolding [⊨]. The substitution lemma does
    the work for the quantifier and equality rules. Double-negation
    elimination needs excluded middle in the metalogic, as it must:
    [⊨] is defined in [Prop]. *)
Theorem soundness Γ A B : Γ ∣ A ⊢ B -> Γ ∣ A ⊨cl B.
Proof.
  intros D M. unfold valid_in. induction D; intros ρ; cbn; try naive_solver.
  - (* ¬¬E *) intros HA. by apply NNPP.
  - (* ∀I *) intros HC d. apply IHD. by apply sat_shift.
  - (* ∀E *) intros HA. apply sat_inst, HA.
  - (* ∃I *) intros HA. exists (teval ρ t). by apply sat_inst.
  - (* ∃E *) intros [d HA]. apply (sat_shift ρ d), IHD, HA.
  - (* ≐E *) intros [Hst HA]. apply sat_inst. rewrite <- Hst. by apply sat_inst.
Qed.

(** A one-element structure refutes [⊤ ⊢ ⊥]. *)
Definition unit_structure : structure :=
  {| dom := unit; dom_inhabited := populate tt; fn _ _ := tt; rl _ _ := True |}.

Corollary consistency Γ : Γ ∣ ⊤ ⊬ ⊥.
Proof. intros D. exact (valid_in_consistent unit_structure Γ (soundness _ _ _ D _)). Qed.

(** ** Satisfaction as a homomorphism of cylindric algebras

    The meaning of [A] in [M] is the set of assignments satisfying it. By
    [sat_ext], this set does not distinguish pointwise-equal assignments,
    so it is an element of the cylindric set algebra [cset (dom M)]. *)
Definition interp (M : structure) (A : form) : cset (dom M) :=
  {| cs_mem ρ := ρ ⊨ A; cs_ext ρ ρ' Hρ := proj1 (sat_ext ρ ρ' A Hρ) |}.
Notation "⟦ A ⟧ M" := (interp M A)
  (at level 1, A at level 200, M at level 1, format "⟦ A ⟧ M") : fol_scope.

Section Homomorphism.
  Local Open Scope heyting_scope.
  Context (M : structure).

  Lemma interp_mem ρ A : ρ ∈ ⟦A⟧M ↔ ρ ⊨ A.
  Proof. done. Qed.

  (** Provability is preserved: this is soundness. *)
  Lemma interp_mono Γ A B : Γ ∣ A ⊢ B -> ⟦A⟧M ⊑ ⟦B⟧M.
  Proof. intros D ρ. apply (soundness _ _ _ D). Qed.

  (** The Boolean operations are preserved by definition. *)
  Lemma interp_and A B : ⟦A ∧ B⟧M ≃ ⟦A⟧M ⊓ ⟦B⟧M.
  Proof. by split; intros ρ. Qed.
  Lemma interp_or A B : ⟦A ∨ B⟧M ≃ ⟦A⟧M ⊔ ⟦B⟧M.
  Proof. by split; intros ρ. Qed.
  Lemma interp_imp A B : ⟦A ⟶ B⟧M ≃ ⟦A⟧M ⇨ ⟦B⟧M.
  Proof. by split; intros ρ. Qed.
  Lemma interp_top : ⟦⊤⟧M ≃ (top : cset (dom M)).
  Proof. by split; intros ρ. Qed.
  Lemma interp_bot : ⟦⊥⟧M ≃ (bottom : cset (dom M)).
  Proof. by split; intros ρ. Qed.

  (** The diagonal formula [$i ≐ $j] denotes the diagonal hyperplane. *)
  Lemma interp_diag i j : ⟦fdiag i j⟧M ≃ 𝖽[i,j].
  Proof. by split; intros ρ. Qed.

  (** The cylinder formula denotes the cylinder. Moving [i] to the
      binder position and then binding it to [d] is the same as updating
      coordinate [i] to [d]. *)
  Lemma interp_cyl i A : ⟦fcyl i A⟧M ≃ 𝖼[i] ⟦A⟧M.
  Proof.
    assert (Hupd : ∀ (ρ : nat -> dom M) d,
      (d .: ρ) ⊨ A.[cylsub i] ↔ <[i:=d]> ρ ⊨ A).
    { intros ρ d. rewrite sat_subst. apply sat_ext. intros x.
      unfold cylsub, insert, fn_insert. repeat case_decide; subst; done. }
    split; intros ρ [d Hd]; exists d; by apply Hupd.
  Qed.
End Homomorphism.
