(** * Completeness: Gödel's theorem by Henkin's method

    Gödel's completeness theorem (1929) says that every valid sequent is
    provable:

<<
      Γ ∣ A ⊨cl B   →   Γ ∣ A ⊢ B
>>

    where [Γ ∣ A ⊨cl B] means that in every structure [M], every
    assignment [ρ : ℕ → dom M] that satisfies [A] satisfies [B]
    ([Structures.valid]).

    Equivalently, every consistent formula has a model. The proof here is
    Henkin's (1949), in four steps.

    + _Henkin witnesses._ Whenever an existential [∃' D] is added to the
      theory, its instance [D.[$k/]] is added too. The variable [k] is a
      _name_ for an object that [∃' D] says exists. It is chosen as
      [k = ffresh (F ∧ ∃' D)] for the current stage [F]: every free index
      of a formula lies strictly below its [ffresh] ([Syntax.v]), so [k]
      is fresh for both [F] and [∃' D]. Later stages may mention [k];
      the witness stays in the theory because later stages entail
      earlier ones.
    + _A maximal theory._ Go through all formulas [enum 0, enum 1, …] and
      add each one that keeps the theory consistent. The resulting
      theory [T] is consistent, contains [C] or [¬C] for every [C], and
      has a witness for each of its existentials.
    + _The term model._ The values are the terms themselves, identified
      when [T] proves them equal. Each equivalence class is represented by
      its first member in an enumeration of terms. That avoids quotient
      types.
    + _The truth lemma._ A formula is satisfied in the term model exactly
      when it belongs to [T].

    This file uses [excluded_middle_informative]
    ([Stdlib.Logic.ClassicalDescription]), which the standard library
    derives from the axioms [classic] and
    [constructive_definite_description]. It turns "is this stage
    consistent?" and "is this term equal to that one?" into yes-or-no
    answers that a definition can branch on. These are dependencies of
    _this_ proof. Undecidability of validity (Church, Turing 1936) does
    not by itself rule out a constructive proof: a map from proofs of
    validity to derivations decides nothing. Which principles are
    necessary depends on the semantics, the class of premises and the
    exact formulation of completeness; Forster, Kirst and Wehr,
    _Completeness theorems for first-order logic analysed in constructive
    type theory_ (2021), work this out in Rocq.

    ** The algebraic reading

    [Structures.v] shows that every structure [M] gives a homomorphism of
    cylindric algebras [⟦·⟧M] from formulas to sets of assignments.
    Completeness says that these homomorphisms together _reflect_ the
    order: if [⟦A⟧M ⊑ ⟦B⟧M] in every structure, then [A ⊢ B]
    ([representation]). So the Lindenbaum algebra embeds, up to [≃], into
    a product of cylindric set algebras: it is a _representable_
    cylindric algebra. It is also locally finite
    ([Lindenbaum.fcyl_fresh]). This is one instance of the Henkin–Tarski
    theorem: every locally finite cylindric algebra of dimension ω is
    representable. *)

From ClassicalFirstOrderLogic Require Export Structures.
From Stdlib Require Import ClassicalDescription.

Local Open Scope fol_scope.

(** ** Some derived rules *)
Lemma up_inst A σ t : A.[⇑σ].[t/] = A.[t .: σ].
Proof.
  rewrite fsubst_comp. apply fsubst_ext. intros [| x]; cbn; [done |].
  apply tshift_inst.
Qed.

Lemma tshift_inst_list (ts : list term) s : tsubst (s .: Var) <$> (tsubst Syntax.shift <$> ts) = ts.
Proof. induction ts as [| t ts IH]; cbn; [done |]. by rewrite tshift_inst, IH. Qed.

Lemma not_all_ex Γ A : Γ ∣ ¬∀' A ⊢ ∃' ¬A.
Proof.
  etrans; [| apply dne]. apply impI. apply (mp _ _ (∀' A)); [hyp |].
  etrans; [apply andE2 | apply ex_all_dual].
Qed.

Lemma all_not_ex Γ D : Γ ∣ ∀' ¬D ∧ ∃' D ⊢ ⊥.
Proof.
  etrans; [apply exchange |]. etrans; [apply frobenius |]. apply exE.
  apply (mp _ _ D); [apply andE2', all_counit | hyp].
Qed.

(** ** Generalizing over a fresh variable

    If [E] proves [D.[$k/]] for a variable [k] at or above both fresh
    bounds [ffresh E] and [ffresh (∃' D)], then [E] proves [∀' D]: nothing
    was assumed about [k]. The bounds are sufficient, not necessary: [k]
    may be absent from a formula and still lie below its fresh bound, as
    [0] does for [$1 ≐ $1], whose bound is [2].
    The proof applies the substitution [cylsub k] of [Lindenbaum.v],
    which turns [k] into the bound variable [0]. *)
Lemma generalize_fresh Γ E D k :
  ffresh E ≤ k -> ffresh (∃' D) ≤ k -> Γ ∣ E ⊢ D.[$k/] -> Γ ∣ E ⊢ ∀' D.
Proof.
  cbn [ffresh]. intros HE HD H. apply allI.
  pose proof (subst_entails _ _ _ H (S Γ) (cylsub k)) as H'.
  replace (E.[cylsub k]) with (E.[↑]) in H'.
  2:{ apply fsubst_fresh_ext. intros x Hx. unfold cylsub. case_decide; [lia | done]. }
  replace (D.[$k/].[cylsub k]) with D in H'; [done |].
  rewrite fsubst_comp. rewrite <- (fsubst_id D) at 1. apply fsubst_fresh_ext.
  intros [| x] Hx; cbn; unfold cylsub; case_decide; try done; lia.
Qed.

(** A Henkin witness keeps a consistent formula consistent. *)
Lemma henkin_step Γ F D k :
  ffresh (F ∧ ∃' D) ≤ k -> Γ ∣ F ∧ ∃' D ⊬ ⊥ -> Γ ∣ F ∧ ∃' D ∧ D.[$k/] ⊬ ⊥.
Proof.
  intros Hk Hcon H. apply Hcon.
  assert (Hall : Γ ∣ F ∧ ∃' D ⊢ ∀' ¬D).
  { apply (generalize_fresh _ _ _ k); [done | cbn in *; lia |].
    cbn [fsubst]. apply impI. etrans; [| exact H]. repeat apply andI; hyp. }
  etrans; [| apply (all_not_ex Γ D)]. apply andI; [done | hyp].
Qed.

(** ** Enumerations and a classical search *)
Definition enum (n : nat) : form := default ⊥ (decode_nat n).

Lemma enum_surj A : enum (encode_nat A) = A.
Proof. unfold enum. by rewrite decode_encode_nat. Qed.

Definition enumt (n : nat) : term := default ($0) (decode_nat n).

Lemma enumt_surj t : enumt (encode_nat t) = t.
Proof. unfold enumt. by rewrite decode_encode_nat. Qed.

(** [holds P] decides [P], classically. *)
Definition holds (P : Prop) : bool := if excluded_middle_informative P then true else false.

Lemma holds_true P : holds P = true ↔ P.
Proof. unfold holds. by destruct excluded_middle_informative. Qed.

(** [first p N] is the least [i ≤ N] with [p i], if there is one. *)
Fixpoint first (p : nat -> bool) (N : nat) : nat :=
  match N with
  | 0 => 0
  | S N => if p (first p N) then first p N else S N
  end.

Lemma first_inv p N :
  first p N ≤ N ∧ (∀ i, i < first p N -> p i = false) ∧
  (p (first p N) = true ∨ first p N = N).
Proof.
  induction N as [| N (Hle & Hmin & Hp)]; cbn; [split_and!; [lia | lia | by right] |].
  destruct (p (first p N)) eqn:E.
  - split_and!; [lia | done | by left].
  - destruct Hp as [Hp | Hp]; [congruence |].
    split_and!; [lia | | by right].
    intros i Hi. destruct (decide (i < first p N)); [by apply Hmin |].
    by replace i with (first p N) by lia.
Qed.

Lemma first_spec p N :
  p N = true -> p (first p N) = true ∧ ∀ i, p i = true -> first p N ≤ i.
Proof.
  intros HN. destruct (first_inv p N) as (Hle & Hmin & Hp). split.
  - destruct Hp as [Hp | ->]; done.
  - intros i Hi. destruct (decide (first p N ≤ i)); [done |].
    rewrite Hmin in Hi by lia. done.
Qed.

(** ** The Henkin construction

    Fix a consistent formula [F0]. The stages are single formulas, the
    conjunction of everything added so far. Step [n] considers the
    formula [enum n]. If adding it keeps the stage consistent, it is
    added, together with a Henkin witness if it is an existential. *)
Definition step (n : nat) (F : form) : form :=
  if excluded_middle_informative (0 ∣ F ∧ enum n ⊬ ⊥) then
    match enum n with
    | ∃' D => F ∧ ∃' D ∧ D.[$(ffresh (F ∧ ∃' D))/]
    | C => F ∧ C
    end
  else F.

Section Henkin.
  Context (F0 : form) (HF0 : 0 ∣ F0 ⊬ ⊥).

  Fixpoint stage (n : nat) : form :=
    match n with
    | 0 => F0
    | S n => step n (stage n)
    end.

  Lemma step_weaker n F : 0 ∣ step n F ⊢ F.
  Proof.
    unfold step. destruct excluded_middle_informative; [| done].
    destruct (enum n); apply andE1.
  Qed.

  Lemma step_consistent n F : 0 ∣ F ⊬ ⊥ -> 0 ∣ step n F ⊬ ⊥.
  Proof.
    intros HF. unfold step. destruct excluded_middle_informative as [Hc | _]; [| done].
    revert Hc. destruct (enum n); intros Hc; try done.
    by apply henkin_step.
  Qed.

  Lemma stage_consistent n : 0 ∣ stage n ⊬ ⊥.
  Proof. induction n; cbn; [done | by apply step_consistent]. Qed.

  Lemma stage_mono n m : n ≤ m -> 0 ∣ stage m ⊢ stage n.
  Proof. induction 1; [done |]. cbn. etrans; [apply step_weaker | done]. Qed.

  (** The theory: everything that some stage proves. *)
  Definition T (C : form) : Prop := ∃ n, 0 ∣ stage n ⊢ C.

  Lemma T_F0 : T F0.
  Proof. by exists 0. Qed.

  Lemma T_closed C D : T C -> 0 ∣ C ⊢ D -> T D.
  Proof. intros [n Hn] HCD. exists n. by etrans. Qed.

  Lemma T_and C D : T C -> T D -> T (C ∧ D).
  Proof.
    intros [n Hn] [m Hm]. exists (n `max` m). apply andI.
    - etrans; [apply (stage_mono n); lia | done].
    - etrans; [apply (stage_mono m); lia | done].
  Qed.

  Lemma T_consistent : ¬ T ⊥.
  Proof. intros [n Hn]. by apply (stage_consistent n). Qed.

  (** Maximality: at stage [encode_nat C], either [C] was added, or it
      was refuted. *)
  Lemma T_max C : T C ∨ T (¬C).
  Proof.
    destruct (excluded_middle_informative (0 ∣ stage (encode_nat C) ∧ C ⊬ ⊥))
      as [Hc | Hc].
    - left. exists (S (encode_nat C)). cbn [stage]. unfold step. rewrite enum_surj.
      destruct excluded_middle_informative; [| contradiction]. destruct C; hyp.
    - right. exists (encode_nat C). apply impI. by apply NNPP.
  Qed.

  (** The Henkin property: every existential in [T] has a witness. *)
  Lemma T_henkin D : T (∃' D) -> ∃ k, T (D.[$k/]).
  Proof.
    intros HD.
    destruct (excluded_middle_informative (0 ∣ stage (encode_nat (∃' D)) ∧ ∃' D ⊬ ⊥))
      as [Hc | Hc].
    - eexists (ffresh (stage (encode_nat (∃' D)) ∧ ∃' D)), (S (encode_nat (∃' D))).
      cbn [stage]. unfold step. rewrite enum_surj.
      destruct excluded_middle_informative; [hyp | contradiction].
    - exfalso. apply T_consistent.
      apply (T_closed (stage (encode_nat (∃' D)) ∧ ∃' D)); [| by apply NNPP].
      apply T_and; [by eexists | done].
  Qed.

  (** *** [T] behaves like truth *)
  Lemma T_top : T ⊤.
  Proof. apply (T_closed F0); [apply T_F0 | apply topI]. Qed.

  Lemma T_mp C D : T (C ⟶ D) -> T C -> T D.
  Proof. intros HCD HC. apply (T_closed ((C ⟶ D) ∧ C)); [by apply T_and | apply eval]. Qed.

  Lemma T_not C : T (¬C) ↔ ¬ T C.
  Proof.
    split.
    - intros HnC HC. apply T_consistent. by apply (T_mp C).
    - intros HC. by destruct (T_max C).
  Qed.

  Lemma T_and_iff C D : T (C ∧ D) ↔ T C ∧ T D.
  Proof.
    split; [| intros []; by apply T_and].
    intros H. split; (eapply T_closed; [exact H | hyp]).
  Qed.

  Lemma T_or_iff C D : T (C ∨ D) ↔ T C ∨ T D.
  Proof.
    split.
    - intros H. destruct (T_max C) as [HC | HnC]; [by left | right].
      apply (T_closed ((C ∨ D) ∧ ¬C)); [by apply T_and | taut].
    - intros [HC | HD]; (eapply T_closed; [done | taut]).
  Qed.

  Lemma T_imp_iff C D : T (C ⟶ D) ↔ (T C -> T D).
  Proof.
    split; [apply T_mp |]. intros H.
    destruct (T_max C) as [HC | HnC].
    - apply (T_closed D); [by apply H | taut].
    - apply (T_closed (¬C)); [done | taut].
  Qed.

  Lemma T_leibniz s t A : T (s ≐ t) -> T A.[s/] -> T A.[t/].
  Proof. intros Hst HA. apply (T_closed (s ≐ t ∧ A.[s/])); [by apply T_and | apply eqE]. Qed.

  Lemma T_refl t : T (t ≐ t).
  Proof. apply (T_closed F0); [apply T_F0 | apply eqI]. Qed.

  Lemma T_sym s t : T (s ≐ t) -> T (t ≐ s).
  Proof. intros H. eapply T_closed; [exact H | apply eq_sym]. Qed.

  Lemma T_trans r s t : T (r ≐ s) -> T (s ≐ t) -> T (r ≐ t).
  Proof. intros H1 H2. apply (T_closed (r ≐ s ∧ s ≐ t)); [by apply T_and | apply eq_trans]. Qed.

  (** Equal terms can be exchanged in an argument list, one position at a
      time. *)
  Lemma T_args_congr (P : list term -> form)
      (Hstep : ∀ pre post s t,
         T (s ≐ t) -> T (P (pre ++ s :: post)) -> T (P (pre ++ t :: post)))
      us vs :
    Forall2 (λ u v, T (u ≐ v)) us vs -> T (P us) -> T (P vs).
  Proof.
    intros Huv. change us with ([] ++ us). change vs with ([] ++ vs).
    generalize (@nil term) as pre. induction Huv as [| u v us vs Huv _ IH]; [done |].
    intros pre H. apply (Hstep pre us u v Huv) in H.
    specialize (IH (pre ++ [v])). rewrite <- !app_assoc in IH. by apply IH.
  Qed.

  Lemma T_pred_step p pre post s t :
    T (s ≐ t) -> T (FPred p (pre ++ s :: post)) -> T (FPred p (pre ++ t :: post)).
  Proof.
    set (A := FPred p ((tsubst Syntax.shift <$> pre) ++ $0 :: (tsubst Syntax.shift <$> post))).
    assert (HA : ∀ r, A.[r/] = FPred p (pre ++ r :: post)).
    { intros r. cbn. by rewrite fmap_app, fmap_cons, !tshift_inst_list. }
    rewrite <- !HA. apply T_leibniz.
  Qed.

  Lemma T_func_step f us pre post s t :
    T (s ≐ t) -> T (Func f us ≐ Func f (pre ++ s :: post)) ->
    T (Func f us ≐ Func f (pre ++ t :: post)).
  Proof.
    set (A := (Func f us).[↑]ₜ ≐ Func f ((tsubst Syntax.shift <$> pre) ++ $0 :: (tsubst Syntax.shift <$> post))).
    assert (HA : ∀ r, A.[r/] = (Func f us ≐ Func f (pre ++ r :: post))).
    { intros r. unfold A. cbn [fsubst]. rewrite tshift_inst. cbn.
      by rewrite fmap_app, fmap_cons, !tshift_inst_list. }
    rewrite <- !HA. apply T_leibniz.
  Qed.

  (** *** Representatives

      [rep t] is the first term in the enumeration that [T] proves equal
      to [t]. The search is bounded by the position of [t] itself. *)
  Definition rep (t : term) : term :=
    enumt (first (λ i, holds (T (enumt i ≐ t))) (encode_nat t)).

  (** [rep] is a classical search, so [cbn] must never try to compute it. *)
  Arguments rep : simpl never.

  Lemma rep_first t :
    let p := λ i, holds (T (enumt i ≐ t)) in
    p (first p (encode_nat t)) = true ∧ ∀ i, p i = true -> first p (encode_nat t) ≤ i.
  Proof. apply first_spec. apply holds_true. rewrite enumt_surj. apply T_refl. Qed.

  Lemma rep_rel t : T (rep t ≐ t).
  Proof. apply holds_true, (rep_first t). Qed.

  Lemma rep_eq s t : rep s = rep t ↔ T (s ≐ t).
  Proof.
    split.
    - intros Hst. apply (T_trans _ (rep s)); [apply T_sym, rep_rel |].
      rewrite Hst. apply rep_rel.
    - intros Hst. unfold rep. f_equal.
      destruct (rep_first s) as [Hs Hsmin]. destruct (rep_first t) as [Ht Htmin].
      apply Nat.le_antisymm; [apply Hsmin | apply Htmin]; apply holds_true.
      + apply (T_trans _ t); [by apply holds_true | by apply T_sym].
      + apply (T_trans _ s); [by apply holds_true | done].
  Qed.

  Lemma rep_idem t : rep (rep t) = rep t.
  Proof. apply rep_eq, rep_rel. Qed.

  Lemma rep_func f us vs :
    Forall2 (λ u v, T (u ≐ v)) us vs -> rep (Func f us) = rep (Func f vs).
  Proof.
    intros Huv. apply rep_eq.
    refine (T_args_congr (λ ts, Func f us ≐ Func f ts) _ us vs Huv (T_refl _)).
    intros pre post s t Hst. by apply T_func_step.
  Qed.

  (** *** The term model

      The values are the representatives. Function symbols build a term
      and take its representative. A relation holds when [T] says so. *)
  Definition tdom : Type := {t : term | rep t = t}.

  Definition repD (t : term) : tdom := rep t ↾ rep_idem t.

  Lemma repD_proj (d : tdom) : repD (`d) = d.
  Proof. apply (sig_eq_pi _). destruct d as [t Ht]. exact Ht. Qed.

  Definition term_model : structure := {|
    dom := tdom;
    dom_inhabited := populate (repD ($0));
    fn f ds := repD (Func f (proj1_sig <$> ds));
    rl p ds := T (FPred p (proj1_sig <$> ds));
  |}.

  (** Under the assignment [x ↦ rep (σ x)], a term evaluates to the
      representative of [t.[σ]]. *)
  Lemma teval_model σ t :
    proj1_sig (teval (M := term_model) (λ x, repD (σ x)) t) = rep t.[σ]ₜ.
  Proof.
    induction t as [x | f ts IH] using term_ind'; cbn; [done |].
    apply rep_func. induction IH as [| t ts Ht _ IH']; cbn; constructor; [| done].
    rewrite Ht. apply rep_rel.
  Qed.

  Lemma teval_model_args σ ts :
    Forall2 (λ u v, T (u ≐ v))
      (proj1_sig <$> (teval (M := term_model) (λ x, repD (σ x)) <$> ts))
      (tsubst σ <$> ts).
  Proof.
    induction ts as [| t ts IH]; cbn; constructor; [| done].
    rewrite teval_model. apply rep_rel.
  Qed.

  Lemma scons_repD (d : tdom) σ :
    ∀ x, (d .: (λ x, repD (σ x))) x = repD ((`d .: σ) x).
  Proof. intros [| x]; cbn; [symmetry; apply repD_proj | done]. Qed.

  Lemma T_leibniz_sub s t A σ : T (s ≐ t) -> T A.[s .: σ] -> T A.[t .: σ].
  Proof. rewrite <- (up_inst A σ s), <- (up_inst A σ t). apply T_leibniz. Qed.

  (** *** The truth lemma

      Generalized over all substitutions [σ], so that the induction goes
      through the quantifiers. *)
  Lemma truth σ A : sat (M := term_model) (λ x, repD (σ x)) A ↔ T A.[σ].
  Proof.
    revert σ. induction A; intros σ; cbn [sat fsubst rl term_model].
    - (* predicates *)
      pose proof (teval_model_args σ ts) as Hargs. split; intros H.
      + by apply (T_args_congr (FPred p) (T_pred_step p) _ _ Hargs).
      + refine (T_args_congr (FPred p) (T_pred_step p) _ _ _ H).
        clear H. induction Hargs; constructor; [by apply T_sym | done].
    - (* equations *)
      etrans; [apply (sig_eq_pi (λ t, rep t = t)) |].
      rewrite !teval_model. apply rep_eq.
    - split; [done | apply T_consistent].
    - split; [intros _; apply T_top | done].
    - by rewrite IHA1, IHA2, T_and_iff.
    - by rewrite IHA1, IHA2, T_or_iff.
    - by rewrite IHA1, IHA2, T_imp_iff.
    - (* ∀: one direction by ∀E, the other by a Henkin witness for ¬A *)
      assert (Hd : ∀ d : tdom,
        sat (M := term_model) (d .: (λ x, repD (σ x))) A ↔ T A.[`d .: σ]).
      { intros d. rewrite (sat_ext (M := term_model) _ _ A (scons_repD d σ)). apply IHA. }
      split.
      + intros Hall. destruct (T_max (∀' A.[⇑σ])) as [| Hn]; [done | exfalso].
        destruct (T_henkin (¬A.[⇑σ])) as [k Hk].
        { eapply T_closed; [exact Hn | apply not_all_ex]. }
        cbn [fsubst] in Hk. apply T_not in Hk. apply Hk.
        rewrite up_inst. apply (T_leibniz_sub (rep ($k))); [apply rep_rel |].
        apply (Hd (repD ($k))), Hall.
      + intros Hall d. apply Hd. rewrite <- up_inst.
        eapply T_closed; [exact Hall | apply allE].
    - (* ∃: one direction by ∃I, the other by a Henkin witness *)
      assert (Hd : ∀ d : tdom,
        sat (M := term_model) (d .: (λ x, repD (σ x))) A ↔ T A.[`d .: σ]).
      { intros d. rewrite (sat_ext (M := term_model) _ _ A (scons_repD d σ)). apply IHA. }
      split.
      + intros [d HdA]. apply Hd in HdA. rewrite <- up_inst in HdA.
        eapply T_closed; [exact HdA | apply exI].
      + intros Hex. destruct (T_henkin _ Hex) as [k Hk]. exists (repD ($k)).
        apply Hd. rewrite up_inst in Hk. apply (T_leibniz_sub ($k)); [| done].
        apply T_sym, rep_rel.
  Qed.
End Henkin.

(** ** Gödel's completeness theorem *)

(** Every consistent formula has a model: the term model, under the
    assignment that sends each variable to its own class. Its domain
    consists of terms, so it is countable ([countable_model_existence]
    below). *)
Theorem model_existence F :
  0 ∣ F ⊬ ⊥ -> ∃ (M : structure) (ρ : nat -> dom M), ρ ⊨ F.
Proof.
  intros HF. exists (term_model F), (λ x, repD F ($x)).
  apply (truth F HF Var). rewrite fsubst_id. apply T_F0.
Qed.

(** The existential in [model_existence] forgets countability. Here it
    is explicit: [n ↦ rep (enumt n)] enumerates the term model. This is a
    countable-model theorem for a single formula, possibly open, in the
    countable signature of [Syntax.v]. *)
Theorem countable_model_existence F :
  0 ∣ F ⊬ ⊥ ->
  ∃ (M : structure) (ρ : nat -> dom M) (e : nat -> dom M),
    ((ρ ⊨ F) ∧ ∀ d, ∃ n, e n = d)%type.
Proof.
  intros HF. exists (term_model F), (λ x, repD F ($x)), (λ n, repD F (enumt n)).
  split.
  - apply (truth F HF Var). rewrite fsubst_id. apply T_F0.
  - intros d. exists (encode_nat (`d)). rewrite enumt_surj. apply repD_proj.
Qed.

Theorem completeness Γ A B : Γ ∣ A ⊨cl B -> Γ ∣ A ⊢ B.
Proof.
  intros Hval. apply (ctx_change 0). apply NNPP. intros HAB.
  assert (Hcon : 0 ∣ A ∧ ¬B ⊬ ⊥).
  { intros H. apply HAB. etrans; [apply impI, H | apply dne]. }
  destruct (model_existence _ Hcon) as (M & ρ & HA & HnB).
  exact (HnB (Hval M ρ HA)).
Qed.

Corollary sound_complete Γ A B : Γ ∣ A ⊢ B ↔ Γ ∣ A ⊨cl B.
Proof. split; [apply soundness | apply completeness]. Qed.

(** ** The Lindenbaum algebra is representable

    The homomorphisms [⟦·⟧M] of [Structures.v] preserve every operation.
    [representation] says that, taken over all structures [M], they also
    preserve and reflect the order of the Lindenbaum algebra. Read as one
    map [A ↦ (M ↦ ⟦A⟧M)] into the product of the set algebras
    [cset (dom M)], with pointwise operations, this is an embedding up to
    [≃]: the Lindenbaum algebra is isomorphic to its image, a subalgebra
    of sets of assignments. The product and the image are not defined as
    Rocq objects here. *)
Corollary representation A B :
  lentails A B ↔ ∀ M : structure, ⟦A⟧M ⊑ ⟦B⟧M.
Proof.
  split.
  - intros H M. apply (interp_mono M 0), H.
  - intros H Γ. apply completeness. intros M ρ. apply (H M ρ).
Qed.

