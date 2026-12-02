(** * Semantics: structures, environments and fixed points

    A formula of FO(LFP) is interpreted in a _structure_: a nonempty
    domain with a relation for each relation symbol. Free variables get
    their values from two _environments_:

<<
      ρ : nat → dom M                  individual variables ↦ elements
      η : nat → (list (dom M) → Prop)  relation variables   ↦ relations
>>

    Both are total, as in [ClassicalFirstOrderLogic]: every variable has
    a value, used or not. A relation is a set of tuples, and a tuple is a
    list. The satisfaction relation [ρ ⊨[η] φ] is defined by recursion on
    [φ]. The first-order connectives are as usual. The fixed point
    [lfp[k] φ ⟨xs⟩] is the least fixed point of the operator

<<
      Φ(R)  =  { ds | φ holds with  y₁…yₖ ↦ ds  and  R ↦ R }
>>

    on [k]-tuples, applied to the tuple of values of [xs]. (What happens
    to tuples of other lengths is explained below.) [Φ] is monotone because [R]
    occurs only positively in [φ] ([den_mono]), so [lfp Φ] is a fixed
    point by the Knaster–Tarski theorem of [ModalMuCalculus.FixedPoints].

    The main results:

    - [den_ext]: satisfaction only depends on the values of the
      variables, pointwise;
    - [den_mono]: every formula is monotone in its relation variables;
    - [den_lfp_unfold], [den_lfp_ind]: the fixed-point rules for [lfp],
      and [den_gfp_unfold], [den_gfp_coind] for [gfp];
    - [den_lfp_length], [den_gfp_length]: a fixed point applied to a
      tuple of the wrong length is false ([lfp]) or true ([gfp]);
    - [den_ren]: renaming variables in a formula is the same as renaming
      them in the environment;
    - [den_neg]: [neg φ] is the negation of [φ], once the relation
      variables are complemented. This one is classical.

    ** Tuples of the wrong length

    A [k]-ary fixed point should be a set of [k]-tuples. But nothing in
    the syntax stops a formula from applying a fixed point, or the
    relation variable [R] inside it, to a tuple of another length, and a
    relation here is a set of lists of any length. We want a reading
    that makes every lemma hold for _every_ formula, with no arity side
    conditions, and that uses nothing but the structure itself.

    So the operator of a fixed point checks the length. The operator of
    [lfp[k] φ] keeps only tuples of length [k]:

<<
      Φ(R)  =  { ds | length ds = k  and  φ holds with ȳ ↦ ds, R ↦ R }
>>

    and the operator of [gfp[k] φ] lets every other tuple in:

<<
      Ψ(R)  =  { ds | length ds = k  implies  φ holds with ȳ ↦ ds, R ↦ R }
>>

    As a result, a least fixed point is false on a tuple of the wrong
    length ([den_lfp_length]) and a greatest fixed point is true on it
    ([den_gfp_length]). The two guards are dual to each other, so
    negation still swaps [lfp] and [gfp] ([den_neg]). On a tuple of
    length [k], both operators are the textbook one ([step_length],
    [gstep_length]).

    The guards also reach calls whose outer tuple has the right length,
    when the body uses the recursive variable at the wrong length. The
    unary [gfp[1] ($0⟨[]⟩) ⟨[0]⟩] holds under every assignment
    ([gfp_wrong_arity_body]): its body asks whether the fixed point
    contains [[]], and the greatest fixed point contains every tuple of
    the wrong length. Arity-checked FO(LFP) rejects this formula. A
    comparison with that syntax should therefore be restricted to
    formulas in which every recursive occurrence and every argument
    tuple of a fixed point respects the arity of its binder. The
    examples and the standard translation are of this kind. *)

From FixedPointLogic Require Export Syntax.
From ModalMuCalculus Require Export FixedPoints.
From Stdlib Require Import Classical_Prop.

Local Open Scope fpl_scope.

(** ** Structures

    A structure has a nonempty domain and interprets each relation symbol
    as a set of tuples. The domain is nonempty, as usual in first-order
    logic, so that an environment exists. The semantics never uses a
    particular element of it. *)
Record structure : Type := {
  dom : Type;
  dom_inhabited :: Inhabited dom;     (* the domain is nonempty *)
  rel : nat -> list dom -> Prop;      (* relation symbols, any number of arguments *)
}.

(** ** Environments

    [x .: f] puts [x] in front of the sequence [f]: it maps [0] to [x]
    and [n+1] to [f n]. It extends an individual environment when a
    quantifier binds a new variable [0], and a relation environment when a
    fixed point binds a new relation variable [0].

    [ds ++ₑ ρ] puts a whole list in front: it maps [n] to the [n]-th
    entry of [ds] if there is one, and to [ρ (n - length ds)] otherwise.
    It extends an individual environment with the parameters of a fixed
    point. *)
Definition scons {X} (x : X) (f : nat -> X) : nat -> X :=
  λ n, match n with 0 => x | S m => f m end.
Notation "x .: f" := (scons x f) (at level 55, right associativity) : fpl_scope.

Fixpoint prepend {X} (ds : list X) (f : nat -> X) : nat -> X :=
  match ds with
  | [] => f
  | d :: ds => d .: prepend ds f
  end.
Notation "ds ++ₑ f" := (prepend ds f) (at level 60, right associativity) : fpl_scope.

(** [++ₑ] binds more loosely than [.:], so [d .: ρ] needs no parentheses
    on the right of [++ₑ]. *)
Example prepend_parses {X} (ds : list X) d ρ : ds ++ₑ d .: ρ = prepend ds (scons d ρ).
Proof. reflexivity. Qed.

(** On a concrete list, [++ₑ] computes to repeated [.:]. *)
Example prepend_compute {X} (a b : X) ρ : [a; b] ++ₑ ρ = a .: b .: ρ.
Proof. reflexivity. Qed.

Section Environments.
  Context {X : Type}.
  Implicit Types (ds : list X) (f g : nat -> X).

  Lemma scons_ext x f g : (∀ n, f n = g n) -> ∀ n, (x .: f) n = (x .: g) n.
  Proof. intros Hfg [| n]; cbn; auto. Qed.

  Lemma prepend_ext ds f g : (∀ n, f n = g n) -> ∀ n, (ds ++ₑ f) n = (ds ++ₑ g) n.
  Proof.
    intros Hfg. induction ds as [| d ds IH]; cbn; [done |]. by apply scons_ext.
  Qed.

  (** The two halves of the definition: inside [ds], and past its end. *)
  Lemma prepend_lookup ds f n d : ds !! n = Some d -> (ds ++ₑ f) n = d.
  Proof.
    revert n. induction ds as [| d' ds IH]; intros [| n] Hn; cbn in *; try done.
    - congruence.
    - by apply IH.
  Qed.

  Lemma prepend_ge ds f n : length ds ≤ n -> (ds ++ₑ f) n = f (n - length ds).
  Proof.
    revert n. induction ds as [| d ds IH]; intros n Hn; cbn in *.
    - by rewrite Nat.sub_0_r.
    - destruct n as [| n]; [lia |]. cbn. apply IH. lia.
  Qed.

  Lemma prepend_add ds f i : (ds ++ₑ f) (length ds + i) = f i.
  Proof. rewrite prepend_ge by lia. f_equal. lia. Qed.

  (** Reading the variables [0 … length ds - 1] gives back [ds]. *)
  Lemma prepend_seq ds f : (ds ++ₑ f) <$> seq 0 (length ds) = ds.
  Proof.
    induction ds as [| d ds IH]; [done |]. cbn [length seq]. rewrite fmap_cons.
    f_equal. rewrite <- fmap_S_seq, <- list_fmap_compose. exact IH.
  Qed.

  Lemma prepend_app ds es f n : ((ds ++ es) ++ₑ f) n = (ds ++ₑ es ++ₑ f) n.
  Proof.
    revert n. induction ds as [| d ds IH]; intros n; [done |].
    destruct n as [| n]; cbn; [done | apply IH].
  Qed.

  (** Under a binder of [|ds|] variables, a renaming [ξ] becomes
      [upn |ds| ξ] ([Syntax.v]). Evaluating it in the extended
      environment is evaluating [ξ] in the old one. *)
  Lemma prepend_upn ds f (ξ : nat -> nat) n :
    (ds ++ₑ f) (upn (length ds) ξ n) = (ds ++ₑ (λ m, f (ξ m))) n.
  Proof.
    unfold upn. case_decide as Hn.
    - destruct (lookup_lt_is_Some_2 ds n Hn) as [d Hd].
      by rewrite !(prepend_lookup _ _ _ d Hd).
    - rewrite prepend_add, prepend_ge by lia. done.
  Qed.
End Environments.

(** Pointwise equal environments give equal tuples. *)
Lemma env_fmap_ext {X} (f g : nat -> X) (xs : list nat) :
  (∀ n, f n = g n) -> f <$> xs = g <$> xs.
Proof. intros Hfg. induction xs as [| x xs IH]; cbn; congruence. Qed.

(** ** Satisfaction

    The parameters of [lfp[k] φ ⟨xs⟩] are read from a tuple [ds] as
    [ds ++ₑ ρ]: the [k] values of [ds], then the outer environment. The
    length guard comes first, so the outer variable [i] is found at index
    [k+i], as the syntax promises, whenever [φ] is evaluated at all. *)
Section Satisfaction.
  Context {M : structure}.
  Implicit Types (ρ : nat -> dom M) (η : nat -> list (dom M) -> Prop).

  Fixpoint den ρ η (φ : form) : Prop :=
    match φ with
    | p⟨xs⟩ => rel M p (ρ <$> xs)
    | ∼p⟨xs⟩ => ¬ rel M p (ρ <$> xs)
    | x ≐ y => ρ x = ρ y
    | x ≭ y => ρ x ≠ ρ y
    | $r⟨xs⟩ => η r (ρ <$> xs)
    | ⊤ => True
    | ⊥ => False
    | φ ∧ ψ => den ρ η φ ∧ den ρ η ψ
    | φ ∨ ψ => den ρ η φ ∨ den ρ η ψ
    | ∀' φ => ∀ d : dom M, den (d .: ρ) η φ
    | ∃' φ => ∃ d : dom M, den (d .: ρ) η φ
    | lfp[k] φ ⟨xs⟩ =>
        lfp (λ R ds, (length ds = k ∧ den (ds ++ₑ ρ) (R .: η) φ)%type) (ρ <$> xs)
    | gfp[k] φ ⟨xs⟩ =>
        gfp (λ R ds, length ds = k → den (ds ++ₑ ρ) (R .: η) φ) (ρ <$> xs)
    end.

  (** The operators of the two fixed points, as named functions.
      [step ρ η k φ R] is the set of [k]-tuples [ds] that satisfy [φ]
      when the parameters are [ds] and the new relation variable is [R].
      [gstep ρ η k φ R] contains the same [k]-tuples, and also every
      tuple whose length is not [k]. *)
  Definition step ρ η (k : nat) (φ : form)
      : (list (dom M) -> Prop) -> (list (dom M) -> Prop) :=
    λ R ds, (length ds = k ∧ den (ds ++ₑ ρ) (R .: η) φ)%type.

  Definition gstep ρ η (k : nat) (φ : form)
      : (list (dom M) -> Prop) -> (list (dom M) -> Prop) :=
    λ R ds, length ds = k → den (ds ++ₑ ρ) (R .: η) φ.
End Satisfaction.

Arguments den : simpl nomatch.

(** [ρ ⊨[η] φ] reads "[φ] holds under the environments [ρ] and [η]". The
    structure is implicit: it is the one [ρ] takes values in. The
    formula [φ] extends as far as possible, so write
    [(ρ ⊨[η] φ) ∧ (ρ ⊨[η] ψ)] and [¬ (ρ ⊨[η] φ)] with parentheses.

    A file that opens [fpl_scope] and also states Rocq propositions with
    [∧] and [∨] under binders, as in [∃ d, P d ∧ Q d], should open
    [type_scope] after it (see [Examples.v]). Formulas still parse in
    [fpl_scope] wherever a [form] is expected. *)
Notation "ρ ⊨[ η ] φ" := (den ρ η φ)
  (at level 92, η at level 200, φ at level 91, no associativity,
   format "ρ  ⊨[ η ]  φ") : fpl_scope.

(** The complement of every relation in a relation environment. *)
Definition rcompl {D} (η : nat -> list D -> Prop) : nat -> list D -> Prop :=
  λ r, pcompl (η r).

Section Properties.
  Context {M : structure}.
  Implicit Types (ρ : nat -> dom M) (η : nat -> list (dom M) -> Prop).

  (** The meaning of a fixed point, by definition. *)
  Lemma den_lfp ρ η k φ xs : (ρ ⊨[η] lfp[k] φ ⟨xs⟩) ↔ lfp (step ρ η k φ) (ρ <$> xs).
  Proof. done. Qed.

  Lemma den_gfp ρ η k φ xs : (ρ ⊨[η] gfp[k] φ ⟨xs⟩) ↔ gfp (gstep ρ η k φ) (ρ <$> xs).
  Proof. done. Qed.

  (** On a tuple of length [k], both operators are the textbook one: the
      parameters are the tuple itself. *)
  Lemma step_length ρ η k φ R ds :
    length ds = k -> step ρ η k φ R ds ↔ (ds ++ₑ ρ ⊨[R .: η] φ).
  Proof. intros Hds. unfold step. tauto. Qed.

  Lemma gstep_length ρ η k φ R ds :
    length ds = k -> gstep ρ η k φ R ds ↔ (ds ++ₑ ρ ⊨[R .: η] φ).
  Proof. intros Hds. unfold gstep. tauto. Qed.

  (** ** Extensionality

      Satisfaction depends only on the values of the environments, not on
      how they are written. Relations are compared with [≡], pointwise
      [↔]. *)
  Lemma den_ext ρ ρ' η η' φ :
    (∀ n, ρ n = ρ' n) -> (∀ r, η r ≡ η' r) -> (ρ ⊨[η] φ) ↔ (ρ' ⊨[η'] φ).
  Proof.
    revert ρ ρ' η η'.
    induction φ as [p xs | p xs | x y | x y | r xs | | | φ1 IH1 φ2 IH2 | φ1 IH1 φ2 IH2
                   | φ IH | φ IH | k φ IH xs | k φ IH xs];
      intros ρ ρ' η η' Hρ Hη; cbn [den].
    - by rewrite (env_fmap_ext ρ ρ' xs Hρ).
    - by rewrite (env_fmap_ext ρ ρ' xs Hρ).
    - by rewrite !Hρ.
    - by rewrite !Hρ.
    - rewrite (env_fmap_ext ρ ρ' xs Hρ). apply Hη.
    - done.
    - done.
    - by rewrite (IH1 ρ ρ' η η'), (IH2 ρ ρ' η η').
    - by rewrite (IH1 ρ ρ' η η'), (IH2 ρ ρ' η η').
    - split; intros H d; [rewrite <- (IH (d .: ρ) (d .: ρ') η η') | rewrite (IH (d .: ρ) (d .: ρ') η η')];
        auto using scons_ext.
    - split; intros [d H]; exists d; [rewrite <- (IH (d .: ρ) (d .: ρ') η η') | rewrite (IH (d .: ρ) (d .: ρ') η η')];
        auto using scons_ext.
    - rewrite (env_fmap_ext ρ ρ' xs Hρ).
      apply (lfp_equiv (step ρ η k φ) (step ρ' η' k φ)). intros R ds. unfold step.
      rewrite (IH (ds ++ₑ ρ) (ds ++ₑ ρ') (R .: η) (R .: η')); [done | by apply prepend_ext |].
      intros [| r]; [done | apply Hη].
    - rewrite (env_fmap_ext ρ ρ' xs Hρ).
      apply (gfp_equiv (gstep ρ η k φ) (gstep ρ' η' k φ)). intros R ds. unfold gstep.
      rewrite (IH (ds ++ₑ ρ) (ds ++ₑ ρ') (R .: η) (R .: η')); [done | by apply prepend_ext |].
      intros [| r]; [done | apply Hη].
  Qed.

  (** ** Monotonicity

      Making the relations bigger can only make more formulas true. The
      proof is a plain induction. No case needs an argument about
      negation, because the syntax has no negated relation variables:
      this is exactly what positivity buys. In the fixed-point cases,
      the induction hypothesis says that the operators are pointwise
      ordered, and [lfp_mono], [gfp_mono] finish. *)
  Theorem den_mono ρ η η' φ :
    (∀ r, η r ⊆ η' r) -> (ρ ⊨[η] φ) -> (ρ ⊨[η'] φ).
  Proof.
    revert ρ η η'.
    induction φ as [p xs | p xs | x y | x y | r xs | | | φ1 IH1 φ2 IH2 | φ1 IH1 φ2 IH2
                   | φ IH | φ IH | k φ IH xs | k φ IH xs];
      intros ρ η η' Hη; cbn [den]; try done.
    - apply Hη.
    - intros [H1 H2]. split; [by apply (IH1 ρ η) | by apply (IH2 ρ η)].
    - intros [H1 | H2]; [left; by apply (IH1 ρ η) | right; by apply (IH2 ρ η)].
    - intros H d. by apply (IH (d .: ρ) η).
    - intros [d H]. exists d. by apply (IH (d .: ρ) η).
    - apply (lfp_mono (step ρ η k φ) (step ρ η' k φ)). intros R ds [Hk H].
      split; [done |]. revert H. apply IH. intros [| r]; [done | apply Hη].
    - apply (gfp_mono (gstep ρ η k φ) (gstep ρ η' k φ)). intros R ds H Hk.
      specialize (H Hk). revert H. apply IH. intros [| r]; [done | apply Hη].
  Qed.

  (** So the operator of every fixed point is monotone, and the
      Knaster–Tarski theorem applies to it. *)
  Corollary step_monotone ρ η k φ : monotone (step ρ η k φ).
  Proof.
    intros R R' HR ds [Hk H]. split; [done |]. revert H. apply den_mono.
    intros [| r]; [exact HR | done].
  Qed.

  Corollary gstep_monotone ρ η k φ : monotone (gstep ρ η k φ).
  Proof.
    intros R R' HR ds H Hk. specialize (H Hk). revert H. apply den_mono.
    intros [| r]; [exact HR | done].
  Qed.

  (** ** Arity

      A least fixed point only contains tuples of the right length, by
      induction: the set of [k]-tuples is closed under [step]. Dually, a
      greatest fixed point contains every tuple of another length, by
      coinduction: [gstep] keeps all of them. So [lfp[1] φ ⟨[]⟩] is false
      and [gfp[1] φ ⟨[]⟩] is true, whatever [φ] is. *)
  Lemma den_lfp_length ρ η k φ xs :
    (ρ ⊨[η] lfp[k] φ ⟨xs⟩) -> length xs = k.
  Proof.
    intros H. rewrite <- (length_fmap ρ xs).
    apply (lfp_ind (step ρ η k φ) (λ ds, length ds = k)); [| exact H].
    by intros ds [Hk _].
  Qed.

  Lemma den_gfp_length ρ η k φ xs :
    length xs ≠ k -> (ρ ⊨[η] gfp[k] φ ⟨xs⟩).
  Proof.
    intros Hxs. apply (gfp_coind (gstep ρ η k φ) (λ ds, length ds ≠ k)).
    - by intros ds Hk Hk'.
    - by rewrite length_fmap.
  Qed.

  (** The guard of [gfp] seen from inside a well-sized call: the body
      applies the unary recursive variable to the empty tuple. *)
  Example gfp_wrong_arity_body ρ η : ρ ⊨[η] gfp[1] ($0⟨[]⟩) ⟨[0]⟩.
  Proof.
    apply (gfp_coind (gstep ρ η 1 ($0⟨[]⟩)) (λ _, True)); [| done].
    intros ds _ _. cbn. done.
  Qed.

  (** For instance, a unary fixed point applied to no argument is false,
      whatever its body says and whatever the structure is. *)
  Example lfp_no_argument ρ η : ¬ (ρ ⊨[η] lfp[1] (0 ≐ 1) ⟨[]⟩).
  Proof. intros H. by apply den_lfp_length in H. Qed.

  (** ** The fixed-point rules

      The relation defined by [lfp[k] φ] is a fixed point of its
      operator ... *)
  Lemma den_lfp_fixed ρ η k φ :
    step ρ η k φ (lfp (step ρ η k φ)) ≡ lfp (step ρ η k φ).
  Proof. apply lfp_fixed, step_monotone. Qed.

  (** ... so a fixed-point formula can be unfolded once: the tuple [xs]
      is in the least fixed point exactly when [φ] holds with the
      parameters set to [xs] and [R] set to the least fixed point itself.

<<
      [lfp_{R,ȳ} φ](x̄)   ⟺   φ(lfp, x̄)
>>
*)
  Lemma den_lfp_unfold ρ η k φ xs :
    length xs = k ->
    (ρ ⊨[η] lfp[k] φ ⟨xs⟩) ↔ ((ρ <$> xs) ++ₑ ρ ⊨[lfp (step ρ η k φ) .: η] φ).
  Proof.
    intros Hxs. rewrite den_lfp, <- step_length by (by rewrite length_fmap).
    symmetry. apply den_lfp_fixed.
  Qed.

  (** _Induction_: if a set [S] of tuples is closed under the operator,
      then every tuple in the least fixed point is in [S]. This is how
      one proves that an inductively defined relation implies something
      else. Since [step] only produces [k]-tuples, closure is only about
      [k]-tuples, and [S] can say anything about the other lists. *)
  Lemma den_lfp_ind ρ η k φ xs (S : list (dom M) -> Prop) :
    step ρ η k φ S ⊆ S -> (ρ ⊨[η] lfp[k] φ ⟨xs⟩) -> S (ρ <$> xs).
  Proof. intros HS H. by apply (lfp_ind _ S HS). Qed.

  (** The same for [gfp]: it is a fixed point, it unfolds, and it
      satisfies _coinduction_. A set [S] of tuples that the operator
      maps into a superset of itself lies inside the greatest fixed
      point. *)
  Lemma den_gfp_fixed ρ η k φ :
    gstep ρ η k φ (gfp (gstep ρ η k φ)) ≡ gfp (gstep ρ η k φ).
  Proof. apply gfp_fixed, gstep_monotone. Qed.

  Lemma den_gfp_unfold ρ η k φ xs :
    length xs = k ->
    (ρ ⊨[η] gfp[k] φ ⟨xs⟩) ↔ ((ρ <$> xs) ++ₑ ρ ⊨[gfp (gstep ρ η k φ) .: η] φ).
  Proof.
    intros Hxs. rewrite den_gfp, <- gstep_length by (by rewrite length_fmap).
    symmetry. apply den_gfp_fixed.
  Qed.

  Lemma den_gfp_coind ρ η k φ xs (S : list (dom M) -> Prop) :
    S ⊆ gstep ρ η k φ S -> S (ρ <$> xs) -> (ρ ⊨[η] gfp[k] φ ⟨xs⟩).
  Proof. intros HS H. by apply (gfp_coind _ S HS). Qed.

  (** ** Renaming

      Renaming the individual variables of a formula by [ξ] has the same
      effect as reading the environment through [ξ]. In the binder cases,
      [prepend_upn] says that [upn k ξ] matches the [k] parameters. For a
      fixed point this needs the length guard: [upn k ξ] matches [ds]
      only when [ds] has length [k]. *)
  Theorem den_ren ξ ρ η φ : (ρ ⊨[η] ren ξ φ) ↔ ((λ n, ρ (ξ n)) ⊨[η] φ).
  Proof.
    revert ξ ρ η.
    induction φ as [p xs | p xs | x y | x y | r xs | | | φ1 IH1 φ2 IH2 | φ1 IH1 φ2 IH2
                   | φ IH | φ IH | k φ IH xs | k φ IH xs];
      intros ξ ρ η; cbn [den ren]; rewrite ?(list_fmap_compose ξ ρ); try done.
    - by rewrite IH1, IH2.
    - by rewrite IH1, IH2.
    - apply forall_proper. intros d. rewrite IH.
      apply den_ext; [| done]. intros n. apply (prepend_upn [d]).
    - apply exist_proper. intros d. rewrite IH.
      apply den_ext; [| done]. intros n. apply (prepend_upn [d]).
    - apply (lfp_equiv (step ρ η k (ren (upn k ξ) φ)) (step (λ n, ρ (ξ n)) η k φ)).
      intros R ds. unfold step.
      destruct (decide (length ds = k)) as [<- | Hk]; [| tauto].
      rewrite IH, (den_ext _ (ds ++ₑ (λ n, ρ (ξ n))) _ (R .: η)); [done | | done].
      intros n. apply prepend_upn.
    - apply (gfp_equiv (gstep ρ η k (ren (upn k ξ) φ)) (gstep (λ n, ρ (ξ n)) η k φ)).
      intros R ds. unfold gstep.
      destruct (decide (length ds = k)) as [<- | Hk]; [| tauto].
      rewrite IH, (den_ext _ (ds ++ₑ (λ n, ρ (ξ n))) _ (R .: η)); [done | | done].
      intros n. apply prepend_upn.
  Qed.

  (** ** Negation duality

      [neg φ] is the negation of [φ], provided every relation variable is
      also complemented:

<<
      ρ ⊨[∁η] neg φ    ⟺    ¬ (ρ ⊨[η] φ)
>>

      The propositional and quantifier cases are De Morgan's laws. The
      fixed-point cases are [lfp_compl] and [gfp_compl] of
      [ModalMuCalculus.FixedPoints]: the complement of a least fixed point
      is the greatest fixed point of the dual operator
      [S ↦ ∁ Φ(∁ S)]. The induction hypothesis identifies the operator of
      [gfp[k] (neg φ)] with this dual, which is why the relation variables
      must be complemented. The length guards are dual too: the
      complement of "[length ds = k] and [φ]" is "[length ds = k]
      implies [¬φ]". The proof uses excluded middle, through double
      negation elimination [NNPP]. *)
  Theorem den_neg ρ η φ : (ρ ⊨[rcompl η] neg φ) ↔ ¬ (ρ ⊨[η] φ).
  Proof.
    revert ρ η.
    induction φ as [p xs | p xs | x y | x y | r xs | | | φ1 IH1 φ2 IH2 | φ1 IH1 φ2 IH2
                   | φ IH | φ IH | k φ IH xs | k φ IH xs];
      intros ρ η; cbn [den neg].
    - done.
    - split; [tauto | apply NNPP].
    - done.
    - split; [tauto | apply NNPP].
    - done.
    - tauto.
    - tauto.
    - rewrite IH1, IH2. split; [tauto |].
      intros H. destruct (classic (ρ ⊨[η] φ1)); tauto.
    - rewrite IH1, IH2. tauto.
    - split.
      + intros [d Hd] H. apply (proj1 (IH (d .: ρ) η) Hd), H.
      + intros H. apply NNPP. intros Hne. apply H. intros d.
        apply NNPP. intros Hd. apply Hne. exists d. by apply IH.
    - split.
      + intros H [d Hd]. exact (proj1 (IH (d .: ρ) η) (H d) Hd).
      + intros H d. apply IH. intros Hd. apply H. by exists d.
    - (* ¬ lfp is the gfp of the dual operator *)
      transitivity (gfp (dual (step ρ η k φ)) (ρ <$> xs)); last first.
      { symmetry. exact (lfp_compl _ (step_monotone ρ η k φ) (ρ <$> xs)). }
      apply (gfp_equiv (gstep ρ (rcompl η) k (neg φ)) (dual (step ρ η k φ))).
      intros R ds.
      assert (Hφ : (ds ++ₑ ρ ⊨[R .: rcompl η] neg φ) ↔ ¬ (ds ++ₑ ρ ⊨[pcompl R .: η] φ)).
      { rewrite <- IH. apply den_ext; [done |].
        intros [| r] es; unfold rcompl, pcompl; cbn [scons]; [| done].
        split; [tauto | apply NNPP]. }
      unfold gstep, dual, step, pcompl at 1. rewrite Hφ. tauto.
    - (* ¬ gfp is the lfp of the dual operator *)
      transitivity (lfp (dual (gstep ρ η k φ)) (ρ <$> xs)); last first.
      { symmetry. exact (gfp_compl _ (gstep_monotone ρ η k φ) (ρ <$> xs)). }
      apply (lfp_equiv (step ρ (rcompl η) k (neg φ)) (dual (gstep ρ η k φ))).
      intros R ds.
      assert (Hφ : (ds ++ₑ ρ ⊨[R .: rcompl η] neg φ) ↔ ¬ (ds ++ₑ ρ ⊨[pcompl R .: η] φ)).
      { rewrite <- IH. apply den_ext; [done |].
        intros [| r] es; unfold rcompl, pcompl; cbn [scons]; [| done].
        split; [tauto | apply NNPP]. }
      unfold step, dual, gstep, pcompl at 1. rewrite Hφ.
      (* the length test is decidable, so [¬ (A → B)] is [A ∧ ¬ B] *)
      destruct (decide (length ds = k)); tauto.
  Qed.

  (** The same fact read the other way: [neg φ] under [η] is the negation
      of [φ] under the complemented environment. *)
  Corollary den_neg' ρ η φ : (ρ ⊨[η] neg φ) ↔ ¬ (ρ ⊨[rcompl η] φ).
  Proof.
    rewrite <- den_neg. apply den_ext; [done |].
    intros r ds. unfold rcompl, pcompl. split; [tauto | apply NNPP].
  Qed.
End Properties.
