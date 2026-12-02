(** * Canonical: completeness for Kripke models

    [Lindenbaum.v] proved completeness for _all_ Heyting algebras, cheaply,
    because the formulas themselves are one. This file proves the much
    stronger statement that _Kripke models_ suffice:

<<
      A ⊨ₖ B  →  A ⊢ B
>>

    The proof builds a single Kripke model out of syntax, the _canonical
    model_:

    - a world is a _prime theory_: a set of formulas closed under [⊢] and
      [∧], containing [⊤], not containing [⊥], and with the disjunction
      property ([A ∨ B ∈ Γ] implies [A ∈ Γ] or [B ∈ Γ]);
    - worlds are ordered by inclusion: a future knows more formulas;
    - [$p] is forced at [Γ] when [$p ∈ Γ].

    The _truth lemma_ says that forcing in this model is membership,
    [Γ ⊩ A ↔ A ∈ Γ], for every formula. Algebraically, a prime theory is a
    prime filter of the Lindenbaum algebra, and the truth lemma says that
    [A ↦ {Γ | A ∈ Γ}] embeds the Lindenbaum algebra into the up-sets of
    the canonical frame. This is the representation theorem for Heyting
    algebras, specialized to formulas.

    The hard step is _Lindenbaum's lemma_: every theory that does not
    prove [B] can be extended to a prime theory that does not prove [B].
    It lists all formulas [φ₀, φ₁, …] and adds each one whose addition
    does not make [B] provable.

    ** A classical axiom

    "Add [φₙ] unless that makes [B] provable" decides an undecidable
    question: [B] might follow from an arbitrary theory. This file
    therefore assumes excluded middle ([Classical_Prop.classic]) _in the
    metatheory_. It is the only file of the tutorial that does.

    For completeness the axiom is a shortcut, not a necessity.
    Propositional IPL is decidable, and every single unprovable sequent
    has a _finite_ countermodel, so a constructive proof of Kripke
    completeness exists. It needs a cut-free sequent calculus and a
    terminating proof search, however, and is much longer. (For
    intuitionistic _predicate_ logic, Kripke completeness is genuinely
    non-constructive: Kreisel showed that it implies Markov's
    principle.)

    Lindenbaum's lemma as stated here is stronger than completeness. It
    extends _every_ closed theory, an arbitrary predicate [form -> Prop],
    and in that generality it is not constructive:
    [prime_extension_wlem] at the end of the file derives the weak
    excluded middle [¬P ∨ ¬¬P] for every [P : Prop] from it. *)

From Stdlib Require Import Classical_Prop.
From stdpp Require Import countable.
From IntuitionisticPropositionalLogic Require Export Lindenbaum Kripke.

Local Open Scope ipl_scope.
Local Open Scope type_scope.

(** ** Enumerating the formulas

    Formulas are countable: encode each as a tree of numbers, which stdpp
    already knows how to count. [enum n] is then the [n]-th formula, and
    every formula appears in the list [enum 0, enum 1, …]. *)
#[export] Instance form_eq_dec : EqDecision form.
Proof. solve_decision. Defined.

#[export] Instance form_countable : Countable form.
Proof.
  set (enc := fix go (A : form) : gen_tree nat :=
    match A with
    | FVar p   => GenLeaf p
    | FBot     => GenNode 0 []
    | FTop     => GenNode 1 []
    | FAnd A B => GenNode 2 [go A; go B]
    | FOr A B  => GenNode 3 [go A; go B]
    | FImp A B => GenNode 4 [go A; go B]
    end).
  set (dec := fix go (t : gen_tree nat) : form :=
    match t with
    | GenLeaf p => FVar p
    | GenNode 1 [] => FTop
    | GenNode 2 [t1; t2] => FAnd (go t1) (go t2)
    | GenNode 3 [t1; t2] => FOr (go t1) (go t2)
    | GenNode 4 [t1; t2] => FImp (go t1) (go t2)
    | GenNode _ _ => FBot
    end).
  refine (inj_countable' enc dec _).
  intros A. induction A; cbn; congruence.
Defined.

Definition enum (n : nat) : form := default FBot (decode_nat n).

Lemma enum_surj A : enum (encode_nat A) = A.
Proof. unfold enum. by rewrite decode_encode_nat. Qed.

(** ** Theories

    A theory is a set of formulas, here a predicate on [form]. We write
    [T ∋ A] for "[A] belongs to [T]". *)
Definition theory := form -> Prop.
Definition th_mem (T : theory) (A : form) : Prop := T A.
Notation "T ∋ A" := (th_mem T A) (at level 70, no associativity) : ipl_scope.

(** A _closed_ theory is closed under consequence and conjunction, and
    contains [⊤]. In algebraic terms it is a _filter_ of the Lindenbaum
    algebra. *)
Record closed_theory (T : theory) : Prop := {
  th_closed A B : T ∋ A -> A ⊢ B -> T ∋ B;
  th_and A B : T ∋ A -> T ∋ B -> T ∋ (A ∧ B);
  th_top : T ∋ ⊤;
}.

(** A _prime_ theory is moreover consistent, and decides every
    disjunction it contains. These are the worlds of the canonical model.
    In algebraic terms it is a _prime filter_. *)
Record prime_theory (T : theory) : Prop := {
  pt_closed : closed_theory T;
  pt_consistent : ¬ T ∋ ⊥;
  pt_prime A B : T ∋ (A ∨ B) -> T ∋ A ∨ T ∋ B;
}.

(** *** Adding one formula

    For a closed theory [T], [extend T A] is the closed theory generated
    by [T] and [A]: it holds the [C] with [D ∧ A ⊢ C] for some [D ∈ T].
    The closure of [T] matters. For the empty theory [λ _, False] there
    is no witness [D], so [extend] would not even contain [A].
    [extend_least] below is the universal property. *)
Definition extend (T : theory) (A : form) : theory :=
  λ C, ∃ D, T ∋ D ∧ (D ∧ A ⊢ C).

Section Extend.
  Context (T : theory) (HT : closed_theory T).

  Lemma extend_closed A : closed_theory (extend T A).
  Proof.
    split; unfold th_mem, extend.
    - intros C C' [D [HD HC]] HCC'. exists D. split; [done | by etrans].
    - intros C1 C2 [D1 [HD1 H1]] [D2 [HD2 H2]]. exists (D1 ∧ D2)%ipl.
      split; [by apply th_and |]. apply andI.
      + etrans; [| exact H1]. apply and_mono; [apply andE1 | reflexivity].
      + etrans; [| exact H2]. apply and_mono; [apply andE2 | reflexivity].
    - exists FTop. split; [apply (th_top _ HT) | apply topI].
  Qed.

  Lemma extend_incl A C : T ∋ C -> extend T A ∋ C.
  Proof. intros HC. exists C. split; [done | apply andE1]. Qed.

  Lemma extend_mem A : extend T A ∋ A.
  Proof. exists FTop. split; [apply (th_top _ HT) | apply andE2]. Qed.

  (** If adding [A] makes [B] provable, then [T] already proves
      [A ⟶ B]: the deduction theorem for theories. *)
  Lemma extend_imp A B : extend T A ∋ B -> T ∋ (A ⟶ B).
  Proof.
    intros [D [HD HDB]]. apply (th_closed _ HT D); [done |]. by apply impI.
  Qed.

  (** [extend T A] is the _least_ closed theory containing [T] and [A]. *)
  Lemma extend_least (U : theory) A :
    closed_theory U -> (∀ C, T ∋ C -> U ∋ C) -> U ∋ A ->
    ∀ C, extend T A ∋ C -> U ∋ C.
  Proof.
    intros HU HTU HA C [D [HD HDC]].
    apply (th_closed _ HU (D ∧ A)); [apply (th_and _ HU); auto | done].
  Qed.
End Extend.

(** ** Lindenbaum's lemma

    Fix a closed theory [F] that does not contain [B]. Stage [n + 1] adds
    the formula [enum n] to stage [n], unless that would make [B]
    provable:

<<
      stage 0       = F
      stage (n + 1) = stage n + enum n    if B ∉ stage n + enum n
                      stage n             otherwise
>>

    A Rocq function cannot branch on the undecidable condition
    [B ∉ stage n + enum n]. So [stage (n + 1)] is defined as a predicate
    that states both branches, each under its own hypothesis. Excluded
    middle later says that exactly one hypothesis is true. *)
Section PrimeExtension.
  Context (F : theory) (B : form) (HF : closed_theory F) (HB : ¬ F ∋ B).

  Fixpoint stage (n : nat) : theory :=
    match n with
    | 0 => F
    | S n => λ C,
        (extend (stage n) (enum n) ∋ B -> stage n ∋ C) ∧
        (¬ extend (stage n) (enum n) ∋ B -> extend (stage n) (enum n) ∋ C)
    end.

  Lemma stage_closed n : closed_theory (stage n).
  Proof.
    induction n as [| n IH]; [done |].
    pose proof (extend_closed _ IH (enum n)) as Hext.
    split; unfold th_mem; cbn [stage].
    - intros C C' [H1 H2] HC. split.
      + intros Hb. eapply (th_closed _ IH); [apply H1, Hb | done].
      + intros Hb. eapply (th_closed _ Hext); [apply H2, Hb | done].
    - intros C1 C2 [H1 H2] [H1' H2']. split.
      + intros Hb. apply (th_and _ IH); [apply H1 | apply H1']; done.
      + intros Hb. apply (th_and _ Hext); [apply H2 | apply H2']; done.
    - split; intros _; [apply (th_top _ IH) | apply (th_top _ Hext)].
  Qed.

  Lemma stage_succ n C : stage n ∋ C -> stage (S n) ∋ C.
  Proof.
    intros HC. split; intros _; [done |]. by apply extend_incl.
  Qed.

  Lemma stage_mono n m C : n ≤ m -> stage n ∋ C -> stage m ∋ C.
  Proof. induction 1; auto using stage_succ. Qed.

  (** No stage contains [B]. Suppose stage [n + 1] did. If the extended
      theory [E] proved [B], then the first branch puts [B] in stage [n].
      So [E] does not prove [B]; but then the second branch shows that it
      does. No case split is needed. *)
  Lemma stage_avoid n : ¬ stage n ∋ B.
  Proof.
    induction n as [| n IH]; [done |].
    intros [H1 H2].
    pose proof (λ Hb, IH (H1 Hb)) as nE.
    exact (nE (H2 nE)).
  Qed.

  (** The prime theory is the union of all stages. *)
  Definition limit : theory := λ C, ∃ n, stage n ∋ C.

  Lemma limit_closed : closed_theory limit.
  Proof.
    split.
    - intros C C' [n Hn] HC. exists n. by eapply (th_closed _ (stage_closed n)).
    - intros C1 C2 [n Hn] [m Hm]. exists (n `max` m).
      apply (th_and _ (stage_closed _)).
      + apply (stage_mono n); [lia | done].
      + apply (stage_mono m); [lia | done].
    - exists 0. apply (th_top _ HF).
  Qed.

  Lemma limit_incl C : F ∋ C -> limit ∋ C.
  Proof. intros HC. by exists 0. Qed.

  Lemma limit_avoid : ¬ limit ∋ B.
  Proof. intros [n Hn]. by apply (stage_avoid n). Qed.

  (** If [A] is not in the limit, then [A] was rejected at its own stage
      [encode_nat A], which means that some formula [D] of that stage
      gives [D ∧ A ⊢ B]. This is where excluded middle first appears:
      one of the two branches applies. *)
  Lemma limit_rejected A : ¬ limit ∋ A -> ∃ n D, stage n ∋ D ∧ (D ∧ A ⊢ B).
  Proof.
    intros HA. set (i := encode_nat A).
    destruct (classic (extend (stage i) (enum i) ∋ B)) as [Hb | Hb].
    - unfold i in Hb. rewrite enum_surj in Hb. destruct Hb as [D [HD HDB]].
      by exists (encode_nat A), D.
    - exfalso. apply HA. exists (S i). split; [done |].
      intros _. unfold i. rewrite enum_surj. apply extend_mem, stage_closed.
  Qed.

  (** The limit is prime. Suppose [A₁ ∨ A₂] is in it but neither [A₁] nor
      [A₂] is. Both were rejected, with witnesses [D₁ ∧ A₁ ⊢ B] and
      [D₂ ∧ A₂ ⊢ B]. Some late stage contains [D₁], [D₂] and [A₁ ∨ A₂].
      Reasoning by cases under a hypothesis ([case_under] in [Entails.v])
      derives [B] in that stage, which is impossible. *)
  Lemma limit_prime A1 A2 : limit ∋ (A1 ∨ A2) -> limit ∋ A1 ∨ limit ∋ A2.
  Proof.
    intros [k Hk]. apply NNPP. intros Hnot.
    apply not_or_and in Hnot as [H1 H2].
    destruct (limit_rejected A1 H1) as (n1 & D1 & HD1 & HB1).
    destruct (limit_rejected A2 H2) as (n2 & D2 & HD2 & HB2).
    set (m := k `max` n1 `max` n2).
    apply (stage_avoid m).
    apply (th_closed _ (stage_closed m) ((D1 ∧ D2) ∧ (A1 ∨ A2))).
    - apply (th_and _ (stage_closed m)); [apply (th_and _ (stage_closed m)) |].
      + apply (stage_mono n1); [lia | done].
      + apply (stage_mono n2); [lia | done].
      + apply (stage_mono k); [lia | done].
    - apply case_under.
      + etrans; [| exact HB1]. apply and_mono; [apply andE1 | reflexivity].
      + etrans; [| exact HB2]. apply and_mono; [apply andE2 | reflexivity].
  Qed.

  Theorem prime_extension :
    ∃ P, prime_theory P ∧ (∀ C, F ∋ C -> P ∋ C) ∧ ¬ P ∋ B.
  Proof.
    exists limit. split_and!.
    - split.
      + apply limit_closed.
      + intros Hbot. apply limit_avoid.
        eapply (th_closed _ limit_closed); [exact Hbot | apply botE].
      + apply limit_prime.
    - apply limit_incl.
    - apply limit_avoid.
  Qed.
End PrimeExtension.

(** ** The canonical model

    Worlds are prime theories, ordered by inclusion. *)
Record ptheory : Type := {
  pt_set : theory;
  pt_is_prime : prime_theory pt_set;
}.

#[export] Instance ptheory_le : SqSubsetEq ptheory :=
  λ T T', ∀ A, pt_set T ∋ A -> pt_set T' ∋ A.

Lemma ptheory_preorder : PreOrder ptheory_le.
Proof. split; [intros T A HA; done | intros T1 T2 T3 H12 H23 A HA; auto]. Qed.

Definition canonical_frame : frame := {| world_preorder := ptheory_preorder |}.

Definition canonical_model : model :=
  {| frame_of := canonical_frame;
     val p T := pt_set T ∋ $p;
     val_mono p T T' H := H (FVar p) |}.

Definition canon := canonical_model.

Lemma ptheory_closed (T : ptheory) : closed_theory (pt_set T).
Proof. apply pt_closed, pt_is_prime. Qed.

(** ** The truth lemma

    The proof is by induction on [A]. The cases for [∧], [∨], [⊤], [⊥]
    are the closure properties of prime theories. The case for [⟶] is
    the interesting one. If [A ⟶ B ∉ T], Lindenbaum's lemma extends
    [T + A] to a prime theory [T'] without [B]. That [T'] is a future of
    [T] that forces [A] but not [B]. *)
Lemma truth_lemma (T : canon) A : T ⊩[canon] A ↔ pt_set T ∋ A.
Proof.
  induction A as [p | | | A IHA B IHB | A IHA B IHB | A IHA B IHB] in T |- *;
    cbn [forces]; pose proof (ptheory_closed T) as HT.
  - done.
  - split; [done | apply pt_consistent, pt_is_prime].
  - split; [intros _; apply (th_top _ HT) | done].
  - rewrite IHA, IHB. split.
    + intros [HA HB]. by apply th_and.
    + intros HAB. split; eapply (th_closed _ HT); [done | apply andE1 | done | apply andE2].
  - rewrite IHA, IHB. split.
    + intros [HA | HB]; eapply (th_closed _ HT); [done | apply orI1 | done | apply orI2].
    + apply pt_prime, pt_is_prime.
  - split.
    + intros H. apply NNPP. intros Hn.
      destruct (prime_extension (extend (pt_set T) A) B (extend_closed _ HT A)
                  (λ Hb, Hn (extend_imp _ HT A B Hb))) as (P & HP & Hincl & HPB).
      set (T' := {| pt_set := P; pt_is_prime := HP |} : canon).
      assert (HTT' : T ⊑ T').
      { intros C HC. apply Hincl, extend_incl, HC. }
      apply HPB. apply (IHB T'). apply (H T' HTT'). apply IHA.
      apply Hincl, extend_mem, HT.
    + intros H T' HTT' HA. apply IHB. apply IHA in HA.
      pose proof (ptheory_closed T') as HT'.
      apply (th_closed _ HT' ((A ⟶ B) ∧ A)); [| apply eval].
      apply (th_and _ HT'); [apply HTT', H | done].
Qed.

(** In the language of [Kripke.v]: the up-set [⟦A⟧] of the canonical
    model is [{T | A ∈ T}]. This identifies membership of a given world;
    [representation_order] below adds that the map [A ↦ ⟦A⟧] into the
    up-sets of prime theories also reflects the order. *)
Corollary representation (T : canon) A :
  T ∈ ⟦A⟧(model_val canon) ↔ pt_set T ∋ A.
Proof. by rewrite <- forces_interp, truth_lemma. Qed.

(** ** Separation and completeness

    If [A ⊬ B], extend the theory [{C | A ⊢ C}] to a prime theory [T]
    without [B]. In the canonical model, [T] forces [A] but not [B]. *)
Lemma canonical_separation A B :
  A ⊬ B -> ∃ T : canon, (T ⊩[canon] A) ∧ (T ⊮[canon] B).
Proof.
  intros HAB.
  set (F := (λ C, A ⊢ C) : theory).
  assert (HF : closed_theory F).
  { split; unfold th_mem, F.
    - intros C C' HC HCC'. by etrans.
    - intros C1 C2 H1 H2. by apply andI.
    - apply topI. }
  destruct (prime_extension F B HF HAB) as (P & HP & Hincl & HPB).
  exists {| pt_set := P; pt_is_prime := HP |}. rewrite !truth_lemma. split.
  - apply Hincl. unfold th_mem, F. reflexivity.
  - exact HPB.
Qed.

Theorem kripke_completeness A B : A ⊨ₖ B -> A ⊢ B.
Proof.
  intros Hvalid. apply NNPP. intros HAB.
  destruct (canonical_separation A B HAB) as (T & HA & HB).
  exact (HB (Hvalid canon T HA)).
Qed.

(** The single canonical model already detects every underivable
    sequent: [A ↦ ⟦A⟧] preserves and reflects the order. Applied in both
    directions, it is injective up to [⊣⊢] on formulas and [≃] on
    up-sets, so it embeds the Lindenbaum algebra into the up-sets of the
    canonical frame. *)
Corollary representation_order A B :
  A ⊢ B ↔ ⟦A⟧(model_val canon) ⊑ ⟦B⟧(model_val canon).
Proof.
  split.
  - intros D T. rewrite <- !forces_interp. exact (kripke_soundness A B D canon T).
  - intros Hle. apply NNPP. intros HAB.
    destruct (canonical_separation A B HAB) as (T & HA & HB).
    apply HB, forces_interp, Hle, forces_interp, HA.
Qed.

Corollary kripke_sound_complete A B : A ⊢ B ↔ A ⊨ₖ B.
Proof. split; [apply kripke_soundness | apply kripke_completeness]. Qed.

(** ** Summary

    The three notions coincide: derivability, validity in all Heyting
    algebras, and validity in all Kripke models.

<<
      A ⊢ B   ⟺   A ⊨ B   ⟺   A ⊨ₖ B
              (Lindenbaum)  (Canonical)
>>

    In particular, Kripke models, which are a small and concrete family of
    Heyting algebras, detect every failure of validity that any Heyting
    algebra can. *)
Corollary heyting_iff_kripke A B : A ⊨ B ↔ A ⊨ₖ B.
Proof. by rewrite <- soundness_completeness, <- kripke_sound_complete. Qed.

(** ** How strong is Lindenbaum's lemma?

    [prime_extension] holds for every closed predicate [F : form -> Prop].
    In that generality it implies the weak excluded middle, so some
    classical principle is unavoidable for it. Fix [P : Prop] and let [F]
    hold the [C] with [P → $0 ⊢ C] and [¬P → ¬$0 ⊢ C]. This [F] is closed
    and consistent and contains [$0 ∨ ¬$0]. A prime extension without
    [⊥] contains [$0] or [¬$0]. If it contains [$0], then [¬P] would put
    [¬$0] in it as well, so [¬¬P]. If it contains [¬$0], then [P] would
    put [$0] in it, so [¬P].

    The proof below is axiom-free. It does not contradict the
    constructive completeness proof mentioned at the top of the file,
    which concerns a single sequent and never extends an arbitrary
    predicate. *)
Theorem prime_extension_wlem :
  (∀ (F : theory) B, closed_theory F -> ¬ F ∋ B ->
     ∃ T, prime_theory T ∧ (∀ C, F ∋ C -> T ∋ C) ∧ ¬ T ∋ B) ->
  ∀ P : Prop, ¬ P ∨ ¬ ¬ P.
Proof.
  intros Hext P.
  set (F := (λ C, (P -> $0 ⊢ C) ∧ (¬ P -> ¬$0 ⊢ C)) : theory).
  assert (HF : closed_theory F).
  { split; unfold th_mem, F.
    - intros C C' [H1 H2] HC. split; intros HP; etrans; eauto.
    - intros C1 C2 [H1 H2] [H1' H2']. split; intros HP; apply andI; auto.
    - split; intros _; apply topI. }
  assert (Hcons : ¬ F ∋ ⊥).
  { intros [H1 H2].
    assert (n1 : ¬ P).
    { intros HP. exact (soundness_prop (λ _, True) _ _ (H1 HP) I). }
    apply (λ nn : ¬ ¬ P, nn n1). intros n2.
    exact (soundness_prop (λ _, False) _ _ (H2 n2) (λ x, x)). }
  destruct (Hext F ⊥ HF Hcons) as (T & HT & HFT & HTB).
  pose proof (pt_closed _ HT) as HTc.
  assert (Hlem : T ∋ ($0 ∨ ¬$0)).
  { apply HFT. split; intros _; [apply orI1 | apply orI2]. }
  assert (Hbot : ∀ A, T ∋ A -> T ∋ (¬A)%ipl -> False).
  { intros A HA HnA. apply HTB.
    apply (th_closed _ HTc ((A ⟶ ⊥) ∧ A)%ipl); [by apply th_and | apply eval]. }
  destruct (pt_prime _ HT _ _ Hlem) as [Ha | Hna].
  - right. intros nP. apply (Hbot $0); [done |]. apply HFT. split; [done |].
    intros _. reflexivity.
  - left. intros HP. apply (Hbot $0); [| done]. apply HFT. split; [| done].
    intros _. reflexivity.
Qed.
