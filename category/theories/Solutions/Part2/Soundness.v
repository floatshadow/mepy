(** * Solutions to the exercises of [Part2/Soundness.v] *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Exponentials.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Limits.
Require Import UniMath.CategoryTheory.Categories.HSET.Structures.
Require Import CTS.Prelude.
Require Import CTS.Part2.Lambda.
Require Import CTS.Part2.Soundness.

Local Open Scope cat.

Module SoundnessSolutions.

(** **** [semH_subst1] *)

Lemma semH_subst1 (X : hSet) {G : ctx unit} {A B : ty unit} (u : tm G B)
    (t : tm (ext G B) A)
    (γ : pr1hSet (sem_ctx TerminalHSET BinProductsHSET Exponentials_HSET (λ _, X) G)) :
  semH X (subst1 u t) γ = semH X t (semH X u γ ,, γ).
Proof.
exact: (eqtohomot (sem_subst1 TerminalHSET BinProductsHSET Exponentials_HSET (λ _, X) u t) γ).
Qed.

(** **** [sem_sound_trunc] *)

Lemma sem_sound_trunc {At : UU} {C : category} (T : Terminal C) (P : BinProducts C)
    (E : Exponentials P) (I : At → C) {G : ctx At} {A : ty At} {t u : tm G A}
    (c : ∥ conv t u ∥) :
  sem_tm T P E I t = sem_tm T P E I u.
Proof.
apply: (squash_to_prop c (homset_property C _ _ _ _)) => c'.
exact: sem_sound.
Qed.

(** **** [true_false_not_conv] *)

Lemma true_false_not_conv :
  ¬ conv (G := emp) (A := Arr (Atom tt) (Arr (Atom tt) (Atom tt)))
      (tlam (tlam (tvar (vs vz)))) (tlam (tlam (tvar vz))).
Proof.
move=> c.
have e := sem_sound TerminalHSET BinProductsHSET Exponentials_HSET (λ _, boolset) c.
have e' : semH boolset (G := emp) (A := Arr (Atom tt) (Arr (Atom tt) (Atom tt)))
            (tlam (tlam (tvar (vs vz)))) tt true false
          = semH boolset (G := emp) (A := Arr (Atom tt) (Arr (Atom tt) (Atom tt)))
            (tlam (tlam (tvar vz))) tt true false.
{ exact: (maponpaths (λ h, h tt true false) e). }
exact: (nopathstruetofalse e').
Qed.

(** **** [church_not_conv] *)

Lemma iteration_S_0 (n : nat) : iteration S n 0 = n.
Proof.
elim: n => [|n IH].
- exact: idpath.
- exact: (maponpaths S IH).
Qed.

Lemma church_not_conv (m n : nat) (ne : ¬ (m = n)) :
  ¬ conv (church (Atom tt) (G := emp) m) (church (Atom tt) n).
Proof.
move=> c; apply: ne.
have e := sem_sound TerminalHSET BinProductsHSET Exponentials_HSET (λ _, natset) c.
have e' : semH natset (church (Atom tt) (G := emp) m) tt S 0
          = semH natset (church (Atom tt) (G := emp) n) tt S 0.
{ exact: (maponpaths (λ h, h tt S 0) e). }
by rewrite !semH_church !iteration_S_0 in e'.
Qed.

(** **** [sem_ren_comp] *)

Lemma sem_ren_comp {At : UU} {C : category} (T : Terminal C) (P : BinProducts C)
    (E : Exponentials P) (I : At → C) {G D D' : ctx At} (ρ : ren G D) (ρ' : ren D D') :
  sem_ren T P E I (λ A x, ρ' A (ρ A x)) = sem_ren T P E I ρ' · sem_ren T P E I ρ.
Proof.
elim: G ρ => [|G IH A] ρ /=.
- exact: TerminalArrowEq.
- by rewrite precompWithBinProductArrow -sem_var_ren -(IH (λ B x, ρ B (vs x))).
Qed.

(** **** [sem_sub_comp] *)

Lemma sem_sub_comp {At : UU} {C : category} (T : Terminal C) (P : BinProducts C)
    (E : Exponentials P) (I : At → C) {G D D' : ctx At} (σ : sub G D) (τ : sub D D') :
  sem_sub T P E I (λ A x, subst τ (σ A x)) = sem_sub T P E I τ · sem_sub T P E I σ.
Proof.
elim: G σ => [|G IH A] σ /=.
- exact: TerminalArrowEq.
- by rewrite precompWithBinProductArrow -sem_tm_sub -(IH (λ B x, σ B (vs x))).
Qed.

(** **** [sem_subst1_weaken] *)

Lemma sem_subst1_weaken {At : UU} {C : category} (T : Terminal C) (P : BinProducts C)
    (E : Exponentials P) (I : At → C) {G : ctx At} {A B : ty At} (u : tm G B)
    (t : tm G A) :
  sem_tm T P E I (subst1 u (weaken t)) = sem_tm T P E I t.
Proof. by rewrite sem_subst1 sem_weaken assoc BinProductPr2Commutes id_left. Qed.

End SoundnessSolutions.
