(** * Solutions to the exercises of [Part2/Lambda.v] *)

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

Local Open Scope cat.

Module LambdaSolutions.

(** **** [sem_church_zero] *)

Lemma sem_church_zero {At : UU} {C : category} (T : Terminal C) (P : BinProducts C)
    (E : Exponentials P) (I : At → C) (s : ty At) :
  sem_tm T P E I (church s (G := emp) 0)
  = exp_lam (E _) (exp_lam (E _) (BinProductPr1 C _)).
Proof. exact: idpath. Qed.

(** **** [add_one_one_conv]

    The numeral [1] applied to a term [f] is [λy. f y] after one beta
    step, and [f] after one eta step. *)

Lemma church_one_app {At : UU} (s : ty At) {G : ctx At} (f : tm G (Arr s s)) :
  conv (tapp (church s 1) f) f.
Proof.
apply: conv_trans; first exact: conv_beta.
exact: conv_eta.
Qed.

Lemma add_one_one_conv {At : UU} (s : ty At) {G : ctx At} :
  conv (tapp (add_tm s) (tpair (church s 1) (church s 1))) (church s (G := G) 2).
Proof.
apply: conv_trans; first exact: conv_beta.
apply: conv_lam; apply: conv_lam.
apply: conv_app.
- apply: conv_trans; last exact: church_one_app.
  apply: conv_app; [exact: conv_beta_fst | exact: conv_refl].
- apply: conv_app; last exact: conv_refl.
  apply: conv_trans; last exact: church_one_app.
  apply: conv_app; [exact: conv_beta_snd | exact: conv_refl].
Qed.

(** **** [semH_add] *)

Lemma iteration_add {X : UU} (f : X → X) (m n : nat) (y : X) :
  iteration f (m + n) y = iteration f m (iteration f n y).
Proof.
elim: m => [|m IH].
- exact: idpath.
- exact: (maponpaths f IH).
Qed.

Lemma semH_add (X : hSet) (m n : nat) (f : pr1hSet X → pr1hSet X) (y : pr1hSet X) :
  semH X (tapp (add_tm (Atom tt)) (tpair (church _ m) (church _ (G := emp) n))) tt f y
  = iteration f (m + n) y.
Proof.
rewrite iteration_add.
exact: (maponpaths (semH X (church (Atom tt) (G := emp) m) tt f) (semH_church X n f y)
        @ semH_church X m f _).
Qed.

(** **** [semH_test0] *)

Lemma semH_test0 (X : hSet) (a b : pr1hSet X) (n : nat) :
  semH X (test0_tm (Atom tt) (G := emp)) tt (a ,, b) (semH X (church (Atom tt) (G := emp) 0) tt) = a
  × semH X (test0_tm (Atom tt) (G := emp)) tt (a ,, b)
      (semH X (church (Atom tt) (G := emp) (S n)) tt) = b.
Proof. exact: (idpath _ ,, idpath _). Qed.

(** **** [rename_ext] *)

Lemma rename_ext {At : UU} {G D : ctx At} (ρ ρ' : ren G D)
    (e : ∏ A (x : var G A), ρ A x = ρ' A x) {A : ty At} (t : tm G A) :
  rename ρ t = rename ρ' t.
Proof.
elim: t D ρ ρ' e => [G0 A0 x | G0 | G0 A0 B0 t IHt u IHu | G0 A0 B0 t IHt
                    | G0 A0 B0 t IHt | G0 A0 B0 t IHt | G0 A0 B0 t IHt u IHu] D ρ ρ' e /=.
- by rewrite e.
- exact: idpath.
- by rewrite (IHt _ _ _ e) (IHu _ _ _ e).
- by rewrite (IHt _ _ _ e).
- by rewrite (IHt _ _ _ e).
- apply: maponpaths; apply: IHt.
  apply: var_ext_rect => //= A1 y.
  by rewrite e.
- by rewrite (IHt _ _ _ e) (IHu _ _ _ e).
Qed.

(** **** [rename_id] *)

Lemma rename_id {At : UU} {G : ctx At} {A : ty At} (t : tm G A) :
  rename (λ B x, x) t = t.
Proof.
elim: t => [G0 A0 x | G0 | G0 A0 B0 t IHt u IHu | G0 A0 B0 t IHt
           | G0 A0 B0 t IHt | G0 A0 B0 t IHt | G0 A0 B0 t IHt u IHu] /=.
- exact: idpath.
- exact: idpath.
- by rewrite IHt IHu.
- by rewrite IHt.
- by rewrite IHt.
- have e : ∏ B (x : var (ext G0 A0) B), ren_ext (λ B0 x0, x0) A0 B x = x.
  { by apply: var_ext_rect. }
  by rewrite (rename_ext _ _ e) IHt.
- by rewrite IHt IHu.
Qed.

(** **** [church_succ_conv]

    Renaming and substitution commute with [napp], and leave the closed
    numerals unchanged. *)

Lemma rename_napp {At : UU} (s : ty At) {G D : ctx At} (ρ : ren G D) (n : nat)
    (f : tm G (Arr s s)) (y : tm G s) :
  rename ρ (napp s n f y) = napp s n (rename ρ f) (rename ρ y).
Proof.
elim: n => [|n IH].
- exact: idpath.
- exact: (maponpaths (tapp (rename ρ f)) IH).
Qed.

Lemma rename_church {At : UU} (s : ty At) {G D : ctx At} (ρ : ren G D) (n : nat) :
  rename ρ (church s n) = church s n.
Proof.
rewrite /church /=.
by rewrite rename_napp.
Qed.

Lemma subst_napp {At : UU} (s : ty At) {G D : ctx At} (σ : sub G D) (n : nat)
    (f : tm G (Arr s s)) (y : tm G s) :
  subst σ (napp s n f y) = napp s n (subst σ f) (subst σ y).
Proof.
elim: n => [|n IH].
- exact: idpath.
- exact: (maponpaths (tapp (subst σ f)) IH).
Qed.

(** A numeral applied to two variables. *)
Lemma church_app_vars {At : UU} (s : ty At) {G : ctx At} (n : nat)
    (a : var G (Arr s s)) (b : var G s) :
  conv (tapp (tapp (church s n) (tvar a)) (tvar b)) (napp s n (tvar a) (tvar b)).
Proof.
apply: conv_trans.
{ apply: conv_app; [exact: conv_beta | exact: conv_refl]. }
rewrite /subst1 /= subst_napp.
apply: conv_trans; first exact: conv_beta.
rewrite /subst1 subst_napp.
exact: conv_refl.
Qed.

Lemma church_succ_conv {At : UU} (s : ty At) {G : ctx At} (n : nat) :
  conv (tapp (succ_tm s) (church s n)) (church s (G := G) (S n)).
Proof.
apply: conv_trans; first exact: conv_beta.
apply: conv_lam; apply: conv_lam.
apply: conv_app; first exact: conv_refl.
rewrite /subst1 /= /weaken !rename_church.
exact: church_app_vars.
Qed.

(** **** [isaset_ty] *)

Section TypesFormASet.
Context {At : UU}.

(** [same_head x y] is [unit] when [x] and [y] start with the same
    constructor and [empty] otherwise. *)
Definition same_head (x y : ty At) : UU :=
  match x, y with
  | Atom _, Atom _ => unit
  | Unit, Unit => unit
  | Prod _ _, Prod _ _ => unit
  | Arr _ _, Arr _ _ => unit
  | _, _ => empty
  end.

Lemma same_head_of_path {x y : ty At} (e : x = y) : same_head x y.
Proof. by induction e; case: x. Qed.

Definition atom_of (x : ty At) (d : At) : At :=
  match x with Atom a => a | _ => d end.

Definition left_of (x : ty At) : ty At :=
  match x with Prod A _ => A | Arr A _ => A | _ => x end.

Definition right_of (x : ty At) : ty At :=
  match x with Prod _ B => B | Arr _ B => B | _ => x end.

Lemma isdeceq_ty (dA : isdeceq At) : isdeceq (ty At).
Proof.
move=> x; elim: x => [a| |A IHA B IHB|A IHA B IHB] [b| |A' B'|A' B'];
  try by right=> e; exact: (same_head_of_path e).
- case: (dA a b) => [e|ne].
  + by left; rewrite e.
  + by right=> e; apply: ne; exact: (maponpaths (λ x, atom_of x a) e).
- by left.
- case: (IHA A') => [e1|ne1]; last by right=> e; apply: ne1; exact: (maponpaths left_of e).
  case: (IHB B') => [e2|ne2]; last by right=> e; apply: ne2; exact: (maponpaths right_of e).
  by left; rewrite e1 e2.
- case: (IHA A') => [e1|ne1]; last by right=> e; apply: ne1; exact: (maponpaths left_of e).
  case: (IHB B') => [e2|ne2]; last by right=> e; apply: ne2; exact: (maponpaths right_of e).
  by left; rewrite e1 e2.
Qed.

End TypesFormASet.

Lemma isaset_ty {At : UU} (dA : isdeceq At) : isaset (ty At).
Proof. exact: (isasetifdeceq _ (isdeceq_ty dA)). Qed.

End LambdaSolutions.
