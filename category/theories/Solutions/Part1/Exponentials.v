(** * Solutions to the exercises of [Part1/Exponentials.v]

    Each exercise is proved under its own name, in a module different from the
    chapter's, so that the names do not clash. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Adjunctions.Coreflections.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Exponentials.
Require Import UniMath.CategoryTheory.IdempotentsAndSplitting.Retracts.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Limits.
Require Import UniMath.CategoryTheory.Categories.HSET.Structures.
Require Import CTS.Prelude.
Require Import CTS.Part1.Exponentials.

Local Open Scope cat.

(** ** [exp_lam_unique] *)

Lemma exp_lam_unique {C : category} {P : BinProducts C} {a : C} (E : is_exponentiable P a)
    {b c : C} (f : P a c --> b) (h : c --> exp E b) :
  BinProductOfArrows C (P a (exp E b)) (P a c) (identity a) h · exp_eval E b = f →
  h = exp_lam E f.
Proof. by move=> e; rewrite -e; exact: exp_eta. Qed.

(** ** [is_exponent_uvp_from_is_exponentiable] *)

Lemma is_exponent_uvp_from_is_exponentiable {C : category} {P : BinProducts C} {a : C}
    (E : is_exponentiable P a) (b : C) :
  is_exponent_uvp P (exp_eval E b).
Proof.
move=> [c f].
use (unique_exists (exp_lam E f)).
- exact: (! exp_beta E f).
- by move=> h; exact: homset_property.
- by move=> h e; apply: exp_lam_unique; exact: (! e).
Qed.

(** ** [exp_app_natural] *)

Lemma exp_app_natural {C : category} {P : BinProducts C} {a : C} (E : is_exponentiable P a)
    {b c d : C} (h : c --> exp E b) (s : d --> c) :
  exp_app E (s · h) = BinProductOfArrows C (P a c) (P a d) (identity a) s · exp_app E h.
Proof. by rewrite !exp_app_unfold assoc BinProductOfArrows_idxcomp. Qed.

(** ** [BinProduct_retraction] *)

Lemma BinProduct_is_retraction {C : category} (P : BinProducts C) {a a' b b' : C}
    (ra : retraction a a') (rb : retraction b b') :
  is_retraction
    (BinProductOfArrows C (P a' b') (P a b) (retraction_section ra) (retraction_section rb))
    (BinProductOfArrows C (P a b) (P a' b') (retraction_retraction ra)
       (retraction_retraction rb)).
Proof.
rewrite /is_retraction BinProductOfArrows_comp !retraction_is_retraction.
exact: BinProductOfArrows_id.
Qed.

Definition BinProduct_retraction {C : category} (P : BinProducts C) {a a' b b' : C}
    (ra : retraction a a') (rb : retraction b b') : retraction (P a b) (P a' b') :=
  make_retraction _ _ (BinProduct_is_retraction P ra rb).

(** ** [reflexive_exp_exp] *)

Definition reflexive_exp_exp {C : category} {P : BinProducts C} (E : Exponentials P)
    (V : C) (R : is_reflexive E V) :
  retraction (exp (E V) (exp (E V) V)) V :=
  compose_retraction
    (exp_retraction E (make_retraction (identity V) (identity V) (id_left _)) R) R.

(** ** [HSET_reflexive_fixpoint] *)

Lemma HSET_reflexive_fixpoint (V : hSet) (R : is_reflexive Exponentials_HSET V)
    (f : V → V) :
  ∑ v : V, f v = v.
Proof.
set r := retraction_retraction R.
set s := retraction_section R.
set q := s (λ x, f (r x x)).
exists (r q q).
have e : r q = (λ x, f (r x x)) := toforallpaths _ _ _ (retraction_is_retraction R) _.
exact: (! toforallpaths _ _ _ e q).
Qed.

(** ** [boolset_not_reflexive] *)

Lemma boolset_not_reflexive : ¬ is_reflexive Exponentials_HSET boolset.
Proof.
move=> R.
have [b e] := HSET_reflexive_fixpoint boolset R negb.
by case: b e => e; [exact: nopathsfalsetotrue | exact: nopathstruetofalse].
Qed.

(** ** [curry_z_iso]

    The two arrows are [Λ_c (Λ_a (α · eval))] and [Λ_{a×c} (β · eval)], where
    [α : a × (c × X) → (a × c) × X] reassociates and [β] reassociates the other
    way and evaluates the inner function first.  Each composite is shown to be
    [Λ(eval)], hence the identity by [exp_lam_eval].  The one auxiliary fact is
    naturality of the reassociation, [curry_assoc_natural]. *)

Section Curry.
Context {C : category} {P : BinProducts C} (E : Exponentials P) (a b c : C).

Let Xe := exp (E (P a c)) b.
Let Ye := exp (E c) (exp (E a) b).

Definition curry_assoc (Z : C) : P a (P c Z) --> P (P a c) Z :=
  BinProductArrow C (P (P a c) Z)
    (BinProductArrow C (P a c) (BinProductPr1 C _) (BinProductPr2 C _ · BinProductPr1 C _))
    (BinProductPr2 C _ · BinProductPr2 C _).

Definition curry_unassoc (Z : C) : P (P a c) Z --> P a (P c Z) :=
  BinProductArrow C (P a (P c Z))
    (BinProductPr1 C _ · BinProductPr1 C _)
    (BinProductArrow C (P c Z) (BinProductPr1 C _ · BinProductPr2 C _) (BinProductPr2 C _)).

Lemma curry_unassoc_assoc (Z : C) : curry_unassoc Z · curry_assoc Z = identity _.
Proof.
apply: BinProductArrowsEq; rewrite id_left assoc'.
- rewrite BinProductPr1Commutes.
  apply: BinProductArrowsEq; rewrite assoc'.
  + by rewrite !BinProductPr1Commutes.
  + by rewrite BinProductPr2Commutes assoc BinProductPr2Commutes BinProductPr1Commutes.
- by rewrite BinProductPr2Commutes assoc BinProductPr2Commutes BinProductPr2Commutes.
Qed.

Lemma curry_assoc_unassoc (Z : C) : curry_assoc Z · curry_unassoc Z = identity _.
Proof.
apply: BinProductArrowsEq; rewrite id_left assoc'.
- by rewrite BinProductPr1Commutes assoc BinProductPr1Commutes BinProductPr1Commutes.
- rewrite BinProductPr2Commutes.
  apply: BinProductArrowsEq; rewrite assoc'.
  + by rewrite BinProductPr1Commutes assoc BinProductPr1Commutes BinProductPr2Commutes.
  + by rewrite !BinProductPr2Commutes.
Qed.

(* naturality of the association in Z *)
Lemma curry_assoc_natural {Z W : C} (k : Z --> W) :
  BinProductOfArrows C (P a (P c W)) (P a (P c Z)) (identity a)
    (BinProductOfArrows C (P c W) (P c Z) (identity c) k) · curry_assoc W
  = curry_assoc Z · BinProductOfArrows C (P (P a c) W) (P (P a c) Z) (identity _) k.
Proof.
rewrite /curry_assoc precompWithBinProductArrow postcompWithBinProductArrow.
rewrite precompWithBinProductArrow id_right BinProductOfArrowsPr1 id_right.
rewrite !assoc BinProductOfArrowsPr2 !assoc' BinProductOfArrowsPr1 BinProductOfArrowsPr2.
by rewrite id_right.
Qed.

Definition curry_fwd : Xe --> Ye :=
  exp_lam (E c) (exp_lam (E a) (curry_assoc Xe · exp_eval (E (P a c)) b)).

Definition curry_bwd : Ye --> Xe :=
  exp_lam (E (P a c))
    (curry_unassoc Ye
     · BinProductOfArrows C (P a (exp (E a) b)) (P a (P c Ye)) (identity a)
         (exp_eval (E c) (exp (E a) b))
     · exp_eval (E a) b).

Lemma curry_fwd_bwd_eval :
  BinProductOfArrows C (P (P a c) Ye) (P (P a c) Xe) (identity (P a c)) curry_fwd
  · (curry_unassoc Ye
     · BinProductOfArrows C (P a (exp (E a) b)) (P a (P c Ye)) (identity a)
         (exp_eval (E c) (exp (E a) b))
     · exp_eval (E a) b)
  = exp_eval (E (P a c)) b.
Proof.
rewrite -[X in X = _]id_left -[X in _ = X]id_left -(curry_unassoc_assoc Xe) !assoc'.
apply: maponpaths.
rewrite !assoc -(curry_assoc_natural curry_fwd).
rewrite (assoc' _ (curry_assoc _) (curry_unassoc _)) curry_assoc_unassoc id_right.
by rewrite BinProductOfArrows_idxcomp /curry_fwd exp_beta exp_beta.
Qed.

Lemma curry_fwd_bwd : curry_fwd · curry_bwd = identity Xe.
Proof. by rewrite /curry_bwd exp_lam_natural curry_fwd_bwd_eval exp_lam_eval. Qed.

Lemma curry_bwd_fwd_eval :
  BinProductOfArrows C (P a (P c Xe)) (P a (P c Ye)) (identity a)
    (BinProductOfArrows C (P c Xe) (P c Ye) (identity c) curry_bwd)
  · (curry_assoc Xe · exp_eval (E (P a c)) b)
  = BinProductOfArrows C (P a (exp (E a) b)) (P a (P c Ye)) (identity a)
      (exp_eval (E c) (exp (E a) b))
    · exp_eval (E a) b.
Proof.
rewrite assoc curry_assoc_natural assoc' /curry_bwd exp_beta.
by rewrite !assoc curry_assoc_unassoc id_left.
Qed.

Lemma curry_bwd_fwd : curry_bwd · curry_fwd = identity Ye.
Proof.
rewrite /curry_fwd exp_lam_natural exp_lam_natural curry_bwd_fwd_eval.
by rewrite -exp_eta exp_lam_eval.
Qed.

Definition curry_z_iso : z_iso (exp (E (P a c)) b) (exp (E c) (exp (E a) b)) :=
  make_z_iso curry_fwd curry_bwd (make_dirprod curry_fwd_bwd curry_bwd_fwd).
End Curry.
