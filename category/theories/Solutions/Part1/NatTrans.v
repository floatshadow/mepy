(** * Solutions to the exercises of [Part1/NatTrans.v] *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Core.NaturalTransformations.
Require Import UniMath.CategoryTheory.FunctorCategory.
Require Import UniMath.CategoryTheory.HorizontalComposition.
Require Import UniMath.CategoryTheory.opp_precat.
Require Import UniMath.CategoryTheory.PrecategoryBinProduct.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Exponentials.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.yoneda.
Require Import CTS.Prelude.
Require CTS.Part1.Functors.
Require CTS.Part1.NatTrans.

Local Open Scope cat.

Module Solutions.

Import CTS.Part1.Functors.
Import CTS.Part1.NatTrans.

Lemma hom_postcomp_is_nat_trans {C : category} {b b' : C} (k : b --> b') :
  is_nat_trans (yoneda_objects C b) (yoneda_objects C b') (λ (a : C) (f : a --> b), f · k).
Proof. by move=> a a' h; apply: funextfun => f; cbn; rewrite assoc. Qed.

Lemma z_iso_is_pointwise {C D : category} {F G : C ⟶ D} (τ : z_iso (C := [C, D]) F G) :
  is_nat_z_iso (pr1 τ : F ⟹ G).
Proof.
move=> a; exists ((inv_from_z_iso τ : G ⟹ F) a); split.
- exact: (nat_trans_eq_pointwise (z_iso_inv_after_z_iso τ) a).
- exact: (nat_trans_eq_pointwise (z_iso_after_z_iso_inv τ) a).
Qed.

Lemma horcomp_interchange {B C D : category} {F F' F'' : B ⟶ C} {H H' H'' : C ⟶ D}
    (τ : F ⟹ F') (τ' : F' ⟹ F'') (σ : H ⟹ H') (σ' : H' ⟹ H'') :
  horcomp (nat_trans_comp _ _ _ τ τ') (nat_trans_comp _ _ _ σ σ')
  = nat_trans_comp _ _ _ (horcomp τ σ) (horcomp τ' σ').
Proof.
apply: book_nat_trans_eq => b; cbn; rewrite /horcomp_data /=.
rewrite functor_comp !assoc'; apply: maponpaths.
by rewrite !assoc nat_trans_ax.
Qed.

Section TerminalProd.
Context {C : category} (T : Terminal C) (P : BinProducts C).

Lemma terminal_prod_is_nat_trans :
  is_nat_trans (constprod_functor1 P T) (functor_identity C) (λ A, BinProductPr2 C (P T A)).
Proof. by move=> A B f; exact: BinProductOfArrowsPr2. Qed.

Definition terminal_prod_nat_trans : constprod_functor1 P T ⟹ functor_identity C :=
  make_nat_trans _ _ _ terminal_prod_is_nat_trans.

Lemma terminal_prod_is_nat_z_iso : is_nat_z_iso terminal_prod_nat_trans.
Proof.
move=> A; exists (BinProductArrow C (P T A) (TerminalArrow T A) (identity A)); split.
- apply: BinProductArrowsEq.
  + exact: TerminalArrowEq.
  + by rewrite assoc' BinProductPr2Commutes id_right id_left.
- exact: BinProductPr2Commutes.
Qed.

Definition terminal_prod_nat_z_iso : nat_z_iso (constprod_functor1 P T) (functor_identity C) :=
  make_nat_z_iso _ _ _ terminal_prod_is_nat_z_iso.

End TerminalProd.

Section Swap.
Context {C : category} (P : BinProducts C) (a : C).

Definition swap_arrow (x y : C) : P x y --> P y x :=
  BinProductArrow C (P y x) (BinProductPr2 C (P x y)) (BinProductPr1 C (P x y)).

Lemma swap_arrow_involutive (x y : C) : swap_arrow x y · swap_arrow y x = identity _.
Proof.
apply: BinProductArrowsEq.
- by rewrite assoc' BinProductPr1Commutes BinProductPr2Commutes id_left.
- by rewrite assoc' BinProductPr2Commutes BinProductPr1Commutes id_left.
Qed.

Lemma prod_swap_is_nat_trans :
  is_nat_trans (constprod_functor1 P a) (constprod_functor2 P a) (λ B, swap_arrow a B).
Proof.
move=> B B' f; rewrite /swap_arrow /=.
rewrite postcompWithBinProductArrow precompWithBinProductArrow.
by rewrite BinProductOfArrowsPr1 BinProductOfArrowsPr2 id_right.
Qed.

Definition prod_swap_nat_trans : constprod_functor1 P a ⟹ constprod_functor2 P a :=
  make_nat_trans _ _ _ prod_swap_is_nat_trans.

Lemma prod_swap_is_nat_z_iso : is_nat_z_iso prod_swap_nat_trans.
Proof.
move=> B; exists (swap_arrow B a); split; exact: swap_arrow_involutive.
Qed.

Definition prod_swap_nat_z_iso : nat_z_iso (constprod_functor1 P a) (constprod_functor2 P a) :=
  make_nat_z_iso _ _ _ prod_swap_is_nat_z_iso.

End Swap.

Section Assoc.
Context {C : category} (P : BinProducts C) (a b c : C).

Definition assoc_right : P (P a b) c --> P a (P b c) :=
  BinProductArrow C _ (BinProductPr1 C _ · BinProductPr1 C _)
    (BinProductArrow C _ (BinProductPr1 C _ · BinProductPr2 C _) (BinProductPr2 C _)).

Definition assoc_left : P a (P b c) --> P (P a b) c :=
  BinProductArrow C _
    (BinProductArrow C _ (BinProductPr1 C _) (BinProductPr2 C _ · BinProductPr1 C _))
    (BinProductPr2 C _ · BinProductPr2 C _).

(** Push the first arrow inside the pairings with [precompWithBinProductArrow],
    compute the projections, and finish with the η-law. *)
Lemma assoc_is_inverse : is_inverse_in_precat assoc_right assoc_left.
Proof.
rewrite /assoc_right /assoc_left.
split.
- rewrite !precompWithBinProductArrow !assoc !BinProductPr1Commutes !BinProductPr2Commutes.
  rewrite ?BinProductPr1Commutes ?BinProductPr2Commutes.
  apply: BinProductArrowsEq.
  + rewrite BinProductPr1Commutes id_left.
    exact: (! BinProductArrowEta _ _ _ _ _ _).
  + by rewrite BinProductPr2Commutes id_left.
- rewrite !precompWithBinProductArrow !assoc !BinProductPr1Commutes !BinProductPr2Commutes.
  rewrite ?BinProductPr1Commutes ?BinProductPr2Commutes.
  apply: BinProductArrowsEq.
  + by rewrite BinProductPr1Commutes id_left.
  + rewrite BinProductPr2Commutes id_left.
    exact: (! BinProductArrowEta _ _ _ _ _ _).
Qed.

Definition prod_assoc_z_iso : z_iso (P (P a b) c) (P a (P b c)) :=
  make_z_iso _ _ assoc_is_inverse.

End Assoc.

Section Converse.
Context {C : category} {a b p : C}
  (τ : nat_z_iso (hom_pair_functor a b) (yoneda_objects C p)).

Let ι := nat_z_iso_inv τ.
Let q := ι p (identity p).

Lemma inv_formula {c : C} (h : C⟦c, p⟧) : ι c h = (h · pr1 q ,, h · pr2 q).
Proof.
have e := eqtohomot (nat_trans_ax ι p c h) (identity p).
cbn in e; rewrite id_right in e.
exact: e.
Qed.

Lemma inv_after (c : C) (fg : (c --> a) × (c --> b)) : ι c (τ c fg) = fg.
Proof. exact: (eqtohomot (z_iso_inv_after_z_iso (nat_z_iso_pointwise_z_iso τ c)) fg). Qed.

Lemma after_inv (c : C) (h : C⟦c, p⟧) : τ c (ι c h) = h.
Proof. exact: (eqtohomot (z_iso_after_z_iso_inv (nat_z_iso_pointwise_z_iso τ c)) h). Qed.

Lemma isBinProduct_from_nat_z_iso_aux : isBinProduct C a b p (pr1 q) (pr2 q).
Proof.
move=> c f g.
use (unique_exists (τ c (f ,, g))).
- have e := inv_after c (f ,, g).
  rewrite inv_formula in e.
  by split; [exact: (maponpaths dirprod_pr1 e) | exact: (maponpaths dirprod_pr2 e)].
- by move=> h; apply: isapropdirprod; exact: homset_property.
- move=> h [e1 e2].
  by rewrite -(after_inv c h) inv_formula e1 e2.
Qed.

End Converse.

Lemma isBinProduct_from_nat_z_iso {C : category} {a b p : C}
    (τ : nat_z_iso (hom_pair_functor a b) (yoneda_objects C p)) :
  let q := nat_z_iso_inv τ p (identity p) in
  isBinProduct C a b p (pr1 q) (pr2 q).
Proof. exact: isBinProduct_from_nat_z_iso_aux. Qed.

End Solutions.
