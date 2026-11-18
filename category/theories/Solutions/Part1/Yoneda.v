(** * Solutions to the exercises of [Part1/Yoneda.v] *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Core.NaturalTransformations.
Require Import UniMath.CategoryTheory.FunctorCategory.
Require Import UniMath.CategoryTheory.opp_precat.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.yoneda.
Require Import UniMath.CategoryTheory.covyoneda.
Require Import UniMath.CategoryTheory.Presheaf.
Require Import CTS.Prelude.
Require CTS.Part1.Functors.
Require CTS.Part1.NatTrans.
Require CTS.Part1.Yoneda.

Local Open Scope cat.

Module Solutions.

Import CTS.Part1.Functors.
Import CTS.Part1.NatTrans.
Import CTS.Part1.Yoneda.

Lemma yoneda_book_map_natural_r {C : category} {r d : C} (K : C ⟶ HSET) (f : r --> d)
    (φ : covyoneda_objects C r ⟹ K) :
  yoneda_book_map d K (nat_trans_comp _ _ _ (hom_precomp_nat_trans f) φ)
  = #K f (yoneda_book_map r K φ).
Proof.
cbn; rewrite /hom_precomp_data id_right.
exact: nat_trans_from_hom_determined.
Qed.

Definition representation_unique {C : category} {K : C ⟶ HSET} (R R' : representation K) :
  z_iso (pr1 R) (pr1 R').
Proof.
set ψ := nat_z_iso_comp (nat_z_iso_inv (pr2 R)) (pr2 R').
set i := invmap (@weq_ff_functor_on_z_iso (op_category C) [C, HSET] (covyoneda C)
                   (covyoneda_fully_faithful C) (pr1 R) (pr1 R'))
           (z_iso_from_nat_z_iso _ ψ).
exact: (z_iso_inv_from_z_iso (invmap (op_z_iso_is_cat_z_iso _ _) i)).
Defined.

Lemma identity_rep_is_nat_trans :
  is_nat_trans (functor_identity HSET) (covyoneda_objects HSET unitset)
    (λ (A : hSet) (a : pr1hSet A), λ _ : unit, a).
Proof. by []. Qed.

Lemma identity_rep_is_nat_z_iso :
  is_nat_z_iso (make_nat_trans _ _ _ identity_rep_is_nat_trans).
Proof.
move=> A; exists (λ g : unit → pr1hSet A, g tt); split.
- by [].
- by apply: funextfun => g; apply: funextfun => -[].
Qed.

Definition identity_representation : representation (functor_identity HSET) :=
  unitset ,, make_nat_z_iso _ _ _ identity_rep_is_nat_z_iso.

Lemma yoneda_nat_trans_determined {C : category} (r : C) (F : C^op ⟶ HSET)
    (φ : yoneda_objects C r ⟹ F) {d : C} (f : d --> r) :
  φ d f = #F f (φ r (identity r)).
Proof.
have e := eqtohomot (nat_trans_ax φ r d f) (identity r).
cbn in e; rewrite id_right in e.
exact: e.
Qed.

Lemma eval_at_is_functor {C : category} (c : C) : is_functor (eval_at_functor_data c).
Proof. by split. Qed.

End Solutions.
