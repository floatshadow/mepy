(** * Solutions to the exercises of [Part1/Indexed.v] *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Core.Univalence.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.NaturalTransformations.
Require Import UniMath.CategoryTheory.IndexedCategories.IndexedCategory.
Require Import UniMath.CategoryTheory.IndexedCategories.IndexedFunctor.
Require Import UniMath.CategoryTheory.IndexedCategories.IndexedTransformation.
Require Import UniMath.CategoryTheory.IndexedCategories.OpIndexedCategory.
Require Import CTS.Prelude.
Require Import CTS.Part1.Indexed.

Local Open Scope cat.

Module IndexedSolutions.

(** [constant_indexed_cat_comp] *)

Lemma constant_indexed_cat_comp {C : category} (D : univalent_category) {x y z : C}
  (f : x --> y) (g : y --> z) (d : D) :
  indexed_cat_comp (constant_indexed_cat C D) f g d = identity d.
Proof. exact: idpath. Qed.

(** [op_indexed_cat_subst] *)

Lemma op_indexed_cat_subst {C : category} (Φ : indexed_cat C) {x y : C} (f : x --> y)
  (xx : Φ x) : (op_indexed_cat Φ $ f) xx = (Φ $ f) xx.
Proof. exact: idpath. Qed.

(** [id_indexed_functor_laws] *)

Lemma id_indexed_functor_laws {C : category} (Φ : indexed_cat C) :
  indexed_functor_laws (id_indexed_functor_data Φ).
Proof.
split.
- by move=> x xx; exact: id_right.
- by move=> x y z f g xx; rewrite /= functor_id !id_left id_right.
Qed.

(** [constant_indexed_functor_laws] *)

Lemma constant_indexed_functor_laws (C : category) {D D' : univalent_category}
  (G : D ⟶ D') : indexed_functor_laws (constant_indexed_functor_data C G).
Proof.
split.
- by move=> x xx; rewrite /= functor_id id_left.
- by move=> x y z f g xx; rewrite /= functor_id !id_left.
Qed.

(** [id_indexed_nat_trans_law] *)

Lemma id_indexed_nat_trans_law {C : category} {Φ Ψ : indexed_cat C}
  (τ : indexed_functor Φ Ψ) :
  indexed_nat_trans_law (τ := τ) (θ := τ) (λ x, nat_trans_id (τ x)).
Proof. by move=> x y f xx; rewrite /= functor_id id_left id_right. Qed.

End IndexedSolutions.
