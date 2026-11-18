(** * Solutions to the exercises of [Part1/Adjunctions.v] *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.NaturalTransformations.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Core.Univalence.
Require Import UniMath.CategoryTheory.PrecategoryBinProduct.
Require Import UniMath.CategoryTheory.Categories.StandardCategories.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.Limits.Initial.
Require Import UniMath.CategoryTheory.Limits.BinCoproducts.
Require Import UniMath.CategoryTheory.Adjunctions.Core.
Require Import UniMath.CategoryTheory.Adjunctions.Reflections.
Require Import UniMath.CategoryTheory.Adjunctions.Coreflections.
Require Import UniMath.CategoryTheory.Exponentials.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Limits.
Require Import UniMath.CategoryTheory.Categories.HSET.Structures.
Require Import CTS.Prelude.
Require Import CTS.Part1.Adjunctions.

Local Open Scope cat.

(** **** [Initial_reflection] *)

Definition Initial_reflection {C : category} (I : Initial C) (x : unit_category) :
  reflection x (functor_to_unit C) :=
  make_reflection' (F := functor_to_unit C) I (iscontrpr1 (isapropunit x _))
    (make_is_reflection_from_equations _ _
       (λ c _, InitialArrow I c)
       (λ c f, unit_category_arrow_eq _ _)
       (λ c h, ! InitialArrowUnique I c h)).

(** **** [BinCoproduct_reflection] *)

Section Coproduct.
Context {C : category} {a b : C} (P : BinCoproduct a b).

Let ins : make_catbinprod a b --> bindelta_functor C P :=
  catbinprodmor (BinCoproductIn1 P) (BinCoproductIn2 P).

Lemma BinCoproduct_reflection_beta (c : C)
    (fg : make_catbinprod a b --> bindelta_functor C c) :
  ins · #(bindelta_functor C) (BinCoproductArrow P (pr1 fg) (pr2 fg)) = fg.
Proof.
apply: pathsdirprod.
- exact: BinCoproductIn1Commutes.
- exact: BinCoproductIn2Commutes.
Qed.

Lemma BinCoproduct_reflection_eta (c : C) (h : P --> c) :
  BinCoproductArrow P (BinCoproductIn1 P · h) (BinCoproductIn2 P · h) = h.
Proof. exact: (! BinCoproductArrowEta _ _ _ _ _ h). Qed.

Definition BinCoproduct_reflection : reflection (make_catbinprod a b) (bindelta_functor C) :=
  make_reflection' (BinCoproductObject P) ins
    (make_is_reflection_from_equations _ ins
       (λ c fg, BinCoproductArrow P (pr1 fg) (pr2 fg))
       BinCoproduct_reflection_beta
       BinCoproduct_reflection_eta).

End Coproduct.

(** **** [book_reflection_along_iso] *)

Lemma book_reflection_along_iso {C D : category} {F : C ⟶ D} {d : D}
    (u : reflection d F) {c' : C} (h : z_iso (reflection_data_object u) c') :
  is_reflection (make_reflection_data c' (#F h ∘ u)).
Proof.
refine (make_is_reflection_from_equations c' (#F h ∘ u)
          (λ c'' f, inv_from_z_iso h · reflection_arrow u (make_reflection_data c'' f)) _ _).
- move=> c'' f.
  rewrite functor_comp !assoc -(assoc u) -functor_comp z_iso_inv_after_z_iso functor_id.
  rewrite id_right.
  exact: (! reflection_arrow_commutes u (make_reflection_data c'' f)).
- move=> c'' g.
  have e : reflection_arrow u (make_reflection_data c'' (#F g ∘ (#F h ∘ u))) = h · g.
  { apply: pathsinv0; apply: reflection_arrow_unique.
    by rewrite /= functor_comp assoc. }
  by rewrite e assoc z_iso_after_z_iso_inv id_left.
Qed.

(** **** [is_reflection_isweq] *)

Lemma is_reflection_isweq {C D : category} {G : C ⟶ D} {d : D} (u : reflection d G)
    (c : C) :
  isweq (λ h : reflection_data_object u --> c, #G h ∘ u).
Proof.
refine (isweq_iso _
          (λ f : d --> G c,
             (reflection_arrow u (make_reflection_data c f) : reflection_data_object u --> c))
          _ _).
- move=> h; exact: (book_reflection_eta u h).
- move=> f; exact: (book_reflection_beta u f).
Qed.

(** **** [isweq_is_reflection] *)

Lemma isweq_is_reflection {C D : category} {G : C ⟶ D} {d : D} (cd : C) (u : d --> G cd)
    (H : ∏ c : C, isweq (λ h : cd --> c, #G h ∘ u)) :
  is_reflection (make_reflection_data cd u).
Proof.
refine (make_is_reflection_from_equations cd u (λ c, invmap (make_weq _ (H c))) _ _).
- move=> c f; exact: (homotweqinvweq (make_weq _ (H c)) f).
- move=> c h; exact: (homotinvweqweq (make_weq _ (H c)) h).
Qed.

(** **** [book_φ_adj_inv_after_φ_adj] *)

Lemma book_φ_adj_inv_after_φ_adj {C D : category} {F : C ⟶ D} {G : D ⟶ C}
    (H : are_adjoints F G) {a : C} {b : D} (f : F a --> b) :
  φ_adj_inv H (φ_adj H f) = f.
Proof.
rewrite /φ_adj /φ_adj_inv functor_comp assoc'.
etrans. { apply: maponpaths; exact: (nat_trans_ax (counit_from_are_adjoints H) _ _ f). }
by rewrite /= assoc (triangle_id_left_ad H) id_left.
Qed.

(** **** [isaprop_is_left_adjoint_of_univalent] *)

Lemma isaprop_is_left_adjoint_of_univalent {C D : category} (HC : is_univalent C)
    (F : C ⟶ D) :
  isaprop (is_left_adjoint F).
Proof.
apply: (isofhlevelweqb 1 (right_adjoint_weq_coreflections F)).
by apply: impred => d; exact: isaprop_coreflection.
Qed.

(** **** [functor_to_unit_right_adjoint_Terminal] *)

Definition functor_to_unit_right_adjoint_Terminal {C : category}
    (H : is_left_adjoint (functor_to_unit C)) : Terminal C.
Proof.
set v := right_adjoint_to_coreflection H tt.
use (make_Terminal (coreflection_data_object v)).
move=> c.
refine (iscontrweqf (weqpr1 _ _)
          (coreflection_is_coreflection v
             (make_coreflection_data (F := functor_to_unit C) (d := (tt : unit_category)) c
                (idpath tt)))).
move=> g; exact: (isapropifcontr (isapropunit _ _) _ _).
Defined.

(** **** [HSET_exp_mor] *)

Lemma HSET_exp_mor (X Y Y' : hSet) (g : HSET⟦Y, Y'⟧)
    (f : pr1hSet (exp (Exponentials_HSET X) Y)) (x : X) :
  exp_mor (Exponentials_HSET X) g f x = g (f x).
Proof. by rewrite book_exp_mor. Qed.
