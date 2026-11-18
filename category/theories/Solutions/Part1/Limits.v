(** * Solutions to the exercises of [Part1/Limits.v]

    Each exercise is proved under its own name, in this separate module;
    the solutions shadow the chapter's admitted statements. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Limits.Graphs.Limits.
Require Import UniMath.CategoryTheory.covyoneda.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require UniMath.CategoryTheory.Limits.Graphs.Terminal.
Require UniMath.CategoryTheory.Limits.Graphs.BinProducts.
Require Import CTS.Prelude.
Require Import CTS.Part1.Limits.

Local Open Scope cat.

(** ** [isBinProduct_isLimCone] *)

Lemma isBinProduct_isLimCone {C : category} {a b p : C} (p1 : p --> a) (p2 : p --> b) :
  isBinProduct C a b p p1 p2 →
  isLimCone (Graphs.BinProducts.binproduct_diagram C a b) p (Graphs.BinProducts.ProdCone C p1 p2).
Proof.
move=> P x s.
set Ps := P x (coneOut s true) (coneOut s false).
use (unique_exists (pr1 (iscontrpr1 Ps))).
- by case; [exact: (pr1 (pr2 (iscontrpr1 Ps))) | exact: (pr2 (pr2 (iscontrpr1 Ps)))].
- by move=> u; exact: isaprop_is_cone_mor.
- move=> u Hu.
  exact: (maponpaths pr1 (iscontr_uniqueness Ps (u ,, (Hu true ,, Hu false)))).
Qed.

Lemma isLimCone_isBinProduct {C : category} {a b p : C} (p1 : p --> a) (p2 : p --> b) :
  isLimCone (Graphs.BinProducts.binproduct_diagram C a b) p (Graphs.BinProducts.ProdCone C p1 p2)
  → isBinProduct C a b p p1 p2.
Proof.
move=> L x h k.
set Ls := L x (Graphs.BinProducts.ProdCone C h k).
use (unique_exists (pr1 (iscontrpr1 Ls))).
- exact: (pr2 (iscontrpr1 Ls) true ,, pr2 (iscontrpr1 Ls) false).
- by move=> u; apply: isapropdirprod; exact: homset_property.
- move=> u [e1 e2].
  have Hu : is_cone_mor (Graphs.BinProducts.ProdCone C h k)
              (Graphs.BinProducts.ProdCone C p1 p2) u by case.
  exact: (maponpaths pr1 (iscontr_uniqueness Ls (u ,, Hu))).
Qed.

(** ** [isTerminal_isLimCone_empty] *)

Lemma isTerminal_isLimCone_empty {C : category} (t : C) :
  isTerminal C t → isLimCone (@Graphs.Terminal.termDiagram C) t (Graphs.Terminal.termCone t).
Proof.
move=> T x s.
use (unique_exists (iscontrpr1 (T x))).
- by case.
- by move=> u; exact: isaprop_is_cone_mor.
- by move=> u _; exact: (iscontr_uniqueness (T x) u).
Qed.

(** ** [lim_z_iso] *)

Lemma lim_z_iso_inverses {C : category} {g : graph} {d : diagram g C} (L L' : LimCone d) :
  is_inverse_in_precat (limArrow L' _ (limCone L)) (limArrow L _ (limCone L')).
Proof.
split.
- apply: pathsinv0; apply: lim_endo_is_identity => u.
  by rewrite assoc' !limArrowCommutes.
- apply: pathsinv0; apply: lim_endo_is_identity => u.
  by rewrite assoc' !limArrowCommutes.
Qed.

Definition lim_z_iso {C : category} {g : graph} {d : diagram g C} (L L' : LimCone d) :
  z_iso (lim L) (lim L') :=
  make_z_iso (limArrow L' _ (limCone L)) (limArrow L _ (limCone L')) (lim_z_iso_inverses L L').

(** ** [precomp_limArrow] *)

Lemma precomp_limArrow {C : category} {g : graph} {d : diagram g C} (L : LimCone d)
  {c x : C} (s : cone d c) (k : x --> c) :
  k · limArrow L c s = limArrow L x (make_cone _ (Cone_precompose s x k)).
Proof. by apply: limArrowUnique => v; rewrite assoc' limArrowCommutes. Qed.

(** ** [identity_preserves_limit] *)

Lemma identity_preserves_limit {C : category} {g : graph} (d : diagram g C) (L : C)
  (t : cone d L) :
  preserves_limit (functor_identity C) d L t.
Proof. by move=> H. Qed.

(** ** [composite_preserves_limit] *)

Lemma composite_preserves_limit {A B C : category} (F : A ⟶ B) (G : B ⟶ C) {g : graph}
  (d : diagram g A) (L : A) (t : cone d L) :
  preserves_limit F d L t →
  preserves_limit G (mapdiagram F d) (F L) (mapcone F d t) →
  preserves_limit (functor_composite F G) d L t.
Proof. by move=> HF HG HL; exact: (HG (HF HL)). Qed.

(** ** [hom_functor_preserves_limit] *)

Lemma hom_functor_preserves_limit {C : category} (c : C) {g : graph} (d : diagram g C)
  (L : C) (t : cone d L) :
  preserves_limit (covyoneda_objects C c) d L t.
Proof.
move=> HL X s.
pose cx := λ x : pr1hSet X,
  make_cone (d := d) (λ v, coneOut s v x) (λ u v e, eqtohomot (coneOutCommutes s u v e) x).
use (unique_exists ((λ x, pr1 (iscontrpr1 (HL c (cx x)))) : HSET⟦X, covyoneda_objects C c L⟧)).
- by move=> v; apply: funextsec => x; exact: (pr2 (iscontrpr1 (HL c (cx x))) v).
- by move=> u; apply: impred => v; exact: homset_property.
- move=> u Hu; apply: funextsec => x.
  have Hux : is_cone_mor (cx x) t (u x) by move=> v; exact: (eqtohomot (Hu v) x).
  exact: (maponpaths pr1 (iscontr_uniqueness (HL c (cx x)) (u x ,, Hux))).
Qed.
