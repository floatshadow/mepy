(** * Solutions to the exercises of [Part1/Functors.v] *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.opp_precat.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Monics.
Require Import CTS.Prelude.
Require CTS.Part1.Functors.

Local Open Scope cat.

Module Solutions.

Import CTS.Part1.Functors.

Lemma contra_hom_is_functor {C : category} (b : C) : is_functor (contra_hom_functor_data b).
Proof.
split.
- by move=> a; apply: funextfun => f; exact: id_left.
- by move=> a a' a'' h h'; apply: funextfun => f; exact: assoc'.
Qed.

Lemma functor_preserves_is_inverse {C D : category} (F : C ⟶ D) {a b : C} (f : z_iso a b) :
  is_inverse_in_precat (#F f) (#F (inv_from_z_iso f)).
Proof.
split.
- by rewrite -functor_comp z_iso_inv_after_z_iso functor_id.
- by rewrite -functor_comp z_iso_after_z_iso_inv functor_id.
Qed.

Definition functor_preserves_z_iso {C D : category} (F : C ⟶ D) {a b : C} (f : z_iso a b) :
  z_iso (F a) (F b) :=
  make_z_iso _ _ (functor_preserves_is_inverse F f).

Lemma faithful_reflects_isMonic {C D : category} (F : C ⟶ D) (HF : faithful F)
    {a b : C} (f : a --> b) :
  isMonic (#F f) → isMonic f.
Proof.
move=> Hm c g h e.
apply: (book_faithful HF); apply: Hm.
by rewrite -!functor_comp e.
Qed.

Lemma faithful_composite {C D E : category} (F : C ⟶ D) (G : D ⟶ E) :
  faithful F → faithful G → faithful (F ∙ G).
Proof.
move=> HF HG; apply: faithful_from_injective => a b f g e.
by apply: (book_faithful HF); apply: (book_faithful HG).
Qed.

Lemma maybe_is_functor : is_functor maybe_functor_data.
Proof.
split.
- by move=> A; apply: funextfun => -[x | []].
- by move=> A B C' f g; apply: funextfun => -[x | []].
Qed.

Lemma powerset_is_functor : is_functor powerset_functor_data.
Proof.
split.
- move=> A; apply: funextfun => S; apply: funextsec => y.
  apply: hPropUnivalence.
  + apply: hinhuniv => -[x [Sx e]].
    by rewrite -e.
  + by move=> Sy; apply: hinhpr; exists y; split.
- move=> A B C' f g; apply: funextfun => S; apply: funextsec => z.
  apply: hPropUnivalence.
  + apply: hinhuniv => -[x [Sx e]].
    apply: hinhpr; exists (f x); split; last exact: e.
    by apply: hinhpr; exists x; split.
  + apply: hinhuniv => -[y [Hy e]].
    apply: (hinhuniv _ Hy) => -[x [Sx e']].
    apply: hinhpr; exists x; split; first exact: Sx.
    by rewrite -e -e'.
Qed.

End Solutions.
