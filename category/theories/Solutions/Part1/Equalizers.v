(** * Solutions to the exercises of [Part1/Equalizers.v]

    Each exercise is proved under its own name.  This file is a different
    module from the chapter, so the names do not clash with the
    chapter's admitted statements, which they shadow. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.opp_precat.
Require Import UniMath.CategoryTheory.Monics.
Require Import UniMath.CategoryTheory.Epis.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Limits.Equalizers.
Require Import UniMath.CategoryTheory.Limits.Coequalizers.
Require Import UniMath.CategoryTheory.Limits.Pullbacks.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import CTS.Prelude.
Require Import CTS.Part1.Equalizers.

Local Open Scope cat.

(** ** [identity_isEqualizer] *)

Lemma identity_isEqualizer {C : category} {a b : C} (f : a --> b) :
  isEqualizer f f (identity a) (idpath _).
Proof.
move=> c h Hh.
use (unique_exists h).
- exact: id_right.
- by move=> k; exact: homset_property.
- by move=> k Hk; rewrite -Hk id_right.
Qed.

(** ** [isCoequalizer_isEpi] *)

Lemma isCoequalizer_isEpi {C : category} {a b e : C} {f g : a --> b} {i : b --> e}
  {H : f · i = g · i} (E : isCoequalizer f g i H) : isEpi i.
Proof. exact: (@isEqualizer_isMonic (op_cat C) e b a f g i H E). Qed.

(** ** [HSET_equalizer_point] *)

Lemma HSET_equalizer_point_eq {X Y : hSet} {f g : HSET⟦X, Y⟧} (x : X) (Hx : f x = g x) :
  ((λ _ : unitset, x) : HSET⟦unitset, X⟧) · f = ((λ _ : unitset, x) : HSET⟦unitset, X⟧) · g.
Proof. by apply: funextsec => u; exact: Hx. Qed.

Definition HSET_equalizer_point {X Y e : hSet} {f g : HSET⟦X, Y⟧} {i : HSET⟦e, X⟧}
  {H : i · f = i · g} (E : isEqualizer f g i H) (x : X) (Hx : f x = g x) :
  ∑ y : e, i y = x :=
  pr1 (iscontrpr1 (E unitset _ (HSET_equalizer_point_eq x Hx))) tt
  ,, eqtohomot (pr2 (iscontrpr1 (E unitset _ (HSET_equalizer_point_eq x Hx)))) tt.

(** ** [fibred_product_isPullback] *)

Lemma fibred_product_isPullback {A B C' : hSet} (f : HSET⟦B, A⟧) (g : HSET⟦C', A⟧) :
  isPullback (fibred_product_sqr f g).
Proof.
move=> W h k Hhk.
use (unique_exists ((λ w, ((h w ,, k w) ,, eqtohomot Hhk w)) : HSET⟦W, fibred_product f g⟧)).
- by split.
- by move=> u; apply: isapropdirprod; exact: homset_property.
- move=> u [Hu1 Hu2]; apply: funextsec => w.
  apply: subtypePath; first by move=> xy; exact: setproperty.
  exact: (pathsdirprod (eqtohomot Hu1 w) (eqtohomot Hu2 w)).
Qed.

(** ** [pullback_isMonic] *)

Lemma pullback_isMonic {C : category} {a b c d : C} {f : b --> a} {g : c --> a}
  {p : d --> b} {q : d --> c} {H : p · f = q · g} (P : isPullback H) :
  isMonic g → isMonic p.
Proof.
move=> g_mono e u v Hu.
apply: (MorphismsIntoPullbackEqual P _ _ _ Hu).
apply: g_mono.
by rewrite !assoc' -H !assoc Hu.
Qed.

(** ** [isMonic_kernel_pair] *)

Lemma isMonic_kernel_pair {C : category} {a b : C} (f : a --> b) :
  isMonic f → isPullback (idpath (identity a · f)).
Proof.
move=> f_mono c h k Hhk.
have hk : h = k := f_mono _ _ _ Hhk.
use (unique_exists h).
- by split; rewrite id_right.
- by move=> u; apply: isapropdirprod; exact: homset_property.
- by move=> u [Hu _]; rewrite -Hu id_right.
Qed.

(** ** [book_equalizer_from_pullback] *)

Section BookEqualizer.
Context {C : category} {a b : C} (f g : a --> b) (P : BinProduct C b a).
Context (Pb : Pullback (BinProductArrow C P f (identity a))
                       (BinProductArrow C P g (identity a))).

(** A helper: the two projections of [Pb] are equal. *)
Lemma book_pullback_projections_eq : PullbackPr1 Pb = PullbackPr2 Pb.
Proof.
have e := maponpaths (λ u, u · BinProductPr2 C P) (PullbackSqrCommutes Pb).
by rewrite /= !assoc' !BinProductPr2Commutes !id_right in e.
Qed.

Lemma book_equalizer_from_pullback_eq : PullbackPr1 Pb · f = PullbackPr1 Pb · g.
Proof.
have e := maponpaths (λ u, u · BinProductPr1 C P) (PullbackSqrCommutes Pb).
rewrite /= !assoc' !BinProductPr1Commutes in e.
by rewrite {2}book_pullback_projections_eq.
Qed.

Lemma book_equalizer_from_pullback :
  isEqualizer f g (PullbackPr1 Pb) book_equalizer_from_pullback_eq.
Proof.
move=> w h Hh.
have Hpb : h · BinProductArrow C P f (identity a) = h · BinProductArrow C P g (identity a).
{ by rewrite !precompWithBinProductArrow Hh. }
use (unique_exists (PullbackArrow Pb w h h Hpb)).
- exact: PullbackArrow_PullbackPr1.
- by move=> u; exact: homset_property.
- move=> u Hu; apply: PullbackArrowUnique'; first exact: Hu.
  by rewrite -book_pullback_projections_eq.
Qed.

End BookEqualizer.
