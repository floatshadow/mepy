(** * Solutions to the exercises of [Part1/Resolutions.v] *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.NaturalTransformations.
Require Import UniMath.CategoryTheory.Adjunctions.Core.
Require Import UniMath.CategoryTheory.Monads.Monads.
Require Import UniMath.CategoryTheory.Monads.Comonads.
Require Import UniMath.CategoryTheory.Monads.MonadAlgebras.
Require Import UniMath.CategoryTheory.Monads.KleisliCategory.
Require Import CTS.Prelude.
Require Import CTS.Part1.Resolutions.

Local Open Scope cat.

(** **** [book_adjunction_monad_law2] *)

Lemma book_adjunction_monad_law2 {C D : category} {L : C ⟶ D} {R : D ⟶ C}
    (H : are_adjoints L R) (c : C) :
  μ (Monad_from_adjunction H) c ∘ #(Monad_from_adjunction H) (η (Monad_from_adjunction H) c)
  = identity _.
Proof. by rewrite /= -functor_comp (triangle_id_left_ad H) functor_id. Qed.

(** **** [book_adjunction_comonad_coassoc] *)

Lemma book_adjunction_comonad_coassoc {C D : category} {L : C ⟶ D} {R : D ⟶ C}
    (H : are_adjoints L R) (d : D) :
  δ (Comonad_from_adjunction H) d · #(Comonad_from_adjunction H) (δ (Comonad_from_adjunction H) d)
  = δ (Comonad_from_adjunction H) d · δ (Comonad_from_adjunction H) _.
Proof.
rewrite /= -!functor_comp; apply: maponpaths.
exact: (! nat_trans_ax (unit_from_are_adjoints H) _ _ (unit_from_are_adjoints H (R d))).
Qed.

(** **** [bind_as_transpose] *)

Lemma bind_as_transpose {C D : category} {L : C ⟶ D} {R : D ⟶ C} (H : are_adjoints L R)
    {c c' : C} (f : c --> Monad_from_adjunction H c') :
  bind (T := Monad_from_adjunction H) f = #R (φ_adj_inv H f).
Proof. by rewrite /φ_adj_inv functor_comp. Qed.

(** **** [kleisli_comparison_left] *)

Lemma kleisli_comparison_left {C D : category} {L : C ⟶ D} {R : D ⟶ C}
    (H : are_adjoints L R) {c c' : C} (f : c --> c') :
  #(kleisli_comparison H) (#(Left_Kleisli_functor (Monad_from_adjunction H)) f) = #L f.
Proof.
rewrite kleisli_comparison_on_arrows /= functor_comp assoc' (triangle_id_left_ad H).
exact: id_right.
Qed.

(** **** [em_comparison_kleisli_structure] *)

Lemma em_comparison_kleisli_structure {C : category} (T : Monad C) (c : C) :
  Alg_map _ (em_comparison (Kleisli_functors_are_adjoints T) c : Algebra _) = μ T c.
Proof. exact: (bind_identity (T := T) c). Qed.

(** **** [kleisli_to_em_fully_faithful] *)

Lemma kleisli_to_em_fully_faithful {C : category} (T : Monad C) :
  fully_faithful (kleisli_to_em T).
Proof.
move=> c c'.
refine (isweq_iso _
          (λ g : MonadAlg T ⟦free_Algebra T c, free_Algebra T c'⟧,
             (η T c · mor_from_Algebra_mor T g : C ⟦c, T c'⟧))
          _ _).
- move=> f; exact: (η_bind (T := T) f).
- move=> g; apply: (Algebra_mor_eq T).
  change (bind (T := T) (η T c · mor_from_Algebra_mor T g) = mor_from_Algebra_mor T g).
  rewrite /bind functor_comp assoc'.
  rewrite -(Algebra_mor_commutes T g) assoc.
  by rewrite (Monad_law2 (T := T)) id_left.
Qed.
