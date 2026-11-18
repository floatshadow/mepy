(** * Solutions to the exercises of [Part1/Monads.v] *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.NaturalTransformations.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Monads.Monads.
Require Import UniMath.CategoryTheory.Monads.KleisliCategory.
Require Import UniMath.CategoryTheory.Monads.MonadAlgebras.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.Algebra.Monoids.
Require Import CTS.Prelude.
Require Import CTS.Part1.Monads.

Local Open Scope cat.

Module MonadsSolutions.

(** Each law is one monoid law, after the definitions are unfolded. *)
Lemma writer_laws (M : monoid) (X : hSet) :
  (∏ p : setdirprod M X, writer_mu M X (writer_eta M (setdirprod M X) p) = p)
  × (∏ (m : M) (x : X), writer_mu M X (m ,, writer_eta M X x) = (m ,, x))
  × (∏ (m n k : M) (x : X),
       writer_mu M X (writer_mu M (setdirprod M X) (m ,, n ,, k ,, x))
       = writer_mu M X (m ,, writer_mu M X (n ,, k ,, x))).
Proof.
split; [|split].
- by move=> -[m x]; rewrite /writer_mu /= lunax.
- by move=> m x; rewrite /writer_mu /= runax.
- by move=> m n k x; rewrite /writer_mu /= assocax.
Qed.

Section WriterMonad.
Context (M : monoid).

Definition writer_functor_data : functor_data HSET HSET :=
  make_functor_data (C := HSET) (C' := HSET) (λ X, setdirprod M X)
    (λ X Y f p, pr1 p ,, f (pr2 p)).

(** Both functor laws hold by computation (pairs have a definitional
    η-rule). *)
Lemma writer_is_functor : is_functor writer_functor_data.
Proof. by split. Qed.

Definition writer_functor : HSET ⟶ HSET := make_functor writer_functor_data writer_is_functor.

Definition writer_eta_nat : functor_identity HSET ⟹ writer_functor :=
  make_nat_trans (functor_identity HSET) writer_functor (λ X, writer_eta M X)
    (λ X Y f, idpath _).

Definition writer_mu_nat : writer_functor ∙ writer_functor ⟹ writer_functor :=
  make_nat_trans (writer_functor ∙ writer_functor) writer_functor (λ X, writer_mu M X)
    (λ X Y f, idpath _).

Lemma writer_left_unit (X : hSet) :
  writer_mu_nat X ∘ writer_eta_nat (writer_functor X) = identity _.
Proof. by apply: funextfun => p; exact: (pr1 (writer_laws M X) p). Qed.

Lemma writer_right_unit (X : hSet) :
  writer_mu_nat X ∘ # writer_functor (writer_eta_nat X) = identity _.
Proof. by apply: funextfun => p; exact: (pr12 (writer_laws M X) (pr1 p) (pr2 p)). Qed.

Lemma writer_assoc (X : hSet) :
  writer_mu_nat X ∘ writer_mu_nat (writer_functor X)
  = writer_mu_nat X ∘ # writer_functor (writer_mu_nat X).
Proof.
apply: funextfun => p.
exact: (pr22 (writer_laws M X) (pr1 p) (pr12 p) (pr122 p) (pr222 p)).
Qed.

End WriterMonad.

Definition writer_monad (M : monoid) : Monad HSET :=
  make_Monad_from_laws (writer_functor M) (writer_mu_nat M) (writer_eta_nat M)
    (writer_left_unit M) (writer_right_unit M) (writer_assoc M).

Lemma free_algebra_laws {C : category} (T : Monad C) (c : C) :
  Algebra_laws T (tpair (λ x : C, T x --> x) (T c) (μ T c)).
Proof. by split; [exact: Monad_law1 | exact: (! Monad_law3 c)]. Qed.

(** The inverse is [η T (T a)]; one composite is the identity by the left
    unit law, the other because the category is thin. *)
Lemma thin_monad_mu_is_z_iso {C : category} (thin : ∏ (a b : C) (f g : a --> b), f = g)
    (T : Monad C) (a : C) :
  is_z_isomorphism (μ T a).
Proof.
exists (η T (T a)).
by split; [exact: thin | exact: Monad_law1].
Qed.

Lemma kleisli_pure_comp {C : category} (T : Monad C) {a b c : C}
    (f : C⟦a, b⟧) (g : C⟦b, c⟧) :
  @compose (Kleisli_cat_monad T) a b c (f · η T b) (g · η T c) = (f · g) · η T c.
Proof.
change ((f · η T b) · bind (g · η T c) = (f · g) · η T c).
by rewrite -assoc η_bind assoc.
Qed.

Lemma book_bind_assoc {C : category} {T : Monad C} {a b c : C}
    (f : C⟦a, T b⟧) (g : C⟦b, T c⟧) :
  bind f · bind g = bind (f · bind g).
Proof.
rewrite /bind !functor_comp -!assoc.
apply: maponpaths.
rewrite Monad_law3 assoc -(nat_trans_ax (μ T) _ _ g).
by rewrite -assoc.
Qed.

End MonadsSolutions.
