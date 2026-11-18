(** * Solutions to the exercises of [Part1/Algebras.v] *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Core.Univalence.
Require Import UniMath.CategoryTheory.PrecategoryBinProduct.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.FunctorAlgebras.
Require Import UniMath.CategoryTheory.CommaCategories.
Require Import UniMath.CategoryTheory.coslicecat.
Require Import UniMath.CategoryTheory.Categories.StandardCategories.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import CTS.Prelude.
Require Import CTS.Part1.Algebras.

Local Open Scope cat.

Module AlgebrasSolutions.

Lemma is_algebra_mor_comp {C : category} {F : C ⟶ C} {X Y Z : algebra_ob F}
    (f : alg_carrier F X --> alg_carrier F Y) (g : alg_carrier F Y --> alg_carrier F Z) :
  is_algebra_mor F X Y f → is_algebra_mor F Y Z g → is_algebra_mor F X Z (f · g).
Proof.
move=> ef eg.
by rewrite /is_algebra_mor functor_comp assoc ef -!assoc eg.
Qed.

(** Insert [identity = # F (inv · f)] in front of [alg_map Y], use the
    square of [f] backwards, and cancel [f · inv]. *)
Lemma is_algebra_mor_inv {C : category} {F : C ⟶ C} {X Y : algebra_ob F}
    (f : z_iso (alg_carrier F X) (alg_carrier F Y)) :
  is_algebra_mor F X Y f → is_algebra_mor F Y X (inv_from_z_iso f).
Proof.
move=> e; rewrite /is_algebra_mor.
rewrite -(id_left (alg_map F Y)) -(functor_id F) -(z_iso_after_z_iso_inv f).
rewrite functor_comp -(assoc (# F (inv_from_z_iso f))) -e -!assoc.
by rewrite z_iso_inv_after_z_iso id_right.
Qed.

Lemma double_is_fold :
  ∑ (z : natset) (s : natset → natset),
    ∏ n : nat, nat_fold (make_algebra_from_operations natset z s) n = n + n.
Proof.
exists 0, (λ m, S (S m)) => n.
elim: n => [|n IH] //=.
by rewrite IH plus_n_Sm.
Qed.

Lemma nat_pred_S (n : nat) : nat_pred (S n) = ii2 n.
Proof.
have e := toforallpaths _ _ _ (pr2 (pr2 nat_lambek)) n.
exact: (maponpaths ii2 e).
Qed.

Section CosliceAsComma.
Context (C : category) (a : C).

Definition coslice_to_comma_ob (f : coslice_cat C a)
  : comma (const_at C a) (functor_identity C) :=
  ((tt : unit_category) ,, pr1 f) ,, pr2 f.

Lemma coslice_to_comma_mor_eq {f g : coslice_cat C a} (h : f --> g) :
  pr2 f · # (functor_identity C) (pr1 h)
  = # (const_at C a) (identity (tt : unit_category)) · pr2 g.
Proof. by rewrite id_left; exact: (pr2 h). Qed.

Definition coslice_to_comma_data
  : functor_data (coslice_cat C a) (comma (const_at C a) (functor_identity C)) :=
  make_functor_data (C := coslice_cat C a) (C' := comma (const_at C a) (functor_identity C))
    coslice_to_comma_ob
    (λ f g h, (identity (tt : unit_category) ,, pr1 h) ,, coslice_to_comma_mor_eq h).

Lemma coslice_to_comma_is_functor : is_functor coslice_to_comma_data.
Proof.
split.
- move=> f; apply: subtypePath; first by move=> ?; exact: homset_property.
  exact: idpath.
- move=> f g k h1 h2; apply: subtypePath; first by move=> ?; exact: homset_property.
  exact: idpath.
Qed.

End CosliceAsComma.

Definition coslice_to_comma (C : category) (a : C)
  : coslice_cat C a ⟶ comma (const_at C a) (functor_identity C) :=
  make_functor (coslice_to_comma_data C a) (coslice_to_comma_is_functor C a).

(** The terminal graph: one node, one loop. *)

Definition terminal_graph : graph_category :=
  tpair (λ x : category_binproduct HSET HSET, HSET⟦pr1 x, setdirprod (pr2 x) (pr2 x)⟧)
    ((unitset : HSET) ,, (unitset : HSET)) (λ _, tt ,, tt).

Definition to_terminal_graph (G : graph_category) : G --> terminal_graph.
Proof.
exists ((λ _, tt) ,, (λ _, tt)).
by apply: funextfun.
Defined.

Lemma to_terminal_graph_unique (G : graph_category) (k : G --> terminal_graph) :
  k = to_terminal_graph G.
Proof.
apply: subtypePath; first by move=> ?; exact: homset_property.
apply: pathsdirprod; apply: funextfun => x; exact: proofirrelevance _ isapropunit _ _.
Qed.

Definition graph_Terminal : Terminal graph_category :=
  make_Terminal terminal_graph
    (λ G, make_iscontr (to_terminal_graph G) (to_terminal_graph_unique G)).

End AlgebrasSolutions.
