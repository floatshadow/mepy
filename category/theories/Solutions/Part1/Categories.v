(** * Solutions to the exercises of [Part1/Categories]

    Each exercise is proved under the same name; this module is
    [CTS.Solutions.Part1.Categories], so the names do not clash with the
    chapter's. *)

Require Import UniMath.Algebra.Monoids.
Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Univalence.
Require Import UniMath.CategoryTheory.opp_precat.
Require Import UniMath.CategoryTheory.PrecategoryBinProduct.
Require Import UniMath.CategoryTheory.slicecat.
Require Import UniMath.CategoryTheory.Subcategory.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.PreorderCategory.Core.
Require Import UniMath.CategoryTheory.Categories.Rel.
Require Import CTS.Prelude.
Require Import CTS.Part1.Categories.

Local Open Scope cat.

Lemma arrow_rel_ispreorder (C : category) : ispreorder (arrow_rel C).
Proof.
split.
- move=> a b c; exact: (hinhfun2 (λ f g, f · g)).
- move=> a; exact: (hinhpr (identity a)).
Qed.

Lemma endomorphisms_ismonoidop {C : category} (a : C) :
  @ismonoidop (homset a a) (λ f g, f · g).
Proof.
split.
- move=> f g h; exact: assoc'.
- exists (identity a); split => f; [exact: id_left | exact: id_right].
Qed.

Lemma square_paste_vertical {C : category} {a b a' b' a'' b'' : C}
  (f : a --> b) (f' : a' --> b') (f'' : a'' --> b'')
  (h : a --> a') (k : b --> b') (h' : a' --> a'') (k' : b' --> b'')
  (sq1 : f · k = h · f') (sq2 : f' · k' = h' · f'') :
  f · (k · k') = (h · h') · f''.
Proof. by rewrite assoc sq1 assoc' sq2 assoc. Qed.

Definition op_cat_binproduct (C D : category) :
  op_cat (category_binproduct C D) = category_binproduct (op_cat C) (op_cat D) :=
  category_eq (op_cat (category_binproduct C D))
    (category_binproduct (op_cat C) (op_cat D)) (idpath _).

Lemma injections_is_sub_precategory :
  is_sub_precategory (C := HSET) (λ X, htrue) (λ X Y (f : HSET⟦X, Y⟧), isInjectiveFunction f).
Proof.
split.
- by move=> X _ x x' e.
- move=> X Y Z f g hf hg x x' e.
  by apply: hf; apply: hg.
Qed.

Lemma slice_HSET_mor_condition {A : hSet} {g g' : slice_cat HSET A}
  (h : HSET⟦pr1 g, pr1 g'⟧) (e : ∏ b, pr2 g' (h b) = pr2 g b) :
  pr2 g = h · pr2 g'.
Proof. by apply: funextfun => b; exact: (! e b). Qed.

Definition section_to_fibres {A : hSet} {g : slice_cat HSET A}
  (s : ∑ s : HSET⟦A, pr1 g⟧, s · pr2 g = @identity HSET A) : ∏ a : A, hfiber (pr2 g) a :=
  λ a, (pr1 s a ,, eqtohomot (pr2 s) a).

Lemma graph_compose {X Y Z : hSet} (f : X → Y) (g : Y → Z) :
  function_to_bin_hrel (λ x, g (f x)) =
  (function_to_bin_hrel f : REL⟦X, Y⟧) · function_to_bin_hrel g.
Proof.
apply: funextsec => x; apply: funextsec => z.
apply: hPropUnivalence.
- move=> e; apply: hinhpr.
  by exists (f x); split; [exact: idpath | exact: e].
- move=> p.
  apply: (squash_to_prop p (setproperty Z _ _)) => -[y [e1 e2]].
  exact: (maponpaths g e1 @ e2).
Qed.

Lemma two_antisymm : isantisymm two_rel.
Proof. move=> [] [] f g //; solve [case: f | case: g]. Qed.

Lemma two_category_is_univalent : is_univalent two_category.
Proof.
have H := pr2 (po_category_is_univalent_iff_is_antisymm isasetbool
                 (make_po two_rel (two_trans ,, two_refl))) two_antisymm.
exact: (transportf is_univalent
          (! preorder_category_is_po_category bool two_rel two_refl two_trans) H).
Qed.

Section CosliceSolution.
Context (C : category) (a : C).

Lemma coslice_mor_eq {f g : coslice_ob_mor C a} (h h' : f --> g) : pr1 h = pr1 h' → h = h'.
Proof.
move=> e; apply: subtypePath; [move=> k; exact: homset_property | exact: e].
Qed.

Lemma coslice_is_precategory : is_precategory (coslice_data C a).
Proof.
apply: make_is_precategory_one_assoc => [f g h | f g h | f g k l h h' h''];
  apply: coslice_mor_eq; [exact: id_left | exact: id_right | exact: assoc].
Qed.

Lemma coslice_has_homsets : has_homsets (coslice_ob_mor C a).
Proof.
move=> f g; apply: isaset_total2; first exact: homset_property.
by move=> h; apply: isasetaprop; exact: homset_property.
Qed.

End CosliceSolution.
