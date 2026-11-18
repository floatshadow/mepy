(** * Solutions to the exercises of [Part1/Morphisms]

    Each exercise is proved under the same name; this module is
    [CTS.Solutions.Part1.Morphisms], so the names do not clash with the
    chapter's. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.Monics.
Require Import UniMath.CategoryTheory.Epis.
Require Import UniMath.CategoryTheory.SplitMonicsAndEpis.
Require Import UniMath.CategoryTheory.IdempotentsAndSplitting.Retracts.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Subobjects.
Require Import CTS.Prelude.
Require Import CTS.Part1.Morphisms.

Local Open Scope cat.

Lemma z_iso_is_principal {C : category} {a b : C} (h : z_iso a b) : is_principal h.
Proof.
move=> f; apply: hinhpr; exists (f · inv_from_z_iso h).
by rewrite assoc' z_iso_after_z_iso_inv id_right.
Qed.

Lemma isMonic_comp_book {C : category} {a b c : C} (f : a --> b) (g : b --> c) :
  isMonic f → isMonic g → isMonic (f · g).
Proof.
move=> hf hg x u v e.
by apply: hf; apply: hg; rewrite !assoc' e.
Qed.

Lemma split_monic_isEpi_is_z_iso {C : category} {a b : C} (m : a --> b) :
  is_split_monic m → isEpi m → is_z_isomorphism m.
Proof.
move=> [r er] hm.
exists r; split; first exact: er.
by apply: hm; rewrite assoc er id_left id_right.
Qed.

Lemma split_monic_not_always_iso :
  (∏ (C : category) (a b : C) (m : a --> b), is_split_monic m → is_z_isomorphism m) → ∅.
Proof.
move=> H.
have hm : @is_split_monic HSET unitset boolset (λ _, true).
{ by exists (λ _, tt); apply: funextfun; case. }
case: (H HSET unitset boolset (λ _, true) hm) => g [_ eg].
apply: nopathstruetofalse; exact: (eqtohomot eg false).
Qed.

Definition retraction_weq_split_epi {C : category} (a b : C) :
  retraction a b ≃ @split_epi C b a.
Proof.
use weq_iso.
- exact: (λ r, retraction_retraction r ,, retraction_section r ,, retraction_is_retraction r).
- exact: (λ f, pr12 f ,, pr1 f ,, pr22 f).
- move=> r; exact: idpath.
- move=> f; exact: idpath.
Defined.

Lemma ret_mor_condition {C : category} {b : C} (e e' : idempotent b) (k : b --> b) :
  k = e · k · e' <-> (e · k = k × k · e' = k)%type.
Proof.
split.
- move=> ek; split; [exact: idempotent_absorb_left ek | exact: idempotent_absorb_right ek].
- by move=> [el er]; rewrite el er.
Qed.

Lemma hsubtype_incl_isMonic (A : hSet) (P : hsubtype A) :
  @isMonic HSET (carrier_subset P) A (pr1carrier P).
Proof.
apply: HSET_injective_isMonic => x x' e.
by apply: subtypePath; [move=> y; exact: propproperty | exact: e].
Qed.

Definition subobject_z_iso_from_factorizations {C : category} {c : C}
  (S T : Subobjectscategory c)
  (h : Subobject_dom S --> Subobject_dom T) (h' : Subobject_dom T --> Subobject_dom S)
  (eh : Subobject_mor S = h · Subobject_mor T) (eh' : Subobject_mor T = h' · Subobject_mor S) :
  z_iso S T :=
  make_z_iso_in_Subobjectscategory h
    (h' ,, mutual_factorization_inverse h h' (Subobject_isM S) eh eh' ,,
           mutual_factorization_inverse h' h (Subobject_isM T) eh' eh)
    eh.

Section RetractionCategory.
Context (C : category).

(** Equality of retraction pairs, by destructing both pairs and path
    induction on the equations between their components.  The accessors do
    not unfold under [/=], so [change] states the equations in their
    reduced form. *)

Lemma retraction_eq {a b : C} (r r' : retraction a b) :
  retraction_section r = retraction_section r' →
  retraction_retraction r = retraction_retraction r' → r = r'.
Proof.
case: r => s [h p]; case: r' => s' [h' p'] es eh.
change (s = s') in es; change (h = h') in eh.
induction es; induction eh.
exact: (maponpaths (λ q : s · h = identity a, (s ,, h ,, q) : retraction a b)
          (proofirrelevance _ (homset_property C _ _ _ _) p p')).
Qed.

Lemma retraction_is_precategory : is_precategory (retraction_data C).
Proof.
apply: make_is_precategory_one_assoc => [a b r | a b r | a b c d r r' r''];
  apply: retraction_eq.
- exact: id_left.
- exact: id_right.
- exact: id_right.
- exact: id_left.
- exact: assoc.
- exact: assoc'.
Qed.

Lemma retraction_has_homsets : has_homsets (retraction_ob_mor C).
Proof. by move=> a b; exact: (isaset_retraction a b (homset_property C)). Qed.

End RetractionCategory.

(** The free category on two arrows [a --> b] and [b --> a], with arrows
    encoded by natural numbers. *)

Definition walk_cost (x y z : bool) : nat :=
  match x, y, z with true, false, true => 1 | false, true, false => 1 | _, _, _ => 0 end.

Definition walk_ob_mor : precategory_ob_mor := make_precategory_ob_mor bool (λ _ _, nat).

Definition walk_data : precategory_data :=
  make_precategory_data walk_ob_mor (λ _, 0) (λ x y z n m, n + m + walk_cost x y z).

Lemma walk_arith (n m k c1 c2 c3 c4 : nat) (e : c3 + c4 = c1 + c2) :
  n + (m + k + c3) + c4 = n + m + c1 + k + c2.
Proof.
have h1 : n + (m + k + c3) + c4 = n + m + k + (c3 + c4) by rewrite -!natplusassoc.
have h2 : n + m + c1 + k + c2 = n + m + k + (c1 + c2).
{ rewrite -!natplusassoc (natplusassoc (n + m) c1 k) (natpluscomm c1 k).
  by rewrite -natplusassoc. }
by rewrite h1 h2 e.
Qed.

Lemma walk_is_precategory : is_precategory walk_data.
Proof.
apply: make_is_precategory_one_assoc => [x y n | x y n | x y z w n m k].
- by move: n; case: x; case: y => n; exact: natplusr0.
- by move: n; case: x; case: y => n; exact: (natplusr0 (n + 0) @ natplusr0 n).
- by move: n m k; case: x; case: y; case: z; case: w => n m k; apply: walk_arith.
Qed.

Lemma walk_has_homsets : has_homsets walk_ob_mor.
Proof. by move=> x y; exact: isasetnat. Qed.

Definition walk_category : category :=
  make_category (make_precategory walk_data walk_is_precategory) walk_has_homsets.

Lemma walk_isMonic {x y : walk_category} (n : x --> y) : isMonic n.
Proof.
move=> d u v e.
apply: (natplusrcan _ _ n); exact: (natplusrcan _ _ _ e).
Qed.

Lemma walk_no_z_iso : @z_iso walk_category true false → ∅.
Proof.
case=> n [m [e1 _]].
exact: (negpathssx0 _ (! natpluscomm (n + m) 1 @ e1)).
Qed.

Definition monics_both_ways_not_iso :
  ∑ (C : category) (a b : C) (f : a --> b) (g : b --> a),
    (isMonic f × isMonic g × (z_iso a b → ∅))%type :=
  walk_category ,, true ,, false ,, 0 ,, 0 ,, walk_isMonic _ ,, walk_isMonic _ ,, walk_no_z_iso.
