(** * Solutions to the exercises of [Part1/Internal.v] *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.NaturalTransformations.
Require Import UniMath.CategoryTheory.opp_precat.
Require Import UniMath.CategoryTheory.Limits.Pullbacks.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import CTS.Prelude.
Require Import CTS.Part1.Internal.

Local Open Scope cat.

Module InternalSolutions.

Section Exercises.
Context {E : category} (PB : Pullbacks E).

(** [discrete_is_internal_functor] *)

Lemma discrete_is_internal_functor {a b : E} (u : a --> b) :
  is_internal_functor PB (c := discrete_internal_cat_data PB a)
    (d := discrete_internal_cat_data PB b) u u.
Proof.
refine (_ ,, _ ,, _ ,, _).
- by rewrite id_left id_right.
- by rewrite id_left id_right.
- by rewrite id_left id_right.
- by move=> e f g H H'; rewrite /int_compose !int_pair_pr1.
Qed.

(** [ext_nat_trans] *)

Lemma ext_nat_trans_subproof {c d : internal_cat PB} {F G : internal_functor PB c d}
  (α : internal_nat_trans PB F G) {e : E} (σ : e --> int_ob c) :
  (σ · pr1 α · int_dom d = σ · int_functor_ob PB F)
  × (σ · pr1 α · int_cod d = σ · int_functor_ob PB G).
Proof. by split; rewrite assoc' ?int_nat_trans_dom ?int_nat_trans_cod. Qed.

Definition ext_nat_trans_data {c d : internal_cat PB} {F G : internal_functor PB c d}
  (α : internal_nat_trans PB F G) (e : E) :
  nat_trans_data (ext_functor PB F e) (ext_functor PB G e) :=
  λ σ, σ · pr1 α ,, ext_nat_trans_subproof α σ.

Lemma ext_nat_trans_is_nat_trans {c d : internal_cat PB} {F G : internal_functor PB c d}
  (α : internal_nat_trans PB F G) (e : E) : is_nat_trans _ _ (ext_nat_trans_data α e).
Proof.
move=> σ τ h; apply: ext_mor_eq => /=.
have p1 : τ · pr1 α = pr1 h · int_cod c · pr1 α by rewrite (pr22 h).
have H : pr1 h · int_functor_mor PB F · int_cod d = pr1 h · int_cod c · pr1 α · int_dom d.
  by rewrite !assoc' int_functor_cod int_nat_trans_dom.
have H' : pr1 h · int_dom c · pr1 α · int_cod d = pr1 h · int_functor_mor PB G · int_dom d.
  by rewrite !assoc' int_functor_dom int_nat_trans_cod.
etrans; first exact: (int_compose_eq PB (idpath _) p1 _ H).
rewrite (int_nat_trans_natural PB α _ H H').
by apply: int_compose_eq => //; rewrite (pr12 h).
Qed.

Definition ext_nat_trans {c d : internal_cat PB} {F G : internal_functor PB c d}
  (α : internal_nat_trans PB F G) (e : E) : ext_functor PB F e ⟹ ext_functor PB G e :=
  make_nat_trans _ _ (ext_nat_trans_data α e) (ext_nat_trans_is_nat_trans α e).

(** [ext_reindex_comp_ob] *)

Lemma ext_reindex_comp_ob (c : internal_cat PB) {e e' e'' : E} (s : e' --> e)
  (s' : e'' --> e') (σ : ext_category PB c e) :
  ext_reindex PB c s' (ext_reindex PB c s σ) = ext_reindex PB c (s' · s) σ.
Proof. exact: assoc. Qed.

(** [ext_functor_reindex_mor] *)

Lemma ext_functor_reindex_mor {c d : internal_cat PB} (F : internal_functor PB c d)
  {e e' : E} (s : e' --> e) {σ τ : ext_category PB c e} (f : σ --> τ) :
  pr1 (# (ext_functor PB F e') (# (ext_reindex PB c s) f))
  = pr1 (# (ext_reindex PB d s) (# (ext_functor PB F e) f)).
Proof. exact: assoc'. Qed.

(** [book_internal_functor_comp] *)

Definition int_functor_pairs {c d : internal_cat_data PB} (F : internal_functor PB c d) :
  int_pairs PB c --> int_pairs PB d :=
  int_pair PB _ _ (int_functor_mor_subproof PB F _ _ (PullbackSqrCommutes (int_pairs PB c))).

Lemma book_internal_functor_comp {c d : internal_cat_data PB} (F : internal_functor PB c d) :
  int_comp PB c · int_functor_mor PB F = int_functor_pairs F · int_comp PB d.
Proof.
have e1 : int_pair PB _ _ (PullbackSqrCommutes (int_pairs PB c)) = identity _.
  by symmetry; apply: int_pair_unique; rewrite id_left.
have e2 : int_comp PB c
          = int_compose PB _ _ (PullbackSqrCommutes (int_pairs PB c)).
  by rewrite /int_compose e1 id_left.
by rewrite e2 (int_functor_comp PB F _ _ _
               (int_functor_mor_subproof PB F _ _ (PullbackSqrCommutes (int_pairs PB c)))).
Qed.

(** [terminal_is_internal_presheaf] *)

Definition terminal_internal_presheaf_data (c : internal_cat PB) :
  internal_presheaf_data PB c :=
  make_internal_presheaf_data PB (identity (int_ob c)) (PullbackPr2 _ · int_dom c).

Lemma terminal_action (c : internal_cat PB) {e : E}
  (x : e --> int_ob c) (f : e --> int_mor c)
  (H : x · ipsh_proj PB (terminal_internal_presheaf_data c) = f · int_cod c) :
  ipsh_action PB (terminal_internal_presheaf_data c) x f H = f · int_dom c.
Proof.
rewrite /ipsh_action /ipsh_act /= assoc.
by rewrite (PullbackArrow_PullbackPr2 (PB _ _ _ (identity (int_ob c)) (int_cod c))).
Qed.

Lemma terminal_is_internal_presheaf (c : internal_cat PB) :
  is_internal_presheaf PB (terminal_internal_presheaf_data c).
Proof.
refine (_ ,, _ ,, _).
- exact: id_right.
- move=> e x f g Hxf Hgf H1 H2.
  by rewrite !terminal_action int_compose_dom.
- move=> e x H; rewrite terminal_action assoc' int_id_dom id_right.
  exact: id_right.
Qed.

(** [ext_presheaf_mor_nat_trans] *)

Lemma ext_presheaf_mor_nat_trans_subproof {c : internal_cat PB}
  (P Q : internal_presheaf PB c) (η : ipsh_ob PB P --> ipsh_ob PB Q)
  (Hη : is_internal_presheaf_mor PB P Q η) {e : E} {σ : e --> int_ob c}
  (x : ext_presheaf_ob PB P e σ) : pr1 x · η · ipsh_proj PB Q = σ.
Proof. by rewrite assoc' (pr1 Hη) (pr2 x). Qed.

Definition ext_presheaf_mor_nat_trans_data {c : internal_cat PB}
  (P Q : internal_presheaf PB c) (η : ipsh_ob PB P --> ipsh_ob PB Q)
  (Hη : is_internal_presheaf_mor PB P Q η) (e : E) :
  nat_trans_data (ext_presheaf PB P e) (ext_presheaf PB Q e) :=
  λ σ x, pr1 x · η ,, ext_presheaf_mor_nat_trans_subproof P Q η Hη x.

Lemma ext_presheaf_mor_is_nat_trans {c : internal_cat PB}
  (P Q : internal_presheaf PB c) (η : ipsh_ob PB P --> ipsh_ob PB Q)
  (Hη : is_internal_presheaf_mor PB P Q η) (e : E) :
  is_nat_trans _ _ (ext_presheaf_mor_nat_trans_data P Q η Hη e).
Proof.
move=> σ τ g; apply: funextfun => x; apply: subtypePath => /=.
  by move=> y; exact: homset_property.
by symmetry; exact: (pr2 Hη).
Qed.

Definition ext_presheaf_mor_nat_trans {c : internal_cat PB} (P Q : internal_presheaf PB c)
  (η : ipsh_ob PB P --> ipsh_ob PB Q) (Hη : is_internal_presheaf_mor PB P Q η) (e : E) :
  ext_presheaf PB P e ⟹ ext_presheaf PB Q e :=
  make_nat_trans _ _ _ (ext_presheaf_mor_is_nat_trans P Q η Hη e).

(** [internal_nat_trans_comp_laws] *)

Lemma internal_nat_trans_comp_laws {c d : internal_cat PB}
  {F G K : internal_functor PB c d}
  (α : internal_nat_trans PB F G) (β : internal_nat_trans PB G K) :
  is_internal_nat_trans PB F K
    (int_compose PB (pr1 α) (pr1 β) (internal_nat_trans_comp_subproof PB α β)).
Proof.
refine (_ ,, _ ,, _).
- by rewrite int_compose_dom int_nat_trans_dom.
- by rewrite int_compose_cod int_nat_trans_cod.
- move=> e f H H'.
  set fh := (f ,, idpath _ ,, idpath _ : ext_category PB c e ⟦f · int_dom c, f · int_cod c⟧).
  have N := maponpaths pr1 (nat_trans_ax (nat_trans_comp _ _ _ (ext_nat_trans α e)
                                                    (ext_nat_trans β e)) _ _ fh).
  simpl in N.
  refine (_ @ N @ _); apply: int_compose_eq => //.
  + exact: int_compose_precomp.
  + by symmetry; exact: int_compose_precomp.
Qed.

End Exercises.

End InternalSolutions.
