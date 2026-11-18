(** * Solutions to the exercises of [Part1/Products.v]

    Each exercise is proved under its own name.  This file is a different
    module from the chapter, so the names do not clash: inside this file the
    definitions below shadow the chapter's admitted statements. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Isos.
Require Import UniMath.CategoryTheory.opp_precat.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Limits.BinCoproducts.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import CTS.Prelude.
Require Import CTS.Part1.Products.

Local Open Scope cat.

(** ** [is_z_isomorphism_opp]

    In [op_cat C] the two equations of an inverse swap places. *)

Definition is_z_isomorphism_opp {C : category} {a b : C} (f : a --> b) :
  is_z_isomorphism f → @is_z_isomorphism (op_cat C) b a f.
Proof.
move=> [g [e1 e2]].
exact: (g ,, make_dirprod e2 e1).
Defined.

(** ** [iscontr_isTerminal_HSET] *)

Lemma iscontr_HSET_arrow_unique (X : hSet) (H : iscontr X) (Y : hSet) (f : HSET⟦Y, X⟧) :
  f = (λ _, iscontrpr1 H).
Proof. by apply: funextfun => y; exact: iscontr_uniqueness. Qed.

Definition iscontr_isTerminal_HSET (X : hSet) (H : iscontr X) : isTerminal HSET X :=
  λ Y, (λ _, iscontrpr1 H) ,, iscontr_HSET_arrow_unique X H Y.

(** ** [is_generator_z_iso]

    An arrow [h : t --> a] factors as [i · (i^-1 · h)], and [i^-1 · h] is an
    arrow out of [t']. *)

Lemma is_generator_z_iso {C : category} {t t' : C} (i : z_iso t t') :
  is_generator t → is_generator t'.
Proof.
move=> Ht a b f g e.
apply: Ht => h.
rewrite -(id_left h) -(z_iso_inv_after_z_iso i) !assoc'.
apply: maponpaths.
by rewrite !assoc; exact: e.
Qed.

(** ** [has_enough_points_Terminal] *)

Lemma has_enough_points_Terminal {C : category} (T : Terminal C) :
  has_enough_points C → is_generator (TerminalObject T).
Proof.
move=> H.
apply: (squash_to_prop H (isaprop_is_generator _)) => -[T' HT'].
exact: (is_generator_z_iso (Terminal_z_iso T' T) HT').
Qed.

(** ** [book_product_arrows_pair] *)

Lemma book_product_arrows_pair {C : category} {a b c d e : C}
    (Pab : BinProduct C a b) (Pcd : BinProduct C c d)
    (f : a --> c) (g : b --> d) (h : e --> a) (k : e --> b) :
  BinProductOfArrows C Pcd Pab f g ∘ BinProductArrow C Pab h k
  = BinProductArrow C Pcd (f ∘ h) (g ∘ k).
Proof.
apply: BinProductArrowsEq; rewrite assoc'.
- by rewrite BinProductOfArrowsPr1 assoc !BinProductPr1Commutes.
- by rewrite BinProductOfArrowsPr2 assoc !BinProductPr2Commutes.
Qed.

(** ** [BinProductOfArrows_z_iso]

    A helper: the product of two identities is the identity, for an individual
    product (UniMath's [BinProductOfArrows_id] wants a chosen structure). *)

Lemma BinProductOfArrows_identity {C : category} {a b : C} (P : BinProduct C a b) :
  BinProductOfArrows C P P (identity a) (identity b) = identity P.
Proof.
apply: BinProductArrowsEq; rewrite id_left.
- by rewrite BinProductOfArrowsPr1 id_right.
- by rewrite BinProductOfArrowsPr2 id_right.
Qed.

Definition BinProductOfArrows_z_iso {C : category} {a a' b b' : C}
    (P : BinProduct C a b) (P' : BinProduct C a' b') (f : z_iso a a') (g : z_iso b b') :
  z_iso P P'.
Proof.
exists (BinProductOfArrows C P' P f g).
exists (BinProductOfArrows C P P' (inv_from_z_iso f) (inv_from_z_iso g)).
split.
- rewrite book_product_arrows_comp !z_iso_inv_after_z_iso.
  exact: BinProductOfArrows_identity.
- rewrite book_product_arrows_comp !z_iso_after_z_iso_inv.
  exact: BinProductOfArrows_identity.
Defined.

(** ** [BinProduct_swap_z_iso] *)

Definition BinProduct_swap_z_iso {C : category} {a b : C}
    (P : BinProduct C a b) (Q : BinProduct C b a) : z_iso P Q.
Proof.
exists (BinProductArrow C Q (BinProductPr2 C P) (BinProductPr1 C P)).
exists (BinProductArrow C P (BinProductPr2 C Q) (BinProductPr1 C Q)).
split.
- apply: BinProductArrowsEq; rewrite assoc' id_left.
  + by rewrite BinProductPr1Commutes BinProductPr2Commutes.
  + by rewrite BinProductPr2Commutes BinProductPr1Commutes.
- apply: BinProductArrowsEq; rewrite assoc' id_left.
  + by rewrite BinProductPr1Commutes BinProductPr2Commutes.
  + by rewrite BinProductPr2Commutes BinProductPr1Commutes.
Defined.

(** ** [terminal_BinProduct_z_iso] *)

Definition terminal_BinProduct_z_iso {C : category} (T : Terminal C) {b : C}
    (P : BinProduct C T b) : z_iso P b.
Proof.
exists (BinProductPr2 C P).
exists (BinProductArrow C P (TerminalArrow T b) (identity b)).
split.
- apply: BinProductArrowsEq; rewrite assoc' id_left.
  + exact: TerminalArrowEq.
  + by rewrite BinProductPr2Commutes id_right.
- exact: BinProductPr2Commutes.
Defined.

(** ** [book_product_assoc] *)

Section Assoc.
Context {C : category} (P : BinProducts C) (a b c : C).

Let q1 := BinProductPr1 C (P a (P b c)).
Let q2 := BinProductPr2 C (P a (P b c)).
Let r1 := BinProductPr1 C (P (P a b) c).
Let r2 := BinProductPr2 C (P (P a b) c).

Definition assoc_fwd : P a (P b c) --> P (P a b) c :=
  BinProductArrow C (P (P a b) c)
    (BinProductArrow C (P a b) q1 (q2 · BinProductPr1 C (P b c)))
    (q2 · BinProductPr2 C (P b c)).

Definition assoc_bwd : P (P a b) c --> P a (P b c) :=
  BinProductArrow C (P a (P b c))
    (r1 · BinProductPr1 C (P a b))
    (BinProductArrow C (P b c) (r1 · BinProductPr2 C (P a b)) r2).

Lemma assoc_fwd_bwd : assoc_fwd · assoc_bwd = identity _.
Proof.
apply: BinProductArrowsEq; rewrite id_left assoc'.
- by rewrite BinProductPr1Commutes assoc BinProductPr1Commutes BinProductPr1Commutes.
- rewrite BinProductPr2Commutes.
  apply: BinProductArrowsEq; rewrite assoc'.
  + by rewrite BinProductPr1Commutes assoc BinProductPr1Commutes BinProductPr2Commutes.
  + by rewrite !BinProductPr2Commutes.
Qed.

Lemma assoc_bwd_fwd : assoc_bwd · assoc_fwd = identity _.
Proof.
apply: BinProductArrowsEq; rewrite id_left assoc'.
- rewrite BinProductPr1Commutes.
  apply: BinProductArrowsEq; rewrite assoc'.
  + by rewrite !BinProductPr1Commutes.
  + by rewrite BinProductPr2Commutes assoc BinProductPr2Commutes BinProductPr1Commutes.
- by rewrite BinProductPr2Commutes assoc BinProductPr2Commutes BinProductPr2Commutes.
Qed.

Definition book_product_assoc : z_iso (P a (P b c)) (P (P a b) c) :=
  make_z_iso assoc_fwd assoc_bwd (make_dirprod assoc_fwd_bwd assoc_bwd_fwd).

End Assoc.

(** ** [book_coproduct_eta] *)

Lemma book_coproduct_eta {C : category} {a b c : C} (Q : @BinCoproduct C a b) (h : Q --> c) :
  BinCoproductArrow Q (h ∘ BinCoproductIn1 Q) (h ∘ BinCoproductIn2 Q) = h.
Proof. exact: (@book_product_eta (op_cat C) a b Q c h). Qed.

(** ** [is_generator_LEM] *)

Lemma is_generator_LEM (lem : LEM) {C : category} (t : C) :
  is_generator t
  <-> (∏ (a b : C) (f g : a --> b), f != g → ∃ h : t --> a, h · f != h · g).
Proof.
split.
- move=> Ht a b f g ne.
  case: (lem (∃ h : t --> a, h · f != h · g)) => [yes | no]; first exact: yes.
  apply: fromempty; apply: ne; apply: Ht => h.
  case: (lem (make_hProp (h · f = h · g) (homset_property C _ _ _ _))) => [e | ne'].
  + exact: e.
  + by apply: fromempty; apply: no; exact: (hinhpr (h ,, ne')).
- move=> Hb a b f g e.
  case: (lem (make_hProp (f = g) (homset_property C _ _ f g))) => [e' | ne]; first exact: e'.
  apply: fromempty.
  apply: (squash_to_prop (Hb a b f g ne) isapropempty) => -[h ne'].
  exact: (ne' (e h)).
Qed.
