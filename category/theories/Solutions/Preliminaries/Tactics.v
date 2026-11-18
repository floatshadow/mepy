(** * Solutions: Proving in SSReflect on UniMath

    Solutions to the exercises of [Preliminaries/Tactics.v], under the same
    names. *)

Require Import CTS.Prelude.
Require Import CTS.Preliminaries.Tactics.

(** **** [sigma_dirprod_swap] *)

Lemma sigma_dirprod_swap {X Y : UU} (P : X → UU) :
  (∑ x, P x) × Y → Y × (∑ x, P x).
Proof. move=> [[x p] y]; exact: (y ,, x ,, p). Qed.

(** **** [coprod_assoc_map] *)

Lemma coprod_assoc_map {X Y Z : UU} : X ⨿ (Y ⨿ Z) → (X ⨿ Y) ⨿ Z.
Proof.
case=> [x | [y | z]].
- exact: ii1 (ii1 x).
- exact: ii1 (ii2 y).
- exact: ii2 z.
Qed.

(** **** [natplus_assoc] *)

Lemma natplus_assoc (n m k : ℕ) : n + m + k = n + (m + k).
Proof. by elim: n => [| n IH] //=; rewrite IH. Qed.

(** **** [natplus_comm] *)

Lemma natplus_comm (n m : ℕ) : n + m = m + n.
Proof.
elim: n => [| n IH] /=.
- by rewrite natplus_zero_r.
- by rewrite IH natplus_succ_r.
Qed.

(** **** [rewrite_shuffle]

    Reassociate to [n + (m + (n + m))], swap the inner [m + n], and
    reassociate back. *)

Lemma rewrite_shuffle (n m : ℕ) : (n + m) + (n + m) = (n + n) + (m + m).
Proof.
rewrite natplusassoc -(natplusassoc m n m) (natpluscomm m n).
by rewrite (natplusassoc n m m) -natplusassoc.
Qed.

(** **** [maponpaths_shift] *)

Lemma maponpaths_shift (n m k : ℕ) (e : n = m) : S (S n) + k = S (S m) + k.
Proof.
apply: (maponpaths (λ x, x + k)).
by apply: maponpaths; apply: maponpaths.
Qed.

(** **** [etrans_three] *)

Lemma etrans_three {X : UU} (a b c d : X) (e1 : a = b) (e2 : c = b) (e3 : c = d) : a = d.
Proof.
etrans. { exact: e1. }
etrans. { exact: (! e2). }
exact: e3.
Qed.

(** **** [isaprop_nat_paths_fun] *)

Lemma isaprop_nat_paths_fun (f g : ℕ → ℕ) : isaprop (∏ n, f n = g n).
Proof. by apply: impred_isaprop => n; exact: isasetnat. Qed.

(** **** [exists_double_plus_two]

    The witness is [S m]; [n + 2] is rewritten to [S (S n)] with
    [natplusnsm] and [natplusr0], and the right side with [natplusnsm]. *)

Lemma exists_double_plus_two (n : ℕ) :
  (∃ m, n = m + m) → ∃ k, n + 2 = k + k.
Proof.
apply: hinhfun => -[m e].
exists (S m).
by rewrite e natplusnsm natplusnsm natplusr0 /= natplusnsm.
Qed.

(** **** [unique_constant_function] *)

Lemma unique_constant_function : ∃! f : unit → bool, f tt = true.
Proof.
use (unique_exists (λ _, true)).
- by [].
- by move=> f; exact: isasetbool.
- by move=> f e; apply: funextfun => -[]; exact: e.
Qed.

(** **** [pred_or_zero] *)

Definition pred_or_zero : ℕ → ℕ := λ n, match n with 0 => 0 | S m => m end.

(** **** [pred_or_zero_computes] *)

Lemma pred_or_zero_computes : pred_or_zero 5 = 4.
Proof. exact: idpath. Qed.
