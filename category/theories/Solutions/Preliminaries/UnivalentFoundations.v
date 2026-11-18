(** * Solutions: Univalent foundations for the working category theorist

    Solutions to the exercises of [Preliminaries/UnivalentFoundations.v],
    under the same names. *)

Require Import CTS.Prelude.
Require Import CTS.Preliminaries.UnivalentFoundations.

(** **** [pathsinv0_involutive] *)

Lemma pathsinv0_involutive {X : UU} {a b : X} (p : a = b) : ! (! p) = p.
Proof. by case: b / p. Qed.

(** **** [maponpaths_concat]

    Induction on [q] first, then on [p]: afterwards both sides compute to
    [idpath (f a)]. *)

Lemma maponpaths_concat {X Y : UU} (f : X → Y) {a b c : X} (p : a = b) (q : b = c) :
  maponpaths f (p @ q) = maponpaths f p @ maponpaths f q.
Proof. by case: c / q; case: b / p. Qed.

(** **** [transportf_constant_family] *)

Lemma transportf_constant_family {X Y : UU} {a b : X} (e : a = b) (y : Y) :
  transportf (λ _ : X, Y) e y = y.
Proof. by case: b / e. Qed.

(** **** [make_pointed_type_paths] *)

Lemma make_pointed_type_paths (X : UU) (x y : X) :
  x = y → make_pointed_type X x = make_pointed_type X y.
Proof. move=> e; exact: (maponpaths (make_pointed_type X) e). Qed.

(** **** [bool_weq_unit_coprod]

    The equivalence is data, so the proof ends with [Defined] and uses no
    [rewrite].  [use] applies [weq_iso] with the two functions given and
    leaves the two homotopies as goals. *)

Definition bool_weq_unit_coprod : bool ≃ unit ⨿ unit.
Proof.
use (weq_iso (λ b, match b with true => ii1 tt | false => ii2 tt end)
             (λ c, match c with ii1 _ => true | ii2 _ => false end)).
- by case.
- by case=> -[].
Defined.

(** **** [isaset_nat_to_bool] *)

Lemma isaset_nat_to_bool : isaset (ℕ → bool).
Proof. by apply: impred_isaset => n; exact: isasetbool. Qed.

(** **** [unit_semigroup] *)

Definition unit_semigroup : semigroup :=
  make_semigroup (make_magma_data unit (λ _ _, tt)) (isasetunit ,, λ x y z, idpath tt).

(** **** [not_hdisj] *)

Lemma not_hdisj (P Q : UU) : ¬ P → ¬ Q → ¬ (P ∨ Q).
Proof.
move=> np nq h.
apply: (squash_to_prop h isapropempty) => -[p|q].
- exact: np p.
- exact: nq q.
Qed.

(** **** [exists_not_forall_not] *)

Lemma exists_not_forall_not {X : UU} (P : X → UU) : (∃ x, P x) → ¬ (∏ x, ¬ P x).
Proof.
move=> h nP.
apply: (squash_to_prop h isapropempty) => -[x px].
exact: nP x px.
Qed.

(** **** [unique_predecessor_of_one] *)

Lemma unique_predecessor_of_one : ∃! n : ℕ, S n = 1.
Proof.
use (unique_exists 0).
- by [].
- by move=> n; exact: isasetnat.
- by move=> n e; exact: (invmaponpathsS _ _ e).
Qed.

(** **** [zero_plus_funext]

    [0 + n] computes to [n], but [n + 0] does not, so [idpath] fails and
    function extensionality is needed. *)

Lemma zero_plus_funext : (λ n : ℕ, 0 + n) = (λ n, n + 0).
Proof. by apply: funextfun => n; exact: (! natplusr0 n). Qed.

(** **** [not_isaprop_bool_paths] *)

Lemma not_isaprop_bool_paths : ¬ isaprop (bool = bool).
Proof.
move=> h.
have e : weqtopaths negb_weq = idpath bool by exact: proofirrelevance _ h _ _.
have := transportf_weqtopaths negb_weq true.
rewrite e /=.
exact: nopathstruetofalse.
Qed.
