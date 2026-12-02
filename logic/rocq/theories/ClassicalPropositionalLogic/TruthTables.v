(** * TruthTables: completeness for the two-element algebra

    [Semantics.v] proved completeness for _all_ Boolean algebras. For
    classical logic much more is true: the single algebra [bool], that is,
    truth tables, already suffices.

<<
      A ⊢c B   ⟺   for every v : nat → bool,  ⟦A⟧v ≤ ⟦B⟧v
>>

    Nothing like this holds intuitionistically. No single finite Heyting
    algebra is complete for IPL (Gödel 1932). In this respect classical
    logic is the degenerate case: a Kripke world with no proper future
    and decidable atomic values, where every formula has its usual
    two-valued meaning. (With arbitrary [Prop]-valued atoms even such a
    world forces [$p ∨ ¬$p] only if the value of [p] is decided.)

    The proof is Kalmár's (1935) and is fully constructive.

    - _Kalmár's lemma_. Fix a valuation [v]. Write each atom [p] as the
      literal [$p] or [¬$p], according to [v p]. The conjunction of these
      literals proves [A] if [⟦A⟧v] is true, and [¬A] if it is false.
      This needs no classical reasoning at all.
    - _Eliminating atoms_. If [A] is true under every valuation, then the
      literals prove [A] whichever signs they have. Excluded middle
      [$p ∨ ¬$p] removes the literals one atom at a time.

    Because only the finitely many atoms of [A] matter, truth tables also
    give a _decision procedure_ for [⊢c] ([tt_check]). *)

From ClassicalPropositionalLogic Require Export Semantics.

Local Open Scope ipl_scope.
Local Open Scope type_scope.

(** ** Truth-table validity *)
Definition tt_valid (A B : form) : Prop := ∀ v : nat -> bool, ⟦A⟧v ⊑ ⟦B⟧v.
Notation "A ⊨₂ B" := (tt_valid A B) (at level 92, no associativity).

Theorem tt_soundness A B : A ⊢c B -> A ⊨₂ B.
Proof. intros D v. exact (boolean_soundness A B D bool _ _ _ _ _ _ _ v). Qed.

(** One valuation that makes [⊤] true and [⊥] false refutes [⊤ ⊢c ⊥]. *)
Theorem cpl_consistency : ⊬c ⊥.
Proof. intros D. discriminate (tt_soundness _ _ D (λ _, true) eq_refl). Qed.

(** ** Kalmár's lemma

    The atoms of a formula, and the literal of an atom under [v]. *)
Fixpoint atoms (A : form) : list nat :=
  match A with
  | FVar p => [p]
  | FBot | FTop => []
  | FAnd A B | FOr A B | FImp A B => atoms A ++ atoms B
  end.

Definition lit (v : nat -> bool) (p : nat) : form :=
  if v p then FVar p else (¬$p)%ipl.

(** [signed v A] is [A] or [¬A], whichever is true under [v]. *)
Definition signed (v : nat -> bool) (A : form) : form :=
  if ⟦A⟧v then A else (¬A)%ipl.

(** Kalmár's lemma is a statement about _intuitionistic_ provability.
    Each case uses one row of the truth table of the connective. Every
    row holds in IPL, for example [A ∧ ¬B ⊢ ¬(A ⟶ B)]. We state the lemma
    for any list [ps] that contains the atoms of [A]. That way every
    subformula can use the same list. *)
Lemma kalmar (v : nat -> bool) (ps : list nat) A :
  atoms A ⊆ ps -> ⋀(lit v <$> ps) ⊢ signed v A.
Proof.
  set (Δ := ⋀(lit v <$> ps)).
  induction A as [p | | | A IHA B IHB | A IHA B IHB | A IHA B IHB];
    cbn [atoms]; intros Hps; unfold signed in *; cbn [interp].
  - (* $p: the literal itself is a hypothesis *)
    apply ctx_hyp. change (lit v p ∈ lit v <$> ps).
    apply list_elem_of_fmap_2. set_solver.
  - (* ⊥ is false, and ¬⊥ is provable *)
    apply impI. hyp.
  - (* ⊤ is true *)
    apply topI.
  - (* ∧ *)
    specialize (IHA ltac:(set_solver)). specialize (IHB ltac:(set_solver)).
    revert IHA IHB. destruct (⟦A⟧v), (⟦B⟧v); intros IHA IHB; cbn.
    + by apply andI.
    + apply impI. apply (mp _ B); [by apply andE1' | hyp].
    + apply impI. apply (mp _ A); [by apply andE1' | hyp].
    + apply impI. apply (mp _ A); [by apply andE1' | hyp].
  - (* ∨ *)
    specialize (IHA ltac:(set_solver)). specialize (IHB ltac:(set_solver)).
    revert IHA IHB. destruct (⟦A⟧v), (⟦B⟧v); intros IHA IHB; cbn.
    + etrans; [exact IHA | apply orI1].
    + etrans; [exact IHA | apply orI1].
    + etrans; [exact IHB | apply orI2].
    + apply impI, case_under.
      * apply (mp _ A); [by apply andE1' | hyp].
      * apply (mp _ B); [by apply andE1' | hyp].
  - (* ⟶ *)
    specialize (IHA ltac:(set_solver)). specialize (IHB ltac:(set_solver)).
    revert IHA IHB. destruct (⟦A⟧v), (⟦B⟧v); intros IHA IHB; cbn.
    + apply impI. by apply andE1'.
    + apply impI. apply (mp _ B); [by apply andE1' |].
      apply (mp _ A); [hyp | by apply andE1'].
    + apply impI. by apply andE1'.
    + apply impI, botE'. apply (mp _ A); [by apply andE1' | hyp].
Qed.

(** ** Eliminating atoms

    [upd v p b] changes the value of [p] to [b]. Literals of other atoms
    are unaffected. *)
Definition upd (v : nat -> bool) (p : nat) (b : bool) : nat -> bool :=
  λ q, if decide (q = p) then b else v q.

Lemma lits_upd v p b (ps : list nat) : p ∉ ps -> lit (upd v p b) <$> ps = lit v <$> ps.
Proof.
  induction ps as [| q ps IH]; intros Hp; [done |]. cbn.
  rewrite IH by set_solver. f_equal.
  unfold lit, upd. case_decide; [set_solver | done].
Qed.

(** If the literals of [ps] prove [C] under every valuation, then [C] is
    a classical theorem. Each step splits on [$p ∨ ¬$p] for the first atom
    [p]. The list has no duplicates, so both branches see the same
    remaining literals. ([NoDup] only serves this proof. The conclusion
    holds for any list: the literals chosen by [v] are true under [v], so
    soundness makes [C] true under every [v], and [tt_complete_thm] below
    applies.) *)
Lemma elim_atoms C ps : NoDup ps -> (∀ v, ⋀(lit v <$> ps) ⊢c C) -> ⊢c C.
Proof.
  induction 1 as [| p ps Hp Hnd IH]; intros H; [exact (H (λ _, false)) |].
  apply IH. intros v.
  pose proof (H (upd v p true)) as H1. pose proof (H (upd v p false)) as H0.
  cbn [fmap list_fmap big_and] in H1, H0. rewrite !lits_upd in H1, H0 by done.
  unfold lit at 1 in H1. unfold lit at 1 in H0.
  unfold upd at 1 in H1. unfold upd at 1 in H0.
  rewrite decide_True in H1, H0 by done.
  apply (by_cases _ ($p)%ipl); (etrans; [apply ipl_to_cpl, exchange | done]).
Qed.

(** ** Completeness *)
Lemma tt_complete_thm C : (∀ v, ⟦C⟧v = true) -> ⊢c C.
Proof.
  intros Hv. apply (elim_atoms C (remove_dups (atoms C))); [apply NoDup_remove_dups |].
  intros v. apply ipl_to_cpl.
  pose proof (kalmar v (remove_dups (atoms C)) C) as K.
  unfold signed in K. rewrite Hv in K. apply K.
  intros p Hp. by apply elem_of_remove_dups.
Qed.

Theorem tt_completeness A B : A ⊨₂ B -> A ⊢c B.
Proof.
  intros Hv. apply cdeduction, tt_complete_thm. intros v.
  specialize (Hv v). revert Hv. cbn [interp].
  destruct (⟦A⟧v), (⟦B⟧v); cbv; naive_solver.
Qed.

Corollary tt_sound_complete A B : A ⊢c B ↔ A ⊨₂ B.
Proof. split; [apply tt_soundness | apply tt_completeness]. Qed.

(** ** Deciding classical provability

    [⟦A⟧v] depends only on the atoms of [A]. So [A ⊢c B] can be checked on
    the [2ⁿ] valuations of the [n] distinct atoms of [A] and [B], which
    [vals] enumerates. [atoms] lists occurrences, so duplicates are removed
    first: [vals] doubles its output for every entry of its input, and
    [vals [0; 0]] already lists each assignment to atom [0] twice. *)
Lemma interp_ext (v w : nat -> bool) A :
  (∀ p, p ∈ atoms A -> v p = w p) -> ⟦A⟧v = ⟦A⟧w.
Proof.
  induction A; cbn [atoms interp]; intros H;
    [apply H; set_solver | done | done | ..];
    rewrite IHA1, IHA2 by (intros; apply H; set_solver); done.
Qed.

Fixpoint vals (ps : list nat) : list (nat -> bool) :=
  match ps with
  | [] => [λ _, false]
  | p :: ps => vals ps ≫= λ v, [upd v p true; upd v p false]
  end.

Lemma vals_complete ps (v : nat -> bool) :
  ∃ w, w ∈ vals ps ∧ ∀ p, p ∈ ps -> w p = v p.
Proof.
  induction ps as [| q ps IH].
  - exists (λ _, false). split; [apply list_elem_of_In; by left | set_solver].
  - destruct IH as (w & Hw & Hagree). exists (upd w q (v q)). split.
    + cbn. apply list_elem_of_bind. exists w. split; [| done].
      apply list_elem_of_In. destruct (v q); cbn; auto.
    + intros p Hp. unfold upd. case_decide; [by subst |].
      apply Hagree. set_solver.
Qed.

Example vals_repeated : (λ v, v 0) <$> vals [0; 0] = [true; false; true; false].
Proof. reflexivity. Qed.

Definition tt_check (A B : form) : bool :=
  forallb (λ v, implb (⟦A⟧v) (⟦B⟧v)) (vals (remove_dups (atoms A ++ atoms B))).

Theorem tt_check_correct A B : tt_check A B = true ↔ A ⊢c B.
Proof.
  rewrite tt_sound_complete. unfold tt_check. rewrite forallb_forall. split.
  - intros Hc v.
    destruct (vals_complete (remove_dups (atoms A ++ atoms B)) v)
      as (w & Hw & Hagree).
    specialize (Hc w (proj1 (list_elem_of_In _ _) Hw)).
    rewrite (interp_ext v w A), (interp_ext v w B)
      by (intros; symmetry; apply Hagree, elem_of_remove_dups; set_solver).
    revert Hc. destruct (⟦A⟧w), (⟦B⟧w); cbv; naive_solver.
  - intros Hv w _. specialize (Hv w). revert Hv.
    destruct (⟦A⟧w), (⟦B⟧w); cbv; naive_solver.
Qed.

#[export] Instance centails_dec A B : Decision (A ⊢c B).
Proof.
  destruct (decide (tt_check A B = true)) as [H | H]; [left | right];
    by rewrite <- tt_check_correct.
Defined.

(** ** Proofs by computation

    The decision procedure runs inside Rocq. A classical tautology can be
    _proved by evaluation_: [bool_decide] computes to [true], and
    [bool_decide_eq_true] turns that into a proof. *)
Example peirce_by_truth_table : ⊢c peirce $0 $1.
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.

Example dummett_by_truth_table : ⊢c dummett $0 $1.
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.

Example atom_not_theorem : ⊬c $0.
Proof. apply (bool_decide_eq_false_1 _). vm_compute. reflexivity. Qed.

(** A formula without atoms is checked on the single valuation
    [λ _, false]. *)
Example no_atom_rows : tt_check FTop FBot = false ∧ tt_check FBot FTop = true.
Proof. split; vm_compute; reflexivity. Qed.
