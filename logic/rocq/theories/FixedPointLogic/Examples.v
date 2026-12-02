(** * Examples: inductive definitions in FO(LFP)

    This file shows what fixed points add to first-order logic, with
    three classic definitions over a directed graph. Each comes with a
    proof that the formula means what it should, stated with a
    relation from stdpp or Rocq's standard library.

<<
      formula                                       meaning
      [lfp_{R,xy} E(x,y) ∨ ∃z. E(x,z) ∧ R(z,y)](u,v)   tc E u v      (a path from u to v)
      [lfp_{W,x} ∀y. ¬E(y,x) ∨ W(y)](u)                Acc E u       (u is well-founded)
      [gfp_{P,x} ∃y. E(x,y) ∧ P(y)](u)                 ex_loop E u   (an infinite path from u)
>>

    None of the three is first-order definable. The proofs follow one
    pattern, which is the point of the file:

    - to show that the least fixed point implies a property, use
      _induction_ ([den_lfp_ind]): the property is closed under the
      operator;
    - to show that a property implies the least fixed point, do induction
      on the property and _fold_ the fixed point ([lfp_fold]) at each
      step;
    - for the greatest fixed point the roles swap: _unfold_
      ([gfp_unfold]) to get out, and _coinduction_ ([den_gfp_coind]) to
      get in.

    The last section looks at the _stages_ of the transitive closure: the
    [n]-th iterate of the operator contains the pairs joined by a path of
    at most [n] edges. *)

From FixedPointLogic Require Export Semantics.
From Stdlib Require Import Classical_Prop.

(** [type_scope] is opened after [fpl_scope], so that [∧] and [∨] mean
    Rocq's connectives by default, as in [∃ c, edge a c ∧ R [c; b]].
    Where a [form] is expected, [fpl_scope] still applies, because it is
    bound to [form]. *)
Local Open Scope fpl_scope.
Local Open Scope type_scope.

(** Throughout, [M] is a structure and [e] a relation symbol, read as
    the edge relation of a directed graph. *)
Section Examples.
  Context (M : structure) (e : nat).

  (** The edge relation, as a binary relation on the domain. *)
  Definition edge : dom M -> dom M -> Prop := λ a b, rel M e [a; b].

  (** ** Transitive closure

      With parameters [x], [y] (variables [0], [1] inside the fixed
      point) and [z] bound by [∃'] (so [x], [y] become [1], [2]):

<<
      TC(u, v)  :=  [lfp_{R,xy} E(x, y) ∨ ∃z. E(x, z) ∧ R(z, y)](u, v)
>>
*)
  Definition tc_body : form := e⟨[0; 1]⟩ ∨ ∃' (e⟨[1; 0]⟩ ∧ $0⟨[0; 2]⟩).
  Definition tc_form (u v : nat) : form := lfp[2] tc_body ⟨[u; v]⟩.

  (** On a pair [[a; b]], the operator of [TC] is the familiar one. The
      pair has the right length, so [step_length] removes the length
      test. The rest is a computation: Rocq evaluates the parameter list
      [[a; b] ++ₑ ρ] and the relation environment [R .: η]. *)
  Lemma tc_step ρ η R a b :
    step ρ η 2 tc_body R [a; b] ↔ edge a b ∨ ∃ c, edge a c ∧ R [c; b].
  Proof. by rewrite step_length. Qed.

  (** [TC(u, v)] holds exactly when there is a nonempty [E]-path from the
      value of [u] to the value of [v]. stdpp's [tc] is the inductive
      transitive closure, with the rules [tc_once] and [tc_l]: the same
      two cases as [tc_body]. *)
  Theorem tc_form_spec ρ η u v :
    (ρ ⊨[η] tc_form u v) ↔ tc edge (ρ u) (ρ v).
  Proof.
    split.
    - (* induction: "the pair is in tc" is closed under the operator *)
      intros H.
      refine (den_lfp_ind ρ η 2 tc_body [u; v]
                (λ ds, ∀ a b, ds = [a; b] -> tc edge a b) _ H (ρ u) (ρ v) eq_refl).
      intros ds Hds a b ->. apply tc_step in Hds as [Hab | (c & Hac & Hcb)].
      + by apply tc_once.
      + apply tc_l with c; [done | by apply Hcb].
    - (* induction on tc, folding the fixed point at each step *)
      unfold tc_form. rewrite den_lfp. cbn [fmap list_fmap].
      induction 1 as [a b Hab | a c b Hac _ IH];
        apply lfp_fold; [apply step_monotone | | apply step_monotone |];
        apply tc_step.
      + by left.
      + right. by exists c.
  Qed.

  (** ** The well-founded part

      An element [u] is _accessible_ when there is no infinite descending
      chain [u ← u₁ ← u₂ ← ⋯] of edges. Inductively: [u] is accessible
      when every [y] with an edge [y → u] is accessible. This is Rocq's
      [Acc edge u], whose constructor [Acc_intro] is the rule

<<
      ∀ y, edge y u → Acc edge y
     ----------------------------
             Acc edge u
>>

      In NNF the implication [E(y, x) → W(y)] becomes [¬E(y, x) ∨ W(y)].
      Inside the fixed point [x] is variable [0]; under [∀'] the new [y]
      is [0] and [x] is [1]. *)
  Definition acc_body : form := ∀' (∼e⟨[0; 1]⟩ ∨ $0⟨[0]⟩).
  Definition acc_form (u : nat) : form := lfp[1] acc_body ⟨[u]⟩.

  Lemma acc_step ρ η R a :
    step ρ η 1 acc_body R [a] ↔ ∀ b, ¬ edge b a ∨ R [b].
  Proof. by rewrite step_length. Qed.

  (** The direction from the formula to [Acc] is constructive. The other
      direction has to prove [¬E(y, x) ∨ W(y)] for every [y], which needs
      to decide whether there is an edge: one use of excluded middle.
      This is the price of negation normal form. *)
  Theorem acc_form_spec ρ η u :
    (ρ ⊨[η] acc_form u) ↔ Acc edge (ρ u).
  Proof.
    split.
    - intros H.
      refine (den_lfp_ind ρ η 1 acc_body [u]
                (λ ds, ∀ a, ds = [a] -> Acc edge a) _ H (ρ u) eq_refl).
      intros ds Hds a ->. rewrite acc_step in Hds.
      constructor. intros b Hba. destruct (Hds b) as [Hn | Hb]; [done |].
      by apply Hb.
    - unfold acc_form. rewrite den_lfp. cbn [fmap list_fmap].
      induction 1 as [a _ IH].
      apply lfp_fold; [apply step_monotone |]. apply acc_step.
      intros b. destruct (classic (edge b a)) as [Hba | Hba]; [right | left]; auto.
  Qed.

  (** ** Infinite paths: a greatest fixed point

      "There is an infinite [E]-path starting at [u]" is the greatest
      relation [P] with [P(x) → ∃y. E(x, y) ∧ P(y)]. It is _not_ the
      least: the empty relation satisfies this condition too. Inside the
      fixed point [x] is [0]; under [∃'] the new [y] is [0] and [x] is
      [1]. *)
  Definition loop_body : form := ∃' (e⟨[1; 0]⟩ ∧ $0⟨[0]⟩).
  Definition loop_form (u : nat) : form := gfp[1] loop_body ⟨[u]⟩.

  Lemma loop_step ρ η R a :
    gstep ρ η 1 loop_body R [a] ↔ ∃ b, edge a b ∧ R [b].
  Proof. by rewrite gstep_length. Qed.

  (** stdpp's [ex_loop edge a] is the coinductive predicate with the one
      rule [ex_loop_do_step : edge a b → ex_loop edge b → ex_loop edge a].
      A proof of it is an infinite derivation, that is, an infinite path
      in [Prop]. It is not a sequence [nat → dom M]: extracting one from
      [ex_loop] would need a choice principle, as for
      [ModalMuCalculus.Temporal.inf_path].

      To leave the greatest fixed point we unfold it once per step, inside
      a [cofix]. To enter it, the set of tuples [[a]] with [ex_loop edge a]
      is shown to be a postfixed point. *)
  Theorem loop_form_spec ρ η u :
    (ρ ⊨[η] loop_form u) ↔ ex_loop edge (ρ u).
  Proof.
    unfold loop_form. rewrite den_gfp. cbn [fmap list_fmap]. split.
    - generalize (ρ u) as a.
      cofix CIH. intros a H.
      apply (gfp_unfold _ (gstep_monotone ρ η 1 loop_body)), loop_step in H
        as (b & Hab & Hb).
      apply ex_loop_do_step with b; [done |]. by apply CIH.
    - intros H.
      apply (gfp_coind _ (λ ds, ∃ a, ds = [a] ∧ ex_loop edge a)); [| by exists (ρ u)].
      intros ds (a & -> & Ha). apply loop_step.
      destruct Ha as [a b Hab Hb]. exists b. split; [done |]. by exists b.
  Qed.

  (** ** Stages

      [approx F n] applies the operator [n] times to the empty relation
      ([ModalMuCalculus.FixedPoints]). These iterates are the _stages_ of
      the inductive definition. For transitive closure, stage [n+1]
      contains the pairs joined by a path of at most [n+1] edges.
      [nsteps edge m a b] is stdpp's "a path of exactly [m] edges". *)
  Lemma tc_stage ρ η n a b :
    approx (step ρ η 2 tc_body) (S n) [a; b] ↔ ∃ m, m ≤ n ∧ nsteps edge (S m) a b.
  Proof.
    revert a b. induction n as [| n IH]; intros a b; cbn [approx]; rewrite tc_step.
    - split.
      + intros [Hab | (c & _ & [])]. exists 0. split; [done |]. by apply nsteps_once.
      + intros (m & Hm & Hab). assert (m = 0) as -> by lia. left. by apply nsteps_once_inv.
    - setoid_rewrite IH. split.
      + intros [Hab | (c & Hac & m & Hm & Hcb)].
        * exists 0. split; [lia |]. by apply nsteps_once.
        * exists (S m). split; [lia |]. by apply nsteps_l with c.
      + intros ([| m] & Hm & Hab).
        * left. by apply nsteps_once_inv.
        * inversion Hab as [| ? ? c ? Hac Hcb]; subst.
          right. exists c. split; [done |]. exists m. split; [lia | done].
  Qed.

  (** So the least fixed point is the union of the stages: a pair is in
      the transitive closure exactly when it appears at some finite
      stage. In general one needs transfinite stages for this. For
      transitive closure the finite ones suffice, because every path is
      finite.

      On a finite structure the stages stop growing after finitely many
      steps, and [approx_stable] then says that the last stage _is_ the
      least fixed point. This is how fixed points are computed, and why
      FO(LFP) stays within polynomial time on finite structures. *)
  Corollary tc_form_stages (ρ : nat -> dom M) η u v :
    (ρ ⊨[η] tc_form u v) ↔ ∃ n, approx (step ρ η 2 tc_body) (S n) [ρ u; ρ v].
  Proof.
    rewrite tc_form_spec, tc_nsteps. split.
    - intros ([| m] & Hm & H); [lia |]. exists m. apply tc_stage. by exists m.
    - intros [n Hn]. apply tc_stage in Hn as (m & _ & H). exists (S m). split; [lia | done].
  Qed.
End Examples.
