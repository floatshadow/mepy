(** * Bisimulation: what the μ-calculus cannot see

    When do two states behave the same? A natural answer, due to Milner
    and Park, is _bisimilarity_: two states are bisimilar when they
    satisfy the same atomic propositions, and every move of one can be
    matched by a move of the other, with the same action, to states
    that are again bisimilar. A _bisimulation_ is a relation [Z]
    between the states of two systems that has this matching property:

<<
         s ───Z─── t               s ───Z─── t
         │                         │         ┆
       a │            ⟹          a │         ┆ a
         ↓                         ↓         ↓
         s'                        s' ──Z─── t'
>>

    This is the "forth" condition: a move of [s] is matched by some
    move of [t]. The "back" condition is the same with the roles of [s]
    and [t] exchanged.

    The main theorem of this file is the _invariance theorem_: the
    μ-calculus cannot distinguish states related by a bisimulation.
    If [Z s t], then [s ⊨ φ ↔ t ⊨ φ] for every formula [φ].

    The theorem tells us what the logic cannot express. A state with a
    loop to itself and the first state of an infinite chain are
    bisimilar, so no formula can say "this state has a loop to
    itself" ([no_self_loop_formula]). A formula sees the tree of
    possible behaviours from a state, never the identity of the
    states.

    The converse is also true, in a strong sense. Janin and Walukiewicz
    (1996) proved that every property of monadic second-order logic
    (MSO) that is invariant under bisimulation is expressible in the
    μ-calculus. So the μ-calculus is exactly the bisimulation-invariant
    fragment of MSO. We do not prove this here.

    The proof of invariance is by induction on formulas. The fixed
    points need care, because their meaning is a set defined by a
    universal or existential quantification over sets. The induction
    hypothesis must therefore talk about formulas with free variables,
    under environments that are themselves related by [Z]. The [μ] case
    is then Park induction on one side, and the [ν] case coinduction on
    the other side. *)

From ModalMuCalculus Require Export Temporal.

Local Open Scope mu_scope.
Local Open Scope type_scope.

(** ** Bisimulations

    A bisimulation relates the states of an LTS [M] to those of an LTS
    [N]. The three conditions are: related states agree on the atomic
    propositions; a move of the left state is matched by the right
    state ("forth"); a move of the right state is matched by the left
    state ("back"). *)
Record bisimulation {M N : lts} (Z : state M -> state N -> Prop) : Prop := {
  bisim_val : ∀ s t p, Z s t -> val p s ↔ val p t;
  bisim_forth : ∀ s t a s', Z s t -> trans a s s' -> ∃ t', trans a t t' ∧ Z s' t';
  bisim_back : ∀ s t a t', Z s t -> trans a t t' -> ∃ s', trans a s s' ∧ Z s' t'
}.

(** The conditions are symmetric, so the converse of a bisimulation is
    a bisimulation from [N] to [M]. *)
Lemma bisimulation_converse {M N : lts} (Z : state M -> state N -> Prop) :
  bisimulation Z -> bisimulation (λ t s, Z s t).
Proof.
  intros HZ. split.
  - intros t s p Hst. symmetry. by apply (bisim_val Z HZ).
  - intros t s a t' Hst Htt'. by apply (bisim_back Z HZ s t a t').
  - intros t s a s' Hst Hss'. by apply (bisim_forth Z HZ s t a s').
Qed.

(** ** The invariance lemma for open formulas

    We prove one direction: meaning on the left implies meaning on the
    right. The statement quantifies over environments [ρ1] for [M] and
    [ρ2] for [N] that are _related by [Z]_: whenever [Z s t] and [s] is
    in the set [ρ1 x], then [t] is in the set [ρ2 x].

    The cases of the induction:

    - [#p] and [¬#p] use agreement on atomic propositions. The case
      [¬#p] needs the direction from [t] back to [s]. This is why
      [bisim_val] is an [↔].
    - [□{a} φ] uses "back": a move of [t] is matched by a move of [s].
      [◇{a} φ] uses "forth".
    - [μ' φ]. The meaning on the left is a least fixed point, so we
      use Park induction on the left. The property to prove is

<<
        S  =  { s | every t with Z s t is in ⟦μ' φ⟧ρ2 }
>>

      To show that [S] is closed under the left operator, we fold the
      fixed point on the right and use the induction hypothesis with
      the environments [S .: ρ1] and [⟦μ' φ⟧ρ2 .: ρ2]. These are related
      by [Z], by the definition of [S].
    - [ν' φ]. The meaning on the right is a greatest fixed point, so we
      use coinduction on the right, with

<<
        T  =  { t | some s with Z s t is in ⟦ν' φ⟧ρ1 }
>>

      To show that [T] is a postfixed point, we unfold the fixed point
      on the left and use the induction hypothesis with the
      environments [⟦ν' φ⟧ρ1 .: ρ1] and [T .: ρ2].

    The proof uses no classical logic. *)
Section Invariance.
  Context {M N : lts} (Z : state M -> state N -> Prop) (HZ : bisimulation Z).

  (** Environments related by [Z]. *)
  Definition env_rel (ρ1 : env M) (ρ2 : env N) : Prop :=
    ∀ x s t, Z s t -> ρ1 x s -> ρ2 x t.

  (** Extending related environments by related sets keeps them related. *)
  Lemma env_rel_cons ρ1 ρ2 (S1 : state M -> Prop) (S2 : state N -> Prop) :
    (∀ s t, Z s t -> S1 s -> S2 t) -> env_rel ρ1 ρ2 -> env_rel (S1 .: ρ1) (S2 .: ρ2).
  Proof. intros HS Hρ [| x] s t Hst; [apply HS, Hst | apply Hρ, Hst]. Qed.

  Lemma den_bisim φ : ∀ ρ1 ρ2 s t,
    env_rel ρ1 ρ2 -> Z s t -> ⟦φ⟧ρ1 s -> ⟦φ⟧ρ2 t.
  Proof.
    induction φ as [p | p | x | | | φ1 IH1 φ2 IH2 | φ1 IH1 φ2 IH2
                    | a φ IH | a φ IH | φ IH | φ IH];
      intros ρ1 ρ2 s t Hρ Hst.
    - (* #p *)
      cbn [den]. by apply (bisim_val Z HZ s t p).
    - (* ¬#p: agreement from right to left *)
      cbn [den]. intros Hn Hp. apply Hn. by apply (bisim_val Z HZ s t p).
    - (* $x: the environments are related *)
      cbn [den]. apply Hρ, Hst.
    - (* ⊤ *)
      intros _. exact I.
    - (* ⊥ *)
      intros [].
    - cbn [den]. intros [H1 H2]. split; [by apply (IH1 ρ1 ρ2 s) | by apply (IH2 ρ1 ρ2 s)].
    - cbn [den]. intros [H1 | H2]; [left; by apply (IH1 ρ1 ρ2 s) | right; by apply (IH2 ρ1 ρ2 s)].
    - (* □{a} φ: every move of t is matched by a move of s *)
      cbn [den]. intros Hs t' Htt'.
      destruct (bisim_back Z HZ s t a t' Hst Htt') as [s' [Hss' Hs't']].
      apply (IH ρ1 ρ2 s' t' Hρ Hs't'). by apply Hs.
    - (* ◇{a} φ: the move of s is matched by a move of t *)
      cbn [den]. intros [s' [Hss' Hs']].
      destruct (bisim_forth Z HZ s t a s' Hst Hss') as [t' [Htt' Hs't']].
      exists t'. split; [done |]. by apply (IH ρ1 ρ2 s' t' Hρ Hs't').
    - (* μ' φ: Park induction on the left *)
      intros Hs. revert t Hst. revert s Hs.
      apply (lfp_ind (λ S, ⟦φ⟧(S .: ρ1)) (λ s, ∀ t, Z s t -> ⟦μ' φ⟧ρ2 t)).
      intros s Hs t Hst. apply den_mu_fold_env.
      refine (IH _ _ s t _ Hst Hs).
      apply env_rel_cons; [| done].
      intros s' t' Hs't' Hs'. by apply Hs'.
    - (* ν' φ: coinduction on the right *)
      intros Hs.
      apply (gfp_coind (λ T, ⟦φ⟧(T .: ρ2)) (λ t, ∃ s, Z s t ∧ ⟦ν' φ⟧ρ1 s));
        [| by exists s].
      intros t' [s' [Hs't' Hs']]. apply den_nu_unfold_env in Hs'.
      refine (IH _ _ s' t' _ Hs't' Hs').
      apply env_rel_cons; [| done].
      intros s'' t'' Hs''t'' Hs''. by exists s''.
  Qed.
End Invariance.

(** ** The invariance theorem

    Applied to [Z] and to its converse, the lemma gives both
    directions. For satisfaction both environments are empty, and
    empty environments are related by any relation. *)
Theorem bisim_den {M N : lts} (Z : state M -> state N -> Prop) (ρ1 : env M) (ρ2 : env N) φ s t :
  bisimulation Z -> (∀ x s t, Z s t -> ρ1 x s ↔ ρ2 x t) -> Z s t -> ⟦φ⟧ρ1 s ↔ ⟦φ⟧ρ2 t.
Proof.
  intros HZ Hρ Hst. split.
  - apply (den_bisim Z HZ φ ρ1 ρ2 s t); [| done].
    intros x s' t' Hs't'. apply Hρ, Hs't'.
  - apply (den_bisim (λ t s, Z s t) (bisimulation_converse Z HZ) φ ρ2 ρ1 t s); [| done].
    intros x t' s' Hs't'. apply Hρ, Hs't'.
Qed.

(** States related by a bisimulation satisfy the same formulas. The
    statement needs no closedness: [⊨] reads every free variable as the
    empty set on both sides. The interesting case is still that of
    closed formulas, whose truth does not depend on this choice
    ([sat_den]). *)
Theorem bisim_sat {M N : lts} (Z : state M -> state N -> Prop) (s : state M) (t : state N) :
  bisimulation Z -> Z s t -> ∀ φ, s ⊨ φ ↔ t ⊨ φ.
Proof.
  intros HZ Hst φ. unfold sat. apply (bisim_den Z); [done | | done].
  intros x s' t' _. done.
Qed.

(** ** Example: a loop and its unfolding

    Consider a system with one state and a loop on it, for every
    action, and a system whose states are the natural numbers, with a
    step from [n] to [n + 1] for every action. In both, the atomic
    proposition [0] holds everywhere and no other proposition holds.

<<
       ╭──╮
       ↓  │
       tt ╯                0 ──→ 1 ──→ 2 ──→ 3 ──→ …
>>

    The chain is the _unfolding_ of the loop: the tree of paths from
    [tt], with each position of a path made into its own state. The
    relation that relates [tt] to every number is a bisimulation. *)
Definition loop_lts : lts := {|
  state := unit;
  trans _ _ _ := True;
  val p _ := p = 0
|}.

Definition chain_lts : lts := {|
  state := nat;
  trans _ n m := m = S n;
  val p _ := p = 0
|}.

Lemma loop_chain_bisim :
  bisimulation (λ (_ : state loop_lts) (_ : state chain_lts), True).
Proof.
  split.
  - (* both valuations are [p = 0] *)
    intros s t p _. done.
  - (* a move of the loop is matched by the next step of the chain *)
    intros s n a s' _ _. by exists (S n).
  - (* a move of the chain is matched by the loop *)
    intros s n a n' _ _. by exists tt.
Qed.

(** So the μ-calculus cannot tell the loop from its unfolding. *)
Corollary loop_chain_sat φ :
  (tt : state loop_lts) ⊨ φ ↔ (0 : state chain_lts) ⊨ φ.
Proof. apply (bisim_sat _ (tt : state loop_lts) (0 : state chain_lts) loop_chain_bisim I). Qed.

(** One use: a fact is often easier to check on the small system. On
    the loop, the full set is a postfixed point of [X ↦ ◇X], so [tt]
    has an infinite path. By invariance, so does [0] in the chain. *)
Example chain_inf_path : (0 : state chain_lts) ⊨ ν' ◇{0} $0.
Proof.
  apply loop_chain_sat.
  apply (gfp_coind _ pfull); [| done].
  intros s _. by exists tt.
Qed.

(** ** What the μ-calculus cannot express

    Since the loop and the chain satisfy the same formulas, a property
    that holds in [tt] but fails in [0] is not expressible. "This
    state has an [a]-transition to itself" is such a property: [tt] has
    a loop, but no state of the chain does. *)
Theorem no_self_loop_formula :
  ¬ ∃ φ, ∀ (M : lts) (s : state M), s ⊨ φ ↔ trans 0 s s.
Proof.
  intros [φ Hφ].
  assert (Hloop : (tt : state loop_lts) ⊨ φ) by (apply (Hφ loop_lts tt); done).
  apply (loop_chain_sat φ) in Hloop.
  apply (Hφ chain_lts 0) in Hloop.
  (* in the chain, a step from 0 to 0 would mean 0 = 1 *)
  cbn in Hloop. lia.
Qed.

(** The same argument rules out other properties, as long as one finds
    two bisimilar states that the property separates. The μ-calculus
    cannot count successors: [tt] has one [a]-successor, while in a
    system with two states, each with a transition to both, every state
    has two, and the relation that relates [tt] to both states is a
    bisimulation. Nor can it say that the reachable part of a system is
    finite: [tt] and [0] are again a counterexample. We do not
    formalize these two arguments. *)
