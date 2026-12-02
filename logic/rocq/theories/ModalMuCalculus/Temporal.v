(** * Temporal: what fixed points express

    A modal formula looks a bounded number of steps ahead: [◇{a} ◇{a} p]
    looks two steps ahead, and no formula without fixed points can say
    "somewhere ahead, at any distance". The fixed points of the
    μ-calculus remove this bound. This file takes the examples of the
    introduction of [Syntax.v] and proves what they mean.

<<
      EF φ  =  μX. φ ∨ ◇X      some reachable state satisfies φ
      AG φ  =  νX. φ ∧ □X      every reachable state satisfies φ
      μX. □X                   every path is finite
      νX. ◇X                   some path is infinite
      νX. μY. (p ∧ ◇X) ∨ ◇Y    some path visits p infinitely often
>>

    The names [EF] and [AG] come from the temporal logic CTL: "Exists a
    path on which Finally φ" and "on All paths Globally φ". In this
    file a path follows the transitions of one fixed action [a].

    Each proof has the same shape. A least fixed point is the smallest
    set closed under its operator, so

    - to show that [μ'] implies a property, use induction ([lfp_ind]):
      show that the property is closed under the operator;
    - to show that a property implies [μ'], use the fixed-point
      equation ([lfp_fold]) and an induction over the evidence for the
      property: a path, an [Acc] derivation.

    For greatest fixed points the roles are swapped. Coinduction
    ([gfp_coind]) shows that a property implies [ν'], and the
    fixed-point equation ([gfp_unfold]) takes [ν'] apart. When the
    property is itself coinductive, as "there is an infinite path" is,
    the second direction is a proof by [cofix].

    The last section explains why the formula for "infinitely often"
    needs a [μ] _inside_ a [ν], and what the alternation depth of a
    formula measures. *)

From ModalMuCalculus Require Export Semantics.

(** We open [type_scope] after [mu_scope]. Then [∧], [∨] and [¬]
    are the connectives of [Prop] by default, and the connectives of
    formulas wherever Rocq expects a [form]: after [⊨], under [μ'] and
    [ν'], and in a definition of type [form]. This saves the
    ascriptions [(… : Prop)]. *)
Local Open Scope mu_scope.
Local Open Scope type_scope.

(** ** Weakening does not change the meaning

    A fixed point [μ' ψ] binds the variable [0] of [ψ]. To put a
    formula [φ] inside [ψ] without capturing its free variables, we
    weaken it to [fren S φ]. Semantically, [fren S φ] ignores the set
    given to the new variable. *)
Lemma den_fren_S {M : lts} (ρ : env M) (T : state M -> Prop) φ :
  ⟦fren S φ⟧(T .: ρ) ≡ ⟦φ⟧ρ.
Proof. etrans; [apply den_fren |]. by apply den_ext. Qed.

(** ** Folding and unfolding

    The fixed-point equations of [FixedPoints.v], read through [den],
    say that [⟦μ' φ⟧ρ] and [⟦ν' φ⟧ρ] are fixed points of the operator
    [T ↦ ⟦φ⟧(T .: ρ)]. We state the four inclusions with the operator
    already applied, so that [apply] finds it from the goal.
    [Semantics.v] states the same equations with a substitution,
    [den_mu_unfold] and [den_nu_unfold]. The versions here extend the
    environment instead, hence the suffix [_env]. The names [mu_fold]
    and [nu_unfold] without prefix are the rules of [Kozen.v]. *)
Section Folding.
  Context {M : lts}.
  Implicit Types (ρ : env M).

  Lemma den_mu_fold_env ρ φ : ⟦φ⟧(⟦μ' φ⟧ρ .: ρ) ⊆ ⟦μ' φ⟧ρ.
  Proof. apply (lfp_fold (λ T, ⟦φ⟧(T .: ρ))), den_monotone. Qed.

  Lemma den_mu_unfold_env ρ φ : ⟦μ' φ⟧ρ ⊆ ⟦φ⟧(⟦μ' φ⟧ρ .: ρ).
  Proof. apply (lfp_unfold (λ T, ⟦φ⟧(T .: ρ))), den_monotone. Qed.

  Lemma den_nu_fold_env ρ φ : ⟦φ⟧(⟦ν' φ⟧ρ .: ρ) ⊆ ⟦ν' φ⟧ρ.
  Proof. apply (gfp_fold (λ T, ⟦φ⟧(T .: ρ))), den_monotone. Qed.

  Lemma den_nu_unfold_env ρ φ : ⟦ν' φ⟧ρ ⊆ ⟦φ⟧(⟦ν' φ⟧ρ .: ρ).
  Proof. apply (gfp_unfold (λ T, ⟦φ⟧(T .: ρ))), den_monotone. Qed.
End Folding.

(** ** Reachability: [EF]

    [EF a φ] is the least set [X] that contains the states satisfying
    [φ] and every state with an [a]-successor in [X]. Starting from the
    [φ]-states and going backwards along transitions, one collects
    exactly the states from which a [φ]-state is reachable:

<<
      X₀ = ∅,   X₁ = φ,   X₂ = φ ∪ ◇φ,   X₃ = φ ∪ ◇φ ∪ ◇◇φ,   …
>>

    "Reachable" is the reflexive-transitive closure [rtc (trans a)] of
    stdpp. *)
Definition EF (a : nat) (φ : form) : form := μ' (fren S φ ∨ ◇{a} $0).

(** For an atomic proposition the weakening disappears by computation. *)
Example EF_prop a p : EF a (#p) = μ' (#p ∨ ◇{a} $0).
Proof. reflexivity. Qed.

Section Reachability.
  Context {M : lts} (a : nat).
  Implicit Types (ρ : env M) (s t : state M).

  (** The characterization holds in every environment, for every
      formula [φ], closed or not. *)
  Theorem den_EF ρ φ s :
    ⟦EF a φ⟧ρ s ↔ ∃ t, rtc (trans a) s t ∧ ⟦φ⟧ρ t.
  Proof.
    split.
    - (* the set of states that reach φ is closed under the operator *)
      revert s. apply lfp_ind. intros s Hs. cbn [den] in Hs.
      destruct Hs as [Hφ | [s' [Hs Hs']]].
      + exists s. split; [apply rtc_refl |]. exact (proj1 (den_fren_S ρ _ φ s) Hφ).
      + destruct Hs' as [t [Hst Ht]]. exists t. split; [| done].
        by apply (rtc_l _ s s' t).
    - (* induction on the path from s to t *)
      intros [t [Hst Ht]]. induction Hst as [s | s s' t Hs Hs't IH].
      + apply den_mu_fold_env. left. by apply (den_fren_S ρ _ φ s).
      + apply den_mu_fold_env. right. exists s'. split; [done |]. by apply IH.
  Qed.

  Corollary sat_EF p s : s ⊨ EF a (#p) ↔ ∃ t, rtc (trans a) s t ∧ val p t.
  Proof. apply den_EF. Qed.
End Reachability.

(** ** Invariance: [AG]

    [AG a φ] is the greatest set [X] inside the [φ]-states such that
    every [a]-successor of a state of [X] is again in [X]. Such a set
    is an _invariant_. The greatest invariant inside [φ] is the set of
    states all of whose reachable states satisfy [φ]. *)
Definition AG (a : nat) (φ : form) : form := ν' (fren S φ ∧ □{a} $0).

Section Invariance.
  Context {M : lts} (a : nat).
  Implicit Types (ρ : env M) (s t : state M).

  Theorem den_AG ρ φ s :
    ⟦AG a φ⟧ρ s ↔ ∀ t, rtc (trans a) s t -> ⟦φ⟧ρ t.
  Proof.
    split.
    - (* walk along the path, unfolding the fixed point at each step *)
      intros Hs t Hst. induction Hst as [s | s s' t Hs' Hs't IH].
      + apply den_nu_unfold_env in Hs as [Hφ _].
        exact (proj1 (den_fren_S ρ _ φ s) Hφ).
      + apply IH. apply den_nu_unfold_env in Hs as [_ Hbox].
        by apply Hbox.
    - (* the set of states whose reachable states satisfy φ is an invariant *)
      revert s. apply gfp_coind. intros s Hs. split.
      + apply (den_fren_S ρ _ φ s). apply Hs, rtc_refl.
      + intros s' Hs' t Hs't. apply Hs. by apply (rtc_l _ s s' t).
  Qed.

  Corollary sat_AG p s : s ⊨ AG a (#p) ↔ ∀ t, rtc (trans a) s t -> val p t.
  Proof. apply den_AG. Qed.
End Invariance.

(** ** Duality of [EF] and [AG]

    "Some reachable state satisfies [φ]" is false exactly when "every
    reachable state satisfies [¬φ]". In the syntax this is the
    computation of [neg]: it turns [μ] into [ν], [∨] into [∧] and [◇]
    into [□]. *)
Lemma neg_EF a φ : neg (EF a φ) = AG a (neg φ).
Proof. unfold EF, AG. cbn [neg]. by rewrite neg_fren. Qed.

Example neg_EF_prop a p : neg (EF a (#p)) = AG a (¬#p).
Proof. reflexivity. Qed.

(** [EF a φ] has the same free variables as [φ]. *)
Lemma closed_EF a φ : closed φ -> closed (EF a φ).
Proof.
  intros Hc. unfold closed, EF. cbn [fbound]. split; [| lia].
  apply (fbound_fren 0); [lia | done].
Qed.

(** So, for a closed [φ], [sat_neg] gives the semantic duality: a
    state satisfies [AG a (neg φ)] exactly when it does not satisfy
    [EF a φ]. The proof uses classical logic, through [sat_neg]. *)
Corollary sat_AG_neg {M : lts} a φ (s : state M) :
  closed φ -> s ⊨ AG a (neg φ) ↔ ¬ (s ⊨ EF a φ).
Proof. intros Hc. rewrite <- neg_EF. apply sat_neg, closed_EF, Hc. Qed.

(** For an atomic [p] the classical step is not needed. Through the
    characterizations [den_EF] and [den_AG], the duality becomes "no
    reachable state satisfies [p] if and only if every reachable state
    satisfies [¬p]", which holds in intuitionistic logic. *)
Example sat_AG_neg_prop {M : lts} a p (s : state M) :
  s ⊨ AG a (¬#p) ↔ ¬ (s ⊨ EF a (#p)).
Proof.
  unfold sat. rewrite (den_AG a _ (¬#p) s), (den_EF a _ (#p) s). cbn [den]. split.
  - intros Hall [t [Hst Hp]]. exact (Hall t Hst Hp).
  - intros Hno t Hst Hp. apply Hno. by exists t.
Qed.

(** ** Termination: [μX. □X]

    [μ' □{a} $0] is the least set [X] such that a state is in [X] as
    soon as all its [a]-successors are. A state without successors is
    in it; then every state whose successors have no successors; and so
    on, possibly transfinitely (see [omega_approximants] in
    [Semantics.v]). This is the definition of _well-foundedness_:
    the states from which every [a]-path is finite.

    In Rocq, well-foundedness is the inductive predicate [Acc]:
    [Acc R x] holds when [Acc R y] holds for every [y] with [R y x].
    Here [R y x] must mean "[y] is a successor of [x]", so [R] is
    [trans a] with its arguments swapped, [flip (trans a)]. The
    theorem says that the least fixed point of the μ-calculus and the
    inductive definition of Rocq agree. *)
Section Termination.
  Context {M : lts} (a : nat).
  Implicit Types (ρ : env M) (s t : state M).

  Theorem den_mu_box ρ s : ⟦μ' □{a} $0⟧ρ s ↔ Acc (flip (trans a)) s.
  Proof.
    split.
    - (* Acc is closed under the operator: this is its constructor *)
      revert s. apply lfp_ind. intros s Hs. constructor. exact Hs.
    - (* induction on the Acc derivation *)
      intros Hacc. induction Hacc as [s _ IH].
      apply den_mu_fold_env. intros t Hst. by apply IH.
  Qed.

  Corollary sat_mu_box s : s ⊨ μ' □{a} $0 ↔ Acc (flip (trans a)) s.
  Proof. apply den_mu_box. Qed.
End Termination.

(** ** Infinite paths: [νX. ◇X]

    Dually, [ν' ◇{a} $0] is the greatest set [X] in which every state
    has an [a]-successor in [X]. From a state of such a set one can
    step to a successor in the set, and again, forever. So the formula
    says that there is an infinite [a]-path.

    The natural Rocq definition of "there is an infinite path" is
    _coinductive_. An inductive proof of [inf_path s] would be a
    finite tree of constructors. A coinductive one may be infinite:
    [inf_step] applied to [inf_step] applied to … without end.

    [inf_path a s] is a proposition. Each constructor supplies a
    successor and a proof of continuation inside [Prop]; it is not a
    sequence [f : nat → state M] that a program could run. The two
    differ constructively: for a serial relation, a guarded [cofix]
    gives [inf_path] from every state without axioms, while turning
    that into a single coherent sequence is an instance of dependent
    choice. The theorems below are about the coinductive reading. A
    stream witness would need a successor selector or a choice
    principle. *)
CoInductive inf_path {M : lts} (a : nat) : state M -> Prop :=
| inf_step s t : trans a s t -> inf_path a t -> inf_path a s.

Section InfinitePaths.
  Context {M : lts} (a : nat).
  Implicit Types (ρ : env M) (s t : state M).

  (** One direction is coinduction for [gfp]: the set [inf_path a] is
      a postfixed point of the operator. The other direction is a proof
      by [cofix], Rocq's coinduction principle for [CoInductive]
      types. The recursive call [CH] is allowed because it appears as
      an argument of the constructor [inf_step]: each step of the proof
      produces one step of the path. *)
  Theorem den_nu_dia ρ s : ⟦ν' ◇{a} $0⟧ρ s ↔ inf_path a s.
  Proof.
    split.
    - revert s. cofix CH. intros s Hs.
      apply den_nu_unfold_env in Hs as [t [Hst Ht]].
      apply (inf_step a s t Hst). apply CH. exact Ht.
    - revert s. apply gfp_coind. intros s Hs.
      destruct Hs as [s t Hst Ht]. by exists t.
  Qed.

  Corollary sat_nu_dia s : s ⊨ ν' ◇{a} $0 ↔ inf_path a s.
  Proof. apply den_nu_dia. Qed.

  (** The two formulas are each other's negation, [neg (μ' □{a} $0) =
      ν' ◇{a} $0], so [sat_neg] proves a fact about Rocq's predicates:
      classically, a state has an infinite path exactly when it is not
      well-founded. *)
  Corollary inf_path_not_Acc s : inf_path a s ↔ ¬ Acc (flip (trans a)) s.
  Proof.
    rewrite <- sat_nu_dia, <- sat_mu_box.
    apply (sat_neg s (μ' □{a} $0)). cbn. lia.
  Qed.
End InfinitePaths.

(** One half of [inf_path_not_Acc] needs no classical logic: an
    infinite path cannot start in a well-founded state. The other half
    does: from [¬ Acc] one must _choose_ a successor that is again not
    well-founded. [Print Assumptions inf_path_not_Acc] shows the use of
    [classic]. *)
Lemma inf_path_Acc {M : lts} a (s : state M) : inf_path a s -> ¬ Acc (flip (trans a)) s.
Proof.
  intros Hinf Hacc. induction Hacc as [s _ IH].
  destruct Hinf as [s t Hst Ht]. by apply (IH t).
Qed.

(** ** Nesting without alternation

    Formulas can be nested. [AG a (EF a φ)] says that from every
    reachable state a [φ]-state is still reachable: [φ] can never
    become out of reach. Its characterization is the composition of
    the two previous ones. *)
Example sat_AG_EF {M : lts} a p (s : state M) :
  s ⊨ AG a (EF a (#p)) ↔ ∀ t, rtc (trans a) s t -> ∃ u, rtc (trans a) t u ∧ val p u.
Proof.
  unfold sat. rewrite den_AG. split; intros H t Hst.
  - apply (proj1 (den_EF a (λ _, pempty) (#p) t)), H, Hst.
  - apply (proj2 (den_EF a (λ _, pempty) (#p) t)), H, Hst.
Qed.

(** Here the [μ] of [EF] sits inside the [ν] of [AG], but it does not
    mention the variable bound by that [ν]: the weakening [fren S] in
    [AG] guarantees it. A model checker can compute the set of states
    satisfying [EF a (#p)] first, and then the invariant. Such a
    formula is _alternation-free_. *)

(** ** Fairness: alternating fixed points

    "There is an infinite path that visits [p] infinitely often" is a
    _fairness_ property, also called a Büchi condition. Read
    coinductively, it says: we can walk, in zero or more steps, to a
    [p]-state, take one more step, and from there do the same again,
    forever. The extra step makes the path move forward, so that the
    visits to [p] are infinitely many distinct positions on one
    infinite path, read coinductively in [Prop] as for [inf_path]. *)
CoInductive inf_visits {M : lts} (a p : nat) : state M -> Prop :=
| visit s t u :
    rtc (trans a) s t -> val p t -> trans a t u -> inf_visits a p u -> inf_visits a p s.

(** "Walk to a [p]-state with a successor in [X]" is [EF] of
    [p ∧ ◇X]. Doing this forever is the greatest [X] with this
    property. So the formula is

<<
      EGF p  =  νX. EF (p ∧ ◇X)  =  νX. μY. (p ∧ ◇X) ∨ ◇Y
>>

    The second form, the one of [Syntax.v], is the first one with [EF]
    unfolded. In de Bruijn notation the variable [X] of the inner body
    becomes [$1]: the weakening [fren S] inside [EF] does this shift. *)
Definition EGF (a p : nat) : form := ν' EF a (#p ∧ ◇{a} $0).

Example EGF_unfolded a p : EGF a p = ν' μ' ((#p ∧ ◇{a} $1) ∨ ◇{a} $0).
Proof. reflexivity. Qed.

Section Fairness.
  Context {M : lts} (a p : nat).
  Implicit Types (ρ : env M) (s t : state M).

  (** The proof reuses [den_EF] for the inner least fixed point, in the
      environment where [$0] is the set [X] of the outer [ν]. *)
  Theorem den_EGF ρ s : ⟦EGF a p⟧ρ s ↔ inf_visits a p s.
  Proof.
    split.
    - revert s. cofix CH. intros s Hs.
      apply den_nu_unfold_env, den_EF in Hs as [t [Hst [Hp [u [Htu Hu]]]]].
      apply (visit a p s t u Hst Hp Htu). apply CH. exact Hu.
    - revert s. apply gfp_coind. intros s Hs.
      destruct Hs as [s t u Hst Hp Htu Hu].
      apply (den_EF a). exists t. split; [done |].
      split; [done |]. by exists u.
  Qed.

  Corollary sat_EGF s : s ⊨ EGF a p ↔ inf_visits a p s.
  Proof. apply den_EGF. Qed.

  (** A path that visits [p] infinitely often is in particular an
      infinite path. The proof is by [cofix]: walk along the finite
      part [rtc (trans a) s t] one step at a time, then take the step
      from [t] to [u] and start again. *)
  Lemma inf_visits_inf_path s : inf_visits a p s -> inf_path a s.
  Proof.
    revert s. cofix CH. intros s Hs.
    destruct Hs as [s t u Hst Hp Htu Hu].
    destruct Hst as [s | s s' t Hss' Hs't].
    - apply (inf_step a s u Htu). apply CH. exact Hu.
    - apply (inf_step a s s' Hss'). apply CH.
      exact (visit a p s' t u Hs't Hp Htu Hu).
  Qed.
End Fairness.

(** ** Alternation depth

    In [EGF] the inner [μY] mentions the outer variable [X]. The inner
    least fixed point can no longer be computed once and for all: it
    must be recomputed for every candidate [X] of the outer greatest
    fixed point. A [μ] that depends on an enclosing [ν], or the other
    way round, is an _alternation_. The _alternation depth_ of a
    formula is the length of the longest chain [ν X₁. … μ X₂. … ν X₃. …]
    in which each fixed point uses the variable of the one before it.
    For an atom [#p], [EF a #p], [AG a #p] and [AG a (EF a #p)] have
    alternation depth 1, and [EGF] has alternation depth 2. For a
    general [φ], the binders that [AG] and [EF] add are independent of
    each other and of [φ] (both weaken their argument), so they add no
    alternation; but [φ] keeps its own, as [AG a (EF a (EGF a p))]
    shows.

    Alternation is what gives the μ-calculus its power. Bradfield
    (1998) proved that the alternation hierarchy is strict: for every
    [n] there are properties expressible with alternation depth [n + 1]
    but not [n]. It is also what makes model checking hard: the
    straightforward algorithm nests one fixed-point iteration per
    level, so its running time grows exponentially with the
    alternation depth. Better algorithms exist, but whether model
    checking the μ-calculus can be done in polynomial time is a
    well-known open problem. We do not prove any of these facts here.

    The order of the two fixed points matters. One can show that the
    formula [μY. νX. (p ∧ ◇X) ∨ ◇Y] describes the paths that, after
    finitely many steps, stay forever in [p]-states: "eventually
    always" instead of "infinitely often". Again we only state this. *)
