(** * MuTranslation: the modal μ-calculus inside FO(LFP)

    A labelled transition system is a structure in disguise. Its states
    form the domain, each atomic proposition [p] is a unary relation
    ("[p] holds in [x]") and each action [a] is a binary relation
    ("[x] has an [a]-transition to [y]"). A formula of the μ-calculus
    talks about one state at a time, so it should correspond to an
    FO(LFP) formula with at most one free individual variable, the
    _current state_. This file defines that correspondence, the _standard
    translation_ [ST], and proves that it preserves meaning.

    For modal logic the standard translation goes back to van Benthem.
    The modal operators become guarded quantifiers:

<<
      ST(□{a} φ)  =  ∀y. E_a(x, y) → ST(φ)(y)
      ST(◇{a} φ)  =  ∃y. E_a(x, y) ∧ ST(φ)(y)
>>

    A fixed point of the μ-calculus is a set of states, that is, a unary
    relation. So [μX. φ] becomes a unary least fixed point of FO(LFP),
    and the fixpoint variable [X] becomes a relation variable:

<<
      ST(μX. φ)  =  [lfp_{X, x} ST(φ)](x)
      ST(νX. φ)  =  [gfp_{X, x} ST(φ)](x)
>>

    Both languages are in negation normal form and both use de Bruijn
    indices for their fixed-point variables, so the translation is a
    plain recursion on formulas. Nothing has to be renamed.

    The plan of the file:

    - every inhabited LTS, in particular every pointed one, becomes a
      structure ([lts_structure]). An LTS may have no states, but a
      structure needs [Inhabited]; the pointed theorems take the
      instance from the distinguished state;
    - the translation [ST] and its basic property: at most the current
      individual variable [0] is free, and the translated formula only
      looks at the current state ([ST_ren], [ST_var0]), in any
      structure and for a fixed relation environment;
    - a transport lemma: the least and greatest fixed points of an
      operator on sets of states agree with those of an operator on
      relations that behaves the same on one-element tuples;
    - the correctness theorem [ST_correct], its corollary for closed
      formulas [sat_ST], and one application: the μ-calculus formula
      for infinite paths inherits the characterization proved in
      [Examples.v] ([inf_path_ex_loop]);
    - a remark on expressiveness: FO(LFP) says strictly more than the
      μ-calculus about transition systems ([self_loop_not_modal]).

    Both libraries are loaded, and several names exist in both: [form],
    [neg], [scons], [den], and the module name [Syntax]. FO(LFP) is
    loaded last, so the short names mean its versions. μ-calculus
    formulas are written with the constructors [MProp], [MAnd], …, or
    in [mu_scope], and their meaning with the notation [⟦φ⟧ρ]. *)

From ModalMuCalculus Require Import Semantics Bisimulation.
From FixedPointLogic Require Import Semantics Examples.
From Stdlib Require Import Classical_Prop.

Local Open Scope mu_scope.
Local Open Scope fpl_scope.
Local Open Scope type_scope.

(** Short names for the two formula types. *)
Notation mform := ModalMuCalculus.Syntax.form.
Notation fform := FixedPointLogic.Syntax.form.

(** ** Transition systems as structures

    The domain of the structure is the set of states. A structure needs
    a nonempty domain, so we ask for an [Inhabited] instance; any state
    [s] gives one, [populate s].

    The μ-calculus numbers propositions and actions separately, both by
    [nat]. FO(LFP) has a single supply of relation symbols, also
    numbered by [nat], and no arities. We let the length of the tuple
    decide what a symbol means:

<<
      rel n [s]       :=  val n s          symbol n as the proposition n
      rel n [s; t]    :=  trans n s t      symbol n as the action n
      rel n _         :=  False            other lengths
>>

    So the same number [n] names the proposition [n] when it is applied
    to one variable, and the action [n] when it is applied to two. No
    information is lost, and no coding of pairs of numbers is needed. *)
Definition lts_rel (M : lts) (n : nat) (ds : list (state M)) : Prop :=
  match ds with
  | [s] => val n s
  | [s; t] => trans n s t
  | _ => False
  end.

Definition lts_structure (M : lts) `{Inhabited (state M)} : structure := {|
  dom := state M;
  rel := lts_rel M
|}.

(** ** The standard translation

    The translated formula has at most one free individual variable,
    [0], which stands for the current state. It may have none:
    [ST ⊤] is [⊤]. Each fixpoint variable [X] of the
    μ-calculus becomes the relation variable with the same index, used
    with one argument. Written with constructor names on the left:

<<
      ST(#p)         =  p⟨[0]⟩
      ST(¬#p)        =  ∼p⟨[0]⟩
      ST($X)         =  $X⟨[0]⟩
      ST(⊤), ST(⊥)   =  ⊤, ⊥
      ST(φ ∧ ψ)      =  ST(φ) ∧ ST(ψ)          (∨ likewise)
      ST(◇{a} φ)     =  ∃' (a⟨[1; 0]⟩ ∧ ST(φ))
      ST(□{a} φ)     =  ∀' (∼a⟨[1; 0]⟩ ∨ ST(φ))
      ST(μ' φ)       =  lfp[1] ST(φ) ⟨[0]⟩
      ST(ν' φ)       =  gfp[1] ST(φ) ⟨[0]⟩
>>

    Why does no variable need shifting? Look at the binders.

    - Under [∃'], the new variable [0] is the successor [y], and the old
      current state has become [1]. The atom [a⟨[1; 0]⟩] is [E_a(x, y)].
      The body [ST(φ)] is about the successor, which is exactly the new
      variable [0].
    - Under [lfp[1]], variable [0] is the parameter of the fixed point,
      and [ST(φ)] is about that parameter. The argument [⟨[0]⟩] outside
      the binder is the current state.

    In both cases [ST(φ)] is used with [0] as its current state, so the
    same formula [ST(φ)] can be reused unchanged. The implication of the
    box is written in negation normal form, [¬E_a(x, y) ∨ ST(φ)].

    The relation variables need no shifting either: [lfp[1]] binds a new
    relation variable [0] and moves the outer ones up by one, exactly as
    [μ'] does for fixpoint variables. *)
Fixpoint ST (φ : mform) : fform :=
  match φ with
  | MProp p => p⟨[0]⟩
  | MNProp p => ∼p⟨[0]⟩
  | MVar X => $X⟨[0]⟩
  | MTop => ⊤
  | MBot => ⊥
  | MAnd φ ψ => ST φ ∧ ST ψ
  | MOr φ ψ => ST φ ∨ ST ψ
  | MBox a φ => ∀' (∼a⟨[1; 0]⟩ ∨ ST φ)
  | MDia a φ => ∃' (a⟨[1; 0]⟩ ∧ ST φ)
  | MMu φ => lfp[1] (ST φ) ⟨[0]⟩
  | MNu φ => gfp[1] (ST φ) ⟨[0]⟩
  end.

(** "A state satisfying [1] is reachable by [0]-steps" becomes "the
    current state is in the least unary relation [R] that contains the
    [1]-states and every state with a [0]-successor in [R]". *)
Example ST_EF :
  ST (μ' (#1 ∨ ◇{0} $0)) = lfp[1] (1⟨[0]⟩ ∨ ∃' (0⟨[1; 0]⟩ ∧ $0⟨[0]⟩)) ⟨[0]⟩.
Proof. reflexivity. Qed.

(** "Some path is infinite" becomes the [gfp] formula [loop_form] of
    [Examples.v], with [E] the symbol [0]. *)
Example ST_inf_path :
  ST (ν' ◇{0} $0) = gfp[1] (∃' (0⟨[1; 0]⟩ ∧ $0⟨[0]⟩)) ⟨[0]⟩.
Proof. reflexivity. Qed.

(** ** The translation only looks at the current state

    Syntactically: a renaming of individual variables that keeps [0] in
    place does not change [ST φ]. The proof follows the explanation
    above. Under a binder, the renaming becomes [upn 1 ξ], which keeps
    [0] in place and sends [1] to [1 + ξ 0 = 1]. *)
Lemma upn1_0 ξ : upn 1 ξ 0 = 0.
Proof. unfold upn. case_decide; lia. Qed.

Lemma upn1_1 ξ : ξ 0 = 0 -> upn 1 ξ 1 = 1.
Proof. intros Hξ. unfold upn. case_decide; [lia |]. cbn. by rewrite Hξ. Qed.

Lemma ST_ren ξ φ : ξ 0 = 0 -> ren ξ (ST φ) = ST φ.
Proof.
  revert ξ. induction φ as [p | p | X | | | φ1 IH1 φ2 IH2 | φ1 IH1 φ2 IH2
                           | a φ IH | a φ IH | φ IH | φ IH];
    intros ξ Hξ; cbn [ST ren fmap list_fmap].
  - by rewrite Hξ.
  - by rewrite Hξ.
  - by rewrite Hξ.
  - done.
  - done.
  - by rewrite IH1, IH2.
  - by rewrite IH1, IH2.
  - rewrite upn1_0, upn1_1, IH; [done | apply upn1_0 | done].
  - rewrite upn1_0, upn1_1, IH; [done | apply upn1_0 | done].
  - by rewrite Hξ, IH by apply upn1_0.
  - by rewrite Hξ, IH by apply upn1_0.
Qed.

(** Semantically, the translated formula only depends on the value of
    the individual variable [0], in every structure, not only in those
    that come from a transition system. Rename every variable to [0]:
    by [ST_ren] the formula does not change, and by [den_ren] its
    meaning under [ρ] becomes its meaning under the constant
    environment [λ _, ρ 0]. *)
Lemma ST_var0 {M : structure} φ (ρ ρ' : nat -> dom M) (η : nat -> list (dom M) -> Prop) :
  ρ 0 = ρ' 0 -> (ρ ⊨[η] ST φ) ↔ (ρ' ⊨[η] ST φ).
Proof.
  intros H0. rewrite <- (ST_ren (λ _, 0) φ eq_refl), !den_ren.
  apply den_ext; [intros n; exact H0 | done].
Qed.

(** ** Sets of states and unary relations

    The μ-calculus interprets a fixpoint variable by a set of states
    [T : state M → Prop]. FO(LFP) interprets a relation variable by a
    relation [R : list (state M) → Prop]. The two meet on one-element
    tuples:

<<
      T  ↦  { [t] | t ∈ T }          (rel_of T)
      R  ↦  { t | [t] ∈ R }          (R restricted to singletons)
>>

    The second map forgets the lists of other lengths, and this is
    harmless: the translated formulas apply their relation variables to
    one argument only. A relation environment [η] _agrees_ with a
    μ-calculus environment [ρ] when they say the same thing on
    singletons. *)
Definition rel_of {D} (T : D -> Prop) : list D -> Prop := λ ds, ∃ t, ds = [t] ∧ T t.

Definition agrees {D} (ρ : nat -> D -> Prop) (η : nat -> list D -> Prop) : Prop :=
  ∀ r t, η r [t] ↔ ρ r t.

Lemma rel_of_agrees {D} (ρ : nat -> D -> Prop) : agrees ρ (λ r, rel_of (ρ r)).
Proof.
  intros r t. split.
  - intros (t' & Ht & H). by injection Ht as ->.
  - intros H. by exists t.
Qed.

(** Every relation environment agrees with some μ-calculus environment:
    its restriction to singletons. *)
Lemma singletons_agree {D} (η : nat -> list D -> Prop) : agrees (λ r t, η r [t]) η.
Proof. done. Qed.

(** ** Transport of fixed points

    Let [F] be an operator on sets of states and [G] an operator on
    relations. Suppose that, on singletons, [G] does what [F] does:

<<
      [t] ∈ G R    ⟺    t ∈ F { u | [u] ∈ R }
>>

    Then their least fixed points agree on singletons, and so do their
    greatest fixed points. Each direction is one application of
    induction or coinduction, with a set built from the other fixed
    point. Both operators must be monotone, so that the other fixed
    point can be folded or unfolded.

    For the least fixed points:

    - [lfp G ⊆ { ds | ∀ t, ds = [t] → t ∈ lfp F }] by induction on [G].
      This set is closed under [G]: on a singleton, [G] is [F], and
      [F (lfp F) ⊆ lfp F]. It contains every list that is not a
      singleton, and it must: the hypothesis says nothing about [G] off
      singletons. With [F] constantly empty and [G R := {[]}], [lfp G]
      contains [[]] while [rel_of (lfp F)] contains no list at all, so
      [lfp G ⊆ rel_of (lfp F)] can fail.
    - [lfp F ⊆ { t | [t] ∈ lfp G }] by induction on [F]: the right-hand
      side is closed under [F], because [F] of it is [G (lfp G)] on
      singletons. *)
Section Transport.
  Context {D : Type}.
  Context (F : (D -> Prop) -> (D -> Prop)) (G : (list D -> Prop) -> (list D -> Prop)).
  Context (HF : monotone F) (HG : monotone G).
  Context (HFG : ∀ R t, G R [t] ↔ F (λ u, R [u]) t).

  Theorem lfp_transport t : lfp G [t] ↔ lfp F t.
  Proof.
    split.
    - intros Ht.
      refine (lfp_ind G (λ ds, ∀ u, ds = [u] -> lfp F u) _ [t] Ht t eq_refl).
      intros ds Hds u ->. apply lfp_fold; [done |].
      apply HFG in Hds. revert u Hds. apply HF.
      intros v Hv. by apply Hv.
    - revert t. apply lfp_ind. intros t Ht.
      apply lfp_fold; [done |]. by apply HFG.
  Qed.

  (** For the greatest fixed points the roles are exchanged:
      coinduction on [F] with the set [{ t | [t] ∈ gfp G }], and
      coinduction on [G] with the set [rel_of (gfp F)]. *)
  Theorem gfp_transport t : gfp G [t] ↔ gfp F t.
  Proof.
    split.
    - revert t. apply gfp_coind. intros t Ht.
      apply gfp_unfold in Ht; [| done]. by apply HFG.
    - intros Ht. apply (gfp_coind G (rel_of (gfp F))); [| by exists t].
      intros ds (u & -> & Hu). apply HFG.
      apply gfp_unfold in Hu; [| done]. revert u Hu. apply HF.
      intros v Hv. by exists v.
  Qed.
End Transport.

(** ** Correctness

    The main theorem: a state [s] satisfies [φ] under [ρ] exactly when
    the structure satisfies [ST φ] with the individual variable [0] set
    to [s] and with relation variables that agree with [ρ]:

<<
      s ∈ ⟦φ⟧ρ    ⟺    ρi ⊨[η] ST φ        when ρi 0 = s and η agrees with ρ
>>

    The proof is by induction on [φ], for all environments at once.

    - Atoms: [p⟨[0]⟩] is [rel p [s]], which is [val p s] by the choice
      of [lts_rel]. A variable [$X⟨[0]⟩] is [η X [s]], which is
      [ρ X s] because [η] agrees with [ρ].
    - Modalities: [a⟨[1; 0]⟩] under [∃'] with the new value [t] is
      [rel a [s; t]], that is [trans a s t]. The body is about [t], the
      new variable [0]. The box is the only step that needs classical
      logic: to pass from "[trans a s t] implies [φ] at [t]" to the
      negation normal form "not [trans a s t], or [φ] at [t]", we must
      decide whether the transition exists. [acc_form_spec] in
      [Examples.v] pays the same price.
    - Fixed points: the meaning of [lfp[1] (ST φ) ⟨[0]⟩] is the least
      fixed point of [G = step ρi η 1 (ST φ)] at [[s]]. A singleton
      [[t]] passes the length test of [G], so [G R [t]] is [ST φ] with
      variable [0] set to [t] and the new relation variable set to [R]
      ([step_length]; [gstep_length] for [gfp]). By induction this is [t ∈ F T] for
      [F T = ⟦φ⟧(T .: ρ)] and [T = { u | [u] ∈ R }]: the environment
      [R .: η] agrees with [T .: ρ]. This is the hypothesis of the
      transport lemma.

    This is why the theorem is stated for every agreeing [η], and not
    only for [λ r, rel_of (ρ r)]: inside the fixed point, the relation
    [R] is arbitrary, and it need not be of the form [rel_of T]. *)
Section Correctness.
  Context (M : lts) `{Inhabited (state M)}.
  Notation N := (lts_structure M).

  Theorem ST_correct φ (ρ : env M) (ρi : nat -> dom N) (η : nat -> list (dom N) -> Prop) :
    agrees ρ η -> ⟦φ⟧ρ (ρi 0) ↔ (ρi ⊨[η] ST φ).
  Proof.
    revert ρ ρi η.
    induction φ as [p | p | X | | | φ1 IH1 φ2 IH2 | φ1 IH1 φ2 IH2
                   | a φ IH | a φ IH | φ IH | φ IH];
      intros ρ ρi η Hη; cbn [ST].
    - done.
    - done.
    - symmetry. apply Hη.
    - done.
    - done.
    - cbn [ModalMuCalculus.Semantics.den den]. by rewrite (IH1 ρ ρi η), (IH2 ρ ρi η).
    - cbn [ModalMuCalculus.Semantics.den den]. by rewrite (IH1 ρ ρi η), (IH2 ρ ρi η).
    - (* box: every a-successor, or no a-edge at all *)
      cbn [ModalMuCalculus.Semantics.den den]. split.
      + intros Hs t. destruct (classic (trans a (ρi 0) t)) as [Ht | Ht].
        * right. apply (IH ρ (t .: ρi) η Hη). by apply Hs.
        * by left.
      + intros Hs t Ht. apply (IH ρ (t .: ρi) η Hη).
        by destruct (Hs t) as [Hn | ?].
    - (* diamond: some a-successor *)
      cbn [ModalMuCalculus.Semantics.den den]. split.
      + intros (t & Ht & Hφ). exists t. split; [done |]. by apply (IH ρ (t .: ρi) η Hη).
      + intros (t & Ht & Hφ). exists t. split; [done |]. by apply (IH ρ (t .: ρi) η Hη).
    - (* μ: transport the least fixed point *)
      rewrite den_lfp. symmetry. apply lfp_transport.
      + apply den_monotone.
      + apply step_monotone.
      + intros R t. rewrite step_length by done.
        symmetry. apply (IH _ (t .: ρi) (R .: η)).
        intros [| r] u; [done | apply Hη].
    - (* ν: transport the greatest fixed point *)
      rewrite den_gfp. symmetry. apply gfp_transport.
      + apply den_monotone.
      + apply gstep_monotone.
      + intros R t. rewrite gstep_length by done.
        symmetry. apply (IH _ (t .: ρi) (R .: η)).
        intros [| r] u; [done | apply Hη].
  Qed.

  (** The theorem is stated for every agreeing [η]. The most natural
      one turns each set [ρ X] into the unary relation [rel_of (ρ X)].
      With the current state written in front of an arbitrary rest
      [ρi], the theorem reads: *)
  Corollary ST_correct_rel_of φ (ρ : env M) (s : state M) (ρi : nat -> dom N) :
    ⟦φ⟧ρ s ↔ ((s .: ρi : nat -> dom N) ⊨[λ r, rel_of (ρ r)] ST φ).
  Proof. apply (ST_correct φ ρ (s .: ρi)), rel_of_agrees. Qed.

  (** For a closed formula the environments play no role on either
      side. A state satisfies [φ] exactly when the structure satisfies
      [ST φ] with the current state set to [s]: *)
  Corollary sat_ST φ (s : state M) (ρi : nat -> dom N) (η : nat -> list (dom N) -> Prop) :
    closed φ -> s ⊨ φ ↔ ((s .: ρi : nat -> dom N) ⊨[η] ST φ).
  Proof.
    intros Hc. rewrite (sat_den (λ r t, η r [t]) φ s Hc).
    apply (ST_correct φ _ (s .: ρi) η), singletons_agree.
  Qed.
End Correctness.

(** One use of the correctness theorem: facts about one logic can be
    read off from the other. Here, the μ-calculus formula for "some
    path is infinite" and the FO(LFP) formula [loop_form] of
    [Examples.v] have the same meaning, since the first translates to
    the second ([ST_inf_path]). So the characterization
    [loop_form_spec] by [ex_loop] applies to [ν' ◇{0} $0] as well.

    [Print Assumptions] lists excluded middle for this example. It comes
    only from the general theorem [ST_correct], whose box case needs it.
    The formula here has no box. *)
Example inf_path_ex_loop (M : lts) (s : state M) :
  s ⊨ ν' ◇{0} $0 ↔ ex_loop (trans 0) s.
Proof.
  rewrite (@sat_ST M (populate s) _ s (λ _, s) (λ _ _, False))
    by (unfold closed; cbn; lia).
  rewrite ST_inf_path.
  exact (loop_form_spec (@lts_structure M (populate s)) 0 (s .: λ _, s) _ 0).
Qed.

(** ** Expressiveness

    The translation shows that the μ-calculus is a fragment of FO(LFP)
    on transition systems: every property of states expressed by a
    μ-calculus formula is expressed by an FO(LFP) formula with at most
    one free individual variable. The fragment is small in a precise sense. The formulas
    [ST φ] use quantifiers only in the guarded form [∃y. E_a(x, y) ∧ …]
    and [∀y. ¬E_a(x, y) ∨ …], and fixed points only of arity one. Such
    formulas cannot see more of a state than its behaviour up to
    bisimulation ([Bisimulation.v]).

    Janin and Walukiewicz (1996) proved the converse for monadic
    second-order logic: every MSO property of states that is invariant
    under bisimulation is expressed by a μ-calculus formula. So the
    μ-calculus is exactly the bisimulation-invariant fragment of MSO,
    much as van Benthem's theorem says that basic modal logic is the
    bisimulation-invariant fragment of first-order logic.

    FO(LFP) is strictly more expressive than the μ-calculus. It can
    compare and count states, which bisimulation cannot see:

<<
      0⟨[0; 0]⟩                                  "x has an a-loop to itself"
      ∃' ∃' (0⟨[2; 1]⟩ ∧ 0⟨[2; 0]⟩ ∧ 1 ≭ 0)       "x has two distinct a-successors"
>>

    (with [a] the symbol [0]). Neither property is invariant under
    bisimulation, so neither is expressed by a μ-calculus formula.
    Higher-arity fixed points add more: on finite systems, "all maximal
    paths from [x] have the same length" is invariant under
    bisimulation, and is definable with a binary fixed point, but not
    in the μ-calculus. Otto (1999) showed that on finite systems, the
    bisimulation-invariant properties decidable in polynomial time are
    those of a _higher-dimensional_ μ-calculus, which allows such
    fixed points of higher arity.

    We prove the first example. The FO(LFP) formula [0⟨[0; 0]⟩] is
    equivalent to no translated formula, even if we only compare them
    with the empty relation environment. By correctness, such a formula
    would give a μ-calculus formula for "[s] has a [0]-loop", which
    [no_self_loop_formula] rules out. *)
Theorem self_loop_not_modal :
  ¬ ∃ φ, ∀ (M : lts) (HM : Inhabited (state M)) (ρi : nat -> dom (lts_structure M)),
           (ρi ⊨[λ _ _, False] ST φ) ↔ (ρi ⊨[λ _ _, False] 0⟨[0; 0]⟩).
Proof.
  intros [φ Hφ]. apply no_self_loop_formula. exists φ. intros M s.
  pose proof (populate s) as Hinh.
  (* the empty environment agrees with the empty relation environment *)
  assert (Hag : agrees (λ _, pempty) (λ (_ : nat) (_ : list (state M)), False)) by done.
  unfold sat. rewrite (ST_correct M φ _ (λ _, s) _ Hag).
  rewrite Hφ. done.
Qed.
