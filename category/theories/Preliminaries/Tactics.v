(** * Proving in SSReflect on UniMath

    Preliminaries.  No book chapter: this file is a phrase book from the
    tactics you know to the proof style of the tutorial.

    UniMath: [Foundations.Init] (the tactic [use]), [Foundations.PartA]
    ([etrans], [maponpaths]), [Foundations.NaturalNumbers],
    [Foundations.Propositions].  SSReflect: [Corelib.ssr.ssreflect].

    The proofs of this tutorial are written in SSReflect, the tactic
    language developed for the Mathematical Components library and shipped
    with Rocq.  Its scripts are short, name every hypothesis they introduce,
    and break loudly when a definition changes, which is what one wants from
    a text that is read and replayed.  SSReflect is only a tactic language: it
    does not care which equality the library uses, so it runs on UniMath's
    identity types almost unchanged.  This file shows the parts we use, each
    with a small proof on UniMath's natural numbers or on paths, then the
    places where ordinary SSReflect habits do not carry over, then UniMath's
    own tactics, and finally the idioms for propositions, sets and existence
    that recur in every chapter.

    The companion file [Preliminaries/UnivalentFoundations.v] introduces
    the notions used here: [UU], Sigma types and [,,], identity types and
    [idpath], [maponpaths], h-levels, the truncation [∥ X ∥], [∃] and [∃!].
    A one-line reminder is given where each first appears. *)

Require Import CTS.Prelude.

(** [CTS.Prelude] loads UniMath's foundations and the SSReflect tactic
    module [Corelib.ssr.ssreflect], nothing else.  The SSReflect libraries
    [ssrfun] and [ssrbool] are not loaded: they are about Rocq's [eq] and
    [bool], which UniMath replaces. *)

(** ** The phrase book

    The left column is what you would write in plain Rocq, the right column
    what this tutorial writes.  Each row is illustrated below.
<<
    intros x y H              move=> x y H
    intros [x y]              move=> [x y]          (a pair, a Sigma, a product)
    intros [x | y]            move=> [x | y]        (a coproduct)
    intros H; rewrite H       move=> ->
    revert H                  move: H
    destruct n as [| m]       case: n => [| m]
    induction n as [| m IH]   elim: n => [| m IH]
    destruct p   (a path)     case: y / p           (path induction)
    apply L                   apply: L
    exact t                   exact: t
    rewrite <- H              rewrite -H
    repeat rewrite H          rewrite !H
    unfold f                  rewrite /f
    simpl                     rewrite /=   or   move=> /=
    assert (H : T)            have H : T
    tac; reflexivity          by tac
    f_equal                   apply: maponpaths
>>
    The plain forms still work.  We use the SSReflect forms because they are
    uniform, and because [apply:] and [exact:] unify more liberally. *)

(** ** Introducing and naming: [move=>]

    [move=> x y h] introduces three hypotheses and names them.  It is the
    same as [intros x y h]; [move] alone does nothing, and [=>] runs the
    intro patterns that follow on the goal.  Patterns can do more than name:

    - [[x y]] destructs a pair, which covers Sigma types [∑ x, P x], products
      [X × Y], and nested combinations such as [[[x p] y]].
    - [[x | y]] splits a coproduct [X ⨿ Y] into its two cases.
    - [->] and [<-] introduce a path and immediately rewrite with it, left to
      right or right to left.
    - [_] introduces and discards; [//] closes trivial goals; [/=]
      simplifies.

    UniMath's Sigma type [total2] is a record with primitive projections,
    and the patterns treat it like any other pair. *)

Lemma sigma_dirprod_assoc_example {X Y : UU} (P : X → UU) :
  (∑ x, P x) × Y → ∑ x, P x × Y.
Proof. move=> [[x p] y]; exact: (x ,, p ,, y). Qed.

(** In the proof, [;] runs the next tactic on the result of the previous
    one, as in plain Rocq, and [x ,, p ,, y] is a nested pair (the pairing
    notation associates to the right). *)

Lemma move_rewrite_example (n m : ℕ) : n = m → S n = S m.
Proof. by move=> ->. Qed.

(** The converse of [move=>] is [move: h], which takes [h] from the context
    and puts it back in the goal as a premise.  It is how one generalizes a
    hypothesis before an induction, and it combines with [=>]:
    [move: (H 3) => H3] specializes [H] to [3] and names the result. *)

Lemma move_colon_example (f : ℕ → ℕ) (H : ∏ n, f n = n) : f (f 3) = 3.
Proof.
move: (H 3) => H3.
by rewrite H3 H3.
Qed.

(** ** Case analysis: [case:]

    [case: t] does case analysis on [t], which may be a variable or any
    term, and the intro pattern after [=>] names the new variables of each
    case.  For [nat] the pattern is [[| m]]: nothing to name in the zero
    case, [m] in the successor case. *)

Lemma negb_involutive_example (b : bool) : negb (negb b) = b.
Proof. by case: b. Qed.

Lemma nat_case_example (n : ℕ) : (n = 0) ⨿ (∑ m, n = S m).
Proof.
case: n => [| m].
- exact: (ii1 (idpath 0)).
- exact: (ii2 (m ,, idpath (S m))).
Qed.

(** Two remarks on the second proof.

    - Bullets [-] focus on one subgoal at a time, as in plain Rocq.
    - [ii1] and [ii2] are the constructors of the coproduct [⨿].  The tactics
      [left] and [right] would work as well.

    With no argument, [case] works on the first premise of the goal, so
    [case=> x y] is "introduce the first premise and destruct it".  The
    tactical [[t1 | t2]] after [;] runs [t1] on the first of the resulting
    subgoals and [t2] on the second. *)

Lemma coprod_comm_example {X Y : UU} : X ⨿ Y → Y ⨿ X.
Proof. by case=> [x | y]; [exact: ii2 x | exact: ii1 y]. Qed.

(** *** Path induction with [case:]

    A path [p : x = y] is an element of an inductive family with one
    constructor, [idpath x].  Case analysis on it replaces [y] by [x] and
    [p] by [idpath x] everywhere.  For that, [y] must be a variable that can
    be generalized, and SSReflect wants to be told which index to
    generalize: [case: y / p] reads "case on [p], generalizing [y]". *)

Lemma pathsinv0_left_example {X : UU} {x y : X} (p : x = y) : ! p @ p = idpath y.
Proof. by case: y / p. Qed.

(** After [case: y / p] the goal is [! idpath x @ idpath x = idpath x],
    which computes to [idpath x = idpath x].  UniMath's lemma is
    [pathsinv0l]. *)

(** ** Induction: [elim:]

    [elim: n => [| n IH]] is induction on [n], naming the predecessor [n]
    and the induction hypothesis [IH].  UniMath's addition recurses on its
    first argument ([0 + m] is [m], [S n + m] is [S (n + m)]), so equations
    with the variable on the left need induction. *)

Lemma natplus_zero_r (n : ℕ) : n + 0 = n.
Proof. by elim: n => [| n IH] //=; rewrite IH. Qed.

(** Step by step: [elim: n => [| n IH]] produces the goals [0 + 0 = 0] and
    [S n + 0 = S n] with [IH : n + 0 = n]; [//] closes the first by
    computation; [/=] simplifies the second to [S (n + 0) = S n];
    [rewrite IH] turns it into [S n = S n], which [by] closes.  UniMath's
    lemma is [natplusr0]. *)

Lemma natplus_succ_r (n m : ℕ) : n + S m = S (n + m).
Proof. by elim: n => [| n IH] //=; rewrite IH. Qed.

(** The same skeleton proves both.  When the statement to prove by induction
    mentions a hypothesis that depends on [n], first put it back in the goal
    with [move:], so that the induction hypothesis is general enough:
    [elim: n h => ...] is [move: h; elim: n => ...]. *)

(** ** Applying lemmas: [apply:] and [exact:]

    [apply: t] matches the conclusion of [t] with the goal and leaves a
    subgoal for every premise it cannot infer.  [exact: t] is [by apply: t]:
    the same, but it must close the goal.  The term [t] may contain holes
    [_] for arguments to be inferred. *)

Lemma apply_example (n m k : ℕ) (e : n = m) : n + k = m + k.
Proof. by apply: (maponpaths (λ x, x + k)). Qed.

(** Here [maponpaths f : x = y → f x = f y] is the action of [f] on paths,
    UniMath's replacement for [f_equal].  [apply:] unifies [f x = f y] with
    the goal [n + k = m + k] once [f] is given, and leaves [n = m], closed by
    [by] using the hypothesis [e].

    [exact:] is also the way to use a lemma with explicit arguments: *)

Lemma exact_example (n m : ℕ) : n + m + 0 = n + (m + 0).
Proof. exact: natplusassoc. Qed.

(** ** Rewriting: [rewrite]

    [rewrite e] rewrites with a path [e : a = b], replacing [a] by [b] in the
    goal.  It works on UniMath's identity types in every type, because it
    only needs the eliminator of the equality, and what it produces is a
    transport ([transportf] in the language of the companion file).

    Modifiers:

    - [rewrite -e] rewrites from right to left.
    - [rewrite !e] rewrites as often as possible, at least once; [rewrite ?e]
      as often as possible, possibly never.
    - [rewrite {2}e] rewrites only the second occurrence.
    - [rewrite (natpluscomm n)] instantiates the lemma first, which selects
      the redex.
    - [rewrite [in X in _ = X]e] rewrites only in the right-hand side; with
      [X = _] only in the left-hand side.  This contextual pattern replaces
      SSReflect's [[RHS]] and [[LHS]], which do not work on UniMath's
      equality.
    - [rewrite /f] unfolds the definition [f]; [rewrite /=] simplifies.
    - [rewrite e in h] rewrites in the hypothesis [h].
    - Several steps chain: [rewrite e1 -e2 /= !e3]. *)

Lemma rewrite_example (n m : ℕ) : (n + 0) + (m + 0) = m + n.
Proof. by rewrite !natplusr0 natpluscomm. Qed.

Lemma rewrite_occurrence_example (n : ℕ) : n + 0 = n + 0 + 0.
Proof. by rewrite {2}natplusr0. Qed.

Lemma rewrite_pattern_example (n m k : ℕ) (e : n = m) : n + k = k + m.
Proof. by rewrite [in X in _ = X]natpluscomm e. Qed.

Lemma rewrite_in_example (n m : ℕ) (e : n = m) (h : n + n = 4) : m + m = 4.
Proof. by rewrite e in h. Qed.

(** ** Intermediate facts: [have], [suff], [set]

    [have h : T] opens a subgoal [T]; once it is proved, [h : T] is available
    in the main goal.  The short form [have h : T by tac] proves [T] at once.
    [have := t] adds [t] as a premise of the goal.  [suff h : T] does the
    same in the other order: first the main goal with [h : T], then [T].
    [set k := t] names a subterm of the goal. *)

Lemma have_example (n m : ℕ) : (n + 0) + m = m + n.
Proof.
have h : n + 0 = n by exact: natplusr0.
by rewrite h natpluscomm.
Qed.

Lemma suff_example (n : ℕ) : S (n + 0) = S n.
Proof.
suff h : n + 0 = n by rewrite h.
exact: natplusr0.
Qed.

(** ** Closing goals: [by], [//], [done]

    [by tac] runs [tac] and then [done], and fails if any goal remains.
    [done] closes goals by [idpath], by an assumption, when a hypothesis is
    an element of [∅], and by splitting pairs into such goals.  [//] inside
    a tactic runs [done] on the goals it can close and leaves the others.
    Every proof in the tutorial ends with [by], [exact:] or a lemma that
    closes the goal, so a script that stops working fails at the line where
    it goes wrong. *)

Lemma by_empty_example (h : ∅) : 3 = 4.
Proof. by []. Qed.

Lemma by_pair_example (n : ℕ) : (n = n) × (0 = 0).
Proof. by []. Qed.

(** ** What does not carry over

    A few features of SSReflect, and of plain Rocq, are tied to Rocq's own
    [eq], [bool] or [Prop].  Each has a replacement.

    *** [congr] and [f_equal]: use [maponpaths]

    Both are about [eq].  The [Fail] command checks that a tactic fails and
    continues. *)

Lemma congr_example (n m : ℕ) (e : n = m) : S (S n) = S (S m).
Proof.
Fail congr S.
Fail f_equal.
by apply: maponpaths; apply: maponpaths.
Qed.

(** To strip a common function from both sides of an equation, apply
    [maponpaths] (UniMath also offers [maponpaths_2] for the first of two
    arguments).  To strip a common right argument, give the function:
    [apply: (maponpaths (λ x, x + k))], as in [apply_example].

    *** [[LHS]] and [[RHS]]: use contextual patterns

    Write [[X in X = _]] for the whole left side, [[in X in X = _]] for
    anywhere inside it, and likewise with [_ = X] for the right side, as in
    [rewrite_pattern_example].

    *** [by []] does not try symmetry

    [done] tries [eq]'s symmetry, not UniMath's.  Write [symmetry] (it works
    on identity types) or [exact: (! e)], where [! e] is the inverse path. *)

Lemma symmetry_example {X : UU} {x y : X} (e : x = y) : y = x.
Proof.
Fail by [].
by symmetry.
Qed.

(** *** [discriminate], [injection], [subst]: use UniMath's lemmas

    [discriminate] and [injection] know only [eq].  For the basic types,
    UniMath has the lemmas:
<<
    negpathssx0    : S n != 0
    invmaponpathsS : S n = S m → n = m
    nopathstruetofalse : true = false → ∅
    negpathsii1ii2 : ii1 x != ii2 y
    ii1_injectivity, ii2_injectivity
>>
    [subst] does nothing on paths and fails silently; use [move=> ->], or
    path induction [case: y / e]. *)

Lemma discriminate_example (n : ℕ) : S n = 0 → ∅.
Proof.
Fail discriminate.
exact: negpathssx0.
Qed.

Lemma injection_example (n m : ℕ) : S n = S m → n = m.
Proof.
Fail injection 1.
exact: invmaponpathsS.
Qed.

(** *** Views on [<->]

    In SSReflect, [move/h] with [h : P <-> Q] turns a hypothesis [P] into
    [Q].  UniMath's [P <-> Q] is a pair of functions ([logeq]), not Rocq's
    [iff], and the view mechanism does not recognize it: apply [pr1 h] or
    [pr2 h] instead. *)

Lemma logeq_example (P Q : UU) (h : P <-> Q) (p : P) : Q.
Proof.
Fail move/h: p.
exact: (pr1 h p).
Qed.

(** *** [if] expects Rocq's [bool]

    SSReflect's notation [if c then a else b] is declared for the [bool] of
    Rocq's library, which SSReflect loads, not for UniMath's [bool].  Write a
    [match] on UniMath's [bool].  If a strange type error mentions
    [Datatypes.bool], this is why. *)

Fail Definition bad_if (b : bool) : ℕ := if b then 1 else 0.

Definition good_if (b : bool) : ℕ := match b with true => 1 | false => 0 end.

(** *** No arithmetic automation

    [lia], [ring] and [congruence] are not available.  Arithmetic facts are
    proved by rewriting with UniMath's lemmas, mostly [natplusr0],
    [natplusnsm], [natpluscomm] and [natplusassoc]; [Search] (last section)
    finds the others. *)

(** ** UniMath's own tactics

    UniMath proofs are written with a few tactics of their own.  The
    tutorial uses four.

    *** [use]

    [use t] applies [t], leaving one goal for every argument it does not
    find, in the order of the arguments.  It does not try to infer those
    arguments by unification first, which is what one wants for UniMath's
    constructors: [use make_X] asks for each component of the structure in
    turn.  It is defined in [Foundations.Init] as [simple refine] with an
    increasing number of holes.

    A typical use is [unique_exists] ([∃! x, P x] is the type of proofs that
    [∑ x, P x] is contractible; see [UnivalentFoundations.v]), whose four
    arguments are the witness, the proof that it works, the proof that the
    condition is a proposition, and uniqueness. *)

Lemma use_example : ∃! n : ℕ, S n = 3.
Proof.
use (unique_exists 2).
- by [].
- by move=> n; exact: isasetnat.
- by move=> n e; exact: (invmaponpathsS _ _ e).
Qed.

(** *** [etrans] and [intermediate_path]

    [etrans] splits a goal [a = c] into [a = ?b] and [?b = c], where [?b]
    will be found while proving the first; [intermediate_path b] does the
    same with [b] given.  Curly braces [{ ... }] focus on the first goal. *)

Lemma etrans_example (a b c : ℕ) (e1 : a = b) (e2 : c = b) : a = c.
Proof.
etrans. { exact: e1. }
exact: (! e2).
Qed.

Lemma intermediate_path_example (a b c : ℕ) (e1 : a = b) (e2 : c = b) : a = c.
Proof.
intermediate_path b.
- exact: e1.
- by symmetry.
Qed.

(** *** [apply maponpaths] and [symmetry]

    Seen above.  The plain-Rocq [apply maponpaths] and SSReflect's
    [apply: maponpaths] are interchangeable here.

    *** When these beat a [rewrite]

    A rewrite is the first choice whenever the equation to use is a lemma
    that can be stated as a rewrite rule.  It is the wrong tool in three
    situations.

    - Under a binder.  [rewrite] cannot rewrite inside [λ x, ...] when the
      subterm mentions [x].  Use function extensionality [funextfun] (see
      the companion file) to reduce the goal to a pointwise equation first.
    - In a dependent position.  If the subterm to rewrite occurs in the type
      of another term in the goal, the rewritten goal would be ill-typed and
      [rewrite] refuses with a typing error ("Illegal application" or "the
      motive is not well-typed").  Path induction or transport lemmas are
      needed.
    - When the path to use is not a rewrite rule but a term, a lemma applied
      to arguments that [rewrite] would have to guess: a chain of [etrans]
      steps, each closed by [exact:], keeps every intermediate goal visible,
      where a long [rewrite] chain makes the reader reconstruct them. *)

Lemma under_binder_example : (λ n : ℕ, n + 0) = (λ n, n).
Proof.
Fail rewrite natplusr0.
by apply: funextfun => n; exact: natplusr0.
Qed.

(** The next goal is trivial; the point is that [rewrite] cannot touch
    [n + 0], because [x] has type [P (n + 0)]. *)

Lemma dependent_rewrite_example (P : ℕ → UU) (n : ℕ) (x : P (n + 0)) :
  transportf P (natplusr0 n) x = transportf P (natplusr0 n) x.
Proof.
Fail rewrite natplusr0.
by [].
Qed.

(** ** Propositions and sets

    Goals of the form [isaprop X] and [isaset X] are proved by the closure
    lemmas of [UnivalentFoundations.v] (section "h-levels"), each applied
    with [apply:] and its premises closed in turn.  The common shapes:
<<
    goal                      tactic
    isaprop (X × Y)           apply: isapropdirprod
    isaprop (∏ x, P x)        apply: impred_isaprop => x
    isaprop (X → Y)           apply: isapropimpl
    isaprop (¬ X)             exact: isapropneg
    isaprop (x = y), X set    exact: isasetnat     (or the set-ness proof)
    isaset (X × Y)            apply: isaset_dirprod
    isaset (∏ x, P x)         apply: impred_isaset => x
    isaset X, X a prop        apply: isasetaprop
    isaprop X, directly       apply: invproofirrelevance => x y
>>
    The definition [isaset X := ∏ x y, isaprop (x = y)] shows why
    [exact: isasetnat] closes [isaprop (n = m)]: it is [isasetnat n m]. *)

Lemma isaprop_example : isaprop (∏ n : ℕ, n + 0 = n).
Proof. by apply: impred_isaprop => n; exact: isasetnat. Qed.

Lemma isaset_example : isaset (ℕ × (bool → ℕ)).
Proof.
apply: isaset_dirprod.
- exact: isasetnat.
- by apply: impred_isaset => b; exact: isasetnat.
Qed.

(** To use that [X] is a proposition, apply [proofirrelevance]: from
    [h : isaprop X] it gives [proofirrelevance X h x y : x = y].  For an
    [P : hProp], [propproperty P] is the proof that [P] is a proposition. *)

Lemma proofirrelevance_example (P : hProp) (p q : P) : p = q.
Proof. exact: proofirrelevance (propproperty P) p q. Qed.

(** ** Truncated existence

    Reminder: [∃ x, P x] is the propositional truncation of [∑ x, P x]; it
    says that a witness exists without providing one.

    To prove it, give the witness under [hinhpr], the map [X → ∥ X ∥]; the
    tactic [exists] then fills the first component of the Sigma type. *)

Lemma exists_example (n : ℕ) : ∃ m, m = n + n.
Proof. by apply: hinhpr; exists (n + n). Qed.

(** To use it, the goal must be a proposition.  [squash_to_prop h hQ]
    opens [h : ∥ X ∥] when [hQ : isaprop Q] and the goal is [Q]; the
    continuation receives the untruncated pair, destructed by the pattern
    [-[m e]] (the [-] marks the brackets as a destructing pattern).  When
    the goal is already an [hProp], [hinhuniv] does the same without the
    extra argument, and [hinhfun] maps a truncated existence to another. *)

Lemma exists_use_example (n : ℕ) : (∃ m, n = S m) → n != 0.
Proof.
move=> h.
apply: (squash_to_prop h (isapropneg _)) => -[m e].
rewrite e.
exact: negpathssx0.
Qed.

Lemma hinhfun_example (n : ℕ) : (∃ m, n = m + m) → ∃ k, S (S n) = k + k.
Proof.
apply: hinhfun => -[m e].
exists (S m).
by rewrite e /= natplusnsm.
Qed.

(** ** [Qed] or [Defined]

    [Qed] makes a proof opaque: Rocq checks it and then forgets its body, so
    the constant no longer computes.  [Defined] keeps the body.  UniMath's
    rule, which the tutorial follows:

    - proofs of propositions end with [Qed], because nobody needs to compute
      with them;
    - data (a function, a pair whose first component matters, an
      equivalence, a category) is a term, or a script ending with [Defined]
      that uses no [rewrite].

    Here is what goes wrong otherwise.  Both definitions below provide the
    number [2] with a proof that it is [1 + 1]. *)

Definition two_opaque : ∑ n : ℕ, n = 1 + 1.
Proof. by exists 2. Qed.

Definition two_transparent : ∑ n : ℕ, n = 1 + 1.
Proof. by exists 2. Defined.

Fail Check (idpath 2 : pr1 two_opaque = 2).

Check (idpath 2 : pr1 two_transparent = 2).

(** The first projection of [two_opaque] is stuck: Rocq knows its type, not
    its value.  The same happens to anything defined from it, and to every
    transport along an opaque path. *)

Lemma three_plus_zero : 3 + 0 = 3.
Proof. by []. Qed.

Fail Check (idpath true : transportf (λ _ : ℕ, bool) three_plus_zero true = true).

(** Transport along [three_plus_zero] does not reduce, because the path is
    opaque and transport computes only on [idpath].  This is why [rewrite]
    is avoided in [Defined] proofs: each [rewrite] inserts a transport along
    the lemma used, and the result computes only if that lemma happens to be
    transparent and to reduce to [idpath].

    A definition that must compute, done right: *)

Definition nat_case (n : ℕ) : (n = 0) ⨿ (∑ m, n = S m).
Proof.
case: n => [| m].
- exact: (ii1 (idpath 0)).
- exact: (ii2 (m ,, idpath (S m))).
Defined.

Lemma nat_case_3 : nat_case 3 = ii2 (2 ,, idpath 3).
Proof. exact: idpath. Qed.

(** Part II relies on this: the interpretation of a λ-term in [HSET] is
    proved to reduce to a function by [idpath], which works only because
    every piece of data on the way is transparent.

    ** Looking things up

    UniMath is large and its names are systematic but terse.  Five commands
    do most of the work.

    - [Check t] shows the type of a term.
    - [About c] shows the type of a constant, its implicit arguments, and
      whether it is opaque.
    - [Print c] shows the definition; it is how you read a nested Sigma
      type.
    - [Locate "∃!"] tells which definition a notation stands for, and
      [Locate c] where a name comes from.
    - [Search] finds lemmas by the shape of their statement:
      [Search (_ + 0 = _)], [Search isaset dirprod], or by name fragments
      [Search "weq" "comm"]. *)

About natplusr0.

Print hSet.

Locate "∃!".

Search isaset dirprod.

(** *** Reading a nested Sigma type

    [Print weq] answers [weq X Y = ∑ f : X → Y, isweq f], and [Print isweq]
    answers [isweq f = ∏ y, iscontr (hfiber f y)].  Unfold one layer at a
    time.  In a proof, [rewrite /isweq] unfolds a definition in the goal, and
    [cbn] or [rewrite /=] computes projections such as [pr1 (x ,, y)].

    When notations hide what is happening (two different [bool]s, a
    coercion such as [hProptoType] or [pr1hSet] inserted silently), use
    [Set Printing Coercions] or [Set Printing All] for a moment. *)

(** ** Summary

    - Introduction and naming with [move=>] and the patterns [[x y]],
      [[x | y]], [->], [<-]; [move:] to generalize.
    - [case:] for case analysis and for path induction ([case: y / p]);
      [elim:] for induction.
    - [apply:], [exact:], [rewrite] with its modifiers and contextual
      patterns, [have], [suff], [set], [by] and [//].
    - Replacements: [maponpaths] for [congr] and [f_equal]; contextual
      patterns for [[LHS]] and [[RHS]]; [symmetry] for the symmetry [done]
      does not try; UniMath lemmas for [discriminate] and [injection];
      [pr1 h] and [pr2 h] for views on [<->]; [match] for [if].
    - UniMath's [use], [etrans], [intermediate_path], [maponpaths].
    - Idioms for [isaprop] and [isaset] goals, for [∃] ([hinhpr],
      [squash_to_prop], [hinhfun]) and for [∃!] ([use unique_exists]).
    - [Qed] for propositions, [Defined] or a term for data.
    - [Check], [About], [Print], [Locate], [Search].

    ** Pointers

    - The SSReflect chapter of the Rocq reference manual documents every
      tactic used here.
    - [docs/ssreflect.md] in this repository lists the features that were
      checked to work on UniMath, with examples from the tutorial.
    - UniMath's [Foundations/Init.v] defines [use]; [Foundations/PartA.v]
      defines [etrans] and [intermediate_path]; [MoreFoundations/Tactics.v]
      has a few more ([split3], [now], [isaprop_goal]) that the tutorial
      does not use. *)

(** ** Exercises *)

(** **** Exercise: [sigma_dirprod_swap] (recommended)

    Use one intro pattern to take the hypothesis apart. *)

Lemma sigma_dirprod_swap {X Y : UU} (P : X → UU) :
  (∑ x, P x) × Y → Y × (∑ x, P x).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [coprod_assoc_map] (practice)

    Reassociate a triple coproduct.  [case=> [x | [y | z]]] splits all three
    cases at once. *)

Lemma coprod_assoc_map {X Y Z : UU} : X ⨿ (Y ⨿ Z) → (X ⨿ Y) ⨿ Z.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [natplus_assoc] (practice)

    By induction on [n].  (UniMath: [natplusassoc].) *)

Lemma natplus_assoc (n m k : ℕ) : n + m + k = n + (m + k).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [natplus_comm] (recommended)

    By induction on [n], using [natplus_zero_r] and [natplus_succ_r].
    (UniMath: [natpluscomm].) *)

Lemma natplus_comm (n m : ℕ) : n + m = m + n.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [rewrite_shuffle] (practice)

    Use [natplusassoc] and [natpluscomm], instantiated or with a contextual
    pattern so that each rewrite hits the intended redex. *)

Lemma rewrite_shuffle (n m : ℕ) : (n + m) + (n + m) = (n + n) + (m + m).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [maponpaths_shift] (practice)

    Without [rewrite]: strip the common parts with [maponpaths]. *)

Lemma maponpaths_shift (n m k : ℕ) (e : n = m) : S (S n) + k = S (S m) + k.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [etrans_three] (practice)

    Prove it with [etrans] or [intermediate_path], not with [rewrite]. *)

Lemma etrans_three {X : UU} (a b c d : X) (e1 : a = b) (e2 : c = b) (e3 : c = d) : a = d.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [isaprop_nat_paths_fun] (practice)

    A family of equations in a set is a proposition. *)

Lemma isaprop_nat_paths_fun (f g : ℕ → ℕ) : isaprop (∏ n, f n = g n).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [exists_double_plus_two] (recommended)

    Open the hypothesis with [squash_to_prop], [hinhuniv] or [hinhfun]. *)

Lemma exists_double_plus_two (n : ℕ) :
  (∃ m, n = m + m) → ∃ k, n + 2 = k + k.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [unique_constant_function] (practice)

    There is exactly one function [f : unit → bool] with [f tt = true].
    Uniqueness needs function extensionality, and [move=> -[]] does case
    analysis on an element of [unit]. *)

Lemma unique_constant_function : ∃! f : unit → bool, f tt = true.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [pred_or_zero] (practice)

    Define the predecessor function by case analysis, as data, so that the
    next exercise holds by computation. *)

Definition pred_or_zero : ℕ → ℕ.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [pred_or_zero_computes] (practice)

    This must be provable by [idpath].  If it is not, look at how
    [pred_or_zero] ends. *)

Lemma pred_or_zero_computes : pred_or_zero 5 = 4.
Proof.
(* FILL IN HERE *)
Admitted.
