# Fixed-Point Logic in Rocq: a tutorial

A literate Rocq development of **least fixed-point logic**, FO(LFP):
first-order logic extended with inductive definitions. If `φ(R, ȳ)` is a
formula in which the `k`-ary relation variable `R` occurs only
positively, then `[lfp_{R,ȳ} φ](x̄)` says that the tuple `x̄` lies in the
least relation `R` with `φ(R, ȳ) ⟺ R(ȳ)`. Transitive closure, the
well-founded part of a relation and the existence of an infinite path
are not first-order definable, and each of them is a single formula
here. The tutorial gives the syntax and the semantics, proves the
fixed-point rules and negation duality, works out these classic
examples, and shows that the modal μ-calculus is the fragment of
FO(LFP) reached by its standard translation. Each file is meant to be
read from top to bottom.

It builds on the first file of the
[modal μ-calculus](../ModalMuCalculus/README.md) tutorial,
`ModalMuCalculus/FixedPoints.v` (Knaster–Tarski for sets), and the last
file uses the μ-calculus semantics and its bisimulation results.

There is no proof system. FO(LFP) can define the natural numbers up to
isomorphism, so its valid sentences are not recursively enumerable and
no effective calculus is complete for them. `Syntax.v` explains this
argument; it is not formalized. The tutorial studies semantics and
expressiveness only.

## What is formalized

| | |
|---|---|
| Syntax | relational first-order formulas in **negation normal form**: `p⟨xs⟩ ∼p⟨xs⟩ x ≐ y x ≭ y $r⟨xs⟩ ⊤ ⊥ ∧ ∨ ∀' ∃'`, and the fixed points `lfp[k] φ ⟨xs⟩`, `gfp[k] φ ⟨xs⟩`; two sorts of de Bruijn indices, for individual and for relation variables; relation symbols of any arity and no function symbols; defined negation `neg` (De Morgan dual, swapping `lfp` and `gfp`); renaming of individual variables |
| Semantics | structures with a nonempty domain; satisfaction `ρ ⊨[η] φ` under total environments for individual and relation variables; a fixed point is `lfp` or `gfp` of an operator on relations, with a **length guard**: a least fixed point is false on tuples of the wrong length and a greatest fixed point is true on them |
| Metatheory | extensionality, **monotonicity** in every relation variable (no positivity side condition), unfolding, induction and coinduction for fixed-point formulas, renaming, and **negation duality** `ρ ⊨[∁η] neg φ ⟺ ¬ (ρ ⊨[η] φ)` (classical) |
| Examples | transitive closure, the well-founded part and infinite paths, characterized by stdpp's `tc`, Rocq's `Acc` and stdpp's coinductive `ex_loop`; the finite stages of transitive closure are paths of bounded length, and their union is the least fixed point |
| Standard translation | inhabited (in particular pointed) labelled transition systems as structures; the translation `ST` of μ-calculus formulas into formulas with at most one free individual variable; **correctness** for open formulas; the translated formula depends only on the current state, in every structure; FO(LFP) can say "this state has a self-loop" and no translated formula can |

## Reading order

1. [`Syntax.v`](Syntax.v): what first-order logic cannot say, why there
   is no proof system, formulas, the two sorts of de Bruijn indices,
   notations, negation and renaming.
2. [`Semantics.v`](Semantics.v): structures, environments, satisfaction,
   tuples of the wrong length, monotonicity, the fixed-point rules,
   renaming and negation duality.
3. [`Examples.v`](Examples.v): transitive closure, the well-founded part
   of a relation, infinite paths, and the stages of an induction.
4. [`MuTranslation.v`](MuTranslation.v): transition systems as
   structures, the standard translation, transport of fixed points
   between sets and unary relations, correctness, and a remark on
   expressiveness.

## Main theorems

| File | Results |
|---|---|
| `Syntax.v` | `neg_involutive`, `ren_neg` |
| `Semantics.v` | `den_ext`, `den_mono`, `step_monotone`, `gstep_monotone`, `step_length`, `gstep_length`, `den_lfp_length`, `den_gfp_length`, `den_lfp_unfold`, `den_lfp_ind`, `den_gfp_unfold`, `den_gfp_coind`, `den_ren`, `den_neg`, `den_neg'` |
| `Examples.v` | `tc_form_spec`, `acc_form_spec`, `loop_form_spec`, `tc_stage`, `tc_form_stages` |
| `MuTranslation.v` | `ST_ren`, `ST_var0`, `lfp_transport`, `gfp_transport`, `ST_correct`, `ST_correct_rel_of`, `sat_ST`, `inf_path_ex_loop`, `self_loop_not_modal` |

Most results are axiom-free: `Print Assumptions` reports *Closed under the
global context*. The only axiom used is `classic` from
`Stdlib.Classical_Prop`, in these places:

- `den_neg` and `den_neg'`: De Morgan's laws for `∧` and `∀'`, and the
  duality `lfp_compl`, `gfp_compl` of the fixed points;
- `acc_form_spec`: the implication `E(y, x) → W(y)` is written in
  negation normal form as `¬E(y, x) ∨ W(y)`, and proving it needs to
  decide whether the edge exists;
- `ST_correct` and its corollaries `ST_correct_rel_of`, `sat_ST`,
  `inf_path_ex_loop` and `self_loop_not_modal`: the box case has the
  same negation normal form problem. `inf_path_ex_loop` concerns a
  formula without a box, and inherits the axiom only through the
  general theorem.

Monotonicity, the fixed-point rules, renaming, the length lemmas,
`tc_form_spec`, `loop_form_spec`, the stages of transitive closure,
`ST_ren`, `ST_var0` and the transport lemmas use no axiom.

## Design choices

- **Negation normal form instead of a positivity check.** Negation is
  applied only to atoms `p⟨xs⟩` and `x ≐ y`, never to a relation
  variable. So every formula is monotone in its relation variables
  (`den_mono`) and every fixed point exists, with no side condition.
  Full negation is the defined operation `neg`. It leaves relation
  variables alone, so `den_neg` complements the relation environment.
  It is ordinary negation only for formulas without free relation
  variables.
- **Two sorts of de Bruijn indices.** `∀'` and `∃'` bind individual
  variable `0`. `lfp[k]` and `gfp[k]` bind relation variable `0` and the
  individual variables `0 … k-1` at once, and the outer individual
  variable `i` becomes `k+i` inside. The arguments `⟨xs⟩` are in the
  outer scope.
- **Relations are sets of lists, guarded by length.** Symbols have no
  fixed arity, and relation variables denote sets of lists of any
  length. The operator of `lfp[k] φ` keeps only lists of length `k`;
  the operator of `gfp[k] φ` admits every list of another length.
  These two guards are dual, so `neg` still swaps `lfp` and `gfp`. A
  fixed point applied to the wrong number of arguments is false (`lfp`)
  or true (`gfp`) (`den_lfp_length`, `den_gfp_length`), and the meaning
  of a formula never depends on a chosen element of the domain. The
  guards also act inside a well-sized call whose body misuses the
  recursive variable: `gfp[1] ($0⟨[]⟩) ⟨[0]⟩` is always true
  (`gfp_wrong_arity_body`). Comparisons with arity-checked FO(LFP) apply
  to formulas that respect each binder's arity.
- **Fixed points from the μ-calculus library.** `lfp` and `gfp` are those
  of `ModalMuCalculus.FixedPoints`, applied to operators on
  `list (dom M) → Prop`. Sets are compared with `≡`, pointwise `↔`;
  functional and propositional extensionality are never used.
- **Rocq's own fixed points as specifications.** Least fixed points are
  compared with inductive definitions (`tc`, `Acc`, `nsteps`), and the
  greatest fixed point with the coinductive `ex_loop`, proved by
  `cofix`.
- **One numbering for propositions and actions.** In `lts_structure`,
  the relation symbol `n` applied to one variable is the proposition
  `n`, and applied to two variables it is the action `n`. No coding of
  pairs is needed.
- **Correctness for every agreeing environment.** `ST_correct` holds for
  every relation environment that agrees with the μ-calculus
  environment on one-element tuples. Inside a fixed point the relation
  variable is arbitrary, so this generality is what makes the induction
  go through. The fixed-point case is the transport lemma
  (`lfp_transport`, `gfp_transport`).
- **Names shared with the μ-calculus.** Both libraries have modules
  called `Syntax` and `Semantics` and define `form`, `neg`, `scons` and
  `den`. `MuTranslation.v` imports FO(LFP) last, so the short names
  mean its versions there, and the μ-calculus is used through its
  constructors and the notations `⟦φ⟧ρ` and `s ⊨ φ`.

## Not formalized

The following facts are explained in the prose and not proved:
non-axiomatizability, the Immerman–Vardi theorem (on finite ordered
structures FO(LFP) captures polynomial time) and the bound of `nᵏ`
stages, the failure of first-order definability for the examples, the
Janin–Walukiewicz theorem, and Otto's characterization of the
bisimulation-invariant polynomial-time properties. The FO(LFP)
results among these concern standard FO(LFP), whose formation rules
fix an arity for every relation symbol and relation variable.
Transferring them here would need a well-formedness judgement on
`form` (argument lengths at atoms and fixed-point calls, the binder's
arity pushed for its body) and a theorem that, on well-formed
formulas, the list semantics restricted to `k`-tuples is the usual
one.

## References

- Y. N. Moschovakis, *Elementary Induction on Abstract Structures* (1974).
- N. Immerman, *Relational queries computable in polynomial time*,
  Information and Control 68 (1986); STOC 1982.
- M. Y. Vardi, *The complexity of relational query languages*, STOC 1982.
- H.-D. Ebbinghaus and J. Flum, *Finite Model Theory* (1995), chapter 8
  (fixed-point logics).
- L. Libkin, *Elements of Finite Model Theory* (2004), chapter 10.
- E. Grädel et al., *Finite Model Theory and Its Applications* (2007),
  chapter 3 (Grädel, *Finite model theory and descriptive complexity*).
- J. van Benthem, *Modal Correspondence Theory*, PhD thesis (1976), for
  the standard translation.
- D. Janin and I. Walukiewicz, *On the expressive completeness of the
  propositional mu-calculus with respect to monadic second order logic*,
  CONCUR 1996.
- M. Otto, *Bisimulation-invariant PTIME and higher-dimensional
  μ-calculus*, Theoretical Computer Science 224 (1999).
- A. Tarski, *A lattice-theoretical fixpoint theorem and its
  applications*, Pacific Journal of Mathematics 5 (1955).
