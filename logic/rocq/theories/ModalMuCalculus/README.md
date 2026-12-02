# The Modal μ-Calculus in Rocq: a tutorial

A literate Rocq development of the **modal μ-calculus** of Kozen (1983):
modal logic over labelled transition systems, extended with least and
greatest fixed points. A least fixed point `μX. φ` is the least set
closed under the operator of `φ`. For reachability `μX. p ∨ ◇X` this
means reaching `p` in finitely many steps. With universal branching the
number of steps need not be bounded: in `Semantics.v`, a state
satisfies `μX. □X` (every path ends) yet belongs to no finite
approximant (`omega_approximants`). A greatest fixed point `νX. φ` is
the largest set `S` with `S ⊆ F(S)`. Whether it describes something
that persists along transitions depends on the body. For `νX. p ∧ □X`
the set stays inside the `p`-states and is closed under taking
successors, so it is an invariant; `νX. ◇X` gives infinite paths. But
`νX. p` is just the set of `p`-states, which a transition can leave.
The tutorial starts from the Knaster–Tarski theorem for sets, gives the
syntax and
the set semantics, proves Kozen's axioms sound, works out what the
standard temporal formulas mean, and ends with the invariance of the
logic under bisimulation. Each file is meant to be read from top to
bottom.

The [fixed-point logic](../FixedPointLogic/README.md) tutorial builds on the first
file, `FixedPoints.v`.

## What is formalized

| | |
|---|---|
| Fixed points | sets as predicates `X → Prop`, ordered by `⊆` and compared by `≡`; `lfp` as the intersection of prefixed points and `gfp` as the union of postfixed points; **Knaster–Tarski**; induction (Park) and coinduction; duality by complement (classical); approximants from below and above |
| Syntax | formulas in **negation normal form**: `#p ¬#p $x ⊤ ⊥ ∧ ∨ □{a} ◇{a} μ' ν'`; fixpoint variables as de Bruijn indices; defined negation `neg` (De Morgan dual); renaming and parallel substitution `φ.[σ]`, `φ.[ψ/]`; free-variable bounds `fbound`, `closed`, both decidable |
| Semantics | labelled transition systems with one transition relation per action; `⟦φ⟧ρ` as a set of states, with `μ'` and `ν'` read as `lfp` and `gfp`; satisfaction `s ⊨ φ`; monotonicity, the substitution lemma, unfolding, induction and coinduction for formulas; `neg` is complement for closed formulas (classical) |
| Approximants | the finite iterates lie below `⟦μ' φ⟧ρ` and stable iterates equal it; an infinite LTS where `μX. □X` is not reached by any finite iterate |
| Proof system | `φ ⊢ ψ`, Kozen's axioms adapted to negation normal form: lattice rules, distributivity, the modal rules with Dunn's two interaction laws, complement rules for closed formulas, `μ`-fold and Park induction, `ν`-unfold and coinduction |
| Proof theory | **soundness**, consistency, the side condition `closed φ` is needed; contraposition for closed formulas; derivations are closed under substitution; monotonicity of every connective and of substitution; derived `μ`-unfold and `ν`-fold; for closed instances, both `ν` rules derived from the `μ` rules |
| Temporal properties | `EF`, `AG`, `μX. □X`, `νX. ◇X` and the fairness formula `νX. μY. (p ∧ ◇X) ∨ ◇Y` are characterized by `rtc`, `Acc`, and coinductive predicates for infinite paths and infinitely many visits |
| Bisimulation | bisimulations between two LTS; **invariance**: related states satisfy the same formulas, for open formulas under related environments; no formula expresses "this state has a self-loop" |

## Reading order

1. [`FixedPoints.v`](FixedPoints.v): sets as predicates, the
   Knaster–Tarski theorem, induction and coinduction, duality, and
   approximants.
2. [`Syntax.v`](Syntax.v): formulas, negation normal form, the defined
   negation, de Bruijn indices, renaming and substitution, free
   variables.
3. [`Semantics.v`](Semantics.v): labelled transition systems, the
   meaning of a formula, the substitution and unfolding theorems,
   negation as complement, and approximants.
4. [`Kozen.v`](Kozen.v): the proof system, soundness, derived rules,
   closure under substitution, the derived halves of the fixed-point
   equations, duality of the fixed-point rules, and example
   derivations.
5. [`Temporal.v`](Temporal.v): reachability, invariants, termination,
   infinite paths, fairness, and a discussion of alternation depth.
6. [`Bisimulation.v`](Bisimulation.v): bisimulations, the invariance
   theorem, and a property that no formula expresses.

## Main theorems

| File | Results |
|---|---|
| `FixedPoints.v` | `lfp_ind`, `lfp_fixed`, `lfp_least`, `gfp_coind`, `gfp_fixed`, `gfp_greatest`, `lfp_mono`, `gfp_mono`, `dual_monotone`, `lfp_compl`, `gfp_compl`, `approx_lfp`, `approx_stable`, `gfp_coapprox`, `coapprox_stable` |
| `Syntax.v` | `neg_involutive`, `neg_fsubst`, `neg_inst`, `fsubst_fsubst`, `fren_S_inst`, `fsubst_inst`, `closed_fsubst`, `fbound_inst`, `closed_unfold_mu`, `closed_unfold_nu`, `closed_dec` |
| `Semantics.v` | `den_mono`, `den_monotone`, `den_closed`, `sat_den`, `den_fsubst`, `den_inst`, `den_mu_unfold`, `den_nu_unfold`, `den_mu_ind`, `den_nu_coind`, `den_neg`, `sat_neg`, `den_mu_stable`, `den_nu_stable`, `omega_None_sat`, `omega_approximants` |
| `Kozen.v` | `soundness`, `sat_soundness`, `consistency`, `compl_bot_open`, `compl_top_open`, `contrapose`, `contrapose_iff`, `entails_fsubst`, `fsubst_mono`, `mu_unfold`, `nu_fold`, `mu_nu`, `nu_unfold_from_mu`, `nu_coind_from_mu`, `ExampleDerivations.AG_EF` |
| `Temporal.v` | `den_EF`, `den_AG`, `neg_EF`, `sat_AG_neg`, `den_mu_box`, `den_nu_dia`, `inf_path_not_Acc`, `den_EGF`, `inf_visits_inf_path` |
| `Bisimulation.v` | `den_bisim`, `bisim_den`, `bisim_sat`, `loop_chain_bisim`, `chain_inf_path`, `no_self_loop_formula` |

Most results are axiom-free: `Print Assumptions` reports *Closed under the
global context*. The only axiom used anywhere is `classic` from
`Stdlib.Classical_Prop`, and only where complements are involved:

- `lfp_compl` and `gfp_compl`: double complements cancel only with
  excluded middle;
- `den_neg` and `sat_neg`, and corollaries such as `sat_AG_neg` and
  `inf_path_not_Acc`: `neg φ` is the complement of `φ`;
- `soundness` and everything proved through it (`sat_soundness`,
  `consistency`, `compl_bot_open`, `compl_top_open`,
  `ExampleDerivations.AG_EF_sat`): the complement rules and the
  interaction law `box_or` are sound only classically.

Induction, coinduction, the substitution and unfolding theorems, all
derivations in the calculus, the temporal characterizations `den_EF`,
`den_AG`, `den_mu_box`, `den_nu_dia`, `den_EGF`, and the invariance
theorem `bisim_den` use no axiom.

## Design choices

- **Sets are predicates, equality is `≡`.** A set of states is
  `state M → Prop`, and two sets are equal when they have the same
  elements. Functional and propositional extensionality are never
  used. Inclusion and equivalence reuse stdpp's `⊆` and `≡`.
- **Fixed points by Knaster–Tarski, for any operator.** `lfp F` and
  `gfp F` are defined for every `F`. Induction and coinduction need no
  monotonicity; only the fixed-point equations do.
- **Negation normal form.** Negation appears only in front of atomic
  propositions, and every connective comes with its dual. Every formula
  is then monotone in its variables (`den_mono`), so no positivity side
  condition is needed. Negation is the defined De Morgan dual `neg`,
  which is the complement for closed formulas.
- **de Bruijn indices for fixpoint variables.** `μ'` and `ν'` bind the
  variable `0` of their body. Substitution is written by hand in the
  style of Autosubst: renamings first, then substitutions that use
  renamings under binders. All lemmas are stated pointwise.
- **Environments everywhere.** The meaning `⟦φ⟧ρ` is defined for open
  formulas. Satisfaction `s ⊨ φ` uses the empty environment; for closed
  formulas the environment does not matter (`sat_den`). The proofs of
  soundness and of bisimulation invariance go through open formulas.
- **One formula on each side of `⊢`.** As in the propositional
  tutorials, the rules are the laws of the algebra of sets: a
  distributive lattice with operators `□{a}` and `◇{a}`, complements
  for closed formulas, and least and greatest fixed points. There is no
  implication, so distributivity is an axiom, and Dunn's two
  interaction laws `box_dia` and `box_or` link `□` and `◇`.
- **Complement rules only for closed formulas.** `neg ($0) = $0`, so the
  open instances of `φ ∧ neg φ ⊢ ⊥` and `⊤ ⊢ φ ∨ neg φ` are false
  (`compl_bot_open`, `compl_top_open`). The rules carry the decidable
  side condition `closed φ`.
- **Only soundness for the calculus.** Kozen's axioms are complete
  (Walukiewicz, 2000), but that theorem is about Kozen's original
  system with full negation, and its proof is long. It is not
  formalized, and we do not prove that the adaptation here is complete.
- **Rocq's own fixed points as specifications.** Least fixed points are
  compared with inductive definitions (`rtc`, `Acc`), and greatest fixed
  points with coinductive ones (`inf_path`, `inf_visits`), proved by
  `cofix`.

Two naming notes. `Kozen.v` and `Temporal.v` both have fold and unfold
lemmas: the rules of the calculus are `mu_fold`, `mu_unfold`, `nu_fold`,
`nu_unfold`, and the semantic inclusions are `den_mu_fold_env` and so on.
The approximants of `FixedPoints.v` are called `approx` and `coapprox`,
which avoids a clash with the `approx` functions that stdpp re-exports.

## Possible extensions

- Completeness of the calculus, at least for a fragment.
- The finite model property, and termination of fixed-point iteration
  on finite systems in at most as many steps as there are states. This
  bound is a statement of classical set semantics (`one_state_bound_em`
  shows why); constructively it calls for an effective finite model,
  with a duplicate-free enumeration of the states and decidable labels,
  transitions and environments, and a verified iteration algorithm.
- A model checker, proved correct against `den`.
- The converse of invariance on finitely branching systems
  (Hennessy–Milner), and the strictness of the alternation hierarchy.

## References

- D. Kozen, *Results on the propositional μ-calculus*, Theoretical
  Computer Science 27 (1983).
- A. Tarski, *A lattice-theoretical fixpoint theorem and its
  applications*, Pacific Journal of Mathematics 5 (1955).
- D. Park, *Fixpoint induction and proofs of program properties*,
  Machine Intelligence 5 (1969).
- J. M. Dunn, *Positive modal logic*, Studia Logica 55 (1995).
- I. Walukiewicz, *Completeness of Kozen's axiomatisation of the
  propositional μ-calculus*, Information and Computation 157 (2000).
- D. Janin and I. Walukiewicz, *On the expressive completeness of the
  propositional mu-calculus with respect to monadic second order logic*,
  CONCUR 1996.
- J. Bradfield, *The modal mu-calculus alternation hierarchy is strict*,
  Theoretical Computer Science 195 (1998).
- J. Bradfield and C. Stirling, *Modal mu-calculi*, in the Handbook of
  Modal Logic (2007).
- A. Arnold and D. Niwiński, *Rudiments of μ-calculus* (2001).
- R. Milner, *Communication and Concurrency* (1989), on bisimulation.
- S. Schäfer, T. Tebbi and G. Smolka, *Autosubst: reasoning with de
  Bruijn terms and parallel substitutions*, ITP 2015.
