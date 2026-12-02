# Classical Propositional Logic in Rocq: a tutorial

A literate Rocq development of **classical propositional logic** (CPL) and
**Boolean algebras**. It is a sequel to the
[intuitionistic propositional logic](../IntuitionisticPropositionalLogic/README.md)
tutorial and reuses its formulas, its single-formula sequents `A ⊢ B`, its
Heyting algebra interface, and its interpretation `⟦A⟧v`. Each file is
meant to be read from top to bottom.

## The idea in one table

| | intuitionistic | classical |
|---|---|---|
| Proof system | `A ⊢ B` | `A ⊢c B` = the same rules + `¬¬A ⊢c A` |
| Algebras | Heyting algebras | Boolean algebras = Heyting + `∼∼x ⊑ x` |
| Lindenbaum algebra | `(form, ⊢)` is the free Heyting algebra | `(form, ⊢c)` is the free Boolean algebra |
| Small complete models | no single finite Heyting algebra; the single canonical Kripke model, which is infinite | the single finite algebra `bool`: truth tables |
| Decidable | yes, but not shown here | yes: `Decision (A ⊢c B)` by truth tables |

Glivenko's theorem connects the two columns: `A ⊢c B ⟺ ¬¬A ⊢ ¬¬B`.

## What is formalized

| | |
|---|---|
| Proof system | the intuitionistic rules (prefixed `c`) plus double-negation elimination `cdne`; embedding `ipl_to_cpl` |
| Classical laws | excluded middle, proof by cases, Peirce, material implication, both De Morgan laws, converse contraposition, Dummett |
| Choice of axiom | the excluded middle, double negation and Peirce schemes yield one another intuitionistically; DNE for `A` alone does not give excluded middle for `A` |
| Boolean algebras | Heyting algebras with `⊤ ⊑ x ⊔ ∼x`; double negation, material implication, De Morgan, unique complements; the instance `bool` |
| Algebraic semantics | soundness and completeness for all Boolean algebras, through the classical Lindenbaum algebra, which is the free Boolean algebra |
| Truth tables | Kalmár's lemma, completeness for `bool`, a verified decision procedure, proofs by `vm_compute` |
| Glivenko | `A ⊢c B ⟺ ¬¬A ⊢ ¬¬B`; classical and intuitionistic logic agree on negations |

## Reading order

1. [`Entails.v`](Entails.v): the classical calculus, classical laws, and
   the choice between excluded middle, double negation and Peirce.
2. [`Boolean.v`](Boolean.v): the Boolean algebra interface, its laws, and
   the two-element algebra `bool`.
3. [`Semantics.v`](Semantics.v): soundness and completeness for Boolean
   algebras. Also, why Boolean algebras are too few for IPL.
4. [`TruthTables.v`](TruthTables.v): Kalmár's completeness proof for
   truth tables, and deciding `⊢c`.
5. [`Glivenko.v`](Glivenko.v): classical logic as the double-negation
   fragment of intuitionistic logic.

## Main theorems

| File | Results |
|---|---|
| `Entails.v` | `ipl_to_cpl`, `lem`, `by_cases`, `cpeirce`, `material_imp`, `cde_morgan_and`, `contrapose_converse`, `cdummett`, `lem_gives_dne`, `peirce_gives_dne`, `dne_gives_peirce`, `dne_gives_lem`, `dne_not_gives_lem`, `ipl_strictly_weaker` |
| `Boolean.v` | `not_not_lem`, `boolean_iff_dne`, `ba_cases`, `double_negation`, `material`, `de_morgan_meet`, `complement_unique`, `bool_boolean` |
| `Semantics.v` | `boolean_soundness`, `boolean_completeness`, `cinterp_hom`, `cinterp_unique`, `ipl_boolean_sound`, `ipl_boolean_incomplete` |
| `TruthTables.v` | `kalmar`, `elim_atoms`, `tt_completeness`, `tt_sound_complete`, `cpl_consistency`, `tt_check_correct`, `centails_dec`, `peirce_by_truth_table` |
| `Glivenko.v` | `nn_and`, `nn_imp_intro`, `nn_imp_elim`, `glivenko`, `glivenko_theorems`, `negations_agree`, `consistency_from_ipl` |

Every result is axiom-free: `Print Assumptions` reports *Closed under the
global context*. Classical _object_ logic needs no classical _metatheory_.
Kalmár's proof is constructive, and truth tables are decidable.

## Design choices

- **One extra axiom, as a sequent.** `¬¬A ⊢c A` has one formula on each
  side, like every other rule. It is the logical form of the Boolean law
  `∼∼x ⊑ x`. Soundness therefore gains exactly one case.
- **A separate inductive `⊢c`**, with every rule, rather than "IPL plus
  hypotheses". Classical derivations can then be inspected by induction,
  which Glivenko's theorem does. Intuitionistic lemmas are reused through
  `ipl_to_cpl` (tactic `chyp`).
- **`BooleanAlgebra` extends `Heyting`.** Every Heyting law, `⟦·⟧`, and
  `valid_in` apply to Boolean algebras unchanged. `∼x` is notation for
  `x ⇨ ⊥` in `heyting_scope`.
- **Kalmár's lemma is intuitionistic.** It is stated with `⊢`, not `⊢c`.
  Classical reasoning enters only when atoms are eliminated, through one
  excluded middle `$p ∨ ¬$p` per atom.

## Sequel

[Classical first-order logic](../ClassicalFirstOrderLogic/README.md)
adds quantifiers and equality, and replaces Boolean algebras with
cylindric algebras.

## References

- V. Glivenko, *Sur quelques points de la logique de M. Brouwer* (1929).
- L. Kalmár, *Über die Axiomatisierbarkeit des Aussagenkalküls* (1935).
- E. Mendelson, *Introduction to Mathematical Logic*, §1.4 (Kalmár's proof).
- H. Rasiowa and R. Sikorski, *The Mathematics of Metamathematics* (1963).
- A. S. Troelstra and H. Schwichtenberg, *Basic Proof Theory*, §2.3
  (negative translations).
