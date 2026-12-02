# Intuitionistic Propositional Logic in Rocq: a tutorial

A literate Rocq development of **intuitionistic propositional logic** (IPL)
and its two standard semantics: **Heyting algebras** (algebraic) and
**Kripke models** (relational). Every file is meant to be read from top to
bottom, and the comments explain the ideas behind each definition.

## What is formalized

| | |
|---|---|
| Formulas | `$p ⊥ ⊤ ∧ ∨ ⟶`, with `¬A := A ⟶ ⊥` |
| Proof system | `A ⊢ B` with **one formula on each side**: identity, cut, and the universal property of each connective |
| Contexts | `Γ ⊢* A := ⋀Γ ⊢ A`; all the natural-deduction rules with contexts are derivable |
| Heyting algebras | a stdpp-style unbundled interface over a **preorder** (`⊑ ⊤ ⊥ ⊓ ⊔ ⇨`), read as a cartesian closed preorder; instances: `Prop`, formulas, up-sets of a frame |
| Algebraic semantics | `A ⊨ B`: `⟦A⟧v ⊑ ⟦B⟧v` in every Heyting algebra |
| Lindenbaum algebra | `(form, ⊢)` is a Heyting algebra; completeness; it is the **free** Heyting algebra |
| Kripke semantics | forcing `w ⊩[M] A`; up-sets form a Heyting algebra and forcing is membership in `⟦A⟧` |
| Countermodels | excluded middle, double negation, Peirce, converse contraposition, Dummett, weak excluded middle, one De Morgan law |
| Kripke completeness | prime theories, Lindenbaum's lemma, the canonical model, the truth lemma, order reflection by the canonical model |

The three semantic notions coincide:

```text
  A ⊢ B   ⟺   A ⊨ B   ⟺   A ⊨ₖ B
       Lindenbaum.v   Canonical.v
```

## How the pieces fit

```text
                    ⟦·⟧v  (soundness: it is monotone)
   Lindenbaum (form, ⊢) ───────────────────────────▶ any Heyting algebra H
   = the free HA                                         ▲
        │                                                │ Up(F), for every
        │ A ↦ {Γ | A ∈ Γ}                                │ Kripke frame F
        │ (truth lemma,                                  │
        │  representation_order)                         │
        ▼                                                │
      Up(W) ─────────────── the case F = W ──────────────┘
        ▲
        │ up-closed sets
        │
   W = canonical_frame   (worlds: prime theories, ordered by ⊆)
```

- A **Heyting algebra** is an interface. Soundness is proved once for all
  of its instances.
- The **Lindenbaum algebra** is the syntax seen as one instance. Its
  existence makes completeness for all Heyting algebras almost
  immediate.
- A **Kripke frame** gives an instance whose elements are the up-closed
  sets of worlds. Forcing is membership, so Kripke soundness is a
  corollary of algebraic soundness.
- The **canonical model** goes back from syntax to a Kripke frame.
  `A ↦ ⟦A⟧` sends each formula to an up-set of prime theories, and it
  preserves and reflects `⊢` (`representation_order`). So the single
  canonical model refutes every unprovable sequent.

The [classical propositional logic](../ClassicalPropositionalLogic/README.md)
tutorial continues from here. It adds double-negation elimination to the
same calculus and Boolean algebras to the same semantics.

## Reading order

1. [`Formula.v`](Formula.v): the BHK reading, the syntax, notations, and
   the classical principles that IPL lacks.
2. [`Entails.v`](Entails.v): the calculus `A ⊢ B`, universal properties,
   monotonicity, structural rules as theorems, reasoning by cases under a
   hypothesis, negation laws, and multi-hypothesis contexts.
3. [`Heyting.v`](Heyting.v): the Heyting algebra interface, its derived
   laws, and the instance `Prop`.
4. [`Semantics.v`](Semantics.v): the interpretation `⟦A⟧v`, soundness,
   and consistency.
5. [`Lindenbaum.v`](Lindenbaum.v): the Lindenbaum algebra, completeness,
   and freeness.
6. [`Kripke.v`](Kripke.v): frames, models, forcing, the up-set algebra,
   Kripke soundness, and countermodels.
7. [`Canonical.v`](Canonical.v): prime theories, Lindenbaum's lemma, the
   truth lemma, and Kripke completeness.

## Main theorems

| File | Results |
|---|---|
| `Entails.v` | `and_spec`, `or_spec`, `imp_spec`, `case_under`, `distr`, `dni`, `triple_neg`, `de_morgan_or`, `de_morgan_and`, `not_not_excluded_middle`, `curry`, `deduction`, `ctx_orE` |
| `Heyting.v` | `impl_intro`, `impl_elim`, `impl_eval`, `impl_unique`, `distr`, `impl_top`, `double_neg_intro`, `prop_heyting`, `prop_boolean_iff` |
| `Semantics.v` | `soundness`, `soundness_prop`, `consistency` |
| `Lindenbaum.v` | `completeness`, `soundness_completeness`, `interp_hom`, `interp_unique` |
| `Kripke.v` | `forces_interp`, `forces_mono`, `kripke_soundness`, `not_excluded_middle`, `not_double_negation`, `not_peirce`, `not_contrapose_converse`, `two_not_boolean`, `not_dummett`, `not_weak_excluded_middle`, `not_de_morgan_and` |
| `Canonical.v` | `extend_least`, `prime_extension`, `truth_lemma`, `representation`, `canonical_separation`, `kripke_completeness`, `representation_order`, `heyting_iff_kripke`, `prime_extension_wlem` |

Every result outside `Canonical.v` is axiom-free: `Print Assumptions`
reports *Closed under the global context*. `Canonical.v` uses excluded
middle (`Classical_Prop.classic`) in the metatheory, to build prime
theories. This is the textbook shortcut for completeness. A constructive
proof of Kripke completeness exists for propositional IPL, because each
unprovable sequent has a finite countermodel, but it needs a cut-free
calculus and is much longer. Lindenbaum's lemma for _arbitrary_ closed
theories `form -> Prop` is a different matter: `prime_extension_wlem`
shows, without axioms, that it implies the weak excluded middle
`¬P ∨ ¬¬P` for every `P : Prop`.

## Design choices

- **One formula on each side of `⊢`.** Each rule is exactly one Heyting
  algebra law, so soundness is one lemma per case. The Lindenbaum
  instance is built directly from `and_spec`, `or_spec` and `imp_spec`.
  In exchange, `cut` is primitive and cannot be eliminated. That is why
  the countermodels go through the semantics rather than through proof
  search.
- **`∨E` without context.** Reasoning by cases next to other hypotheses
  (`case_under`) is derived through `⟶`. It is the logical counterpart of
  "every Heyting algebra is distributive".
- **Preorders, not partial orders.** Equality in a Heyting algebra is
  mutual inclusion `≃`. The Lindenbaum algebra is then `form` itself, with
  no quotient by `⊣⊢`.
- **stdpp's lattice classes.** The interface reuses `SqSubsetEq`, `Top`,
  `Bottom`, `Meet`, `Join` and adds `HImpl` (`⇨`). `Proper` instances make
  `rewrite` work with `⊢`, `⊣⊢`, `⊑` and `≃`.
- **Notation.** The formula connectives `∧ ∨ ¬ ⊥ ⊤` live in `ipl_scope`,
  which is bound to `form`, so they coexist with Rocq's `Prop`
  connectives and stdpp's `⊤ ⊥`. Object-level implication is `⟶`, which
  keeps it apart from Rocq's `→`. Constructors are prefixed with `F`
  (`FTop`, …) so they do not clash with stdpp's `Top` and `Bottom` classes.

## References

- A. Heyting, *Die formalen Regeln der intuitionistischen Logik* (1930).
- S. Kripke, *Semantical analysis of intuitionistic logic I* (1965).
- A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics*, vol. 1,
  ch. 2 and 13 (1988).
- H. Rasiowa and R. Sikorski, *The Mathematics of Metamathematics* (1963).
- D. van Dalen, *Logic and Structure*, ch. 5 (Springer).
- M. Dummett, *A propositional calculus with denumerable matrix*, JSL 24 (1959).
