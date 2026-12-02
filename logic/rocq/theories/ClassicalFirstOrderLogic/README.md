# Classical First-Order Logic in Rocq: a tutorial

A literate Rocq development of **classical first-order logic** with
equality and its algebra, **Tarski's cylindric algebras**. It continues
the [intuitionistic](../IntuitionisticPropositionalLogic/README.md) and
[classical](../ClassicalPropositionalLogic/README.md) propositional
tutorials and keeps their style: one formula on each side of `⊢`, and
proof rules that line up with algebraic laws. Each file is meant to be
read from top to bottom.

## Two views of the same logic

| | Indexed by context (hyperdoctrine) | One algebra for all contexts (cylindric) |
|---|---|---|
| Judgement | `Γ ∣ A ⊢ B` | `A ⊑ B` |
| Objects | all formulas; `Γ` is bookkeeping and does not bound free variables. Intended reading: formulas with `ffresh ≤ Γ` | all formulas, with all variables in scope: dimension ω |
| `∃`, `∀` | adjoints of weakening `A ↦ A.[↑]` between `Γ+1` and `Γ` | cylindrification `𝖼[i]` (`∃xᵢ`) and its dual |
| Equality | the rules `≐I`, `≐E` (Leibniz) | diagonals `𝖽[i,j]` (`xᵢ = xⱼ`) |
| Substitution | `A.[σ]`, by arbitrary terms | replacing `xᵢ` by `xⱼ`: `𝖼[i] (𝖽[i,j] ⊓ x)` for `i ≠ j` (variables only) |

The two views meet in `Lindenbaum.v`. Cylindrification is weakening after
existential quantification, `𝖼[0] A = (∃' A).[↑]`. It is the closure
operator (monad) of the adjunction `∃ ⊣ wk`.

## What is formalized

| | |
|---|---|
| Syntax | terms with function symbols of any arity, formulas with relation symbols of any arity, `≐`, `⊥ ⊤ ∧ ∨ ⟶`, `∀'`, `∃'`; de Bruijn indices |
| Substitution | parallel substitutions written by hand, without Autosubst: `A.[σ]`, `t .: σ`, `↑`, `⇑σ`, with extensionality and composition proved pointwise, so no functional extensionality |
| Proof system | `Γ ∣ A ⊢ B`: the classical propositional rules in a fixed context, natural-deduction rules for `∀'` and `∃'`, reflexivity and Leibniz's law for `≐` |
| Structure | substitution is admissible; the context does not affect provability; **`∃ ⊣ wk ⊣ ∀`**; Frobenius; `∀' A ⊣⊢ ¬∃'¬A`; symmetry and transitivity of `≐` |
| Propositional reuse | every classical propositional derivation embeds; the tactic `taut` proves propositional tautologies by truth tables |
| Cylindric algebras | the axioms C1–C7 over a preorder; closure operator, independence, the adjunctions `cyl_adj` and `ucyl_adj`, symmetric diagonals |
| Set algebras | sets of assignments `ℕ → D` form a cylindric algebra |
| Lindenbaum algebra | the formulas form a cylindric algebra, with `𝖼[i] A := ∃' A.[cylsub i]` and `𝖽[i,j] := $i ≐ $j` |
| Tarski semantics | structures, nonempty domains (`Inhabited (dom M)`), satisfaction over total assignments `ρ : ℕ → dom M`, validity `Γ ∣ A ⊨[M] B` and `Γ ∣ A ⊨cl B`, the substitution lemma, soundness, consistency; `⟦·⟧M` preserves every cylindric operation |
| Completeness | Henkin witnesses as fresh variables, a maximal consistent theory, the term model (terms modulo provable equality, by least representatives), the truth lemma; **Gödel completeness** `Γ ∣ A ⊢ B ↔ Γ ∣ A ⊨cl B`; a consistent formula has a countable model; the interpretations preserve and reflect the order (**representability**), and the Lindenbaum algebra is locally finite |

## Reading order

1. [`Syntax.v`](Syntax.v): terms, formulas, de Bruijn indices, and the
   substitution lemmas.
2. [`Entails.v`](Entails.v): the calculus `Γ ∣ A ⊢ B`, admissible
   substitution, and the adjunctions `∃ ⊣ wk ⊣ ∀`.
3. [`Cylindric.v`](Cylindric.v): the cylindric algebra interface, its
   laws, and set algebras.
4. [`Lindenbaum.v`](Lindenbaum.v): the formulas form a cylindric algebra.
5. [`Structures.v`](Structures.v): Tarski's semantics, soundness, and
   satisfaction as a homomorphism of cylindric algebras.
6. [`Completeness.v`](Completeness.v): Gödel's completeness theorem by
   Henkin's method, and representability of the Lindenbaum algebra.

## Main theorems

| File | Results |
|---|---|
| `Syntax.v` | `term_ind'`, `fsubst_ext`, `fsubst_comp`, `inst_subst`, `shift_up`, `form_countable` |
| `Entails.v` | `subst_entails`, `ctx_change`, `ex_adj`, `all_adj`, `frobenius`, `all_ex_dual`, `ex_all_dual`, `eq_sym`, `eq_trans`, `cpl_embed`, `tautology` |
| `Cylindric.v` | `cyl_idem`, `cyl_adj`, `ucyl_adj`, `indep_neg`, `diag_elim`, `diag_sym`, `cset_cylindric` |
| `Lindenbaum.v` | `cyl_zero`, `fcyl_fresh`, `fcyl_diag_subst`, `ex_swap`, `lind_cylindric` |
| `Structures.v` | `sat_subst`, `sat_fresh_ext`, `valid_in_consistent`, `soundness`, `consistency`, `interp_cyl`, `interp_diag` |
| `Completeness.v` | `generalize_fresh`, `henkin_step`, `T_max`, `T_henkin`, `rep_eq`, `truth`, `model_existence`, `countable_model_existence`, `completeness`, `sound_complete`, `representation` |

Most results are axiom-free: `Print Assumptions` reports *Closed under the
global context*. The exceptions:

- `cset_cylindric` uses `classic`: a set of assignments contains an
  assignment or not;
- `soundness` and `consistency` use `classic`: `¬¬A ⊢ A` is valid when
  satisfaction is a `Prop`;
- `T_max`, `T_henkin`, `rep_eq`, `truth`, `model_existence`,
  `countable_model_existence`, `completeness`, `sound_complete` and
  `representation` use both `classic` and
  `constructive_definite_description`, through the library theorem
  `excluded_middle_informative`. The Henkin construction branches on
  "is this stage consistent?", and the term model picks the least
  representative of each class of provably equal terms. These are
  dependencies of this proof, not lower bounds: undecidability of
  validity alone does not rule out a constructive completeness proof.

## Design choices

- **De Bruijn indices.** A context is a number `Γ`, and the variables
  intended to be in scope are `0 … Γ-1`. The judgement does not enforce
  this: `0 ∣ ⊤ ⊢ $17 ≐ $17` is derivable, which is why `ctx_change`
  holds. Bound variables have no names, so formulas never
  need renaming. Quantifier rules use the weakening `C.[↑]` where
  textbooks write "`x` not free in `C`".
- **Hand-written substitution.** Terms have no binders, so the term lemmas
  are plain inductions. Only formulas need `⇑σ`. Two lemmas,
  `fsubst_ext` and `fsubst_comp`, carry the theory.
- **Symbols are numbers.** Every countable signature can be numbered, and
  symbols take argument lists of any length. This avoids section
  parameters in every file, and `Countable form` comes for free.
- **Textbook quantifier rules, adjunctions as theorems.** `∀I`, `∀E`,
  `∃I`, `∃E` are the primitive rules. The inverse directions of the
  adjunctions need admissible substitution, which is proved by induction
  over derivations. Taking them as rules would break that induction.
- **Nonempty domains.** A structure carries `Inhabited (dom M)`, as the
  calculus requires: `0 ∣ ⊤ ⊢ ∃' ⊤` is provable. With numbered function
  symbols the field is redundant, since `fn M 0 [] : dom M`, but it makes
  the convention explicit. In a signature that admitted empty domains,
  an empty structure would validate every sequent, even `⊤ ⊢ ⊥`. The
  context records which algebra a judgement lives in, but does not
  change provability (`ctx_change`).
- **Cylindric algebras over a preorder.** As with Heyting algebras, `≃` is
  mutual inclusion, so monotonicity of `𝖼[i]` is stated as an axiom. Set
  algebras require their sets to be closed under pointwise equality of
  assignments, which avoids functional extensionality.
- **Function symbols live in the syntax, not the algebra.** Cylindric
  algebras algebraize relations: terms are not elements. So there is no
  "complete for all cylindric algebras" theorem. Instead, satisfaction in
  a structure is a homomorphism from the Lindenbaum algebra into a set
  algebra.
- **Total assignments, not tuples.** `Γ ∣ A ⊨[M] B` quantifies over
  `ρ : ℕ → dom M`, the points of the ω-dimensional space of the cylindric
  set algebra, not over `(dom M)ᴳ`. The definition does not look at `Γ`.
  When `ffresh A ≤ Γ` and `ffresh B ≤ Γ`, only the first `Γ` values
  matter (`sat_fresh_ext`). Domains are nonempty, so every tuple extends
  to a total assignment, and for such formulas the two readings agree.
- **Henkin witnesses are variables.** No constants are added to the
  signature. The witness for `∃' D` at stage `F` is the variable
  `k = ffresh (F ∧ ∃' D)`, fresh for both formulas because every free
  index lies strictly below its bound. `generalize_fresh` justifies it.
  Later stages may mention `k`.
- **No quotient types.** The term model's elements are least
  representatives, `{t | rep t = t}`. Equality of these is equality of
  terms, which is decidable, so proofs of `rep t = t` are unique.

## Possible extensions

- Compactness and completeness for theories (sets of formulas).
- Equality as a left adjoint (Lawvere): `#0 ≐ #1 ∧ –` is left adjoint to
  contraction.
- The general Henkin–Tarski representation theorem for abstract locally
  finite cylindric algebras.

## References

- A. Tarski, *A simplified formalization of predicate logic with identity*
  (1965).
- K. Gödel, *Die Vollständigkeit der Axiome des logischen Funktionenkalküls* (1930).
- L. Henkin, *The completeness of the first-order functional calculus* (1949).
- L. Henkin, J. D. Monk and A. Tarski, *Cylindric Algebras, Part I*
  (1971), §1.1–1.3 (the axioms and their first consequences).
- F. W. Lawvere, *Adjointness in foundations* (1969) and *Equality in
  hyperdoctrines and comprehension schema as an adjoint functor* (1970).
- N. G. de Bruijn, *Lambda calculus notation with nameless dummies* (1972).
- B. Jacobs, *Categorical Logic and Type Theory* (1999), chapter 4
  (first-order logic in fibrations).
