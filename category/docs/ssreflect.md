# SSReflect proof style on UniMath

Proofs in this development are written in SSReflect, on UniMath's definitions.
This document says which SSReflect features work with UniMath's identity types, which do not and what replaces them, and which UniMath idioms a proof still needs.
Every example is taken from the compiled sources or was checked against the installed Rocq 9.1.1 and UniMath.

## 1. Setup

`CTS.Prelude` exports UniMath's foundations and the SSReflect tactic language:

```coq
Require Export UniMath.Foundations.All.
Require Export UniMath.MoreFoundations.All.
From Corelib Require Export ssreflect.
```

A chapter then imports the UniMath modules it discusses and opens the category scope:

```coq
Require Import UniMath.CategoryTheory.Core.Categories.
Require Import CTS.Prelude.

Local Open Scope cat.
```

None of the usual SSReflect option settings (`Set Implicit Arguments` and friends) are used.
Implicit arguments are declared with braces in each statement, as UniMath does.
`ssrfun` and `ssrbool` are not loaded: they are libraries about Rocq's `eq` and `bool`.

## 2. What works and what does not

| Feature | Status | Notes |
|---|---|---|
| `rewrite lem`, `rewrite -lem` | works | on identity types |
| `!lem`, `?lem` | works | `rewrite !assoc` |
| `rewrite (lem args)` | works | `rewrite -(id_right g)` |
| occurrence selectors `{1}`, `-{2}` | works | |
| contextual patterns | works | `[X in X = _]` is the whole left side, `[in X in X = _]` anywhere inside it; likewise `_ = X` for the right |
| `rewrite /def`, `/=`, `//`, `//=` | works | |
| `move=> x y`, `move: x`, `move/(_ n)` | works | |
| intro patterns `->`, `<-`, `[x y]`, `[x|y]` | works | `[x y]` destructs a Σ-type or a product |
| `case:`, `elim:` | works | `elim: n => [|n IH]` on UniMath's `nat` |
| `have`, `suff`, `set`, `pose` | works | |
| `apply:`, `exact:` | works | see section 6 for a limitation |
| `by tac`, `by []` | works | closes goals by `idpath` and by assumption |
| `[LHS]`, `[RHS]` | does not work | they are notations about `eq`; use the contextual patterns above |
| `congr` | does not work | tied to `eq`; use `maponpaths` (section 4) |
| `by []` on a goal that needs symmetry | does not work | `done` does not try `pathsinv0`; write `symmetry` or `exact: (! e)` |
| views `move/H` with `H : P <-> Q` | does not work | UniMath's `<->` is a pair of functions; apply `pr1 H` or `pr2 H` |
| `if b then x else y` on UniMath's `bool` | does not work | the notation is bound to Rocq's own `bool`, which loading SSReflect brings in under a qualified name; write a `match` |
| `discriminate`, `injection`, `f_equal`, `lia` | do not work | use `maponpaths` and UniMath's lemmas such as `negpaths0sx` |
| `subst` | does nothing, silently | use the `->` intro pattern or `case: _ / e` |

`Preliminaries/Tactics.v` demonstrates each of these failures with `Fail` and shows the replacement.
Two more things to know: when `rewrite` hits a position that other terms depend on, the error reads "Illegal application"; and `unique_exists` sometimes needs its predicate given explicitly, as `@unique_exists A (λ x, ...)`.

## 3. Equational proofs

An equation between arrows is proved by a chain of rewrites with the laws of the structures involved.

```coq
Lemma z_iso_isMonic {C : category} {a b : C} (f : z_iso a b) : isMonic f.
Proof.
move=> x g h e.
rewrite -(id_right g) -(id_right h) -(z_iso_inv_after_z_iso f) !assoc.
by rewrite e.
Qed.
```

The first line names the hypotheses.
The second inserts an identity after `g` and after `h`, expands it as `f` followed by its inverse, and reassociates so that `g · f` and `h · f` appear.
The third uses the hypothesis.

UniMath's law names, in its composition order:

| Lemma | Statement |
|---|---|
| `id_left` | `identity a · f = f` |
| `id_right` | `f · identity b = f` |
| `assoc` | `f · (g · h) = (f · g) · h` |
| `assoc'` | `(f · g) · h = f · (g · h)` |
| `functor_id`, `functor_comp` | `# F (identity a) = identity (F a)`, `# F (f · g) = # F f · # F g` |
| `nat_trans_ax` | `# F f · α b = α a · # G f` |

Associativity has many possible redexes.
When `rewrite assoc` picks the wrong one, name the redex by instantiating the lemma (`rewrite (assoc f g h)`) or restrict the side (`rewrite [in X in _ = X]assoc`); do not count occurrences.

Both directions of associativity exist as lemmas, so `rewrite assoc'` and `rewrite -assoc` are interchangeable.

## 4. UniMath idioms that replace `congr`

To prove `f · g = f · g'` from `g = g'`, strip the common part with `maponpaths`:

```coq
apply: maponpaths.            (* goal  f · g = f · g'   becomes   g = g' *)
apply: (maponpaths (λ x, x · _)).   (* strips a common right factor *)
```

UniMath also provides `maponpaths_2` for the first of two arguments, and `cancel_precomposition` and `cancel_postcomposition` specialized to arrows.

For a proof by transitivity, `etrans` splits `a = c` into `a = ?b` and `?b = c`:

```coq
etrans. { exact: e. }
```

In practice most such steps are better written as a `rewrite`; `maponpaths` and `etrans` are for the cases where the equation to use is itself the result of a lemma application and not a rewrite rule.

## 5. Propositions, sets, and existence

These have no counterpart in ordinary SSReflect practice and come up in every chapter.

**Two parallel proofs are equal.** Whenever a goal is an equation between elements of a proposition:

```coq
exact: proofirrelevance (propproperty (R a b)) f g.
```

**An equation between arrows is a proposition.** `homset_property C a b f g : isaprop (f = g)`.
It is the fact to cite when a Σ-type of arrows-with-equations must be shown to have unique elements:

```coq
by move=> h; apply: isapropdirprod; exact: homset_property.
```

**A predicate is a proposition.** Each property comes with its `isaprop_` lemma; a dependent product of propositions is one by `impred`:

```coq
Lemma isaprop_is_principal {C : category} {a b : C} (h : a --> b) :
  isaprop (is_principal h).
Proof. by apply: impred => f; exact: propproperty. Qed.
```

**Proving unique existence.** `unique_exists` takes the witness, the proof that it works, the proof that the condition is a proposition, and uniqueness.
With UniMath's `use`, the four goals become bullets:

```coq
move=> c f g.
use (unique_exists (pair c f g)).
- by split; [exact: beta1 | exact: beta2].
- by move=> h; apply: isapropdirprod; exact: homset_property.
- by move=> h [e1 e2]; rewrite -(eta c h) e1 e2.
```

**Proving truncated existence.** Give the witness under `hinhpr`:

```coq
move=> f; apply: hinhpr; exists (f · i).
```

**Using truncated existence.** A hypothesis `∃ g, ...` can only be opened when the goal is a proposition.
`squash_to_prop` takes the hypothesis and the proof that the goal is a proposition; the continuation receives the untruncated pair, destructed by an intro pattern:

```coq
apply: (squash_to_prop (hp k) (homset_property C _ _ _ _)) => -[g' kE].
```

## 6. Definitional checks and duality

A lemma `X_book` states that a UniMath definition equals the book's formulation, and is proved by

```coq
Proof. exact: idpath. Qed.
```

If this fails, the two are not definitionally equal and the chapter needs an adapter lemma instead.
One trap: inside the category scope `C × D` may not mean the product of types.
Write `(ob C × ob D)%type` when stating such an equation.

Duality is a one-line `exact:` with the lemma instantiated at the dual category, because `op_cat (op_cat C)` is `C` by computation:

```coq
Lemma z_iso_isEpi {C : category} {a b : C} (f : z_iso a b) : isEpi f.
Proof. exact: (@z_iso_isMonic (op_cat C) b a (opp_z_iso f)). Qed.
```

## 7. `Qed` and `Defined`

UniMath's rule applies unchanged.
A proof of a proposition (an equation between arrows, an `isaprop`, an `is_precategory`) ends with `Qed`.
Anything that is data and may be computed with later (a category, a product, an isomorphism) is a `Definition` given as a term, or a proof ending in `Defined` that uses no `rewrite`.

`Terminal_z_iso` shows the pattern: the two arrows are given explicitly, and only the two equations, which are propositions, are proved by tactics.

```coq
Definition Terminal_z_iso {C : category} (t t' : Terminal C) : z_iso t t'.
Proof.
exists (TerminalArrow t' t), (TerminalArrow t t').
by split; exact: TerminalArrowEq.
Defined.
```

Keeping data transparent is what lets `swap_sem_computes` in `Part2/Lambda.v` be proved by `idpath`: the interpretation of a λ-term in `HSET` reduces to a function.

## 8. Building a structure in layers

A new category is built with UniMath's constructors, one layer at a time, data as terms and laws as lemmas (`Part1/Categories.v`):

```coq
Definition preorder_ob_mor : precategory_ob_mor :=
  make_precategory_ob_mor X (λ a b, R a b).

Definition preorder_data : precategory_data :=
  make_precategory_data preorder_ob_mor
    (λ a, Rrefl a) (λ a b c f g, Rtrans a b c f g).

Lemma preorder_is_precategory : is_precategory preorder_data.
Proof.
by apply: make_is_precategory_one_assoc => *; exact: preorder_arrow_eq.
Qed.

Definition preorder_precategory : precategory :=
  make_precategory preorder_data preorder_is_precategory.

Lemma preorder_has_homsets : has_homsets preorder_ob_mor.
Proof. by move=> a b; apply: isasetaprop; exact: propproperty. Qed.

Definition preorder_category : category :=
  make_category preorder_precategory preorder_has_homsets.
```

`make_is_precategory_one_assoc` asks for the two identity laws and one direction of associativity and derives the other.
The same layering applies to functors (`make_functor_data`, `is_functor`, `make_functor`) and natural transformations (`make_nat_trans`).

## 9. Checking assumptions

`Print Assumptions` on any constant prints one line per constant saying that it "relies on an unsafe hierarchy", and ends with "Type hierarchy is collapsed"; this is UniMath's disabled universe checking ([design.md](design.md) section 2.3).
The genuine axioms are the remaining lines.
At the time of writing, `retraction_isEpi`, `isBinProduct_from_equations`, and `preorder_category` use none, while `principal_isEpi` and `swap_sem_computes` use function extensionality (`funcontrAxiom`, `isweqtoforallpathsAxiom`), which comes in through UniMath's lemmas on propositions and on `HSET`.

## 10. Not used

- `congr`, `[LHS]`, `[RHS]`, and anything from `ssrfun`, `ssrbool`, or MathComp.
- `destruct` and `inversion` on anything but object-language syntax; intro patterns and `case:` cover the Σ-types.
- `rewrite` inside a proof that ends with `Defined`.
- Automation beyond `by` and `//`.
