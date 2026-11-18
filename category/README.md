# Categories, Types and Structures in Rocq, on UniMath

A tutorial in the style of *Programming Language Foundations in Agda*: literate Rocq files in which explanatory text and checked code alternate, with exercises at the end of every chapter.
The subject is category theory and its use in the semantics of programming languages and logics.

- The text we follow is Asperti & Longo, *Categories, Types and Structures* (`book.pdf`); chapters keep its order and numbering.
- The formalization is built on the [UniMath](https://github.com/UniMath/UniMath) library and its univalent foundations.
- Proofs are written in SSReflect.

You are assumed to know category theory on paper at the level of the book and basic Rocq (`Definition`, `Lemma`, `intros`, `apply`, `rewrite`, `destruct`, `induction`).
You are not assumed to know univalent foundations, UniMath, or SSReflect: the two preliminary chapters introduce them.

## Build

Requires the `_opam` switch (Rocq 9.1.1 with `coq-unimath`).

```
make          # compile all chapters and all solutions
make html     # render the tutorial as HTML in ./html
```

The build is clean: no errors, no warnings, no axioms of our own, and `Admitted` only on exercises.
Every exercise has a compiled solution under `theories/Solutions/`.

## How to read

Open a chapter in your editor and step through it with Rocq, or read the HTML.
Each chapter has the same shape:

1. what the book says, in words;
2. what UniMath says, and a lemma named `..._book` checking that the two agree;
3. where they differ, lemmas and constructors that connect them;
4. examples built by hand, usually in the category of sets `HSET`;
5. a remark wherever univalent foundations change the paper definition;
6. a summary, pointers into UniMath, and exercises tagged `recommended`, `practice`, or `stretch`.

Start with the two preliminary chapters.
After them, the chapters follow the book, but most are independent of each other as Rocq files: they import UniMath and `CTS.Prelude` only.
The exceptions are `Morphisms` (imports `Categories`), `NatTrans` (imports `Functors`), `Yoneda` (imports both), `Monads` (imports `Algebras`), and `Soundness` (imports `Lambda`).
If your interest is semantics, a short path is: Preliminaries, `Categories`, `Products`, `Exponentials`, `Lambda`, `Soundness`.

## Reading order

All paths are under `theories/`.

| # | File | Book | What you learn |
|---|---|---|---|
| 0.1 | `Preliminaries/UnivalentFoundations.v` | | Types, Σ-types, identity types, equivalences, propositions and sets, truncated existence, function extensionality and univalence |
| 0.2 | `Preliminaries/Tactics.v` | | A phrase book from plain Rocq tactics to SSReflect on UniMath, and what does not carry over |
| 1.1 | `Part1/Categories.v` | 1.1–1.3 | UniMath's layered definition of a category; sets, preorders, monoids, relations as categories; dual, product, slice; what univalence adds |
| 1.2 | `Part1/Morphisms.v` | 1.4–1.5 | Monic, epic, iso; principal morphisms and retractions; idempotents; subobjects |
| 2.1 | `Part1/Products.v` | 2.1–2.2 | Initial and terminal objects, products and coproducts; equations against universal properties; chosen structure against mere existence |
| 2.2 | `Part1/Exponentials.v` | 2.3, 2.4 | Exponents, Cartesian closed categories, reflexive objects; Scott domains at reading level |
| 2.3 | `Part1/Equalizers.v` | 2.5 | Equalizers and pullbacks, and what each builds from the other |
| 3.1 | `Part1/Functors.v` | 3.1, 3.3 | Functors built by hand; hom-functors; full and faithful |
| 3.2 | `Part1/NatTrans.v` | 3.2, 3.3 | Natural transformations, functor categories, whiskering |
| 3.3 | `Part1/Yoneda.v` | 3.5–3.6 | Representable functors, the Yoneda lemma proved by hand, presheaves |
| 4.1 | `Part1/Algebras.v` | 4.1 | Algebras of an endofunctor, the natural numbers as an initial algebra, Lambek's lemma, comma categories |
| 4.2 | `Part1/Monads.v` | 4.2, 4.3 | Monads and comonads, the exceptions monad, Kleisli and Eilenberg–Moore categories; monoidal categories at reading level |
| 5.1 | `Part1/Adjunctions.v` | 5.1–5.3 | Universal arrows, adjunctions in both presentations, and why UniMath defines exponentials as adjoints |
| 5.2 | `Part1/Resolutions.v` | 5.4 | The monad of an adjunction, and its Kleisli and Eilenberg–Moore resolutions |
| 6 | `Part1/Limits.v` | 6.1–6.4 | Diagrams, cones, limits; limits from products and equalizers; preservation |
| 7.1 | `Part1/Indexed.v` | 7.1 | Indexed categories as UniMath has them, with the coherence the book leaves out |
| 7.2 | `Part1/Internal.v` | 7.2–7.4 | Internal categories, functors and presheaves, defined here because UniMath has none; externalization |
| 8.1 | `Part2/Lambda.v` | 8.1–8.3, 8.7 | The typed λ-calculus as intrinsically typed terms, substitution, βη-conversion, and its meaning in any CCC |
| 8.2 | `Part2/Soundness.v` | 8.7 | The substitution lemma and soundness: convertible terms have equal meanings |

Nineteen chapters, about 16,000 lines, 150 exercises.

## Outlines

### Preliminaries

**`UnivalentFoundations.v`: Univalent foundations for the working category theorist.**
Why a different foundation.
The `-noinit` world.
Types and functions.
Σ-types and how structures are built from them.
Identity types.
Contractible types and equivalences.
h-levels: propositions and sets.
Logic inside the type theory, and why "exists" is truncated.
The two axioms.

**`Tactics.v`: Proving in SSReflect on UniMath.**
The phrase book.
`move=>`, `case:`, `elim:`, `apply:`, `exact:`, `rewrite`, `have`, `by`.
What does not carry over.
UniMath's own tactics.
Proving that something is a proposition or a set.
Truncated existence.
`Qed` or `Defined`.

### Part I: Categories and structures

**`Categories.v`: Categories: objects, arrows, and composition.**
Definition 1.1.1, layer by layer.
The book's examples.
Diagrams as rewrite chains.
Subcategories, the dual, the product, the slice.
What univalence adds.

**`Morphisms.v`: Monic, epic, iso, principal, retractions, subobjects.**
Monic, epic, iso, and their characterization in `HSET`.
Principal morphisms and retractions.
Proposition 1.4.3.
Idempotents and the category Ret_b.
Subobjects.

**`Products.v`: Initial and terminal objects, products and coproducts.**
Initial and terminal objects, generators and enough points.
The product by equations and by unique existence.
Cartesian categories.
Coproducts by duality.

**`Exponentials.v`: Exponents, Cartesian closed categories, reflexive objects.**
The exponent as the book defines it.
From the book's equations to UniMath's exponent.
Cartesian closed categories, with `HSET`.
Retractions and exponents.
Reflexive objects and what they contain.
Scott domains.

**`Equalizers.v`: Equalizers and pullbacks.**
Equalizers; every equalizer is monic; every epic equalizer is iso.
Equalizers and pullbacks in `HSET`.
Products and equalizers from pullbacks.
The pullback lemma.
Coequalizers and pushouts by duality.

**`Functors.v`: Structure-preserving maps between categories.**
Definition 3.1.1.
A functor built by hand.
Functors preserve retractions and isomorphisms.
Faithful, full, forgetful.
Contravariant functors and hom-functors.
The diagonal functor.

**`NatTrans.v`: Natural transformations and functor categories.**
Definition 3.2.1, and transformations built by hand.
Equality of natural transformations.
Functor categories and natural isomorphisms.
Whiskering and horizontal composition.
Products as a natural isomorphism.

**`Yoneda.v`: Representable functors, the Yoneda lemma, and presheaves.**
Representable functors.
The key observation.
The Yoneda lemma.
The Yoneda embeddings.
Presheaves.

**`Algebras.v`: Algebras of an endofunctor, Lambek's lemma, comma categories.**
Ω-algebras.
Algebras of an endofunctor.
Ω-algebras are `T`-algebras.
Lambek's lemma.
Comma categories; graphs.

**`Monads.v`: Monads, comonads, Eilenberg–Moore algebras, Kleisli categories.**
From monoids to monads.
Definition 4.2.1 and the exceptions monad on sets.
Comonads.
Algebras of a monad.
Monads as notions of computation; the Kleisli category.
Monoidal categories, at reading level.

**`Adjunctions.v`: Universal arrows and adjunctions.**
A note on directions.
Universal and couniversal arrows; universal arrows by equations; uniqueness.
From universal arrows to adjunctions.
Adjunctions as natural bijections of hom-sets, and by unit and counit.
The diagonal and the product.
The exponential as a right adjoint.
The free monoid on a set.

**`Resolutions.v`: Adjunctions and monads.**
The monad of an adjunction; the state monad.
Resolutions.
The Eilenberg–Moore resolution and its comparison functor.
The Kleisli resolution and its comparison functor.
From Kleisli to Eilenberg–Moore.

**`Limits.v`: Cones and limits.**
Diagrams, cones, limits.
Earlier constructions as limits.
Existence of limits.
Preservation of limits.

**`Indexed.v`: Indexed categories.**
Definition 7.1.1 with its coherence conditions.
The constant indexed category, built by hand.
Slices indexed by the base.
Indexed functors and natural transformations.
Indexed and internal categories.

**`Internal.v`: Category theory inside a category.**
Pullbacks in UniMath.
Internal graphs.
Composable pairs and generalized elements.
Definition 7.2.1, and the book's diagrams.
Examples.
Internal functors and the category Cat(E).
Small categories as internal categories of `HSET`.
Internal natural transformations and presheaves.
Externalization.

### Part II: Types as objects

**`Lambda.v`: The typed lambda calculus and its meaning in a CCC.**
λ-notation.
The typed λ-calculus with explicit pairs.
Renaming and substitution.
The equational theory: β, η, and congruence.
Definition 8.7.5, the categorical interpretation.
Examples in the category of sets.
Formulae as types.

**`Soundness.v`: Substitution is composition.**
Two equations in a CCC.
The meaning of a renaming and of a substitution.
Soundness.
An application: the calculus is consistent.

## Not covered yet

Book sections 2.6 (partial morphisms), 2.7 (topoi), 3.4 (PERs, filter spaces), 4.4 and 5.5 (linear logic), 6.5 (ω-limits), 8.3–8.6 (sequents and cut elimination), 8.8 (fixpoint operators), and chapters 9–12.
Inside the chapters above, each "Summary" says which items of its sections are left at reading level.
`docs/roadmap.md` has the full list.

## Other material

| Path | Contents |
|---|---|
| `docs/design.md` | what UniMath style means, and how the book's definitions are adapted to it |
| `docs/roadmap.md` | coverage, book section by book section |
| `docs/definitions.md` | book definition by book definition, the UniMath identifier and our additions |
| `docs/ssreflect.md` | reference for the proof style |
| `docs/conventions.md` | naming, chapter template, build flags, exercise format |
| `theories/Solutions/` | solutions, mirroring the chapters |
| `attic/standalone/` | an earlier scaffold that did not use UniMath; kept for comparison, not built |
