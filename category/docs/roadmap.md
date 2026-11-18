# Roadmap

Coverage of *Categories, Types and Structures*, section by section: what UniMath provides, which chapter treats it, and how far.

Status values:

- **written**: a full tutorial chapter with prose, examples, exercises, and compiled solutions.
- **reading**: discussed in a written chapter, with pointers into UniMath and at most a few checked statements, but not formalized.
- **open**: not treated.

Each written chapter ends with a "Summary" that lists precisely what it proves and what it leaves at reading level; this file is the overview.

UniMath paths are relative to `UniMath/` in `_opam/lib/coq/user-contrib/`; `CT/` abbreviates `CategoryTheory/`.

## 1. Preliminaries

| Topic | UniMath | File | Status |
|---|---|---|---|
| Univalent foundations | `Foundations/`, `MoreFoundations/` | `Preliminaries/UnivalentFoundations.v` | written |
| SSReflect on UniMath | | `Preliminaries/Tactics.v` | written |

## 2. Part I: Categories and structures

| Book | Topic | UniMath | File | Status |
|---|---|---|---|---|
| 1.1 | Category; **Set**, preorders, monoids, **1**, **2**, discrete categories, **Rel**, deductive systems | `CT/Core/Categories.v`, `CT/Categories/HSET/Core.v`, `CT/Categories/PreorderCategory/Core.v`, `CT/Categories/MonoidToCategory.v`, `CT/Categories/Rel.v` | `Part1/Categories.v` | written |
| 1.2 | Diagrams | | `Part1/Categories.v` | written |
| 1.3 | Subcategories, dual, product, slice | `CT/Subcategory/`, `CT/opp_precat.v`, `CT/PrecategoryBinProduct.v`, `CT/slicecat.v` | `Part1/Categories.v` | written |
| 1.4 | Monic, epic, iso; principal morphisms; retractions; Proposition 1.4.3; **Ret**_b | `CT/Monics.v`, `CT/Epis.v`, `CT/Core/Isos.v`, `CT/IdempotentsAndSplitting/Retracts.v`, `CT/Categories/KaroubiEnvelope/` | `Part1/Morphisms.v` | written |
| 1.5 | Subobjects | `CT/Subobjects.v` | `Part1/Morphisms.v` | written |
| 2.1 | Initial and terminal objects; generators, enough points | `CT/Limits/Terminal.v`, `CT/Limits/Initial.v` | `Part1/Products.v` | written |
| 2.2 | Products, coproducts, Cartesian categories | `CT/Limits/BinProducts.v`, `CT/Limits/BinCoproducts.v` | `Part1/Products.v` | written |
| 2.3 | Exponents, CCCs, reflexive objects, Propositions 2.3.4 and 2.3.6 | `CT/Exponentials.v`, `CT/Categories/HSET/Structures.v`, `AlgebraicTheories/ReflexiveObjects.v` | `Part1/Exponentials.v` | written |
| 2.4.1 | Scott domains as a CCC | `OrderTheory/DCPOs/`, `CT/DisplayedCats/Examples/DCPOStructures.v` | `Part1/Exponentials.v` | reading |
| 2.4.2 | Coherent domains | | | open |
| 2.5 | Equalizers, pullbacks | `CT/Limits/Equalizers.v`, `CT/Limits/Pullbacks.v` | `Part1/Equalizers.v` | written |
| 2.6 | Partial morphisms, lifting, complete objects | none | | open |
| 2.7 | Subobject classifiers, topoi, power objects | `CT/SubobjectClassifier/`, `CT/ElementaryTopos.v`, `CT/PowerObject.v` | | open |
| 3.1 | Functors, hom-functors | `CT/Core/Functors.v`, `CT/yoneda.v`, `CT/covyoneda.v` | `Part1/Functors.v` | written |
| 3.2 | Natural transformations, functor categories, whiskering | `CT/Core/NaturalTransformations.v`, `CT/FunctorCategory.v`, `CT/whiskering.v`, `CT/HorizontalComposition.v` | `Part1/NatTrans.v` | written |
| 3.3 | Product and diagonal functors; products as a natural isomorphism | `CT/Limits/BinProducts.v`, `CT/PrecategoryBinProduct.v` | `Part1/Functors.v`, `Part1/NatTrans.v` | written |
| 3.3 | Proposition 3.3.2 and the exponential isomorphisms of Remark 3.3.3 | `CT/Exponentials.v` | `Part1/NatTrans.v`, `Part1/Adjunctions.v` | reading |
| 3.4 | PERs; limit and filter spaces | `CT/Hyperdoctrines/PartialEqRels/` | | open |
| 3.5 | Representable functors, Yoneda lemma, Yoneda embedding | `CT/yoneda.v`, `CT/covyoneda.v`, `CT/RepresentableFunctors/` | `Part1/Yoneda.v` | written |
| 3.6 | Presheaves | `CT/Presheaf.v` | `Part1/Yoneda.v` | written; Theorem 3.6.1 reading |
| 4.1 | Algebras of an endofunctor, Lambek's lemma, comma categories | `CT/FunctorAlgebras.v`, `CT/CommaCategories.v` | `Part1/Algebras.v` | written |
| 4.2 | Monads, comonads, Eilenberg–Moore algebras, Kleisli category | `CT/Monads/` | `Part1/Monads.v` | written |
| 4.3 | Monoidal, symmetric, closed categories | `CT/Monoidal/` | `Part1/Monads.v` | reading |
| 4.4 | Linear logic, `*`-autonomous categories | `Semantics/LinearLogic/` | | open |
| 5.1–5.2 | Universal arrows; adjunctions from them | `CT/Adjunctions/Reflections.v`, `CT/Adjunctions/Coreflections.v` | `Part1/Adjunctions.v` | written |
| 5.3 | Adjunctions as hom-set bijections and by unit and counit; exponentials as adjoints | `CT/Adjunctions/Core.v`, `CT/Exponentials.v` | `Part1/Adjunctions.v` | written |
| 5.4 | The monad of an adjunction; Eilenberg–Moore and Kleisli resolutions | `CT/Monads/Monads.v`, `CT/Monads/MonadAlgebras.v`, `CT/Monads/KleisliCategory.v` | `Part1/Resolutions.v` | written; uniqueness of the comparison functors reading |
| 5.5 | `!`-models | `Semantics/LinearLogic/` | | open |
| 6.1–6.2 | Diagrams, cones, limits; earlier constructions as limits | `CT/Limits/Graphs/` | `Part1/Limits.v` | written |
| 6.3 | Existence of limits (Theorem 6.3.1) | | `Part1/Limits.v` | written; Corollaries 6.3.3, 6.3.4 reading |
| 6.4 | Preservation of limits | `CT/Limits/Graphs/Limits.v`, `CT/Limits/Preservation.v` | `Part1/Limits.v` | written through the library; 6.4.3–6.4.6 reading |
| 6.5 | ω-limits | `CT/Chains/` | `Part1/Limits.v` | reading |
| 7.1 | Indexed categories | `CT/IndexedCategories/` | `Part1/Indexed.v` | written; indexed adjunctions reading |
| 7.2 | Internal categories, functors, Cat(E), natural transformations | none | `Part1/Internal.v` | written; examples 7.2.2.2, 7.2.2.3, 7.2.7 reading |
| 7.3 | Internal presheaves | none | `Part1/Internal.v` | written (7.3.1, 7.3.3); internal adjunctions and internal CCCs reading |
| 7.4 | Externalization | none | `Part1/Internal.v` | written (7.4.1–7.4.3, 7.4.7); Propositions 7.4.8–7.4.11 reading |
| 7.5 | Internalization | none | `Part1/Internal.v` | reading |

## 3. Part II: Types as objects

| Book | Topic | UniMath | File | Status |
|---|---|---|---|---|
| 8.1–8.2 | `λβηπt`: syntax, substitution, βη-conversion | `SubstitutionSystems/STLC_alt.v` (a different route, not used) | `Part2/Lambda.v` | written |
| 8.3 | Formulae as types | | `Part2/Lambda.v` | reading |
| 8.4–8.6 | Cut elimination, semantics of derivations | | | open |
| 8.7 | Categorical interpretation (8.7.5) | `CT/Exponentials.v` | `Part2/Lambda.v` | written |
| 8.7 | Substitution lemma (8.7.6), soundness | | `Part2/Soundness.v` | written |
| 8.7 | Type structures, Theorems 8.7.7 and 8.7.10 | | | open |
| 8.8 | Fixpoint operators; **Ret**_V | `OrderTheory/DCPOs/FixpointTheorems/`, `AlgebraicTheories/CategoryOfRetracts.v` | | open |
| 9 | Reflexive objects and the type-free calculus; the categorical abstract machine | `AlgebraicTheories/` | | open |
| 10 | Recursive domain equations | `CT/Chains/`, `OrderTheory/DCPOs/` | | open |
| 11 | Second-order calculus; external and internal models | `CT/Hyperdoctrines/` | | open |
| 12 | PER inside ω-Set | `CT/Hyperdoctrines/Tripos.v`, `PartialEqRels/` | | open |

## 4. What to do next

1. **Read the chapters as a learner and revise.** The nineteen chapters were written in parallel by different authors. They compile and their exercises are solved, but nobody has yet worked through them in order. Expect uneven depth, repeated explanations of the same foundational point, and heading levels that differ between chapters.
2. **Chapter 9.** Reflexive objects, the type-free calculus, and the categorical abstract machine, on top of `Exponentials.v` (which already has reflexive objects and Proposition 2.3.6) and UniMath's `AlgebraicTheories`.
3. **Domains.** Scott domains as a CCC in full, fixpoint operators (8.8), then recursive domain equations (chapter 10).
4. **Linear logic.** Sections 4.3, 4.4, and 5.5 against `Monoidal` and `Semantics/LinearLogic`.
5. **Topoi and partial morphisms.** Sections 2.6 and 2.7.
6. **Chapters 11 and 12.** They build on the internal categories of `Internal.v`; the reading-level parts of 7.3 (internal adjunctions, internal CCCs) have to be formalized first.

## 5. What makes a chapter complete

- Prose before each definition, in the book's order and with the book's numbering.
- A `_book` check for every definition of the section that UniMath has, and a UniMath-style definition for every one it lacks.
- The section's propositions, either proved or matched with the library lemma that proves them.
- One instance built by hand.
- Exercises with compiled solutions.
- No `Admitted` outside exercises and no axioms of our own.
