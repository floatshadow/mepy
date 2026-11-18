# Design

This document says what the project is, what "UniMath style" means, and how a pen-and-paper definition from the book is turned into a UniMath one.
Companion documents:

- [roadmap.md](roadmap.md): the chapter plan, with what UniMath already provides for each book section.
- [definitions.md](definitions.md): book definition by book definition, the UniMath identifier that formalizes it and what we add.
- [ssreflect.md](ssreflect.md): the proof style, and which SSReflect features work on UniMath.
- [conventions.md](conventions.md): naming, file template, build flags.

## 1. Goal and sources

The goal is a tutorial in the style of *Programming Language Foundations in Agda*: a sequence of literate, machine-checked chapters on category theory and its use in the semantics of programming languages and logics, each chapter building on the previous ones.

| Source | Role |
|---|---|
| Asperti & Longo, *Categories, Types and Structures* (`book.pdf`) | The text. Chapter order, definitions, and numbering come from it. |
| UniMath (installed in `_opam`) | The foundation and the library. The development is compiled the way UniMath is, imports it, and uses its definitions of category, functor, limit, adjunction, and so on. |
| SSReflect (the tactic language in Rocq's `Corelib`) | How proofs are written. |

The reader is assumed to know category theory on paper and basic Rocq, and nothing about univalent foundations or SSReflect; `theories/Preliminaries/` introduces both.

The development is a *client* of UniMath, not a second library next to it.
A chapter does not redefine what a category is; it shows the reader UniMath's definition, checks that it says what the book says, and then works with it.

## 2. What "UniMath style" means

UniMath differs from ordinary Rocq developments in its foundations, in how definitions are written, and in how it is compiled.

### 2.1 Foundations

UniMath is a library of *univalent* mathematics.
The points that matter for reading and writing category theory:

- **Equality is a type.** `a = b` is the identity type `paths a b`, an ordinary type in `UU` (UniMath's name for `Type`). Rocq's `Prop` and `eq` are not used at all.
- **Propositions and sets are types with a property.** A type is a proposition (`isaprop`) if any two of its elements are equal, and a set (`isaset`) if its equality types are propositions. `hProp` and `hSet` are the types of propositions and of sets.
- **A category has sets of arrows.** `category` is a precategory together with `has_homsets`, a proof that every `C⟦a, b⟧` is a set. This is what makes an equation between arrows a proposition, so that two proofs of it never need comparing.
- **"There exists" comes in two strengths.** `∑ x, P x` is a pair of a witness and a proof; the witness can be used. `∃ x, P x` is its propositional truncation: it says a witness exists without providing one, and it can only be opened while proving a proposition.
- **"There exists a unique" keeps its witness.** `∃! x, P x` means that the type `∑ x, P x` is contractible, and its centre is the witness. Universal properties are stated this way, so mediating arrows are always available as data.
- **Axioms come with the library.** Function extensionality and univalence are axioms of UniMath. Proof irrelevance is not an axiom: it is a theorem for types that are propositions. We add no axioms.
- **Isomorphic objects may be equal.** In a *univalent* category, isomorphisms between objects correspond to equalities. The book never needs equality of objects, so this stays in the background, but it is why UniMath distinguishes `category` from `univalent_category`.

### 2.2 How definitions are written

- No `Record`. A structure is an iterated Σ-type, with a constructor function `make_X` and accessor functions, for instance `make_BinProduct`, `BinProductPr1`, `BinProductArrow`.
- Structures are layered: data first, then laws, then packaging. A category is `precategory_ob_mor`, then `precategory_data`, then `is_precategory`, then `has_homsets`.
- Properties are predicates into `UU`, accompanied by a lemma `isaprop_...`.
- Unicode notation for the type formers: `∏`, `∑`, `λ`, `×`, `,,` for pairing.
- Composition is diagrammatic: `f · g` is "first `f`, then `g`".
- Inside the UniMath library, `Inductive`, `Record`, `Admitted`, and new axioms are not allowed.

### 2.3 How it is compiled

UniMath is compiled with `-noinit` (Rocq's own prelude is not loaded, so UniMath's `nat`, `unit`, and `=` are the only ones) and `-indices-matter`.
Our `_RocqProject` uses the same two flags.

UniMath also switches universe checking off for everything that imports it (`Unset Universe Checking` in `Foundations/Init.v`).
Rocq reports this honestly: `Print Assumptions` says "Type hierarchy is collapsed (logic is inconsistent)" and flags every constant as relying on an unsafe hierarchy.
That is a property of UniMath as distributed, and we inherit it.
Its practical meaning for us is that size distinctions (small and locally small categories, the book's "(meta)category CAT") are not tracked by the type checker.

### 2.4 The earlier standalone scaffold

The first scaffold defined its own categories with records and Rocq's `eq`, and treated UniMath only as reading material.
It is kept in `attic/standalone/` for comparison and is no longer built.
The differences, in one table:

| | Standalone (attic) | On UniMath (current) |
|---|---|---|
| Category theory | redefined from scratch | imported from UniMath |
| Equality | Rocq's `eq`, with `funext` and proof irrelevance added as axioms | identity types; the axioms are UniMath's |
| Structures | records | Σ-types with `make_` and accessors |
| Composition | `g ∘ f` | `f · g`, with `g ∘ f` accepted as input |
| Universal properties | operations and equations | contractibility, with the equations as lemmas |
| Reuse | none; every model built by hand | sets, presheaves, DCPOs, linear categories, λ-theories are already there |
| Compatible with UniMath | no | yes |

## 3. From the book to UniMath

The book is written in the usual informal set-theoretic language.
Each of its ways of speaking has a fixed counterpart.
This table is the working dictionary for every chapter.

| The book says | UniMath form | Remark |
|---|---|---|
| a collection of objects, a collection of morphisms with `dom` and `cod` | `ob C : UU` and a family `C⟦a, b⟧ : UU` | arrows are indexed by source and target, so "`dom(f) = cod(g)`" is a typing condition |
| `g ∘ f` | `f · g` | `g ∘ f` is accepted as input and printed as `f · g` |
| `f = g` for arrows | a path in the set `C⟦a, b⟧` | a proposition, by `homset_property` |
| "there exists a unique `h` such that ..." | `∃! h, ...` | the witness is the centre of contraction; see `BinProductArrow` |
| "there exists `g` such that ..." used only as a condition | `∃ g, ...` (truncated) | the notion is then a proposition; see `is_principal` |
| "there exists `g` such that ..." where `g` is used afterwards | `∑ g, ...` | allowed without truncation when the witness is unique, as for inverses |
| "`C` has products", "`C` is Cartesian", "`C` is a CCC" | chosen structure: `T : Terminal C`, `P : BinProducts C`, `E : Exponentials P` | UniMath also has the truncated `hasBinProducts`; the book's later use of `×`, `Λ`, `eval` needs the chosen form |
| a definition by operations and equations (2.2.1, 2.3.1) | the universal property (`isBinProduct`), with the equations as accessor lemmas | we supply the constructor from the equations |
| a property of arrows (monic, epic, principal) | a predicate into `UU` with an `isaprop_` lemma | |
| `a ≅ b` | `z_iso a b` | data: both arrows and both equations |
| `a < b` (retract) | `retraction a b` | |
| **Set**; "a set `A`" | `HSET`; `A : hSet` | `HSET` is a category; the type of all types is only a precategory |
| a subset, a subcollection of objects | `hsubtype` | a predicate into `hProp` |
| equivalence classes (subobjects, 1.5.1) | a set quotient, or better a category of representatives (`Subobjectscategory`) | |
| `(C^op)^op = C` | `idpath` | holds by computation |
| "by duality" | the same lemma in `op_cat C` | `CategoryTheory/Limits/Opp.v` has the transfer lemmas |
| "small", "locally small" | nothing | sizes are not tracked (2.3) |
| the exponent `b^a` with `eval : b^a × a → b` | `exp (E a) b` with `exp_eval : a × b^a → b` | UniMath puts the argument on the left; we follow it |
| a context `x1:A1, ..., xn:An` as `t × A1 × ... × An` | `An × (... × (A1 × t))` | follows from the previous row |
| terms, types, derivations of a calculus | inductive families | the one departure from UniMath's rules (section 6) |

Three of these deserve a paragraph.

**Existence.** The book's "iff there exists" hides a choice the formalization must make.
For isomorphisms the inverse is unique, so UniMath keeps it as data (`is_z_isomorphism h := ∑ g, ...`) and the type is still a proposition.
For principal morphisms (Definition 1.4.2: for all `f` there is some `g` with `f = h ∘ g`) nothing makes `g` unique, so the definition truncates.
The price shows in Proposition 1.4.3(2): its proof opens the existential with `squash_to_prop`, which is allowed because the goal, an equation between arrows, is a proposition.

**Chosen structure.** "`C` is Cartesian closed" in the book is a property of `C`; in the formalization it is extra data.
The two agree when `C` is univalent, because then products and exponents are unique up to equality.
For the semantics of the λ-calculus the chosen form is the one needed: the interpretation is a function of `T`, `P`, and `E`.

**Equational against universal.** The book defines the product by three equations (2.2.1) and then by unique existence (2.2.2), and leaves the equivalence as an exercise.
UniMath takes the second as the definition.
`Part1/Products.v` supplies the first as a constructor, `make_BinProduct_from_equations`, and restates the library's accessor lemmas in the book's notation (`book_product_beta1`, `book_product_eta`).
Exponents get the same treatment, with one more difference: UniMath defines them as a right adjoint (`is_exponentiable P a := is_left_adjoint (constprod_functor1 P a)`), which the book only reaches in chapter 5.

## 4. What a chapter contains

A chapter works on UniMath's definitions in four ways, in this order.

1. **Read.** For each book definition, a lemma named `X_book` states that UniMath's `X` is the book's definition, written in the book's notation, and is proved by `idpath`. Example: `isMonic_book`. When this type-checks, the reader knows the two definitions agree on the nose.
2. **Adapt.** Where they do not agree on the nose, lemmas named `book_...` prove the book's statements from UniMath's, and constructors named `make_X_from_...` build UniMath's structure from the book's data. Example: `make_BinProduct_from_equations`.
3. **Build.** Concrete instances assembled by hand from the `make_` constructors, layer by layer, before the library's version is shown. Example: `preorder_category`, to be compared with UniMath's `po_category`.
4. **Add.** Notions the book has and UniMath lacks, defined in UniMath style. Examples: `is_principal`, and the categorical interpretation `sem_tm` of λ-terms.

Propositions of the book that UniMath already proves are still proved in the chapter when the proof is instructive, as an exercise or as a worked example, with a pointer to the library lemma (`z_iso_isMonic` next to `is_iso_isMonic`).

## 5. SSReflect on top of UniMath

SSReflect is a tactic language; it does not depend on which equality the library uses, with two exceptions.
Checked against the installed versions:

- `rewrite` works with identity types, including `-`, `!`, `?`, occurrence selectors, instantiated rules, and contextual patterns.
- `move=>`, `case:`, `elim:`, `have`, `apply:`, `exact:`, `by`, `//`, `/=` and the `->` and `[x y]` intro patterns all work.
- `congr` and the `[LHS]`/`[RHS]` shorthands are tied to Rocq's `eq` and do not work. UniMath's `maponpaths` and the pattern `[X in _ = X]` replace them.

Only the `ssreflect` tactic module is loaded.
`ssrfun` and `ssrbool` are libraries about `eq` and `bool` and have no place here.
Details and examples are in [ssreflect.md](ssreflect.md).

## 6. Where we depart from UniMath's rules

UniMath's contribution rules bind code inside the UniMath repository.
We follow them except in two places, both deliberate.

1. **SSReflect tactics.** UniMath proofs use plain Ltac (`use`, `intros`, `apply`, `etrans`). Ours use SSReflect, and UniMath's `use`, `etrans`, and `apply maponpaths` where they are the better tool. The statements and the terms defined are unaffected.
2. **Inductive types for object-language syntax.** UniMath avoids `Inductive`; it builds syntax as an initial algebra (`SubstitutionSystems`) or axiomatizes it (`AlgebraicTheories.LambdaCalculus`, whose header explains the choice). For a tutorial on semantics, types, contexts, and intrinsically typed terms are defined as inductive families, as PLFA does. `Inductive` is used for nothing else: no mathematical structure is an inductive type or a record.

No `Admitted` outside exercises, and no axioms.

## 7. Open questions

1. **Syntax and h-levels.** A term model (Definition 9.6.2) is a category whose arrows are terms, so the types of terms must be sets. For inductive families this needs a proof, by decidable equality or an encode-decode argument. It can be postponed until chapter 9, and it is also the point at which switching to UniMath's axiomatized `lambda_calculus` should be weighed, since `ReflexiveObjects` and `CategoryOfRetracts` are stated for it.
2. **Partial morphisms and complete objects** (section 2.6). Nothing in UniMath matches; they have to be added.
3. **Internal categories** (chapter 7, and the models of chapters 11 and 12). We formalize the book's internal categories ourselves, in UniMath style, in `Part1/Internal.v`; UniMath has indexed categories and displayed categories but no internal ones. The laws are stated for generalized elements (arrows `e --> c1` at every stage `e`), which avoids isomorphisms between chosen pullbacks, and are proved equivalent to the book's diagrams. Internal functors, Cat(E), natural transformations, presheaves, and externalization are done. Still open: the internal dual and product, internal adjunctions, and internal Cartesian closed categories (7.3.5–7.3.8), which chapters 11 and 12 need and which do require comparing different chosen pullbacks.
4. **PERs.** The book's PERs are over a combinatory algebra (sections 3.4.1, 9.5). UniMath's `Hyperdoctrines/PartialEqRels` are partial equivalence relations in a first-order hyperdoctrine. The relation between the two needs working out before chapter 3.4.
5. **Monoidal categories.** The book's definition uses a bifunctor `C × C → C`; UniMath's main definition (`Monoidal/Categories.v`) is "whiskered", with the book's form in `Monoidal/AlternativeDefinitions/MonoidalCategoriesTensored.v`. Since `Semantics/LinearLogic` is built on the whiskered form, the tutorial should present the book's and then move to UniMath's.
6. **Consistency across chapters.** The chapters were written in parallel. A pass by one reader, in order, is still needed to even out depth, remove repeated explanations, and align heading levels.
