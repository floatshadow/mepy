# Conventions

Rules that keep the chapters uniform and close to UniMath.
The reasons are in [design.md](design.md); the proof idioms are in [ssreflect.md](ssreflect.md).

## 1. Layout and build

```
book.pdf              the text we follow
docs/                 design documents (lower-case file names)
theories/Prelude.v    UniMath foundations and the SSReflect tactic language
theories/Preliminaries/   univalent foundations and the proof language, for newcomers
theories/Part1/       categories and structures (book chapters 1–7)
theories/Part2/       types as objects (book chapters 8–12)
theories/Solutions/   one solutions file per chapter, same relative path
_RocqProject          logical root CTS, compiler flags, files in dependency order
Makefile              wraps rocq makefile through the _opam switch
attic/standalone/     the earlier scaffold that did not use UniMath; not built
```

The logical root is `CTS` (*Categories, Types and Structures*): `theories/Part1/Products.v` is `CTS.Part1.Products`.

```
make          # compile all chapters and all solutions
make html     # coqdoc HTML in ./html
make clean
```

`_RocqProject` passes UniMath's flags to every file:

| Flag | Why |
|---|---|
| `-noinit` | Rocq's prelude is not loaded; `nat`, `unit`, `=` are UniMath's |
| `-indices-matter` | the universe of an inductive family accounts for its indices, as univalent foundations require |
| `-w -notation-overridden` | silences a warning raised inside UniMath when `MoreFoundations` is loaded |

To check one file by hand:

```
opam exec -- rocq compile -noinit -indices-matter -w -notation-overridden \
  -Q theories CTS theories/Part1/Products.v
```

A new chapter is listed in `_RocqProject` after the chapters it imports, and its solutions file after it.
The build must stay free of warnings.
A few chapters print output on purpose (`Check`, `About`, `Search` in `Preliminaries/Tactics.v`); that is not a warning.

A chapter imports UniMath and `CTS.Prelude`, and another chapter only when it reuses that chapter's definitions.
Most chapters are therefore independent of each other; the README lists the exceptions.

## 2. Chapter template

```coq
(** * Title: what the chapter is about

    Book §N.M.

    UniMath: [CategoryTheory.Module], [CategoryTheory.Other.Module]. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Module.
Require Import CTS.Prelude.

Local Open Scope cat.

(** ** Definition N.M.K: name of the notion *)

(** Prose: what the book says, what UniMath says, how they relate. *)

Lemma X_book ... : X ... = (the book's formulation).
Proof. exact: idpath. Qed.

(** ** Exercises *)
```

- UniMath modules are imported one per line with their full name, as UniMath does, so the reader sees where each definition lives. `CTS.Prelude` comes last.
- Comments are coqdoc comments, with `[code]` in square brackets.
- Section headings carry the book's numbering.
- Definitions appear in the book's order. When UniMath's order differs (exponentials are defined through adjunctions, which the book introduces three chapters later), the prose says so and gives the forward reference.

## 3. Writing definitions the UniMath way

- `UU`, never `Type`, `Prop`, or `Set`.
- `∏`, `∑`, `λ`, `×`, and `,,` for the type formers and pairing.
- No `Record`, `Structure`, or `Class`. A structure is a Σ-type with a constructor `make_X` and one accessor per component.
- Data, then laws, then the packaged structure, as three definitions.
- A property is a function into `UU`; if it is a proposition, a lemma `isaprop_X` says so.
- "There exists" is `∃` (truncated) unless the witness is unique or is meant to be data; see [design.md](design.md) section 3.
- Structure on a category is passed as separate arguments (`T : Terminal C`, `P : BinProducts C`, `E : Exponentials P`), not bundled into a new type, unless UniMath already has the bundle.
- Implicit arguments are written with braces in each statement. `Arguments` declarations are used only for inductive constructors.
- `Inductive` only for object-language syntax (types, contexts, terms, derivations).
- No `Admitted` outside exercises, no `Axiom`.
- Lines of at most 100 characters.

## 4. Naming

UniMath's names are used unchanged for everything UniMath defines.
For what we add:

| Kind | Convention | Examples |
|---|---|---|
| "UniMath's `X` is the book's definition" | `X_book`, proved by `idpath` | `isMonic_book`, `isBinProduct_book`, `retraction_book` |
| Other definitional checks | a descriptive name | `op_cat_involutive`, `slice_arrows`, `is_exponentiable_unfold` |
| The book's statement, proved from UniMath's | `book_` prefix | `book_associative_law`, `book_product_eta`, `book_exponent_beta` |
| Constructor from the book's data | `make_X_from_...` | `make_BinProduct_from_equations` |
| New predicate | `is_...` with `isaprop_is_...` | `is_principal`, `isaprop_is_principal` |
| Layers of a structure built by hand | UniMath's layer names as suffixes | `preorder_ob_mor`, `preorder_data`, `preorder_is_precategory`, `preorder_category` |
| Lemmas | UniMath's pattern: subject, then property | `retraction_isEpi`, `z_iso_isMonic`, `principal_isEpi` |
| Syntax | short lower-case constructors, `sem_` for the interpretation | `tlam`, `tapp`, `sem_ty`, `sem_tm` |

Variables: categories `C D`; objects `a b c d`; arrows `f g h k`; functors `F G`; natural transformations `α β`; sets `X Y`; contexts `G`; types of the object language `A B`.

## 5. Notations

We define no notations of our own so far; everything comes from UniMath.

| Notation | Meaning | Input (Agda-style Unicode input) |
|---|---|---|
| `a --> b`, `C⟦a, b⟧` | arrows from `a` to `b` | `\[[`, `\]]` |
| `f · g` | composition, first `f` then `g` | `\centerdot` or `\cdot` |
| `g ∘ f` | the same arrow, book order; input only | `\circ` |
| `# F f` | action of a functor on an arrow | |
| `C ⟶ D` | functors | `\-->` |
| `F ⟹ G` | natural transformations | `\==>` |
| `C^op` | dual category | |
| `∏ x, P`, `∑ x, P`, `λ x, t` | dependent product, dependent sum, function | `\prod`, `\sum`, `\lambda` |
| `X × Y`, `x ,, y` | product type, pair | `\times` |
| `∃ x, P`, `∃! x, P` | truncated existence, unique existence | `\exists` |
| `∥ X ∥` | propositional truncation | |
| `! p`, `p @ q` | inverse and composite of paths | |

The key sequences for the arrow, composition, functor, and binder notations are the ones UniMath documents in its source comments (mostly `Foundations/Init.v`); exact sequences depend on the editor.

In prose and in statements that quote the book, `g ∘ f` may be typed; Rocq prints it back as `f · g`.
Proof scripts and lemma names always think in UniMath's order.

A notation of our own is introduced only when a chapter's statements become unreadable without it (the semantic brackets `⟦t⟧` of Part II are the likely first case), and then locally to that chapter.

## 6. Proofs

- SSReflect style, as described in [ssreflect.md](ssreflect.md).
- One-step proofs on one line: `Proof. exact: idpath. Qed.`
- Longer proofs put one logical step per line and close with `by`.
- Bullets `-`, `+`, `*` for subgoals.
- Every introduced hypothesis is named.
- `Qed` for propositions, a term or `Defined` for data ([ssreflect.md](ssreflect.md) section 7).

## 7. Exercises

The format, in the manner of PLFA:

```coq
(** **** Exercise: [Initial_z_iso] (recommended)

    Proposition 2.1.2.  Initial objects are unique up to isomorphism.
    Obtain it from [Terminal_z_iso] by duality. *)

Definition Initial_z_iso {C : category} (i i' : Initial C) : z_iso i i'.
Proof.
(* FILL IN HERE *)
Admitted.
```

- The tag is one of `recommended`, `practice`, `stretch`.
- Exercises live at the end of the chapter, after everything it exports.
- No later chapter may depend on an exercise.
- Where UniMath already proves the statement, the exercise names the library lemma so the reader can compare afterwards.
- Every exercise has a solution in `theories/Solutions/<same path>`, which imports the chapter and proves the exercise under the same name. The solutions are part of the build: that is how we know each exercise is true and solvable.
