# Definitions

For each definition of the book: the UniMath identifier that formalizes it, how closely the two agree, and what this development adds.
Section 1 gives the correspondence in detail for the first chapters; section 2 lists the notions UniMath lacks and where we define them; section 3 gives the UniMath entry points for the rest of the book.

Every chapter under `theories/` ends with a "Summary" listing what it defines and proves.
Those summaries are the authority for the chapters written after this table was first drawn up; the tables here are the cross-reference by book number.

UniMath names were checked against the sources installed in `_opam`.
The module is given in parentheses, relative to `UniMath/`, with `CT/` for `CategoryTheory/`.

The "agreement" column uses three words:

- **same**: equal to the book's definition by computation; a `_book` lemma proved by `idpath` records it.
- **reordered**: the same content with arguments or composition in a different order.
- **different**: a different but equivalent definition; an adapter is needed.

## 1. The first chapters in detail

### `Part1/Categories.v` (book 1.1–1.3)

| Book | UniMath | Agreement | Ours |
|---|---|---|---|
| 1.1.1 category | `precategory_ob_mor`, `precategory_data`, `is_precategory`, `has_homsets`, `category`; `identity`, `·`; `id_left`, `id_right`, `assoc`, `assoc'` (`CT/Core/Categories.v`) | reordered: `dom`/`cod` become indices, composition is diagrammatic, and arrows must form a set | `book_identity_law_1`, `book_identity_law_2`, `book_associative_law` |
| 1.1 preorder as a category | `po_category` (`CT/Categories/PreorderCategory/Core.v`) | | built by hand: `preorder_ob_mor`, `preorder_data`, `preorder_is_precategory`, `preorder_precategory`, `preorder_has_homsets`, `preorder_category` |
| 1.3.2 dual category | `opp_precat`, `op_cat`, notation `C^op` (`CT/opp_precat.v`) | same | `op_cat_involutive`, `op_cat_arrows` |
| 1.3.3 product category | `category_binproduct` (`CT/PrecategoryBinProduct.v`) | same | `category_binproduct_objects`, `category_binproduct_arrows` |
| 1.3.4 objects over `a` | `slice_cat` (`CT/slicecat.v`) | same | `slice_objects`, `slice_arrows` |

### `Part1/Morphisms.v` (book 1.4)

| Book | UniMath | Agreement | Ours |
|---|---|---|---|
| 1.4.1 monic | `isMonic` (`CT/Monics.v`) | same | `isMonic_book` |
| 1.4.1 epic | `isEpi` (`CT/Epis.v`) | same | `isEpi_book`, `isEpi_is_isMonic_op` |
| 1.4.1 iso | `is_z_isomorphism`, `z_iso`, `inv_from_z_iso`, `z_iso_inv_after_z_iso`, `z_iso_after_z_iso_inv` (`CT/Core/Isos.v`) | same, with the inverse kept as data | `is_z_isomorphism_book` |
| 1.4.1 iso implies monic and epic | `is_iso_isMonic` (`CT/Monics.v`), `is_iso_isEpi` (`CT/Epis.v`) | | reproved: `z_iso_isMonic`, `z_iso_isEpi` |
| 1.4.2 principal morphism | none | | `is_principal`, `isaprop_is_principal` |
| 1.4.2 retraction pair, `a < b` | `retraction`, `is_retraction`, `retraction_section`, `retraction_retraction`, `retraction_is_retraction` (`CT/IdempotentsAndSplitting/Retracts.v`) | same | `retraction_book` |
| 1.4.3 (1) | | | `retraction_is_principal`, `retraction_isEpi`, `section_isMonic` |
| 1.4.3 (2) | | | `principal_isEpi` |

### `Part1/Products.v` (book 2.1–2.2)

| Book | UniMath | Agreement | Ours |
|---|---|---|---|
| 2.1.1 terminal object | `isTerminal`, `Terminal`, `TerminalArrow`, `TerminalArrowUnique`, `TerminalArrowEq` (`CT/Limits/Terminal.v`) | same | `isTerminal_book` |
| 2.1.1 initial object | `isInitial`, `Initial`, `InitialArrow`, `InitialArrowUnique` (`CT/Limits/Initial.v`) | same | |
| 2.1.3 uniqueness | `z_iso_Terminals` (`CT/Limits/Terminal.v`) | | reproved: `Terminal_z_iso` |
| 2.2.2 product, by unique existence | `isBinProduct`, `BinProduct`, `BinProducts`, `make_BinProduct`, `make_isBinProduct` (`CT/Limits/BinProducts.v`) | same | `isBinProduct_book` |
| 2.2.1 product, by equations | accessors `BinProductPr1`, `BinProductPr2`, `BinProductArrow`, `BinProductPr1Commutes`, `BinProductPr2Commutes`, `BinProductArrowEta`, `BinProductArrowUnique`, `BinProductArrowsEq` | different | `isBinProduct_from_equations`, `make_BinProduct_from_equations`; `book_product_beta1`, `book_product_beta2`, `book_product_eta` |
| 2.2.3 `f × g` | `BinProductOfArrows` | same | |
| 2.2.5 Cartesian category | `Terminal C` and `BinProducts C`, passed separately; `hasBinProducts` is the truncated form | chosen structure where the book has a property | |
| 2.2.6 coproduct | `isBinCoproduct`, `BinCoproduct`, `BinCoproductIn1`, `BinCoproductIn2`, `BinCoproductArrow` (`CT/Limits/BinCoproducts.v`) | same | |

### `Part1/Exponentials.v` (book 2.3)

| Book | UniMath | Agreement | Ours |
|---|---|---|---|
| 2.3.1 exponent | `is_exponentiable`, `Exponentials`, `exp`, `exp_eval`, `exp_lam`, `exp_app`, `exp_beta`, `exp_eta`, `exp_lam_natural` (`CT/Exponentials.v`) | different: defined as a right adjoint to `a × _`, with the argument on the left | `is_exponentiable_unfold`; `book_exponent_beta`, `book_exponent_eta` |
| 2.3.1 with the argument on the right | `exp_eval_alt` | | |
| 2.3.3 CCC | `Terminal C`, `BinProducts C`, `Exponentials P`, passed separately | chosen structure | `HSET_is_CCC`, from `TerminalHSET`, `BinProductsHSET` (`CT/Categories/HSET/Limits.v`) and `Exponentials_HSET` (`CT/Categories/HSET/Structures.v`) |
| 2.3.5 reflexive object | `reflexive_object`, which bundles the category, its structure, and the object (`AlgebraicTheories/ReflexiveObjects.v`) | bundled | `is_reflexive`, for an object of a given CCC |

### `Part2/Lambda.v` (book 8.2 and 8.7)

| Book | UniMath | Ours |
|---|---|---|
| 8.2 types and terms of `λβηπt` | syntax as an initial algebra in `SubstitutionSystems/STLC_alt.v`; not used | inductive families `ty`, `ctx`, `var`, `tm`, with constructors `Atom`, `Unit`, `Prod`, `Arr`; `emp`, `ext`; `vz`, `vs`; `tvar`, `tunit`, `tpair`, `tfst`, `tsnd`, `tlam`, `tapp` |
| 8.7.5 categorical interpretation | the operations of `CT/Limits/Terminal.v`, `CT/Limits/BinProducts.v`, `CT/Exponentials.v` | `sem_ty`, `sem_ctx`, `sem_var`, `sem_tm`, for any `C` with `T : Terminal C`, `P : BinProducts C`, `E : Exponentials P`, and an interpretation `I : At → C` of the atoms |
| | | `swap_tm`, `swap_sem`, `swap_sem_computes`: the interpretation in `HSET` reduces to a function |

The interpretation clause by clause, with the context `G, x:A` read as `A × G`:

| Term | Meaning |
|---|---|
| newest variable | `BinProductPr1` |
| older variable | `BinProductPr2` followed by its meaning in the shorter context |
| `tunit` | `TerminalArrow` |
| `tpair t u` | `BinProductArrow` of the two meanings |
| `tfst t`, `tsnd t` | the meaning of `t` followed by a projection |
| `tlam t` | `exp_lam` of the meaning of `t` |
| `tapp t u` | `BinProductArrow` of the meanings of `u` and `t`, followed by `exp_eval` |

## 2. Notions UniMath lacks

Defined here, in UniMath style.

| Book | Notion | Where |
|---|---|---|
| 1.4.2 | principal morphism | `is_principal`; Proposition 1.4.3 (3) is `principal_retraction` (`Part1/Morphisms.v`) |
| 1.4.4 | **Ret**_b, the category of idempotents on one object | `ret_category` (`Part1/Morphisms.v`), related there to `karoubi_envelope` |
| 2.1.4 | generator, enough points | `is_generator`, `has_enough_points` (`Part1/Products.v`), in a positive form that needs no excluded middle |
| 2.3.1 | exponent from `eval`, `Λ`, β, η | `make_is_exponentiable_from_equations` (`Part1/Exponentials.v`) |
| 3.5.1 | representable functor in the book's covariant form | `representation`, `is_representable`, `yoneda_book_weq` (`Part1/Yoneda.v`) |
| 4.2.1 | monad from the book's three laws | `make_Monad_from_laws` (`Part1/Monads.v`) |
| 5.1.1 | universal arrow as a predicate | `is_universal_arrow` (`Part1/Adjunctions.v`) |
| 5.4.2 | resolution of a monad | `resolution`, `make_resolution` (`Part1/Resolutions.v`) |
| 6.3.1 | limits from products and equalizers, for graph-shaped diagrams | `LimCone_from_Products_Equalizers` (`Part1/Limits.v`) |
| 7.2–7.4 | internal categories, functors, natural transformations, presheaves; externalization | `internal_cat`, `internal_functor`, `internal_cat_category`, `internal_nat_trans`, `internal_presheaf`, `ext_category` (`Part1/Internal.v`) |
| 8.2 | syntax, substitution, βη-conversion | `ty`, `ctx`, `var`, `tm`, `subst1`, `conv` (`Part2/Lambda.v`) |
| 8.7.6 | substitution lemma and soundness | `sem_subst1`, `sem_sound` (`Part2/Soundness.v`) |

Still to be added:

| Book | Notion |
|---|---|
| 2.4.2 | coherent domains |
| 2.6 | partial maps, lifting, complete objects |
| 3.4.1, 9.5 | PERs over a combinatory algebra |
| 7.3.5–7.3.8 | internal adjunctions, internal Cartesian closed categories |
| 8.3–8.6 | the sequent calculus and cut elimination |
| 9.1 | combinatory algebras; `AlgebraicTheories/Combinators.v` has the combinators of a λ-theory |
| 9.4 | the categorical abstract machine |
| 10.2 | 0-categories, projection pairs |
| 11.2 | PL-categories |

## 3. UniMath entry points by book definition

| Book | Notion | UniMath |
|---|---|---|
| 1.3.1 | subcategory, full subcategory | `is_sub_precategory`, `sub_precategories` (`CT/Subcategory/Core.v`), `full_sub_precategory` (`CT/Subcategory/Full.v`) |
| 1.4 | split monic, split epic | `is_split_monic`, `is_split_epi` (`CT/SplitMonicsAndEpis.v`) |
| 1.5.1 | subobjects | `Subobjectscategory`, `SubObj` (`CT/Subobjects.v`) |
| 2.5.1 | equalizer | `isEqualizer`, `Equalizer`, `EqualizerArrow`, `EqualizerIn`, `EqualizerCommutes`, `EqualizerArrowisMonic` (`CT/Limits/Equalizers.v`) |
| 2.5.4 | pullback | `isPullback`, `Pullback`, `PullbackPr1`, `PullbackPr2`, `PullbackArrow`, `PullbackSqrCommutes` (`CT/Limits/Pullbacks.v`) |
| 2.7.1 | subobject classifier | `is_subobject_classifier`, `subobject_classifier` (`CT/SubobjectClassifier/SubobjectClassifier.v`) |
| 2.7.2 | topos | `Topos` (`CT/ElementaryTopos.v`) |
| 2.7.3 | power object | `is_PowerObject`, `PowerObject` (`CT/PowerObject.v`) |
| 3.1.1 | functor | `functor_data`, `is_functor`, `functor`, `# F f`, `functor_id`, `functor_comp`, `functor_identity`, `functor_composite`, `full`, `faithful` (`CT/Core/Functors.v`) |
| 3.1.5–3.1.7 | hom-functors | `yoneda_objects` (`CT/yoneda.v`), `covyoneda_objects` (`CT/covyoneda.v`) |
| 3.2.1 | natural transformation | `is_nat_trans`, `nat_trans`, `nat_trans_ax`, `nat_trans_eq`, `nat_trans_id`, `nat_trans_comp`, `nat_z_iso` (`CT/Core/NaturalTransformations.v`); `functor_category` (`CT/FunctorCategory.v`) |
| 3.3.1 | product functor, diagonal | `binproduct_functor` (`CT/Limits/BinProducts.v`), `bindelta_functor` (`CT/PrecategoryBinProduct.v`) |
| 3.5 | Yoneda | `yoneda`, `yoneda_map_1`, `yoneda_map_2`, `yoneda_iso_sets`, `yoneda_fully_faithful` (`CT/yoneda.v`); `Representation` (`CT/RepresentableFunctors/Representation.v`) |
| 4.1.2 | `T`-algebras | `algebra_ob`, `alg_carrier`, `alg_map`, `is_algebra_mor`, `category_FunctorAlg`, `initialAlg_is_z_iso` (`CT/FunctorAlgebras.v`) |
| 4.2.1 | monad | `Monad`, `η`, `μ`, `Monad_law1`, `Monad_law2`, `Monad_law3`, `bind` (`CT/Monads/Monads.v`) |
| 4.2.4 | Kleisli category | `Kleisli_cat_monad`, `Left_Kleisli_functor`, `Right_Kleisli_functor` (`CT/Monads/KleisliCategory.v`) |
| 4.3.1 | monoidal category | `monoidal`, `monoidal_cat` (`CT/Monoidal/Categories.v`); `symmetric` (`CT/Monoidal/Structure/Symmetric.v`); `sym_mon_closed_cat` (`CT/Monoidal/Structure/Closed.v`) |
| 4.4, 5.5 | linear categories, `!`-models | `linear_category` (`Semantics/LinearLogic/LinearCategory.v`), `lafont_category` (`Semantics/LinearLogic/LafontCategory.v`) |
| 5.1.1 | universal arrow | `reflection_data`, `is_reflection`, `left_adjoint_weq_reflections` (`CT/Adjunctions/Reflections.v`) |
| 5.3.1 | adjunction | `are_adjoints`, `is_left_adjoint`, `is_right_adjoint`, `φ_adj`, `φ_adj_inv`, `φ_adj_natural_precomp`, `φ_adj_natural_postcomp`, `natural_hom_weq`, `adj_from_nathomweq`, `adjunction_homsetiso_weq`, `unit_from_left_adjoint`, `counit_from_left_adjoint` (`CT/Adjunctions/Core.v`) |
| 5.4.1 | monad of an adjunction | `Monad_from_adjunction` (`CT/Monads/Monads.v`) |
| 5.4.3 | Eilenberg–Moore category | `Algebra`, `MonadAlg`, `free_Algebra`, `forget_Alg` (`CT/Monads/MonadAlgebras.v`); `eilenberg_moore_cat` (`CT/Categories/EilenbergMoore.v`) |
| 6.1 | diagrams, cones, limits | `graph`, `diagram` (`CT/Limits/Graphs/Diagrams.v`); `cone`, `LimCone`, `limArrow`, `limOut`, `Lims` (`CT/Limits/Graphs/Limits.v`); `ColimCocone` (`CT/Limits/Graphs/Colimits.v`) |
| 6.4.2 | right adjoints preserve limits | `preserves_limit`, `right_adjoint_preserves_limit` (`CT/Limits/Graphs/Limits.v`) |
| 6.5.2 | initial algebra of an ω-continuous functor | `CT/Chains/Adamek.v`, `CT/Chains/OmegaCocontFunctors.v` |
| 7.1.1 | indexed category | `indexed_cat` (`CT/IndexedCategories/IndexedCategory.v`) |
| 2.4.1, 8.8.3 | cpos, continuous functions, least fixpoints | `dcpo` (`OrderTheory/DCPOs/Core/Basics.v`), `scott_continuous_map` (`OrderTheory/DCPOs/Core/ScottContinuous.v`), `least_fixpoint` (`OrderTheory/DCPOs/FixpointTheorems/LeastFixpoint.v`) |
| 8.8.6–8.8.8 | **Ret**_V is a CCC with fixpoints | `AlgebraicTheories/CategoryOfRetracts.v` |
| 9 | the type-free λ-calculus and its models | `lambda_calculus` (`AlgebraicTheories/LambdaCalculus.v`), `lambda_theory` (`AlgebraicTheories/LambdaTheories.v`), `AlgebraicTheories/RepresentationTheorem.v` |
