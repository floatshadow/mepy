(** * Internal categories: category theory inside a category

    Book §7.2, §7.3 (definitions), §7.4 (Definitions 7.4.1–7.4.3 and 7.4.7).

    UniMath: [CategoryTheory.Limits.Pullbacks], [CategoryTheory.Core.Setcategories],
    [CategoryTheory.Categories.HSET.Limits].  UniMath has no internal categories; everything
    defined in this chapter is new, written in UniMath style. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Core.NaturalTransformations.
Require Import UniMath.CategoryTheory.Core.Setcategories.
Require Import UniMath.CategoryTheory.opp_precat.
Require Import UniMath.CategoryTheory.Limits.Pullbacks.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Limits.
Require Import CTS.Prelude.

Local Open Scope cat.

(** ** Introduction

    A small category consists of a set of objects [c0], a set of arrows [c1], two functions
    [DOM, COD : c1 → c0], a function [ID : c0 → c1] and a composition [COMP].  Composition is
    only partially defined: [f] and [g] compose exactly when the target of [f] is the source
    of [g].  So [COMP] is a function on the set of composable pairs
<<
      c1 ×0 c1  =  { (f, g) | COD f = DOM g },
>>
    and this set is the pullback of [COD] and [DOM].  Nothing else in the description uses a
    property of sets.  The book's observation (§7.2) is therefore that the whole definition
    makes sense in any category [E] with pullbacks: [c0] and [c1] become objects of [E], the
    five functions become arrows of [E], and the laws become equations between arrows.  Such
    a structure is an _internal category_ of [E].

    Why one wants this: an internal category in a category [E] other than sets is a
    "category made of the stuff of [E]".  In chapter 11 the book needs a category of types
    that is _small_ enough to quantify over (for the polymorphic λ-calculus) and yet closed
    under the type constructors.  No such category exists inside sets, but one exists inside
    the category of ω-sets, as an internal category (Example 7.2.7).  This chapter builds the
    general theory that the later chapters use.

    UniMath has a rich theory of displayed categories and fibrations, and of indexed
    categories (see the companion chapter [Part1/Indexed.v]), but no internal categories.  We
    add them.  The main design decision, explained in the section on generalized elements
    below, is to state every law "for all generalized elements" instead of as a diagram.  This
    keeps the statements free of pullback isomorphisms, and it makes the externalization of
    §7.4 almost free.

    The chapter covers:
    - internal graphs and internal categories (Definition 7.2.1), with the laws shown to be a
      proposition, and the book's diagrams proved equivalent to our formulation;
    - the internal discrete category (Example 7.2.2.1), and every small category with a set
      of objects as an internal category of [HSET];
    - internal functors and the category [Cat(E)] (Definitions 7.2.3, 7.2.4);
    - internal natural transformations (Definition 7.2.5);
    - internal presheaves and their morphisms (Definitions 7.3.1, 7.3.3);
    - externalization: the category [[e, c]] (Definition 7.4.1), reindexing along an arrow of
      [E] (Definition 7.4.2), externalized functors (7.4.3) and presheaves (7.4.7); and the
      precise sense in which an internal category of [HSET] is a category whose objects form
      a set.

    Reminders on foundations, from [Preliminaries/UnivalentFoundations.v]: [UU] is the
    universe; [∑ x, P x] is a dependent pair type, with pairs [x ,, p] and projections [pr1],
    [pr2] (and the abbreviations [pr12 x] for [pr1 (pr2 x)], [pr22 x] for [pr2 (pr2 x)] and so
    on); [a = b] is an identity type; a type is a proposition ([isaprop]) when any two of its
    elements are equal, and a set ([isaset]) when its identity types are propositions. *)

(** ** Pullbacks in UniMath

    The setting of the chapter is a category [E] with _chosen_ pullbacks.  A pullback of
    [f : b --> a] and [g : c --> a] is, in UniMath, a value [P : Pullback f g] packaging
    - an object, written [P] itself (a coercion [PullbackObject] turns [P] into an object);
    - two projections [PullbackPr1 P : P --> b] and [PullbackPr2 P : P --> c];
    - the commuting square [PullbackSqrCommutes P : PullbackPr1 P · f = PullbackPr2 P · g];
    - the universal property: for [h : e --> b] and [k : e --> c] with
      [H : h · f = k · g] there is a unique arrow [PullbackArrow P e h k H : e --> P] with
      [PullbackArrow_PullbackPr1] and [PullbackArrow_PullbackPr2] as its two equations.
    This is the book's [<h, k>0] (the book writes it without the proof [H], which it leaves
    implicit).  [PullbackArrowUnique'] says that any arrow with the two equations is the
    pullback arrow.  A whole chapter of this tutorial treats pullbacks (book §2.5); here we
    only use the operations just listed.

    [Pullbacks E] is the type of functions choosing a pullback for every cospan:
    [∏ (a b c : E) (f : b --> a) (g : c --> a), Pullback f g].

    _Remark (chosen pullbacks)._  The book assumes "a category with all finite limits" and
    speaks of "the" pullback [c1 ×0 c1], noting that it is defined only up to isomorphism.  A
    formal definition must name one, so we take a function [PB : Pullbacks E] as a parameter
    and use [PB] everywhere.  UniMath also has the truncated [hasPullbacks] ("for every
    cospan there merely exists a pullback"), but from a mere existence we could not extract
    the object [c1 ×0 c1] that [COMP] needs as its source.  When [E] is univalent, the choice
    is harmless: UniMath proves [isaprop_Pullbacks], so any two choices of pullbacks for a
    univalent category are equal.  For a category that is not univalent the choice is extra
    structure, exactly as the book's "canonical choice" is. *)

(** ** Internal graphs

    We follow UniMath's layering: data first, then laws.  The first layer has no composition
    at all, and so does not need pullbacks: an _internal graph_ is a pair of objects with two
    parallel arrows. *)

Section Graphs.
Context {E : category}.

Definition internal_graph : UU := ∑ (c0 c1 : E), (c1 --> c0) × (c1 --> c0).

Definition make_internal_graph {c0 c1 : E} (dom cod : c1 --> c0) : internal_graph :=
  c0 ,, c1 ,, dom ,, cod.

Definition int_ob (G : internal_graph) : E := pr1 G.
Definition int_mor (G : internal_graph) : E := pr12 G.
Definition int_dom (G : internal_graph) : int_mor G --> int_ob G := pr122 G.
Definition int_cod (G : internal_graph) : int_mor G --> int_ob G := pr222 G.

End Graphs.

(** The four accessors are the book's [c0], [c1], [DOM] and [COD].  We prefix them with
    [int_] to keep them apart from the domain and codomain of arrows of [E] itself. *)

Section InternalCategories.
Context {E : category} (PB : Pullbacks E).

(** A [Section] with [Context] declarations makes [E] and [PB] parameters of everything
    defined below; outside the section, each definition that uses [PB] takes it as an explicit
    argument (as in [discrete_internal_cat PB a]). *)

(** ** Composable pairs and generalized elements

    The object of composable pairs [c1 ×0 c1] is the chosen pullback of [COD] and [DOM].  We
    order the pair diagrammatically, as UniMath composes: the first component is the arrow
    that comes first.  So [PullbackPr1] is "the first arrow" [f], [PullbackPr2] is "the second
    arrow" [g], and the commuting square says [COD f = DOM g]. *)

Definition int_pairs (G : @internal_graph E) : Pullback (int_cod G) (int_dom G) :=
  PB _ _ _ (int_cod G) (int_dom G).

(** The book's text writes a composable pair as [(f, g)] with [DOM f = COD g] and composite
    [f ∘ g]; its diagrams, however, use [Π1] for the arrow applied first (the square
    [DOM ∘ COMP = DOM ∘ Π1]).  Our convention agrees with the diagrams.

    Now the key device.  An arrow [x : e --> a] of [E] is called a _generalized element_ of
    [a] at _stage_ [e].  In [HSET], an element of a set [a] is the same as an arrow from the
    one-point set into [a]; a generalized element at stage [e] is an "[e]-indexed family of
    elements".  The universal property of a pullback says precisely that a generalized element
    of [c1 ×0 c1] at stage [e] is a pair of generalized elements [f, g] of [c1] with
    [f · COD = g · DOM]: a composable pair, at stage [e].  We name the pairing. *)

Definition int_pair {G : @internal_graph E} {e : E} (f g : e --> int_mor G)
  (H : f · int_cod G = g · int_dom G) : e --> int_pairs G :=
  PullbackArrow (int_pairs G) e f g H.

Lemma int_pair_pr1 {G : @internal_graph E} {e : E} (f g : e --> int_mor G)
  (H : f · int_cod G = g · int_dom G) : int_pair f g H · PullbackPr1 _ = f.
Proof. exact: PullbackArrow_PullbackPr1. Qed.

Lemma int_pair_pr2 {G : @internal_graph E} {e : E} (f g : e --> int_mor G)
  (H : f · int_cod G = g · int_dom G) : int_pair f g H · PullbackPr2 _ = g.
Proof. exact: PullbackArrow_PullbackPr2. Qed.

(** An arrow into the pullback is determined by its two components.  The proof uses an
    intro pattern: [move=> e1 e2] names the two hypotheses before [apply:] uses them. *)

Lemma int_pair_unique {G : @internal_graph E} {e : E} (f g : e --> int_mor G)
  (H : f · int_cod G = g · int_dom G) (w : e --> int_pairs G) :
  w · PullbackPr1 _ = f → w · PullbackPr2 _ = g → w = int_pair f g H.
Proof. by move=> e1 e2; apply: PullbackArrowUnique'. Qed.

(** ** Definition 7.2.1: internal categories

    The book: [c = (c0, c1, DOM, COD, COMP, ID)] is an internal category of [E] if [c0], [c1]
    are objects, [DOM, COD : c1 → c0], [COMP : c1 ×0 c1 → c1] and [ID : c0 → c1], and seven
    diagrams commute (we list them below).

    The data layer adds [ID] and [COMP] to an internal graph.  The type of [COMP] mentions
    the object [int_pairs G], which depends on [DOM] and [COD]: this is why the graph is a
    separate layer. *)

Definition internal_cat_data : UU :=
  ∑ G : @internal_graph E, (int_ob G --> int_mor G) × (int_pairs G --> int_mor G).

Definition make_internal_cat_data (G : @internal_graph E)
  (id : int_ob G --> int_mor G) (comp : int_pairs G --> int_mor G) : internal_cat_data :=
  G ,, id ,, comp.

(** A _coercion_ lets us write [c] where an internal graph is expected; Rocq inserts
    [internal_cat_data_to_graph c] silently.  UniMath uses coercions the same way, for
    instance to view a [category] as a [precategory]. *)

Definition internal_cat_data_to_graph (c : internal_cat_data) : @internal_graph E := pr1 c.
Coercion internal_cat_data_to_graph : internal_cat_data >-> internal_graph.

Definition int_id (c : internal_cat_data) : int_ob c --> int_mor c := pr12 c.
Definition int_comp (c : internal_cat_data) : int_pairs c --> int_mor c := pr22 c.

(** Composition of a composable pair of generalized elements: pair them into
    [c1 ×0 c1], then apply [COMP].  In [HSET] at the one-point stage this is literally
    "compose [f] with [g]". *)

Definition int_compose {c : internal_cat_data} {e : E} (f g : e --> int_mor c)
  (H : f · int_cod c = g · int_dom c) : e --> int_mor c :=
  int_pair f g H · int_comp c.

(** *** The laws, and how we state them

    The book's seven diagrams are:
    - (dom) [DOM ∘ COMP = DOM ∘ Π1] and (cod) [COD ∘ COMP = COD ∘ Π2], on [c1 ×0 c1];
    - (iddom) [DOM ∘ ID = id] and (idcod) [COD ∘ ID = id], on [c0];
    - (left unit) [COMP ∘ (ID ×0 id) = Π2], on an object [c0 ×0 c1];
    - (right unit) [COMP ∘ (id ×0 ID) = Π1], on an object [c1 ×0 c0];
    - (assoc) [COMP ∘ (COMP ×0 id) = COMP ∘ (id ×0 COMP)], on [c1 ×0 c1 ×0 c1].

    The first four are equations between arrows out of objects we already have, and we state
    them as they are.  The last three are awkward to state directly, for two reasons.  First,
    they need three more pullbacks, and the book itself admits that the two sides of (assoc)
    live on different objects [(c1 ×0 c1) ×0 c1] and [c1 ×0 (c1 ×0 c1)], connected by an
    isomorphism it "always skips".  Second, maps like [ID ×0 id] are pullback arrows whose
    existence depends on (idcod) already holding, so the statement of one law would mention
    the proof of another.

    We avoid both problems by stating the last three laws _for all generalized elements_:
    - (left unit) for every stage [e] and every [f : e --> c1], the composite of the identity
      on the source of [f] followed by [f] is [f];
    - (right unit) symmetrically;
    - (assoc) for every stage [e] and every composable triple [f, g, h] at stage [e],
      [(f ; g) ; h = f ; (g ; h)].
    Each statement takes the proofs that the pairs are composable as _arguments_ ([H],
    [Hfg], [H1], ...), so it never needs a proof of another law.  Since all such proofs are
    equations between arrows of [E], they are propositions, and quantifying over them is
    harmless: it is equivalent to asking the law for one particular proof.

    This is the standard "internal language" reading of internal category theory: a law
    holds internally if it holds for all generalized elements.  The section "The book's
    diagrams" below proves that our laws are equivalent to the book's diagrams, with the
    triple pullback presented as [(c1 ×0 c1) ×0 c1]. *)

Definition is_internal_cat (c : internal_cat_data) : UU :=
  (int_comp c · int_dom c = PullbackPr1 _ · int_dom c)
  × (int_comp c · int_cod c = PullbackPr2 _ · int_cod c)
  × (int_id c · int_dom c = identity _)
  × (int_id c · int_cod c = identity _)
  × (∏ (e : E) (f : e --> int_mor c)
       (H : f · int_dom c · int_id c · int_cod c = f · int_dom c),
     int_compose (f · int_dom c · int_id c) f H = f)
  × (∏ (e : E) (f : e --> int_mor c)
       (H : f · int_cod c = f · int_cod c · int_id c · int_dom c),
     int_compose f (f · int_cod c · int_id c) H = f)
  × (∏ (e : E) (f g h : e --> int_mor c)
       (Hfg : f · int_cod c = g · int_dom c) (Hgh : g · int_cod c = h · int_dom c)
       (H1 : int_compose f g Hfg · int_cod c = h · int_dom c)
       (H2 : f · int_cod c = int_compose g h Hgh · int_dom c),
     int_compose (int_compose f g Hfg) h H1 = int_compose f (int_compose g h Hgh) H2).

(** Read the left unit law slowly: [f · int_dom c] is the source of [f] (a generalized
    element of [c0]), and [f · int_dom c · int_id c] is the identity arrow on it.

    Being an internal category is a property of the data, not extra structure: every
    component is an equation between arrows of [E], possibly under [∏], and arrows of a
    UniMath category form a set ([homset_property]).  The proof combines [isapropdirprod]
    (a product of propositions is a proposition) and [impred] (a dependent function type into
    propositions is a proposition).  The tactical [repeat] applies a tactic until it fails,
    and [try] makes a failing tactic do nothing. *)

Lemma isaprop_is_internal_cat (c : internal_cat_data) : isaprop (is_internal_cat c).
Proof.
repeat apply: isapropdirprod; try exact: homset_property;
  by repeat (apply: impred => ?); exact: homset_property.
Qed.

Definition internal_cat : UU := ∑ c : internal_cat_data, is_internal_cat c.

Definition make_internal_cat (c : internal_cat_data) (H : is_internal_cat c) : internal_cat :=
  c ,, H.

Definition internal_cat_to_data (c : internal_cat) : internal_cat_data := pr1 c.
Coercion internal_cat_to_data : internal_cat >-> internal_cat_data.

(** One accessor lemma per law.  The proof terms only select a component of the iterated
    pair; their names are what the rest of the chapter uses. *)

Section Accessors.
Context (c : internal_cat).

Lemma int_comp_dom : int_comp c · int_dom c = PullbackPr1 _ · int_dom c.
Proof. exact: (pr12 c). Qed.

Lemma int_comp_cod : int_comp c · int_cod c = PullbackPr2 _ · int_cod c.
Proof. exact: (pr122 c). Qed.

Lemma int_id_dom : int_id c · int_dom c = identity _.
Proof. exact: (pr1 (pr222 c)). Qed.

Lemma int_id_cod : int_id c · int_cod c = identity _.
Proof. exact: (pr12 (pr222 c)). Qed.

Lemma int_id_left {e : E} (f : e --> int_mor c)
  (H : f · int_dom c · int_id c · int_cod c = f · int_dom c) :
  int_compose (f · int_dom c · int_id c) f H = f.
Proof. exact: (pr122 (pr222 c)). Qed.

Lemma int_id_right {e : E} (f : e --> int_mor c)
  (H : f · int_cod c = f · int_cod c · int_id c · int_dom c) :
  int_compose f (f · int_cod c · int_id c) H = f.
Proof. exact: (pr1 (pr222 (pr222 c))). Qed.

Lemma int_assoc {e : E} (f g h : e --> int_mor c)
  (Hfg : f · int_cod c = g · int_dom c) (Hgh : g · int_cod c = h · int_dom c)
  (H1 : int_compose f g Hfg · int_cod c = h · int_dom c)
  (H2 : f · int_cod c = int_compose g h Hgh · int_dom c) :
  int_compose (int_compose f g Hfg) h H1 = int_compose f (int_compose g h Hgh) H2.
Proof. exact: (pr2 (pr222 (pr222 c))). Qed.

End Accessors.

(** *** Working with generalized composition

    Three lemmas do most of the work in the rest of the chapter.

    The first says that [int_compose] does not care about its proof argument, and respects
    equal arguments.  This is where univalent foundations show: the proof [H] is part of the
    term, and two composites with different proofs are equal only because the type of [H] is
    a proposition.  The proof first rewrites [f'] and [g'] away inside the type of [H'] (the
    idiom [move: H'; rewrite ... => H'] moves [H'] into the goal, rewrites, and moves it back),
    then uses [proofirrelevance] on the proposition [f · int_cod c = g · int_dom c]. *)

Lemma int_compose_eq {c : internal_cat_data} {e : E} {f f' g g' : e --> int_mor c}
  (pf : f = f') (pg : g = g') (H : f · int_cod c = g · int_dom c)
  (H' : f' · int_cod c = g' · int_dom c) :
  int_compose f g H = int_compose f' g' H'.
Proof.
move: H'; rewrite -pf -pg => H'.
by rewrite (proofirrelevance _ (homset_property _ _ _ _ _) H H').
Qed.

(** The second is the reason generalized elements are a good idea: composition is _stable
    under change of stage_.  Precomposing a composite at stage [e] with [k : e' --> e] gives
    the composite of the precomposed arrows at stage [e'].  In the proof,
    [apply: (maponpaths (λ x, x · _))] strips the common factor [int_comp c] on the right
    (UniMath's replacement for [congr], see [docs/ssreflect.md]); the two equations of the
    pairing then follow by reassociating. *)

Lemma int_compose_precomp {c : internal_cat_data} {e e' : E} (k : e' --> e)
  (f g : e --> int_mor c) (H : f · int_cod c = g · int_dom c)
  (H' : k · f · int_cod c = k · g · int_dom c) :
  k · int_compose f g H = int_compose (k · f) (k · g) H'.
Proof.
rewrite /int_compose assoc; apply: (maponpaths (λ x, x · _)).
by apply: int_pair_unique; rewrite assoc'; [rewrite int_pair_pr1 | rewrite int_pair_pr2].
Qed.

(** The third gives source and target of a composite, from the laws (dom) and (cod). *)

Lemma int_compose_dom (c : internal_cat) {e : E} (f g : e --> int_mor c)
  (H : f · int_cod c = g · int_dom c) : int_compose f g H · int_dom c = f · int_dom c.
Proof. by rewrite /int_compose assoc' int_comp_dom assoc int_pair_pr1. Qed.

Lemma int_compose_cod (c : internal_cat) {e : E} (f g : e --> int_mor c)
  (H : f · int_cod c = g · int_dom c) : int_compose f g H · int_cod c = g · int_cod c.
Proof. by rewrite /int_compose assoc' int_comp_cod assoc int_pair_pr2. Qed.

(** ** The book's diagrams

    We now build the three extra objects of the book's diagrams and show that our laws and
    the diagrams say the same thing.  The objects are chosen pullbacks again:
    - [int_unit_pairs c] is [c0 ×0 c1], pairs [(x, g)] with [x = DOM g];
    - [int_pairs_unit c] is [c1 ×0 c0], pairs [(f, x)] with [COD f = x];
    - [int_triples c] is [(c1 ×0 c1) ×0 c1], a composable pair followed by an arrow.
    For the triples we pick one bracketing, [(c1 ×0 c1) ×0 c1], and we never need the other:
    the map [id ×0 COMP] is defined on this object directly, by pairing.  This is how the
    "implicit isomorphism" of the book disappears. *)

Definition int_unit_pairs (c : internal_cat_data) :
  Pullback (identity (int_ob c)) (int_dom c) := PB _ _ _ (identity _) (int_dom c).

Definition int_pairs_unit (c : internal_cat_data) :
  Pullback (int_cod c) (identity (int_ob c)) := PB _ _ _ (int_cod c) (identity _).

(** The map [ID ×0 id : c0 ×0 c1 --> c1 ×0 c1] pairs [ID] of the first component with the
    second component.  Its definition needs the law (idcod), passed as the argument [Hidc]:
    this is the dependency mentioned above.  The proof that the pair is composable is a
    separate lemma, named with UniMath's suffix [_subproof], so that the map itself is a plain
    term (data, ending in [Defined] or given as a term, as [docs/ssreflect.md] section 7
    asks). *)

Lemma int_id_times_id_subproof (c : internal_cat_data)
  (Hidc : int_id c · int_cod c = identity _) :
  PullbackPr1 (int_unit_pairs c) · int_id c · int_cod c
  = PullbackPr2 (int_unit_pairs c) · int_dom c.
Proof. by rewrite assoc' Hidc -PullbackSqrCommutes. Qed.

Definition int_id_times_id (c : internal_cat_data)
  (Hidc : int_id c · int_cod c = identity _) : int_unit_pairs c --> int_pairs c :=
  int_pair _ _ (int_id_times_id_subproof c Hidc).

Lemma id_times_int_id_subproof (c : internal_cat_data)
  (Hidd : int_id c · int_dom c = identity _) :
  PullbackPr1 (int_pairs_unit c) · int_cod c
  = PullbackPr2 (int_pairs_unit c) · int_id c · int_dom c.
Proof. by rewrite assoc' Hidd PullbackSqrCommutes. Qed.

Definition id_times_int_id (c : internal_cat_data)
  (Hidd : int_id c · int_dom c = identity _) : int_pairs_unit c --> int_pairs c :=
  int_pair _ _ (id_times_int_id_subproof c Hidd).

(** Triples, with their three projections. *)

Definition int_triples (c : internal_cat_data) :
  Pullback (PullbackPr2 (int_pairs c) · int_cod c) (int_dom c) :=
  PB _ _ _ (PullbackPr2 (int_pairs c) · int_cod c) (int_dom c).

Definition int_triple_pr1 (c : internal_cat_data) : int_triples c --> int_mor c :=
  PullbackPr1 (int_triples c) · PullbackPr1 (int_pairs c).
Definition int_triple_pr2 (c : internal_cat_data) : int_triples c --> int_mor c :=
  PullbackPr1 (int_triples c) · PullbackPr2 (int_pairs c).
Definition int_triple_pr3 (c : internal_cat_data) : int_triples c --> int_mor c :=
  PullbackPr2 (int_triples c).

Lemma int_triple_12 (c : internal_cat_data) :
  int_triple_pr1 c · int_cod c = int_triple_pr2 c · int_dom c.
Proof.
by rewrite /int_triple_pr1 /int_triple_pr2 !assoc' (PullbackSqrCommutes (int_pairs c)).
Qed.

Lemma int_triple_23 (c : internal_cat_data) :
  int_triple_pr2 c · int_cod c = int_triple_pr3 c · int_dom c.
Proof. by rewrite /int_triple_pr2 assoc' PullbackSqrCommutes. Qed.

Lemma int_triple_pair12 (c : internal_cat_data) :
  int_pair _ _ (int_triple_12 c) = PullbackPr1 (int_triples c).
Proof. by symmetry; apply: int_pair_unique. Qed.

(** [COMP ×0 id] and [id ×0 COMP], both from triples to pairs.  The first needs (cod) and
    the second needs (dom). *)

Lemma int_comp_times_id_subproof (c : internal_cat_data)
  (Hcc : int_comp c · int_cod c = PullbackPr2 _ · int_cod c) :
  PullbackPr1 (int_triples c) · int_comp c · int_cod c
  = int_triple_pr3 c · int_dom c.
Proof. by rewrite assoc' Hcc (PullbackSqrCommutes (int_triples c)). Qed.

Definition int_comp_times_id (c : internal_cat_data)
  (Hcc : int_comp c · int_cod c = PullbackPr2 _ · int_cod c) :
  int_triples c --> int_pairs c := int_pair _ _ (int_comp_times_id_subproof c Hcc).

Lemma id_times_int_comp_subproof (c : internal_cat_data)
  (Hcd : int_comp c · int_dom c = PullbackPr1 _ · int_dom c) :
  int_triple_pr1 c · int_cod c = int_compose _ _ (int_triple_23 c) · int_dom c.
Proof. by rewrite /int_compose assoc' Hcd assoc int_pair_pr1 int_triple_12. Qed.

Definition id_times_int_comp (c : internal_cat_data)
  (Hcd : int_comp c · int_dom c = PullbackPr1 _ · int_dom c) :
  int_triples c --> int_pairs c := int_pair _ _ (id_times_int_comp_subproof c Hcd).

(** *** From our laws to the book's diagrams

    For an internal category, each diagram is the corresponding law applied to the _generic_
    generalized element: the stage is the source object of the diagram itself, and the
    elements are its projections.  For the left unit, the stage is [c0 ×0 c1] and the element
    is [PullbackPr2], whose source [PullbackPr2 · DOM] equals [PullbackPr1] by the pullback
    square.

    Two idioms appear.  [have e1 : ... by ...] proves an auxiliary fact on the spot.
    [etrans] (UniMath) splits a goal [a = b] into [a = ?x] and [?x = b]; [etrans; last
    exact: t] fixes [?x] by the proof [t] of the second half, leaving the first. *)

Section BookDiagrams.
Context (c : internal_cat).

Lemma book_internal_id_left :
  int_id_times_id c (int_id_cod c) · int_comp c = PullbackPr2 _.
Proof.
have e1 : PullbackPr1 (int_unit_pairs c) = PullbackPr2 _ · int_dom c.
  by rewrite -PullbackSqrCommutes id_right.
have H : PullbackPr2 (int_unit_pairs c) · int_dom c · int_id c · int_cod c
         = PullbackPr2 (int_unit_pairs c) · int_dom c.
  by rewrite assoc' int_id_cod id_right.
etrans; last exact: (int_id_left c _ H).
by apply: int_compose_eq => //; rewrite e1.
Qed.

Lemma book_internal_id_right :
  id_times_int_id c (int_id_dom c) · int_comp c = PullbackPr1 _.
Proof.
have e1 : PullbackPr2 (int_pairs_unit c) = PullbackPr1 _ · int_cod c.
  by rewrite PullbackSqrCommutes id_right.
have H : PullbackPr1 (int_pairs_unit c) · int_cod c
         = PullbackPr1 (int_pairs_unit c) · int_cod c · int_id c · int_dom c.
  by rewrite assoc' int_id_dom id_right.
etrans; last exact: (int_id_right c _ H).
by apply: int_compose_eq => //; rewrite e1.
Qed.

(** For associativity the generic triple is the three projections of [int_triples c].  The
    first projection of the triple object is itself the pair of the first two components
    ([int_triple_pair12]); after that, the diagram is literally [int_assoc]. *)

Lemma book_internal_assoc :
  int_comp_times_id c (int_comp_cod c) · int_comp c
  = id_times_int_comp c (int_comp_dom c) · int_comp c.
Proof.
have H1 : int_compose _ _ (int_triple_12 c) · int_cod c = int_triple_pr3 c · int_dom c.
  by rewrite int_compose_cod int_triple_23.
have e1 : PullbackPr1 (int_triples c) · int_comp c = int_compose _ _ (int_triple_12 c).
  by rewrite /int_compose int_triple_pair12.
etrans; first exact: (int_compose_eq e1 (idpath _) _ H1).
exact: int_assoc.
Qed.

End BookDiagrams.

(** *** From the book's diagrams to our laws

    Conversely, data satisfying the book's seven diagrams is an internal category.  This is
    the constructor [make_X_from_...] of [docs/design.md]: whoever has checked the diagrams
    can obtain an [internal_cat].

    The idea is the converse of the one above: every generalized element factors through the
    generic one.  For the left unit, a generalized element [f] at stage [e] gives an arrow
    [k : e --> c0 ×0 c1] (the pair of the source of [f] and [f]), and the pair we compose is
    [k] followed by [ID ×0 id].  The diagram then finishes the proof.  [set k := ...] names a
    term so that the goals stay readable, and [have -> : a = b] proves an equation and
    immediately rewrites the goal with it.  The braces [{ ... }] focus on the first goal
    created by [have].  The first line of the proof uses [refine] with a pattern of holes,
    [refine (Hcd ,, Hcc ,, Hidd ,, Hidc ,, _ ,, _ ,, _)]: it supplies the four components we
    already have and leaves one subgoal per hole [_]. *)

Section FromDiagrams.
Context (c : internal_cat_data).
Context (Hcd : int_comp c · int_dom c = PullbackPr1 _ · int_dom c).
Context (Hcc : int_comp c · int_cod c = PullbackPr2 _ · int_cod c).
Context (Hidd : int_id c · int_dom c = identity _).
Context (Hidc : int_id c · int_cod c = identity _).
Context (Hl : int_id_times_id c Hidc · int_comp c = PullbackPr2 _).
Context (Hr : id_times_int_id c Hidd · int_comp c = PullbackPr1 _).
Context (Ha : int_comp_times_id c Hcc · int_comp c = id_times_int_comp c Hcd · int_comp c).

Lemma is_internal_cat_from_diagrams : is_internal_cat c.
Proof.
refine (Hcd ,, Hcc ,, Hidd ,, Hidc ,, _ ,, _ ,, _).
- move=> e f H.
  have Hk : f · int_dom c · identity _ = f · int_dom c by rewrite id_right.
  set k := PullbackArrow (int_unit_pairs c) e _ _ Hk.
  rewrite /int_compose.
  have -> : int_pair _ _ H = k · int_id_times_id c Hidc.
  { symmetry; apply: int_pair_unique; rewrite assoc'.
    + by rewrite int_pair_pr1 assoc PullbackArrow_PullbackPr1.
    + by rewrite int_pair_pr2 PullbackArrow_PullbackPr2. }
  by rewrite assoc' Hl PullbackArrow_PullbackPr2.
- move=> e f H.
  have Hk : f · int_cod c = f · int_cod c · identity _ by rewrite id_right.
  set k := PullbackArrow (int_pairs_unit c) e _ _ Hk.
  rewrite /int_compose.
  have -> : int_pair _ _ H = k · id_times_int_id c Hidd.
  { symmetry; apply: int_pair_unique; rewrite assoc'.
    + by rewrite int_pair_pr1 PullbackArrow_PullbackPr1.
    + by rewrite int_pair_pr2 assoc PullbackArrow_PullbackPr2. }
  by rewrite assoc' Hr PullbackArrow_PullbackPr1.
- move=> e f g h Hfg Hgh H1 H2.
  have Hk : int_pair f g Hfg · (PullbackPr2 _ · int_cod c) = h · int_dom c.
    by rewrite assoc int_pair_pr2.
  set k := PullbackArrow (int_triples c) e _ _ Hk.
  have k1 : k · int_triple_pr1 c = f.
    by rewrite assoc PullbackArrow_PullbackPr1 int_pair_pr1.
  have k2 : k · int_triple_pr2 c = g.
    by rewrite assoc PullbackArrow_PullbackPr1 int_pair_pr2.
  have k3 : k · int_triple_pr3 c = h by exact: PullbackArrow_PullbackPr2.
  have eL : int_pair _ _ H1 = k · int_comp_times_id c Hcc.
  { symmetry; apply: int_pair_unique; rewrite assoc'.
    + by rewrite int_pair_pr1 assoc PullbackArrow_PullbackPr1.
    + by rewrite int_pair_pr2 k3. }
  have eR : int_pair _ _ H2 = k · id_times_int_comp c Hcd.
  { symmetry; apply: int_pair_unique; rewrite assoc'.
    + by rewrite int_pair_pr1 k1.
    + rewrite int_pair_pr2 /int_compose assoc; apply: (maponpaths (λ x, x · _)).
      by apply: int_pair_unique; rewrite assoc' ?int_pair_pr1 ?int_pair_pr2. }
  by rewrite /int_compose eL eR !assoc' Ha.
Qed.

End FromDiagrams.

(** In the last bullet, [rewrite assoc' ?int_pair_pr1 ?int_pair_pr2] uses the [?] modifier:
    "rewrite with this rule zero or more times", so the same line serves two goals where only
    one of the two rules applies. *)

(** ** Examples 7.2.2

    *** The internal discrete category

    Example 7.2.2.1: for an object [a] of [E], the discrete category on [a] is
    [(a, a, id, id, id, id)].  Every "arrow" is an identity.  The book writes [id] for [COMP]
    too, identifying [a ×0 a] (the pullback of [id] and [id]) with [a]; with a chosen
    pullback we must say which arrow [a ×0 a --> a] we mean, and we take the first projection.
    Both projections are equal, because the pullback square reads [Pr1 · id = Pr2 · id]. *)

Section Discrete.
Context (a : E).

Definition discrete_internal_graph : @internal_graph E :=
  make_internal_graph (identity a) (identity a).

Definition discrete_internal_cat_data : internal_cat_data :=
  make_internal_cat_data discrete_internal_graph (identity a) (PullbackPr1 _).

(** As in [is_internal_cat_from_diagrams], [refine (_ ,, _ ,, ...)] splits the goal into
    one subgoal per law. *)

Lemma discrete_is_internal_cat : is_internal_cat discrete_internal_cat_data.
Proof.
have Hpr : PullbackPr1 (int_pairs discrete_internal_cat_data) = PullbackPr2 _.
  by rewrite -(id_right (PullbackPr1 _)) PullbackSqrCommutes id_right.
refine (_ ,, _ ,, _ ,, _ ,, _ ,, _ ,, _).
- exact: idpath.
- exact: (maponpaths (λ x, x · identity a) Hpr).
- exact: id_left.
- exact: id_left.
- by move=> e f H; rewrite /int_compose int_pair_pr1 !id_right.
- by move=> e f H; rewrite /int_compose int_pair_pr1.
- by move=> e f g h Hfg Hgh H1 H2; rewrite /int_compose !int_pair_pr1.
Qed.

Definition discrete_internal_cat : internal_cat :=
  make_internal_cat _ discrete_is_internal_cat.

End Discrete.

(** The book's Example 7.2.2.2 (the internal category of retractions of an object [A] of a
    CCC with finite limits) and 7.2.2.3 (the internal full subcategory [Full(f)] of a topos)
    are not formalized here.  The first needs equalizers and exponentials together with a fair
    amount of equational reasoning about [Λ] and [eval]; the second needs exponentials in the
    slices [E/C × C].  Both are within reach of the definitions above, but each would be a
    chapter of its own.  The example we do treat in [HSET], small categories, follows after
    internal functors. *)

(** ** Definition 7.2.3: internal functors

    A functor between small categories is a pair of functions, on objects and on arrows,
    preserving source, target, identities and composition.  Internally: [F = (f0, f1)] with
    [f0 : c0 --> d0], [f1 : c1 --> d1] and four commuting squares.  The first three are
    equations between arrows.  The fourth, [COMP ∘ (f1 ×0 f1) = f1 ∘ COMP], involves the map
    [f1 ×0 f1] whose existence depends on the first two squares, so we state it for
    generalized elements, as before: [F] maps the composite of [f] and [g] to the composite of
    their images. *)

Definition is_internal_functor {c d : internal_cat_data}
  (f0 : int_ob c --> int_ob d) (f1 : int_mor c --> int_mor d) : UU :=
  (f1 · int_dom d = int_dom c · f0)
  × (f1 · int_cod d = int_cod c · f0)
  × (int_id c · f1 = f0 · int_id d)
  × (∏ (e : E) (f g : e --> int_mor c) (H : f · int_cod c = g · int_dom c)
       (H' : f · f1 · int_cod d = g · f1 · int_dom d),
     int_compose f g H · f1 = int_compose (f · f1) (g · f1) H').

Lemma isaprop_is_internal_functor {c d : internal_cat_data}
  (f0 : int_ob c --> int_ob d) (f1 : int_mor c --> int_mor d) :
  isaprop (is_internal_functor f0 f1).
Proof.
repeat apply: isapropdirprod; try exact: homset_property;
  by repeat (apply: impred => ?); exact: homset_property.
Qed.

Definition internal_functor (c d : internal_cat_data) : UU :=
  ∑ f : (int_ob c --> int_ob d) × (int_mor c --> int_mor d),
    is_internal_functor (pr1 f) (pr2 f).

Definition make_internal_functor {c d : internal_cat_data}
  (f0 : int_ob c --> int_ob d) (f1 : int_mor c --> int_mor d)
  (H : is_internal_functor f0 f1) : internal_functor c d := (f0 ,, f1) ,, H.

Definition int_functor_ob {c d : internal_cat_data} (F : internal_functor c d) :
  int_ob c --> int_ob d := pr11 F.
Definition int_functor_mor {c d : internal_cat_data} (F : internal_functor c d) :
  int_mor c --> int_mor d := pr21 F.

Section FunctorAccessors.
Context {c d : internal_cat_data} (F : internal_functor c d).

Lemma int_functor_dom : int_functor_mor F · int_dom d = int_dom c · int_functor_ob F.
Proof. exact: (pr12 F). Qed.

Lemma int_functor_cod : int_functor_mor F · int_cod d = int_cod c · int_functor_ob F.
Proof. exact: (pr122 F). Qed.

Lemma int_functor_id : int_id c · int_functor_mor F = int_functor_ob F · int_id d.
Proof. exact: (pr1 (pr222 F)). Qed.

Lemma int_functor_comp {e : E} (f g : e --> int_mor c) (H : f · int_cod c = g · int_dom c)
  (H' : f · int_functor_mor F · int_cod d = g · int_functor_mor F · int_dom d) :
  int_compose f g H · int_functor_mor F
  = int_compose (f · int_functor_mor F) (g · int_functor_mor F) H'.
Proof. exact: (pr2 (pr222 F)). Qed.

End FunctorAccessors.

(** Two internal functors are equal as soon as their two arrows are: the laws are a
    proposition.  This is UniMath's [subtypePath]: in a Σ-type whose second component is a
    proposition, equality is equality of first components.  The first components are pairs,
    compared componentwise by [dirprod_paths]. *)

Lemma internal_functor_eq {c d : internal_cat_data} (F G : internal_functor c d) :
  int_functor_ob F = int_functor_ob G → int_functor_mor F = int_functor_mor G → F = G.
Proof.
move=> e0 e1; apply: subtypePath.
  by move=> f; exact: isaprop_is_internal_functor.
exact: dirprod_paths.
Qed.

(** Internal functors form a set: a Σ-type is a set when its base is a set and its fibres
    are sets ([isaset_total2]); the base is a product of two hom-sets ([isasetdirprod]), and
    each fibre is a proposition, hence a set ([isasetaprop]). *)

Lemma isaset_internal_functor (c d : internal_cat_data) : isaset (internal_functor c d).
Proof.
apply: isaset_total2.
  by apply: isasetdirprod; exact: homset_property.
by move=> f; apply: isasetaprop; exact: isaprop_is_internal_functor.
Qed.

(** An internal functor maps composable pairs to composable pairs. *)

Lemma int_functor_mor_subproof {c d : internal_cat_data} (F : internal_functor c d)
  {e : E} (f g : e --> int_mor c) (H : f · int_cod c = g · int_dom c) :
  f · int_functor_mor F · int_cod d = g · int_functor_mor F · int_dom d.
Proof. by rewrite !assoc' int_functor_cod int_functor_dom !assoc H. Qed.

(** Identity and composition, Definition 7.2.4: "composition of functors is defined in the
    obvious way", [(f0, f1) ; (g0, g1) = (f0 · g0, f1 · g1)]. *)

Lemma internal_functor_id_laws (c : internal_cat_data) :
  is_internal_functor (identity (int_ob c)) (identity (int_mor c)).
Proof.
refine (_ ,, _ ,, _ ,, _).
- by rewrite id_left id_right.
- by rewrite id_left id_right.
- by rewrite id_left id_right.
- by move=> e f g H H'; rewrite id_right; apply: int_compose_eq; rewrite id_right.
Qed.

Definition internal_functor_id (c : internal_cat_data) : internal_functor c c :=
  make_internal_functor _ _ (internal_functor_id_laws c).

Lemma internal_functor_comp_laws {c d d' : internal_cat_data}
  (F : internal_functor c d) (G : internal_functor d d') :
  is_internal_functor (int_functor_ob F · int_functor_ob G)
    (int_functor_mor F · int_functor_mor G).
Proof.
refine (_ ,, _ ,, _ ,, _).
- by rewrite assoc' int_functor_dom assoc int_functor_dom assoc.
- by rewrite assoc' int_functor_cod assoc int_functor_cod assoc.
- by rewrite assoc int_functor_id assoc' int_functor_id assoc.
- move=> e f g H H'.
  have HF := int_functor_mor_subproof F f g H.
  rewrite assoc (int_functor_comp F _ _ _ HF).
  rewrite (int_functor_comp G _ _ _ (int_functor_mor_subproof G _ _ HF)).
  by apply: int_compose_eq; rewrite assoc.
Qed.

Definition internal_functor_comp {c d d' : internal_cat_data}
  (F : internal_functor c d) (G : internal_functor d d') : internal_functor c d' :=
  make_internal_functor _ _ (internal_functor_comp_laws F G).

(** ** Definition 7.2.4: the category Cat(E)

    Internal categories and internal functors form a category, built in UniMath's layers
    exactly as the preorder category of [Part1/Categories.v]: objects and arrows, identities
    and composition, the laws, and the proof that arrows form a set.  The laws reduce, by
    [internal_functor_eq], to the laws of [E] for the two components.
    [make_is_precategory_one_assoc] asks for the two unit laws and one associativity law. *)

Definition internal_cat_ob_mor : precategory_ob_mor :=
  make_precategory_ob_mor internal_cat (λ c d, internal_functor c d).

Definition internal_cat_precategory_data : precategory_data :=
  make_precategory_data internal_cat_ob_mor
    (λ c : internal_cat, internal_functor_id c)
    (λ (c d d' : internal_cat) F G, internal_functor_comp F G).

Lemma internal_cat_is_precategory : is_precategory internal_cat_precategory_data.
Proof.
apply: make_is_precategory_one_assoc => *; apply: internal_functor_eq;
  by rewrite /= /int_functor_ob /int_functor_mor /= ?id_left ?id_right ?assoc.
Qed.

Definition internal_cat_precategory : precategory :=
  make_precategory internal_cat_precategory_data internal_cat_is_precategory.

Definition internal_cat_category : category :=
  make_category internal_cat_precategory
    (λ c d : internal_cat, isaset_internal_functor c d).

(** _Remark (equality of internal categories)._  An equality of two internal categories
    [c = c'] in [internal_cat] is, since the laws are a proposition, an equality of the data:
    equalities [c0 = c0'] and [c1 = c1'] of objects of [E] together with the transported
    arrows.  When [E] is univalent, equalities of objects are isomorphisms of [E], so equality
    of internal categories becomes "isomorphic objects of objects and of arrows, compatibly".
    We do not study whether [internal_cat_category] is itself univalent.

    The book continues with the dual [c^op] (which swaps [DOM] and [COD] and precomposes
    [COMP] with the symmetry of [c1 ×0 c1]) and the product [c × d] of internal categories.
    These are not formalized here; the dual is a good exercise in using the generic element,
    since its pairs object is a different chosen pullback, related to [int_pairs c] by
    [switchPullback]. *)

(** ** Small categories as internal categories of HSET

    The book: "every small category may be completely described internally to the category
    [Set]", and "[Cat(Set)] is the category [Cat] of all small categories".  We make this
    precise in both directions, in UniMath's terms.  This direction comes first: a category
    whose objects form a set is an internal category of [HSET].

    _Remark (which categories are small?)._  In UniMath a [category] has a _type_ of objects
    and _sets_ of arrows.  The objects need not form a set; in [HSET] itself the objects are
    the sets, and by univalence the equalities between two sets are the bijections, so they do
    not form a proposition.  An internal category of [HSET] has a set [c0] of objects.  So the
    categories that [HSET] can internalize are the _setcategories_ of UniMath
    ([CategoryTheory.Core.Setcategories]): a [setcategory] is a category together with a proof
    [isaset_ob] that its objects form a set.  This is the book's "small category" in
    univalent foundations.  [HSET] itself is not a setcategory, even if one ignores size, and
    neither are most of the standard univalent categories (groups, rings, posets, ...).

    The object of arrows is the set of triples [(a, b, f)] with [f : a --> b]; source and
    target are projections, and the identity on [a] is [(a, a, identity a)].  An object of
    [HSET] is an [hSet], a type with a proof that it is a set; [make_hSet] pairs the two, and
    [setcategory_objects_set C] is the [hSet] of objects of [C]. *)

End InternalCategories.

Section SmallCategories.
Context (C : setcategory).

Definition sc_ob : hSet := setcategory_objects_set C.

Definition sc_mor : hSet :=
  make_hSet (∑ ab : (C × C)%type, C⟦pr1 ab, pr2 ab⟧)
    (isaset_total2 _ (isasetdirprod _ _ (isaset_ob C) (isaset_ob C))
       (λ ab, homset_property C _ _)).

Definition sc_graph : @internal_graph HSET :=
  @make_internal_graph HSET sc_ob sc_mor (λ f, pr11 f) (λ f, pr21 f).

(** Composition is where univalent foundations make a visible difference.  An element of the
    pullback [c1 ×0 c1] in [HSET] is a pair of triples [(a, b, f)], [(b', c, g)] together with
    a _proof_ [q : b = b'], not a pair whose middle objects coincide on the nose.  To compose
    [f : a --> b] with [g : b' --> c] we must turn [q] into an arrow: UniMath's
    [idtomor _ _ q : b --> b'] does this (by path induction, it is the identity when [q] is
    [idpath]). *)

Definition sc_compose (f g : sc_mor) (q : pr21 f = pr11 g) : sc_mor :=
  (pr11 f ,, pr21 g) ,, pr2 f · idtomor _ _ q · pr2 g.

Definition sc_data : internal_cat_data PullbacksHSET :=
  make_internal_cat_data PullbacksHSET sc_graph
    (λ a, (a ,, a) ,, identity a)
    (λ p, sc_compose (pr11 p) (pr21 p) (pr2 p)).

(** The laws come down to three facts about [sc_compose].  Each uses that the objects form a
    set: any two proofs of [b = b'] are equal ([setcategory_eq_morphism_pi] says that they
    give the same arrow under [idtomor]).  For a category whose objects do not form a set this
    would fail: a non-trivial loop [q : b = b] would give a non-identity [idtomor _ _ q]. *)

Lemma sc_compose_id_left (f : sc_mor) (q : pr11 f = pr11 f) :
  sc_compose ((pr11 f ,, pr11 f) ,, identity _) f q = f.
Proof.
by rewrite /sc_compose (setcategory_eq_morphism_pi C _ _ q (idpath _)) /= !id_left.
Qed.

Lemma sc_compose_id_right (f : sc_mor) (q : pr21 f = pr21 f) :
  sc_compose f ((pr21 f ,, pr21 f) ,, identity _) q = f.
Proof.
by rewrite /sc_compose (setcategory_eq_morphism_pi C _ _ q (idpath _)) /= !id_right.
Qed.

Lemma sc_compose_assoc (f g h : sc_mor) (q1 : pr21 f = pr11 g) (q2 : pr21 g = pr11 h)
  (q3 : pr21 g = pr11 h) (q4 : pr21 f = pr11 g) :
  sc_compose (sc_compose f g q1) h q2 = sc_compose f (sc_compose g h q3) q4.
Proof.
rewrite /sc_compose (setcategory_eq_morphism_pi C _ _ q4 q1).
by rewrite (setcategory_eq_morphism_pi C _ _ q3 q2) !assoc.
Qed.

(** In [HSET] composition of arrows is composition of functions, and UniMath's pullbacks of
    sets ([PullbacksHSET]) compute: the pairing of two functions is [λ x, (f x, g x)] with a
    proof.  Hence the four typing laws hold by [idpath], and the three others reduce, after
    [funextfun] (function extensionality: functions that agree everywhere are equal), to the
    lemmas above applied at each point [x]. *)

Lemma sc_is_internal_cat : is_internal_cat PullbacksHSET sc_data.
Proof.
refine (_ ,, _ ,, _ ,, _ ,, _ ,, _ ,, _).
- exact: idpath.
- exact: idpath.
- exact: idpath.
- exact: idpath.
- by move=> e f H; apply: funextfun => x; exact: sc_compose_id_left.
- by move=> e f H; apply: funextfun => x; exact: sc_compose_id_right.
- move=> e f g h Hfg Hgh H1 H2; apply: funextfun => x; exact: sc_compose_assoc.
Qed.

Definition setcategory_to_internal_cat : internal_cat PullbacksHSET :=
  make_internal_cat PullbacksHSET sc_data sc_is_internal_cat.

End SmallCategories.

(** The other direction (an internal category of [HSET] is a setcategory) is a special case
    of externalization, and comes at the end of the chapter.

    We return to a general category [E] with chosen pullbacks [PB], in a new section with
    the same parameters. *)

Section InternalCategories2.
Context {E : category} (PB : Pullbacks E).

(** ** Definition 7.2.5: internal natural transformations

    A natural transformation [τ : F ⟹ G] between functors of small categories assigns to
    each object an arrow; internally, [τ : c0 --> d1].  The book asks for a triangle
    ([τ] goes from [f0] to [g0], i.e. [DOM ∘ τ = f0] and [COD ∘ τ = g0]) and a naturality
    square: the two arrows [c1 --> d1]
<<
      <τ ∘ COD, f1>0 ; COMP    and    <g1, τ ∘ DOM>0 ; COMP
>>
    are equal.  In our order: for an arrow [f], [F f] followed by [τ] at the target of [f]
    equals [τ] at the source of [f] followed by [G f].  As before we state the square for all
    generalized elements [f : e --> c1]; the book's square is the case [f = identity c1]. *)

Definition is_internal_nat_trans {c d : internal_cat_data PB}
  (F G : internal_functor PB c d) (τ : int_ob c --> int_mor d) : UU :=
  (τ · int_dom d = int_functor_ob PB F)
  × (τ · int_cod d = int_functor_ob PB G)
  × (∏ (e : E) (f : e --> int_mor c)
       (H : f · int_functor_mor PB F · int_cod d = f · int_cod c · τ · int_dom d)
       (H' : f · int_dom c · τ · int_cod d = f · int_functor_mor PB G · int_dom d),
     int_compose PB (f · int_functor_mor PB F) (f · int_cod c · τ) H
     = int_compose PB (f · int_dom c · τ) (f · int_functor_mor PB G) H').

Lemma isaprop_is_internal_nat_trans {c d : internal_cat_data PB}
  (F G : internal_functor PB c d) (τ : int_ob c --> int_mor d) :
  isaprop (is_internal_nat_trans F G τ).
Proof.
repeat apply: isapropdirprod; try exact: homset_property;
  by repeat (apply: impred => ?); exact: homset_property.
Qed.

Definition internal_nat_trans {c d : internal_cat_data PB} (F G : internal_functor PB c d) :
  UU := ∑ τ : int_ob c --> int_mor d, is_internal_nat_trans F G τ.

Section NatTransAccessors.
Context {c d : internal_cat_data PB} {F G : internal_functor PB c d}.
Context (α : internal_nat_trans F G).

Lemma int_nat_trans_dom : pr1 α · int_dom d = int_functor_ob PB F.
Proof. exact: (pr12 α). Qed.

Lemma int_nat_trans_cod : pr1 α · int_cod d = int_functor_ob PB G.
Proof. exact: (pr122 α). Qed.

Lemma int_nat_trans_natural {e : E} (f : e --> int_mor c)
  (H : f · int_functor_mor PB F · int_cod d = f · int_cod c · pr1 α · int_dom d)
  (H' : f · int_dom c · pr1 α · int_cod d = f · int_functor_mor PB G · int_dom d) :
  int_compose PB (f · int_functor_mor PB F) (f · int_cod c · pr1 α) H
  = int_compose PB (f · int_dom c · pr1 α) (f · int_functor_mor PB G) H'.
Proof. exact: (pr222 α). Qed.

End NatTransAccessors.

Lemma internal_nat_trans_eq {c d : internal_cat_data PB} {F G : internal_functor PB c d}
  (α β : internal_nat_trans F G) : pr1 α = pr1 β → α = β.
Proof.
by move=> e; apply: subtypePath => // τ; exact: isaprop_is_internal_nat_trans.
Qed.

(** The identity transformation on [F] is [f0 ; ID]: the identity arrow on the image of each
    object.  Naturality says [F f ; id = id ; F f], and both sides are [F f] by the unit
    laws.  The proof first rewrites each side into the exact shape of [int_id_right] and
    [int_id_left], using [int_compose_eq] with the functor laws. *)

Lemma internal_nat_trans_id_laws {c : internal_cat_data PB} {d : internal_cat PB}
  (F : internal_functor PB c d) :
  is_internal_nat_trans F F (int_functor_ob PB F · int_id PB d).
Proof.
refine (_ ,, _ ,, _).
- by rewrite assoc' int_id_dom id_right.
- by rewrite assoc' int_id_cod id_right.
- move=> e f H H'.
  have e1 : f · int_cod c · (int_functor_ob PB F · int_id PB d)
            = f · int_functor_mor PB F · int_cod d · int_id PB d.
    by rewrite [f · int_functor_mor PB F · _]assoc' int_functor_cod !assoc.
  have e2 : f · int_dom c · (int_functor_ob PB F · int_id PB d)
            = f · int_functor_mor PB F · int_dom d · int_id PB d.
    by rewrite [f · int_functor_mor PB F · _]assoc' int_functor_dom !assoc.
  have H0 : f · int_functor_mor PB F · int_cod d
            = f · int_functor_mor PB F · int_cod d · int_id PB d · int_dom d.
    by rewrite [X in _ = X]assoc' int_id_dom id_right.
  have H0' : f · int_functor_mor PB F · int_dom d · int_id PB d · int_cod d
             = f · int_functor_mor PB F · int_dom d.
    by rewrite assoc' int_id_cod id_right.
  etrans; first exact: (int_compose_eq PB (idpath _) e1 H H0).
  rewrite int_id_right; symmetry.
  etrans; first exact: (int_compose_eq PB e2 (idpath _) H' H0').
  by rewrite int_id_left.
Qed.

Definition internal_nat_trans_id {c : internal_cat_data PB} {d : internal_cat PB}
  (F : internal_functor PB c d) : internal_nat_trans F F :=
  int_functor_ob PB F · int_id PB d ,, internal_nat_trans_id_laws F.

(** The composability proof for the vertical composite of Definition 7.2.6 (see the
    remark below): both [α · COD] and [β · DOM] are the object part of the middle functor. *)

Lemma internal_nat_trans_comp_subproof {c d : internal_cat_data PB}
  {F G K : internal_functor PB c d} (α : internal_nat_trans F G)
  (β : internal_nat_trans G K) : pr1 α · int_cod d = pr1 β · int_dom d.
Proof. by rewrite int_nat_trans_cod int_nat_trans_dom. Qed.

(** The pattern [[X in _ = X]assoc'] restricts the rewrite to the right-hand side of the
    goal; [[f · int_functor_mor PB F · _]assoc'] restricts it to the first subterm matching
    the pattern.  Both replace the [[RHS]] shorthand that does not work on UniMath's equality.

    Vertical composition (Definition 7.2.6) is [τ ; σ := COMP ∘ <τ, σ>0], at the stage [c0].
    Its naturality is an exercise (stretch); the category [Nat(c, d)] built from it is not
    formalized here.  The
    hint given there is worth stating now: naturality of an internal transformation is
    equivalent to naturality of its externalizations at all stages, which turns the proof
    into a computation in an ordinary UniMath category. *)

(** ** Section 7.3: internal presheaves

    A presheaf [F : C^op → Set] on a small category can be described by the set
    [X = { (c, m) | m ∈ F c }] of all its elements, the projection [ρ0 : X → c0] to the index,
    and the action [ρ1((c, m), f) = (d, F f m)] of an arrow [f : d → c].  The action is defined
    on the pullback of [ρ0] and [COD].  Definition 7.3.1 internalizes this: an _internal
    presheaf_ on [c] is [(X, ρ0, ρ1)] with [ρ0 : X --> c0] and [ρ1 : X ×0 c1 --> X], where
    [X ×0 c1] is the pullback of [ρ0] and [COD], such that
    - (i) [ρ0 ∘ ρ1 = DOM ∘ Π2]: acting by [f] lands over the source of [f];
    - (ii) acting by [g ∘ f] (book order) is acting by [f], then by [g];
    - (iii) acting by an identity does nothing.
    It is a right action: an element [x] over [b] can be acted on by an arrow [f : a --> b],
    giving an element over [a]. *)

Definition internal_presheaf_data (c : internal_cat_data PB) : UU :=
  ∑ (X : E) (ρ0 : X --> int_ob c), PB _ _ _ ρ0 (int_cod c) --> X.

Definition make_internal_presheaf_data {c : internal_cat_data PB} {X : E}
  (ρ0 : X --> int_ob c) (ρ1 : PB _ _ _ ρ0 (int_cod c) --> X) : internal_presheaf_data c :=
  X ,, ρ0 ,, ρ1.

Definition ipsh_ob {c : internal_cat_data PB} (P : internal_presheaf_data c) : E := pr1 P.
Definition ipsh_proj {c : internal_cat_data PB} (P : internal_presheaf_data c) :
  ipsh_ob P --> int_ob c := pr12 P.
Definition ipsh_act {c : internal_cat_data PB} (P : internal_presheaf_data c) :
  PB _ _ _ (ipsh_proj P) (int_cod c) --> ipsh_ob P := pr22 P.

(** The action on generalized elements: an element [x] and an arrow [f] whose target is the
    index of [x]. *)

Definition ipsh_action {c : internal_cat_data PB} (P : internal_presheaf_data c) {e : E}
  (x : e --> ipsh_ob P) (f : e --> int_mor c) (H : x · ipsh_proj P = f · int_cod c) :
  e --> ipsh_ob P := PullbackArrow _ e x f H · ipsh_act P.

(** Law (ii) in our order: acting by [f] and then by [g] (where [g] comes before [f], so
    that [g] and [f] compose to [int_compose g f]) is acting by the composite. *)

Definition is_internal_presheaf {c : internal_cat_data PB} (P : internal_presheaf_data c) :
  UU :=
  (ipsh_act P · ipsh_proj P = PullbackPr2 _ · int_dom c)
  × (∏ (e : E) (x : e --> ipsh_ob P) (f g : e --> int_mor c)
       (Hxf : x · ipsh_proj P = f · int_cod c) (Hgf : g · int_cod c = f · int_dom c)
       (H1 : ipsh_action P x f Hxf · ipsh_proj P = g · int_cod c)
       (H2 : x · ipsh_proj P = int_compose PB g f Hgf · int_cod c),
     ipsh_action P (ipsh_action P x f Hxf) g H1 = ipsh_action P x (int_compose PB g f Hgf) H2)
  × (∏ (e : E) (x : e --> ipsh_ob P)
       (H : x · ipsh_proj P = x · ipsh_proj P · int_id PB c · int_cod c),
     ipsh_action P x (x · ipsh_proj P · int_id PB c) H = x).

Lemma isaprop_is_internal_presheaf {c : internal_cat_data PB}
  (P : internal_presheaf_data c) : isaprop (is_internal_presheaf P).
Proof.
repeat apply: isapropdirprod; try exact: homset_property;
  by repeat (apply: impred => ?); exact: homset_property.
Qed.

Definition internal_presheaf (c : internal_cat_data PB) : UU :=
  ∑ P : internal_presheaf_data c, is_internal_presheaf P.

Definition internal_presheaf_to_data {c : internal_cat_data PB} (P : internal_presheaf c) :
  internal_presheaf_data c := pr1 P.
Coercion internal_presheaf_to_data : internal_presheaf >-> internal_presheaf_data.

Section PresheafAccessors.
Context {c : internal_cat_data PB} (P : internal_presheaf c).

Lemma ipsh_act_proj : ipsh_act P · ipsh_proj P = PullbackPr2 _ · int_dom c.
Proof. exact: (pr12 P). Qed.

Lemma ipsh_action_comp {e : E} (x : e --> ipsh_ob P) (f g : e --> int_mor c)
  (Hxf : x · ipsh_proj P = f · int_cod c) (Hgf : g · int_cod c = f · int_dom c)
  (H1 : ipsh_action P x f Hxf · ipsh_proj P = g · int_cod c)
  (H2 : x · ipsh_proj P = int_compose PB g f Hgf · int_cod c) :
  ipsh_action P (ipsh_action P x f Hxf) g H1 = ipsh_action P x (int_compose PB g f Hgf) H2.
Proof. exact: (pr122 P). Qed.

Lemma ipsh_action_id {e : E} (x : e --> ipsh_ob P)
  (H : x · ipsh_proj P = x · ipsh_proj P · int_id PB c · int_cod c) :
  ipsh_action P x (x · ipsh_proj P · int_id PB c) H = x.
Proof. exact: (pr222 P). Qed.

Lemma ipsh_action_proj {e : E} (x : e --> ipsh_ob P) (f : e --> int_mor c)
  (H : x · ipsh_proj P = f · int_cod c) :
  ipsh_action P x f H · ipsh_proj P = f · int_dom c.
Proof.
by rewrite /ipsh_action assoc' ipsh_act_proj assoc PullbackArrow_PullbackPr2.
Qed.

End PresheafAccessors.

Lemma ipsh_action_eq {c : internal_cat_data PB} (P : internal_presheaf_data c) {e : E}
  {x x' : e --> ipsh_ob P} {f f' : e --> int_mor c} (px : x = x') (pf : f = f')
  (H : x · ipsh_proj P = f · int_cod c) (H' : x' · ipsh_proj P = f' · int_cod c) :
  ipsh_action P x f H = ipsh_action P x' f' H'.
Proof.
move: H'; rewrite -px -pf => H'.
by rewrite (proofirrelevance _ (homset_property _ _ _ _ _) H H').
Qed.

(** Definition 7.3.3: a morphism of internal presheaves [η : X --> Y] commutes with the
    projections and with the actions. *)

Definition is_internal_presheaf_mor {c : internal_cat_data PB}
  (P Q : internal_presheaf_data c) (η : ipsh_ob P --> ipsh_ob Q) : UU :=
  (η · ipsh_proj Q = ipsh_proj P)
  × (∏ (e : E) (x : e --> ipsh_ob P) (f : e --> int_mor c)
       (H : x · ipsh_proj P = f · int_cod c) (H' : x · η · ipsh_proj Q = f · int_cod c),
     ipsh_action Q (x · η) f H' = ipsh_action P x f H · η).

Lemma isaprop_is_internal_presheaf_mor {c : internal_cat_data PB}
  (P Q : internal_presheaf_data c) (η : ipsh_ob P --> ipsh_ob Q) :
  isaprop (is_internal_presheaf_mor P Q η).
Proof.
apply: isapropdirprod; first exact: homset_property.
by repeat (apply: impred => ?); exact: homset_property.
Qed.

(** Not formalized from §7.3: the constant presheaf and the internal hom-functor
    (Definition 7.3.2, which needs the internal product [c × c^op]); the pullback [F^*(X)] of
    a presheaf along an internal functor (7.3.4); internal adjunctions (7.3.5, 7.3.6), their
    equational characterization (Theorem 7.3.7, proved in the book's appendix) and internal
    CCCs (7.3.8, 7.3.9).  They are all built from the notions above, but each needs the
    internal dual and product categories, and a systematic treatment of isomorphisms between
    chosen pullbacks, which this chapter does not develop.  An exercise below asks for the
    simplest internal presheaf, the terminal one. *)

(** ** Section 7.4: externalization

    For an object [e] of [E], the functor [E⟦e, _⟧ : E → Set] preserves pullbacks.  So it
    sends an internal category [c] of [E] to an internal category of sets: a small category
    [[e, c]] (Definition 7.4.1).  Its objects are the arrows [σ : e --> c0]; an arrow from [σ]
    to [τ] is an [f : e --> c1] with [f · DOM = σ] and [f · COD = τ]; identities and
    composition are [ID] and [COMP] applied pointwise.

    In our formulation this is no extra work: objects and arrows of [[e, c]] are generalized
    elements at stage [e], and its laws are our laws at stage [e]. *)

Section Externalization.
Context (c : internal_cat PB) (e : E).

Definition ext_ob_mor : precategory_ob_mor :=
  make_precategory_ob_mor (e --> int_ob c)
    (λ σ τ, ∑ f : e --> int_mor c, (f · int_dom c = σ) × (f · int_cod c = τ)).

(** An arrow of [[e, c]] is a triple, but the two equations are propositions, so arrows are
    equal when their underlying arrows of [E] are. *)

Lemma ext_mor_eq {σ τ : ext_ob_mor} (f g : σ --> τ) : pr1 f = pr1 g → f = g.
Proof.
move=> p; apply: subtypePath => // h.
by apply: isapropdirprod; exact: homset_property.
Qed.

Lemma ext_id_dom (σ : e --> int_ob c) : σ · int_id PB c · int_dom c = σ.
Proof. by rewrite assoc' int_id_dom id_right. Qed.

Lemma ext_id_cod (σ : e --> int_ob c) : σ · int_id PB c · int_cod c = σ.
Proof. by rewrite assoc' int_id_cod id_right. Qed.

Definition ext_identity (σ : ext_ob_mor) : σ --> σ :=
  σ · int_id PB c ,, ext_id_dom σ ,, ext_id_cod σ.

(** The composability proof for [f : σ --> τ] and [g : τ --> υ] is the path
    [f · COD = τ = g · DOM], written with UniMath's path composition [@] and inverse [!]. *)

Lemma ext_comp_subproof {σ τ υ : ext_ob_mor} (f : σ --> τ) (g : τ --> υ) :
  pr1 f · int_cod c = pr1 g · int_dom c.
Proof. exact: (pr22 f @ ! pr12 g). Qed.

Definition ext_compose {σ τ υ : ext_ob_mor} (f : σ --> τ) (g : τ --> υ) : σ --> υ :=
  int_compose PB (pr1 f) (pr1 g) (ext_comp_subproof f g)
  ,, (int_compose_dom PB c _ _ _ @ pr12 f)
  ,, (int_compose_cod PB c _ _ _ @ pr22 g).

Definition ext_data : precategory_data :=
  make_precategory_data ext_ob_mor ext_identity (λ σ τ υ f g, ext_compose f g).

(** The unit laws need one step before the internal laws apply: the identity on [σ] is
    [σ · ID], while [int_id_left] speaks of [f · DOM · ID]; these agree because
    [f · DOM = σ]. *)

Lemma ext_is_precategory : is_precategory ext_data.
Proof.
apply: make_is_precategory_one_assoc.
- move=> σ τ f; apply: ext_mor_eq => /=.
  have p : σ · int_id PB c = pr1 f · int_dom c · int_id PB c by rewrite (pr12 f).
  have H : pr1 f · int_dom c · int_id PB c · int_cod c = pr1 f · int_dom c.
    by rewrite ext_id_cod.
  by rewrite (int_compose_eq PB p (idpath _) _ H) int_id_left.
- move=> σ τ f; apply: ext_mor_eq => /=.
  have p : τ · int_id PB c = pr1 f · int_cod c · int_id PB c by rewrite (pr22 f).
  have H : pr1 f · int_cod c = pr1 f · int_cod c · int_id PB c · int_dom c.
    by rewrite ext_id_dom.
  by rewrite (int_compose_eq PB (idpath _) p _ H) int_id_right.
- move=> σ τ υ ρ f g h; apply: ext_mor_eq => /=.
  by symmetry; exact: int_assoc.
Qed.

Lemma ext_has_homsets : has_homsets ext_ob_mor.
Proof.
move=> σ τ; apply: isaset_total2; first exact: homset_property.
by move=> f; apply: isasetaprop; apply: isapropdirprod; exact: homset_property.
Qed.

Definition ext_category : category :=
  make_category (make_precategory ext_data ext_is_precategory) ext_has_homsets.

(** _Remark (externalizations are strict)._  The objects of [[e, c]] are the arrows
    [e --> c0] of [E], and these form a set.  So every externalization is a setcategory,
    whatever [E] and [c] are.  The book adds "in case [E] has small hom-sets, [[e, c]] is
    small"; in UniMath the hom-types of a category are always sets, and this is what makes the
    objects of [[e, c]] a set. *)

Definition ext_setcategory : setcategory :=
  make_setcategory ext_category (homset_property E e (int_ob c)).

End Externalization.

(** *** Definition 7.4.2: reindexing

    An arrow [s : e' --> e] gives a functor [[s, c] : [e, c] ⟶ [e', c]], precomposition
    with [s] on objects and on arrows.  Preservation of composition is exactly the stability
    of composition under change of stage, [int_compose_precomp]. *)

Section Reindexing.
Context (c : internal_cat PB) {e e' : E} (s : e' --> e).

Lemma ext_reindex_mor_subproof {σ τ : ext_category c e} (f : σ --> τ) :
  (s · pr1 f · int_dom c = s · σ) × (s · pr1 f · int_cod c = s · τ).
Proof. by split; rewrite assoc' ?(pr12 f) ?(pr22 f). Qed.

Definition ext_reindex_data : functor_data (ext_category c e) (ext_category c e') :=
  make_functor_data (C := ext_category c e) (C' := ext_category c e')
    (λ σ : e --> int_ob c, s · σ)
    (λ σ τ f, s · pr1 f ,, ext_reindex_mor_subproof f).

Lemma ext_reindex_is_functor : is_functor ext_reindex_data.
Proof.
split.
- by move=> σ; apply: ext_mor_eq; rewrite /= assoc.
- move=> σ τ υ f g; apply: ext_mor_eq => /=; exact: int_compose_precomp.
Qed.

Definition ext_reindex : ext_category c e ⟶ ext_category c e' :=
  make_functor ext_reindex_data ext_reindex_is_functor.

End Reindexing.

(** The book goes on: [e ↦ [e, c]] and [s ↦ [s, c]] form a functor [E^op → Cat], that is,
    an [E]-indexed category, and this is how internal categories give rise to indexed ones.
    It is a _strict_ functor: [[s' ; s, c]] and [[s', c] ∘ [s, c]] agree on objects and arrows
    up to the associativity of [E] (see the exercise [ext_reindex_comp_ob]).  UniMath's
    [indexed_cat], studied in [Part1/Indexed.v], asks for univalent fibre categories and
    identities and composites preserved up to coherent isomorphism.  The categories [[e, c]]
    are setcategories, which are rarely univalent, so the externalization is not an
    [indexed_cat] as it stands; we leave the indexed packaging at the level of prose.

    *** Definition 7.4.3: externalizing an internal functor

    An internal functor [F : c --> d] gives [[e, F] : [e, c] ⟶ [e, d]], postcomposition with
    [f0] on objects and with [f1] on arrows.  Each functor law of [[e, F]] is the
    corresponding internal law. *)

Section ExtFunctor.
Context {c d : internal_cat PB} (F : internal_functor PB c d) (e : E).

Lemma ext_functor_mor_subproof {σ τ : ext_category c e} (f : σ --> τ) :
  (pr1 f · int_functor_mor PB F · int_dom d = σ · int_functor_ob PB F)
  × (pr1 f · int_functor_mor PB F · int_cod d = τ · int_functor_ob PB F).
Proof.
split; rewrite assoc' ?int_functor_dom ?int_functor_cod assoc.
- by rewrite (pr12 f).
- by rewrite (pr22 f).
Qed.

Definition ext_functor_data : functor_data (ext_category c e) (ext_category d e) :=
  make_functor_data (C := ext_category c e) (C' := ext_category d e)
    (λ σ : e --> int_ob c, σ · int_functor_ob PB F)
    (λ σ τ f, pr1 f · int_functor_mor PB F ,, ext_functor_mor_subproof f).

Lemma ext_functor_is_functor : is_functor ext_functor_data.
Proof.
split.
- by move=> σ; apply: ext_mor_eq; rewrite /= assoc' int_functor_id assoc.
- move=> σ τ υ f g; apply: ext_mor_eq => /=; exact: int_functor_comp.
Qed.

Definition ext_functor : ext_category c e ⟶ ext_category d e :=
  make_functor ext_functor_data ext_functor_is_functor.

End ExtFunctor.

(** Definition 7.4.5, the externalization [[e, τ] : [e, F] ⟹ [e, G]] of an internal
    natural transformation, is the book's exercise after that definition; it is the exercise
    [ext_nat_trans] below.

    *** Definition 7.4.7: externalizing an internal presheaf

    An internal presheaf [P = (X, ρ0, ρ1)] on [c] gives a presheaf
    [[e, P] : [e, c]^op ⟶ HSET] on the externalization: the set over [σ] is
    [{ x : e --> X | x · ρ0 = σ }], and an arrow [g : τ --> σ] of [[e, c]] acts by
    [x ↦ ρ1 ∘ <x, g>0].  The book remarks that, unlike the previous constructions, this is no
    longer a Yoneda-style hom-functor. *)

Section ExtPresheaf.
Context {c : internal_cat PB} (P : internal_presheaf c) (e : E).

Definition ext_presheaf_ob (σ : e --> int_ob c) : hSet :=
  make_hSet (∑ x : e --> ipsh_ob P, x · ipsh_proj P = σ)
    (isaset_total2 _ (homset_property _ _ _) (λ x, isasetaprop (homset_property _ _ _ _ _))).

Lemma ext_presheaf_mor_subproof {σ τ : ext_category c e} (g : τ --> σ)
  (x : ext_presheaf_ob σ) : pr1 x · ipsh_proj P = pr1 g · int_cod c.
Proof. exact: (pr2 x @ ! pr22 g). Qed.

Definition ext_presheaf_mor {σ τ : ext_category c e} (g : τ --> σ) :
  ext_presheaf_ob σ → ext_presheaf_ob τ :=
  λ x, ipsh_action P (pr1 x) (pr1 g) (ext_presheaf_mor_subproof g x)
       ,, (ipsh_action_proj P _ _ _ @ pr12 g).

(** An arrow [σ --> τ] of the opposite category [op_cat (ext_category c e)] is an arrow
    [τ --> σ] of [[e, c]], so [ext_presheaf_mor] has the right type for the action of a
    functor on the opposite category. *)

Definition ext_presheaf_data : functor_data (op_cat (ext_category c e)) HSET :=
  make_functor_data (C := op_cat (ext_category c e)) (C' := HSET)
    ext_presheaf_ob (λ σ τ g, ext_presheaf_mor g).

(** Elements of [ext_presheaf_ob σ] are again pairs with a propositional second component,
    so they are compared with [subtypePath]; arrows of [HSET] are functions, compared with
    [funextfun]. *)

Lemma ext_presheaf_is_functor : is_functor ext_presheaf_data.
Proof.
split.
- move=> σ; apply: funextfun => x; apply: subtypePath => /=.
    by move=> y; exact: homset_property.
  have p : σ · int_id PB c = pr1 x · ipsh_proj P · int_id PB c by rewrite (pr2 x).
  have H : pr1 x · ipsh_proj P = pr1 x · ipsh_proj P · int_id PB c · int_cod c.
    by rewrite ext_id_cod.
  by rewrite (ipsh_action_eq P (idpath _) p _ H) ipsh_action_id.
- move=> σ τ υ f g; apply: funextfun => x; apply: subtypePath => /=.
    by move=> y; exact: homset_property.
  by symmetry; exact: ipsh_action_comp.
Qed.

Definition ext_presheaf : op_cat (ext_category c e) ⟶ HSET :=
  make_functor ext_presheaf_data ext_presheaf_is_functor.

End ExtPresheaf.

End InternalCategories2.

(** *** Internal categories of HSET are setcategories

    We can now state the converse of [setcategory_to_internal_cat].  An internal category [c]
    of [HSET] gives the setcategory [[1, c]], the externalization at the one-point set
    [unitHSET] (the terminal object of [HSET], [TerminalHSET]).  Its objects are the functions
    [unit → c0], which are the elements of [c0] by [weqfunfromunit]; likewise its arrows from
    [σ] to [τ] are the elements [f] of [c1] with [DOM f = σ tt] and [COD f = τ tt], up to the
    same equivalence.  This is "[Cat(Set)] is the category of small categories", one direction
    made precise; we do not prove here that the two constructions are mutually inverse. *)

Definition internal_cat_HSET_to_setcategory (c : internal_cat PullbacksHSET) : setcategory :=
  ext_setcategory PullbacksHSET c unitHSET.

Definition internal_cat_HSET_objects (c : internal_cat PullbacksHSET) :
  ob (internal_cat_HSET_to_setcategory c) ≃ pr1hSet (int_ob c) := weqfunfromunit _.

(** _Remark (why the book's externalization works so smoothly here)._  The book defines
    [[e, c]] by applying [E⟦e, _⟧] to all the data and invoking "[E⟦e, _⟧] preserves
    pullbacks" to know that [[e, COMP]] has the right source.  We never needed that fact as a
    separate statement: composing generalized elements at stage [e] _is_ applying
    [E⟦e, _⟧], and the universal property of the chosen pullback is used once, inside
    [int_pair]. *)

(** ** Summary

    - [internal_graph], [internal_cat_data], [is_internal_cat], [internal_cat]: Definition
      7.2.1, with the laws stated for generalized elements and [isaprop_is_internal_cat].
    - [int_compose] (composition of generalized elements), [int_compose_eq],
      [int_compose_precomp], [int_compose_dom], [int_compose_cod].
    - [book_internal_id_left], [book_internal_id_right], [book_internal_assoc]: the book's
      diagrams hold; [is_internal_cat_from_diagrams]: the diagrams suffice.
    - [discrete_internal_cat]: Example 7.2.2.1.
    - [setcategory_to_internal_cat]: a category with a set of objects is an internal
      category of [HSET].
    - [internal_functor], [internal_functor_id], [internal_functor_comp],
      [internal_cat_category]: Definitions 7.2.3, 7.2.4, the category [Cat(E)].
    - [internal_nat_trans], [internal_nat_trans_id]: Definition 7.2.5.
    - [internal_presheaf], [is_internal_presheaf_mor]: Definitions 7.3.1, 7.3.3.
    - [ext_category], [ext_setcategory], [ext_reindex], [ext_functor], [ext_presheaf]:
      Definitions 7.4.1, 7.4.2 (one functor at a time), 7.4.3, 7.4.7.
    - [internal_cat_HSET_to_setcategory], [internal_cat_HSET_objects]: internal categories of
      [HSET] are setcategories.

    Not formalized: Examples 7.2.2.2, 7.2.2.3 and 7.2.7 (retractions, [Full(f)], [PER] in
    [ω-Set]); the internal dual and product; internal hom-functors, pullback of presheaves,
    internal adjunctions and internal CCCs (7.3.2, 7.3.4–7.3.9); Propositions 7.4.8, 7.4.10,
    7.4.11; internalization (§7.5).

    ** UniMath pointers

    - [CategoryTheory/Limits/Pullbacks.v]: [Pullback], [PullbackArrow], [isaprop_Pullbacks],
      [switchPullback] and the isomorphisms between pullbacks of the same cospan.
    - [CategoryTheory/Core/Setcategories.v]: [setcategory], [setcategory_eq_morphism_pi].
    - [CategoryTheory/Categories/HSET/Limits.v]: [PullbacksHSET], [TerminalHSET].
    - [CategoryTheory/DisplayedCats/]: the fibred alternative to internal categories; for
      instance [DisplayedCats/Codomain.v] is the codomain fibration, the fibred view of the
      slices [E / a] that the book's Example 7.2.2.3 uses.
    - [CategoryTheory/IndexedCategories/]: indexed categories, the target of
      externalization; see [Part1/Indexed.v]. *)

(** ** Exercises *)

Section Exercises.
Context {E : category} (PB : Pullbacks E).

(** **** Exercise: [discrete_is_internal_functor] (recommended)

    Every arrow [u : a --> b] of [E] gives an internal functor between the discrete internal
    categories, with [u] on objects and on arrows.  Hint: in a discrete category
    [int_compose f g H] is [f] (unfold [int_compose] and use [int_pair_pr1]). *)

Lemma discrete_is_internal_functor {a b : E} (u : a --> b) :
  is_internal_functor PB (c := discrete_internal_cat_data PB a)
    (d := discrete_internal_cat_data PB b) u u.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [ext_nat_trans] (recommended)

    Exercise after Definition 7.4.5.  An internal natural transformation [α : F ⟹ G]
    externalizes, at each stage [e], to a natural transformation [[e, α]] whose component at
    [σ] is [σ · pr1 α].  Check that the components are arrows of [[e, d]] from [[e, F] σ] to
    [[e, G] σ] and that they are natural.  Use [int_nat_trans_dom], [int_nat_trans_cod],
    [int_nat_trans_natural], [int_compose_eq] and [ext_mor_eq]; [make_nat_trans] builds a
    natural transformation from its components and the naturality proof. *)

Definition ext_nat_trans {c d : internal_cat PB} {F G : internal_functor PB c d}
  (α : internal_nat_trans PB F G) (e : E) : ext_functor PB F e ⟹ ext_functor PB G e.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [ext_reindex_comp_ob] (practice)

    Reindexing is strictly functorial on objects: reindexing along [s'] after [s] is
    reindexing along [s' · s]. *)

Lemma ext_reindex_comp_ob (c : internal_cat PB) {e e' e'' : E} (s : e' --> e)
  (s' : e'' --> e') (σ : ext_category PB c e) :
  ext_reindex PB c s' (ext_reindex PB c s σ) = ext_reindex PB c (s' · s) σ.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [ext_functor_reindex_mor] (practice)

    Definition 7.4.4 claims that the externalizations of [F] are natural in the stage:
    [[e', F] ∘ [s, c] = [s, d] ∘ [e, F]].  Prove it on arrows, at the level of underlying
    arrows of [E] (on objects it is the same computation). *)

Lemma ext_functor_reindex_mor {c d : internal_cat PB} (F : internal_functor PB c d)
  {e e' : E} (s : e' --> e) {σ τ : ext_category PB c e} (f : σ --> τ) :
  pr1 (# (ext_functor PB F e') (# (ext_reindex PB c s) f))
  = pr1 (# (ext_reindex PB d s) (# (ext_functor PB F e) f)).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [book_internal_functor_comp] (practice)

    The book's fourth square for internal functors, [COMP ∘ (f1 ×0 f1) = f1 ∘ COMP], as an
    equation between arrows out of [int_pairs c].  First define [f1 ×0 f1] by pairing (the
    composability proof is [int_functor_mor_subproof]); then use the generic composable pair
    [PullbackPr1], [PullbackPr2], whose pairing is the identity. *)

Definition int_functor_pairs {c d : internal_cat_data PB} (F : internal_functor PB c d) :
  int_pairs PB c --> int_pairs PB d :=
  int_pair PB _ _ (int_functor_mor_subproof PB F _ _ (PullbackSqrCommutes (int_pairs PB c))).

Lemma book_internal_functor_comp {c d : internal_cat_data PB} (F : internal_functor PB c d) :
  int_comp PB c · int_functor_mor PB F = int_functor_pairs F · int_comp PB d.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [terminal_is_internal_presheaf] (practice)

    The terminal presheaf on [c] (the constant presheaf whose value is a point) has
    [X = c0] and [ρ0 = identity]; it acts on an element [x] by an arrow [f] by returning the
    source of [f], that is [ρ1 = PullbackPr2 · int_dom c].  Prove the three laws.  It helps
    to compute [ipsh_action] for this presheaf first, as a separate lemma. *)

Definition terminal_internal_presheaf_data (c : internal_cat PB) :
  internal_presheaf_data PB c :=
  make_internal_presheaf_data PB (identity (int_ob c)) (PullbackPr2 _ · int_dom c).

Lemma terminal_is_internal_presheaf (c : internal_cat PB) :
  is_internal_presheaf PB (terminal_internal_presheaf_data c).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [ext_presheaf_mor_nat_trans] (recommended)

    Definition 7.4.9: a morphism of internal presheaves [η] externalizes to a natural
    transformation [[e, η] : [e, P] ⟹ [e, Q]], with components [x ↦ x · η]. *)

Definition ext_presheaf_mor_nat_trans {c : internal_cat PB} (P Q : internal_presheaf PB c)
  (η : ipsh_ob PB P --> ipsh_ob PB Q) (Hη : is_internal_presheaf_mor PB P Q η) (e : E) :
  ext_presheaf PB P e ⟹ ext_presheaf PB Q e.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [internal_nat_trans_comp_laws] (stretch)

    Definition 7.2.6: the vertical composite of [α : F ⟹ G] and [β : G ⟹ K] is the
    composite [int_compose (pr1 α) (pr1 β) _] of generalized elements at the stage [c0].
    Prove that it is an internal natural transformation from [F] to [K].  Hint: rather than
    juggling associativity with proof arguments, use the solution of [ext_nat_trans]: take
    the naturality square of the composite [ext_nat_trans α e] then [ext_nat_trans β e] at
    the arrow [(f ,, idpath _ ,, idpath _)] of [[e, c]], and compare it with the goal using
    [int_compose_eq] and [int_compose_precomp]. *)

Lemma internal_nat_trans_comp_laws {c d : internal_cat PB}
  {F G K : internal_functor PB c d}
  (α : internal_nat_trans PB F G) (β : internal_nat_trans PB G K) :
  is_internal_nat_trans PB F K
    (int_compose PB (pr1 α) (pr1 β) (internal_nat_trans_comp_subproof PB α β)).
Proof.
(* FILL IN HERE *)
Admitted.

End Exercises.
