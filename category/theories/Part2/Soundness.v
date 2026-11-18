(** * Substitution is composition: soundness of the interpretation

    Book: §8.7, the Substitution Lemma 8.7.6 and the soundness of the
    categorical interpretation of [λβηπt] (the discussion around
    Definition 8.7.2 and after Lemma 8.7.6).

    UniMath: [CategoryTheory.Limits.Terminal] ([TerminalArrowEq]),
    [CategoryTheory.Limits.BinProducts] ([precompWithBinProductArrow],
    [postcompWithBinProductArrow], [BinProductArrowEta]),
    [CategoryTheory.Exponentials] ([exp_beta], [exp_eta],
    [exp_lam_natural]).

    [Part2/Lambda.v] gave every term [t : tm G A] a meaning
    [sem_tm t : sem_ctx G --> sem_ty A] in a CCC.  A meaning is worth
    having only if it respects the equational theory: if [conv t u], the
    two arrows must be equal.  Every rule of [conv] is easy except beta,
    because beta mentions substitution, an operation on syntax with no
    evident categorical counterpart.  The book's answer, and the central
    fact of categorical semantics, is that substitution is composition:
    substituting [u] for the newest variable of [t] means precomposing the
    meaning of [t] with the pairing of the meaning of [u] and the
    identity.  That is the Substitution Lemma 8.7.6.  With it, the beta rule
    of the calculus becomes the beta law [exp_beta] of the exponential,
    and soundness follows rule by rule.

    The chapter proves all of it: the interpretation commutes with
    renaming (Lemma 8.7.6 (i) is a special case) and with substitution
    (8.7.6 (ii)), and [sem_sound] proves that convertible terms have equal
    meanings, for the full beta-eta theory with products and unit.  As an
    application, soundness in [HSET] shows that the calculus does not
    identify the numerals [0] and [1].

    The strategy, which is PLFA's and is also standard in formalized
    semantics, is to prove more than the book states.  The book's (i) is
    about one weakening and needs an isomorphism [ξ] that swaps two
    variables; we prove the corresponding statement for every renaming at
    once, and the swap never appears.  Likewise for (ii): we interpret an
    arbitrary substitution as an arrow between context objects and show
    that it commutes with the interpretation of terms; the single
    substitution of beta is then one instance. *)

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Functors.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Exponentials.
Require Import UniMath.CategoryTheory.Categories.HSET.Core.
Require Import UniMath.CategoryTheory.Categories.HSET.Limits.
Require Import UniMath.CategoryTheory.Categories.HSET.Structures.
Require Import CTS.Prelude.
Require Import CTS.Part2.Lambda.

Local Open Scope cat.

(** ** Two equations in a CCC

    We first isolate the two facts about exponentials that soundness will
    need, stated for arrows, with no syntax in sight.

    The book observes, before Lemma 8.7.6, that in every CCC
    [(βcat)  eval ∘ <Λ(f), g> = f ∘ <id, g>].
    With UniMath's orientation (argument on the left) it reads
    [exp_eval ∘ <g, exp_lam f> = f ∘ <g, id>].  The proof is the book's:
    [<g, exp_lam f>] factors as [<g, id>] followed by [id × exp_lam f],
    and [exp_beta] says that [id × exp_lam f] followed by [exp_eval] is
    [f].

    In the proof, [have -> : e] proves an auxiliary equation [e] and
    immediately rewrites the goal with it, left to right.  The equation is
    proved in the block that follows; [postcompWithBinProductArrow]
    computes a pairing followed by a product of arrows. *)

Section CCCEquations.
Context {C : category} (P : BinProducts C) (E : Exponentials P).

Lemma book_beta_cat {a b c : C} (f : P a c --> b) (g : c --> a) :
  exp_eval (E a) b ∘ BinProductArrow C _ g (exp_lam (E a) f)
  = f ∘ BinProductArrow C _ g (identity c).
Proof.
have -> : BinProductArrow C _ g (exp_lam (E a) f)
          = BinProductArrow C _ g (identity c)
            · BinProductOfArrows C (P a _) (P a c) (identity a) (exp_lam (E a) f).
{ by rewrite postcompWithBinProductArrow id_right id_left. }
by rewrite -assoc exp_beta.
Qed.

(** The eta law of exponentials, [exp_eta], says
    [h = exp_lam (id × h · exp_eval)].  The product of arrows [id × h] is,
    by definition, the pairing [<π1 · id, π2 · h>].  Soundness of the eta
    rule of the calculus will produce exactly the pairing [<π1, π2 · h>],
    so we restate the law in that form. *)

Lemma eta_cat {a b c : C} (h : c --> exp (E a) b) :
  exp_lam (E a) (BinProductArrow C _ (BinProductPr1 C _) (BinProductPr2 C _ · h)
                 · exp_eval (E a) b)
  = h.
Proof.
apply: pathsinv0.
rewrite {1}(exp_eta (E a) h).
by rewrite /BinProductOfArrows id_right.
Qed.

(** In the proof, [rewrite {1}(exp_eta (E a) h)] uses the instance of the
    law for [h] to rewrite only the first occurrence of [h], the
    left-hand side; the occurrence inside the right-hand side is left
    alone.  The remaining step unfolds [BinProductOfArrows]. *)

End CCCEquations.

(** ** The meaning of a renaming

    A renaming [ρ : ren G D] sends the variables of [G] to variables of
    [D].  Semantically, a term in context [G] is an arrow out of
    [sem_ctx G]; after renaming it is an arrow out of [sem_ctx D].  So
    the meaning of [ρ] should be an arrow in the opposite direction,
    [sem_ctx D --> sem_ctx G], which tells us how to compute the
    environment of [G] from the environment of [D]: its component for
    each variable [x] of [G] is the projection for [ρ x].

    Since [sem_ctx G] is an iterated product, an arrow into it is a tuple
    of arrows, built by recursion on [G]: the terminal arrow for [emp],
    and for [ext G A] the pairing of the projection for the image of
    [vz] with the meaning of the rest of the renaming.  As for [rename]
    in [Part2/Lambda.v], the recursion on [G] must carry [ρ], whose type
    depends on [G], through the [match]. *)

Section Renaming.
Context {At : UU} {C : category}.
Context (T : Terminal C) (P : BinProducts C) (E : Exponentials P) (I : At → C).

(** Local abbreviations for the interpretation at the fixed structure. *)
Local Notation semc := (sem_ctx T P E I).
Local Notation semv := (sem_var T P E I).
Local Notation sem := (sem_tm T P E I).

Fixpoint sem_ren {G D : ctx At} (ρ : ren G D) {struct G} : semc D --> semc G :=
  match G return ren G D → semc D --> semc G with
  | emp => λ _, TerminalArrow T _
  | ext G A => λ ρ, BinProductArrow C _ (semv (ρ A vz)) (sem_ren (λ B x, ρ B (vs x)))
  end ρ.

(** The defining property: the meaning of a renamed variable is the
    meaning of the renaming followed by the projection for the variable.
    The proof is by induction on the variable, generalizing the target
    context and the renaming ([elim: x D ρ] does the generalization:
    the first argument is eliminated, the rest are generalized first).
    The trailing [/=] unfolds [sem_ren] and [sem_var] by computation in
    both cases.  The case [vz] is then the first pairing equation
    [BinProductPr1Commutes]; the case [vs x] is the second one followed by
    the induction hypothesis, used right to left ([-IH]) so that the
    renaming it needs, "[ρ] after [vs]", is read off from the goal. *)

Lemma sem_var_ren {G D : ctx At} (ρ : ren G D) {A : ty At} (x : var G A) :
  semv (ρ A x) = sem_ren ρ · semv x.
Proof.
elim: x D ρ => [G0 A0 | G0 A0 B0 x IH] D ρ /=.
- by rewrite BinProductPr1Commutes.
- by rewrite assoc BinProductPr2Commutes -IH.
Qed.

(** Post-composing a renaming with [vs] (so that it lands in a context
    with one more variable) adds a second projection in front of its
    meaning.  The proof is by induction on the source context [G].  In
    the base case both sides are arrows into the terminal object, so they
    are equal by [TerminalArrowEq], the uniqueness half of the universal
    property.  The step distributes the second projection over the
    pairing with [precompWithBinProductArrow], and uses the induction
    hypothesis at the renaming [λ B0 x, ρ B0 (vs x)].  Notice that the first component,
    [semv (vs (ρ A vz))], is already [π2 · semv (ρ A vz)] by computation:
    that is the definition of [sem_var] on [vs]. *)

Lemma sem_ren_wk {G D : ctx At} {B : ty At} (ρ : ren G D) :
  sem_ren (λ A x, vs (B := B) (ρ A x)) = BinProductPr2 C _ · sem_ren ρ.
Proof.
elim: G ρ => [|G IH A] ρ /=.
- exact: TerminalArrowEq.
- by rewrite precompWithBinProductArrow (IH (λ B0 x, ρ B0 (vs x))).
Qed.

(** The identity renaming means the identity arrow.  The step of the
    induction uses [sem_ren_wk] for the identity renaming, then the
    characterization of the identity of a product as the pairing of the
    two projections, which we obtain from the uniqueness part of the
    universal property, [BinProductArrowUnique]. *)

Lemma sem_ren_id {G : ctx At} : sem_ren (λ A (x : var G A), x) = identity _.
Proof.
elim: G => [|G IH A] /=.
- exact: TerminalArrowEq.
- rewrite (sem_ren_wk (λ B x, x)) IH id_right.
  by apply: pathsinv0; apply: BinProductArrowUnique; rewrite id_left.
Qed.

(** Weakening by one variable means the second projection.  This is
    the arrow the book calls [fst] in Lemma 8.7.6 (i), on the other side
    because our contexts grow to the left. *)

Lemma sem_ren_wk_ren {G : ctx At} {B : ty At} :
  sem_ren (wk_ren (G := G) (B := B)) = BinProductPr2 C _.
Proof. by rewrite (sem_ren_wk (λ A x, x)) sem_ren_id id_right. Qed.

(** Pushing a renaming under a binder gives [id × (meaning of ρ)].  By
    computation, [sem_ren (ren_ext ρ B)] is the pairing of the first
    projection with [sem_ren] of [λ A x, vs (ρ A x)]; [sem_ren_wk]
    rewrites the latter.  The final [exact: idpath] is the computation. *)

Lemma sem_ren_ext {G D : ctx At} (ρ : ren G D) (B : ty At) :
  sem_ren (ren_ext ρ B) = BinProductOfArrows C _ _ (identity _) (sem_ren ρ).
Proof.
rewrite /BinProductOfArrows id_right -sem_ren_wk.
exact: idpath.
Qed.

(** *** The interpretation commutes with renaming

    Now the main lemma for renamings, by induction on the term.  Most
    cases are the laws of pairing and associativity.  The case [tlam]
    is the interesting one: the body is renamed by [ren_ext ρ], whose
    meaning is [id × sem_ren ρ], and [exp_lam_natural] moves this
    precomposition out of the transposition:
    [s · exp_lam f = exp_lam ((id × s) · f)].  This is the naturality of
    [Λ] that the book uses in its proof of 8.7.6 (i). *)

Lemma sem_tm_ren {G D : ctx At} (ρ : ren G D) {A : ty At} (t : tm G A) :
  sem (rename ρ t) = sem_ren ρ · sem t.
Proof.
elim: t D ρ => [G0 A0 x | G0 | G0 A0 B0 t IHt u IHu | G0 A0 B0 t IHt
               | G0 A0 B0 t IHt | G0 A0 B0 t IHt | G0 A0 B0 t IHt u IHu] D ρ /=.
- exact: sem_var_ren.
- exact: TerminalArrowEq.
- by rewrite IHt IHu precompWithBinProductArrow.
- by rewrite IHt assoc.
- by rewrite IHt assoc.
- by rewrite IHt sem_ren_ext exp_lam_natural.
- by rewrite IHt IHu assoc precompWithBinProductArrow.
Qed.

(** *** Lemma 8.7.6 (i): weakening

    The book: if [y] is not free in [N], then [[N]] in the context with
    [y] is [[N]] in the context without [y], composed with the projection
    that forgets [y].  With de Bruijn terms "[y] is not free in [N]"
    means "[N] is a weakened term", and the projection is [π2]. *)

Lemma sem_weaken {G : ctx At} {A B : ty At} (t : tm G A) :
  sem (weaken (B := B) t) = BinProductPr2 C _ · sem t.
Proof. by rewrite /weaken sem_tm_ren sem_ren_wk_ren. Qed.

End Renaming.

(** ** The meaning of a substitution

    A substitution [σ : sub G D] sends each variable of [G] to a term in
    [D].  Its meaning is again an arrow [sem_ctx D --> sem_ctx G], the
    tuple of the meanings of the terms [σ x].  The development repeats the
    one for renamings, with [sem_tm] in place of [sem_var]; the one new
    ingredient is that pushing a substitution under a binder weakens
    terms, so the lemma about weakening, [sem_weaken], is used in the
    proof about [exts].  This is the same dependency as in the book,
    where the proof of 8.7.6 (ii) uses (i) in its [λ] case. *)

Section Substitution.
Context {At : UU} {C : category}.
Context (T : Terminal C) (P : BinProducts C) (E : Exponentials P) (I : At → C).

Local Notation semc := (sem_ctx T P E I).
Local Notation semv := (sem_var T P E I).
Local Notation sem := (sem_tm T P E I).

Fixpoint sem_sub {G D : ctx At} (σ : sub G D) {struct G} : semc D --> semc G :=
  match G return sub G D → semc D --> semc G with
  | emp => λ _, TerminalArrow T _
  | ext G A => λ σ, BinProductArrow C _ (sem (σ A vz)) (sem_sub (λ B x, σ B (vs x)))
  end σ.

Lemma sem_var_sub {G D : ctx At} (σ : sub G D) {A : ty At} (x : var G A) :
  sem (σ A x) = sem_sub σ · semv x.
Proof.
elim: x D σ => [G0 A0 | G0 A0 B0 x IH] D σ /=.
- by rewrite BinProductPr1Commutes.
- by rewrite assoc BinProductPr2Commutes -IH.
Qed.

(** A renaming, viewed as a substitution by variables, has the same
    meaning: both are tuples of projections. *)

Lemma sem_sub_ren {G D : ctx At} (ρ : ren G D) :
  sem_sub (λ A x, tvar (ρ A x)) = sem_ren T P E I ρ.
Proof.
elim: G ρ => [|G IH A] ρ //=.
by rewrite (IH (λ B x, ρ B (vs x))).
Qed.

Lemma sem_sub_id {G : ctx At} : sem_sub (λ A (x : var G A), tvar x) = identity _.
Proof. by rewrite (sem_sub_ren (λ A x, x)) sem_ren_id. Qed.

Lemma sem_sub_wk {G D : ctx At} {B : ty At} (σ : sub G D) :
  sem_sub (λ A x, weaken (B := B) (σ A x)) = BinProductPr2 C _ · sem_sub σ.
Proof.
elim: G σ => [|G IH A] σ /=.
- exact: TerminalArrowEq.
- by rewrite precompWithBinProductArrow sem_weaken (IH (λ B0 x, σ B0 (vs x))).
Qed.

Lemma sem_sub_exts {G D : ctx At} (σ : sub G D) (B : ty At) :
  sem_sub (exts σ B) = BinProductOfArrows C _ _ (identity _) (sem_sub σ).
Proof.
rewrite /BinProductOfArrows id_right -sem_sub_wk.
exact: idpath.
Qed.

(** *** The interpretation commutes with substitution

    The proof has the same seven cases as [sem_tm_ren]; only the variable
    case ([sem_var_sub]) and the [tlam] case ([sem_sub_exts]) use the
    lemmas just proved.  The book writes out the cases of variables,
    application and abstraction and leaves pairs and projections as an
    exercise; here they are the third to fifth bullets. *)

Lemma sem_tm_sub {G D : ctx At} (σ : sub G D) {A : ty At} (t : tm G A) :
  sem (subst σ t) = sem_sub σ · sem t.
Proof.
elim: t D σ => [G0 A0 x | G0 | G0 A0 B0 t IHt u IHu | G0 A0 B0 t IHt
               | G0 A0 B0 t IHt | G0 A0 B0 t IHt | G0 A0 B0 t IHt u IHu] D σ /=.
- exact: sem_var_sub.
- exact: TerminalArrowEq.
- by rewrite IHt IHu precompWithBinProductArrow.
- by rewrite IHt assoc.
- by rewrite IHt assoc.
- by rewrite IHt sem_sub_exts exp_lam_natural.
- by rewrite IHt IHu assoc precompWithBinProductArrow.
Qed.

(** *** Lemma 8.7.6 (ii): the Substitution Lemma

    The single substitution [sub1 u] sends [vz] to [u] and every other
    variable to itself.  Its meaning is therefore the pairing
    [<sem u, id>]: by computation, it is the pairing of [sem u] with the
    meaning of the identity substitution, which is the identity by
    [sem_sub_id]. *)

Lemma sem_sub1 {G : ctx At} {B : ty At} (u : tm G B) :
  sem_sub (sub1 u) = BinProductArrow C _ (sem u) (identity _).
Proof.
rewrite -sem_sub_id.
exact: idpath.
Qed.

(** The Substitution Lemma.  The book's statement
    [[[N/x] M]_Δ = [M]_(Δ ∪ {x}) ∘ <id, [N]_Δ>] becomes, with the newest
    variable on the left: *)

Theorem sem_subst1 {G : ctx At} {A B : ty At} (u : tm G B) (t : tm (ext G B) A) :
  sem (subst1 u t) = BinProductArrow C _ (sem u) (identity _) · sem t.
Proof. by rewrite /subst1 sem_tm_sub sem_sub1. Qed.

(** The same statement with the book's composition order. *)
Lemma book_substitution_lemma {G : ctx At} {A B : ty At} (u : tm G B)
    (t : tm (ext G B) A) :
  sem (subst1 u t) = sem t ∘ BinProductArrow C _ (sem u) (identity _).
Proof. exact: sem_subst1. Qed.

End Substitution.

(** ** Soundness

    The book: a type structure is a model when "[λβηπt ⊢ M = N] implies
    that [M] and [N] have the same meaning".  For the categorical
    interpretation this is our theorem [sem_sound]: every conversion
    [conv t u] gives an equation [sem_tm t = sem_tm u] of arrows.

    The proof is an induction on the derivation of [conv t u]: one case per
    rule.  [elim: c] with [conv]'s induction principle generalizes the
    indices (the context, the type and the two terms), so the intro
    pattern names fresh ones in every case; the clear switch [{G A t u}]
    first removes the old names, which no longer say anything.  An
    underscore in the pattern discards a hypothesis we do not need (the
    sub-derivation itself, as opposed to its induction hypothesis).  The
    cases:

    - reflexivity, symmetry and transitivity are those of the identity
      type: [idpath], the inverse [! p] of a path and the composite
      [p @ q] of two paths;
    - the congruence rules rewrite with the induction hypotheses;
    - [(→β)] is [sem_subst1] followed by [book_beta_cat];
    - [(×β1)] and [(×β2)] are the two pairing equations of the product;
    - [(→η)] is [sem_weaken] followed by [eta_cat];
    - [(×η)] is [BinProductArrowEta];
    - [(tη)] is the uniqueness of arrows into the terminal object.

    Remark (univalent foundations).  The goal of every case is an
    equation between arrows, which is a proposition because [C] is a
    category (its hom-types are sets).  That is why the induction may
    ignore which derivation of [conv t u] it is given: two derivations of
    the same conversion produce equal proofs of the equation, by
    [homset_property]. *)

Section Soundness.
Context {At : UU} {C : category}.
Context (T : Terminal C) (P : BinProducts C) (E : Exponentials P) (I : At → C).

Local Notation sem := (sem_tm T P E I).

Theorem sem_sound {G : ctx At} {A : ty At} {t u : tm G A} (c : conv t u) :
  sem t = sem u.
Proof.
elim: c => {G A t u}
  [ G A t
  | G A t u _ IH
  | G A t u v _ IH1 _ IH2
  | G A B t t' u u' _ IH1 _ IH2
  | G A B t t' _ IH
  | G A B t t' _ IH
  | G A B t t' _ IH
  | G A B t t' u u' _ IH1 _ IH2
  | G A B t u
  | G A B t u
  | G A B t u
  | G A B t
  | G A B t
  | G t ] /=.
- exact: idpath.
- exact: (! IH).
- exact: (IH1 @ IH2).
- by rewrite IH1 IH2.
- by rewrite IH.
- by rewrite IH.
- by rewrite IH.
- by rewrite IH1 IH2.
- by rewrite sem_subst1 book_beta_cat.
- exact: BinProductPr1Commutes.
- exact: BinProductPr2Commutes.
- by rewrite sem_weaken eta_cat.
- exact: (! BinProductArrowEta _ _ _ _ _ _).
- exact: TerminalArrowEq.
Qed.

End Soundness.

(** The key step was the beta case: after [sem_subst1] the goal is the
    categorical beta law of the book, an equation between arrows that no
    longer mentions syntax.  Everything about substitution was done once,
    in the Substitution Lemma.

    The theorem covers the whole theory of §8.2: beta and eta for arrows
    and products, eta for the unit type, and the congruence rules,
    including [(ξ)] under [tlam]. *)

(** ** An application: the calculus is consistent

    Soundness is also a tool for proving that two terms are not
    convertible.  To show [¬ conv t u] it suffices to find one CCC and one
    interpretation of the atoms in which [t] and [u] have different
    meanings.  Here the model is [HSET] with the atom interpreted by the
    set of natural numbers [natset], and the two terms are the numerals
    [0σ] and [1σ].  Their meanings, applied to the successor function and
    to [0], are [0] and [1] ([semH_church] of [Part2/Lambda.v]).

    In UniMath, [¬ X] is [X → empty], so the proof assumes a conversion
    [c] and derives an element of [empty].  [maponpaths (λ h, h tt S 0)]
    applies both sides of the soundness equation to the same arguments;
    [negpathssx0] says that a successor is never [0]. *)

Lemma church_zero_one_not_conv :
  ¬ conv (church (Atom tt) (G := emp) 0) (church (Atom tt) 1).
Proof.
move=> c.
have e := sem_sound TerminalHSET BinProductsHSET Exponentials_HSET (λ _, natset) c.
have e' : semH natset (church (Atom tt) (G := emp) 0) tt S 0
          = semH natset (church (Atom tt) (G := emp) 1) tt S 0.
{ exact: (maponpaths (λ h, h tt S 0) e). }
rewrite !semH_church in e'.
exact: (negpathssx0 _ (! e')).
Qed.

(** After [rewrite !semH_church], [e'] is [iteration S 0 0 = iteration S 1 0],
    which is [0 = 1] by computation. *)

(** ** Summary

    - Two arrow-level laws: [book_beta_cat] (the book's [(βcat)]) and
      [eta_cat].
    - The meaning of a renaming, [sem_ren], and of a substitution,
      [sem_sub], as arrows between context objects.
    - [sem_tm_ren] and [sem_tm_sub]: the interpretation turns renaming and
      substitution into precomposition.
    - Lemma 8.7.6: [sem_weaken] (part (i)) and [sem_subst1] (part (ii)),
      also stated as [book_substitution_lemma].
    - [sem_sound]: convertible terms have equal meanings, for the full
      beta-eta theory of §8.2 with products and unit.
    - [church_zero_one_not_conv]: soundness in [HSET] separates the
      numerals [0] and [1].

    Not formalized here: the book's set-theoretic notion of model
    (Definitions 8.7.1 and 8.7.2), categories with enough points and the
    category [C_set] (8.7.3, 8.7.4), and the passage between models and
    CCCs (Theorems 8.7.7 and 8.7.10).  They concern the relation between
    the Tarskian and the categorical readings and are not needed for
    soundness.

    ** UniMath pointers

    - [CategoryTheory/Exponentials.v]: [exp_beta], [exp_eta],
      [exp_lam_natural]; also [exp_funext], extensionality for arrows into
      an exponential.
    - [CategoryTheory/Limits/BinProducts.v]: the pairing laws, and
      [BinProductOfArrows_idxcomp] for composing products of arrows.
    - [AlgebraicTheories/LambdaCalculus.v] and
      [AlgebraicTheories/LambdaTheories.v]: in UniMath's axiomatic approach
      to the untyped calculus, the substitution laws ([subst_subst],
      [beta]) are part of the definition rather than theorems. *)

(** ** Exercises *)

(** **** Exercise: [semH_subst1] (recommended)

    The exercise before Theorem 8.7.7 of the book: the Substitution Lemma
    in the style of environments.  In [HSET], an element [γ] of the
    context object is an environment, and the meaning of [subst1 u t] in
    [γ] is the meaning of [t] in the environment extended by the value of
    [u].  Derive it from [sem_subst1]; [eqtohomot] turns an equation of
    functions into a pointwise equation. *)

Lemma semH_subst1 (X : hSet) {G : ctx unit} {A B : ty unit} (u : tm G B)
    (t : tm (ext G B) A)
    (γ : pr1hSet (sem_ctx TerminalHSET BinProductsHSET Exponentials_HSET (λ _, X) G)) :
  semH X (subst1 u t) γ = semH X t (semH X u γ ,, γ).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [sem_sound_trunc] (recommended)

    The book's relation "[t = u] in [λβηπt]" is a proposition: the
    truncation [∥ conv t u ∥].  Show that it, too, implies equality of
    meanings.  Use [squash_to_prop] (see [docs/ssreflect.md], or the
    preliminary chapter on univalent foundations): the goal is a
    proposition by [homset_property]. *)

Lemma sem_sound_trunc {At : UU} {C : category} (T : Terminal C) (P : BinProducts C)
    (E : Exponentials P) (I : At → C) {G : ctx At} {A : ty At} {t u : tm G A}
    (c : ∥ conv t u ∥) :
  sem_tm T P E I t = sem_tm T P E I u.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [true_false_not_conv] (recommended)

    The Church booleans [λx. λy. x] and [λx. λy. y] are not convertible.
    Interpret the atom by [boolset]; [nopathstruetofalse] says
    [true ≠ false]. *)

Lemma true_false_not_conv :
  ¬ conv (G := emp) (A := Arr (Atom tt) (Arr (Atom tt) (Atom tt)))
      (tlam (tlam (tvar (vs vz)))) (tlam (tlam (tvar vz))).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [church_not_conv] (practice)

    Distinct numerals are never convertible.  First prove
    [iteration S n 0 = n] by induction on [n]. *)

Lemma church_not_conv (m n : nat) (ne : ¬ (m = n)) :
  ¬ conv (church (Atom tt) (G := emp) m) (church (Atom tt) n).
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [sem_ren_comp] (practice)

    The meaning of a composite renaming is the composite of the meanings,
    in the opposite order.  Induction on [G]; the step uses
    [sem_var_ren] and [precompWithBinProductArrow]. *)

Lemma sem_ren_comp {At : UU} {C : category} (T : Terminal C) (P : BinProducts C)
    (E : Exponentials P) (I : At → C) {G D D' : ctx At} (ρ : ren G D) (ρ' : ren D D') :
  sem_ren T P E I (λ A x, ρ' A (ρ A x)) = sem_ren T P E I ρ' · sem_ren T P E I ρ.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [sem_sub_comp] (practice)

    The same for substitutions: substituting [σ] and then [τ] means the
    composite of the meanings.  Use [sem_tm_sub]. *)

Lemma sem_sub_comp {At : UU} {C : category} (T : Terminal C) (P : BinProducts C)
    (E : Exponentials P) (I : At → C) {G D D' : ctx At} (σ : sub G D) (τ : sub D D') :
  sem_sub T P E I (λ A x, subst τ (σ A x)) = sem_sub T P E I τ · sem_sub T P E I σ.
Proof.
(* FILL IN HERE *)
Admitted.

(** **** Exercise: [sem_subst1_weaken] (practice)

    Substituting into a term that does not use the newest variable has no
    effect on its meaning.  (Syntactically, [subst1 u (weaken t)] is [t];
    proving that needs the substitution laws of the calculus, which this
    chapter avoids.  Semantically it is a two-line consequence of the two
    parts of Lemma 8.7.6.) *)

Lemma sem_subst1_weaken {At : UU} {C : category} (T : Terminal C) (P : BinProducts C)
    (E : Exponentials P) (I : At → C) {G : ctx At} {A B : ty At} (u : tm G B)
    (t : tm G A) :
  sem_tm T P E I (subst1 u (weaken t)) = sem_tm T P E I t.
Proof.
(* FILL IN HERE *)
Admitted.
