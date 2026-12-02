(** * Formula: the language of intuitionistic propositional logic

    Start reading the tutorial here. The files develop intuitionistic
    propositional logic (IPL) together with its algebraic semantics,
    _Heyting algebras_, and its relational semantics, _Kripke models_.

    ** Why intuitionistic logic?

    Classical logic reads a formula as a statement that is either true or
    false, whether or not anyone knows which. Intuitionistic logic reads a
    formula as a _problem_ and a proof as a _construction_ that solves it.
    This is the Brouwer–Heyting–Kolmogorov (BHK) interpretation:

    - a proof of [A ∧ B] is a proof of [A] together with a proof of [B];
    - a proof of [A ∨ B] is a proof of [A] or a proof of [B], _together
      with the information which one it is_;
    - a proof of [A ⟶ B] is a method that turns any proof of [A] into a
      proof of [B];
    - [⊥] has no proof, and [¬A] abbreviates [A ⟶ ⊥].

    Under this reading, excluded middle [A ∨ ¬A] would be a method that,
    for every problem [A], either solves it or refutes it. Nobody has such a
    method, and IPL does not prove [A ∨ ¬A]. It does not prove
    [¬¬A ⟶ A] or Peirce's law [((A ⟶ B) ⟶ A) ⟶ A] either. Rocq's own
    logic is intuitionistic in exactly this sense.

    ** The plan

    The files are meant to be read in order:

    - [Formula.v] (this file): syntax and notations;
    - [Entails.v]: a proof system with judgements [A ⊢ B], one formula on
      each side, and its basic theory;
    - [Heyting.v]: the interface of Heyting algebras;
    - [Semantics.v]: interpreting formulas in any Heyting algebra, and
      soundness;
    - [Lindenbaum.v]: the formulas themselves form a Heyting algebra. This
      gives completeness, and shows that it is the _free_ Heyting algebra;
    - [Kripke.v]: Kripke models are Heyting algebras of up-closed sets, so
      their soundness is a corollary. Small Kripke models refute
      excluded middle and its relatives;
    - [Canonical.v]: completeness for Kripke models, via prime theories.
      This is the only file that uses a classical axiom.

    The overall picture is:

<<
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
>>
*)

From stdpp Require Export prelude.

(** ** Syntax

    Propositional variables are numbered by [nat]. The connectives are the
    usual five, with constants [⊥] and [⊤]. Negation is not a constructor:
    [¬A] is notation for [A ⟶ ⊥], as in BHK. *)
Inductive form : Type :=
| FVar (p : nat)       (* propositional variable   *)
| FBot                 (* ⊥   falsity              *)
| FTop                 (* ⊤   truth                *)
| FAnd (A B : form)    (* A ∧ B   conjunction      *)
| FOr  (A B : form)    (* A ∨ B   disjunction      *)
| FImp (A B : form).   (* A ⟶ B   implication      *)

(** ** Notations

    The formula connectives live in [ipl_scope], which is bound to [form].
    Arguments of type [form] select this scope. The later files also put
    sequents, validity, interpretation and forcing in [ipl_scope]. Use
    [(A ⊢ B)%ipl] for one judgement or [Local Open Scope ipl_scope.] for
    a file. With the scope open, the following expressions use different
    conjunctions.

<<
      A ∧ B ⊢ A      (* ∧ is the formula FAnd: ⊢ takes formulas  *)
      P ∧ Q → Q      (* ∧ is Rocq's and: P, Q are Props          *)
>>

    The levels are those of Rocq's [Prop] connectives, tightest first:

<<
        ¬        prefix        (level 75)
        ∧        right assoc.  (level 80)
        ∨        right assoc.  (level 85)
        ⟶        right assoc.  (level 90)
>>

    Object-level implication is the long arrow [⟶]. The short arrow [→]
    stays Rocq's implication, so statements about the logic such as
    [A ⊢ B → B ⊢ C → A ⊢ C] keep the two levels apart. Variables are
    written [$0], [$1], …, as in the linear logic tutorial ([#0] would
    clash with stdpp's vector notation [[# …]]). *)
Declare Scope ipl_scope.
Delimit Scope ipl_scope with ipl.
Bind Scope ipl_scope with form.

Notation "$ p" := (FVar p) (at level 1, format "$ p") : ipl_scope.
Notation "⊥" := FBot : ipl_scope.
Notation "⊤" := FTop : ipl_scope.
Notation "¬ A" := (FImp A FBot) : ipl_scope.
Infix "∧" := FAnd : ipl_scope.
Infix "∨" := FOr : ipl_scope.
Infix "⟶" := FImp (at level 90, right associativity) : ipl_scope.

(** ** Some formulas

    This file opens [ipl_scope] locally so that the standalone expressions
    in the following [Check] commands are read as formulas. *)
Local Open Scope ipl_scope.

Check ($0 ∧ $1 ⟶ $1 ∨ $2).
Check (¬¬$0 ⟶ $0).

(** These classical principles are _not_ provable in IPL. [Kripke.v]
    refutes each of them with a Kripke model of two or three worlds. *)
Definition excluded_middle (A : form) : form := A ∨ ¬A.
Definition double_negation (A : form) : form := ¬¬A ⟶ A.
Definition dummett (A B : form) : form := (A ⟶ B) ∨ (B ⟶ A).
Definition peirce (A B : form) : form := ((A ⟶ B) ⟶ A) ⟶ A.

(** Their double negations, by contrast, are all provable. This is
    Glivenko's theorem: [¬¬A] is intuitionistically provable for every
    classical propositional tautology [A]. [Entails.v] proves the case
    [¬¬(A ∨ ¬A)]. Intuitionistic logic does not deny excluded middle. It
    just refuses to assert it. *)
Check (¬¬ excluded_middle $0).
