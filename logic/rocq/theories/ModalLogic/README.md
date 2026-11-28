# Modal Logic in Rocq

This project formalizes small Hilbert-style normal modal logics in Rocq.

The currently formalized systems are:

- `ModalLogic.ModalK`: normal modal logic K.
- `ModalLogic.ModalD`: normal modal logic D, presented as K plus seriality.
- `ModalLogic.ModalT`: normal modal logic T, presented as K plus reflexivity.

The next systems are planned but not formalized yet:

- System K4: K plus transitivity.
- System S4: K plus reflexivity and transitivity.
- System S5: K plus equivalence-frame semantics.
- Belief-style systems such as KD45.

The files intentionally use Unicode notation for readability:

- `⊥` for falsity
- `φ ⟶ ψ` for implication
- `¬ φ` for negation, defined as `φ ⟶ ⊥`
- `□ φ` for necessity
- `◇ φ` for possibility, defined as `¬ □ ¬ φ`
- `Γ ⊢ φ` for derivability
- `Γ ⊨ φ` for semantic entailment
- `M, w ⊩ φ` for forcing at a world

## Development Order

The recommended reading and development order is:

1. Read [`ModalK.v`](ModalK.v).
2. Define the formula syntax:
   atoms, falsity, implication, and box.
3. Add derived notations:
   negation and diamond are notation, not extra constructors.
4. Define the Hilbert proof system for K:
   propositional axioms, the K axiom, modus ponens, and necessitation.
5. Define Kripke semantics for K:
   arbitrary accessibility relations, with no frame condition.
6. Prove soundness for K:
   every syntactic rule preserves semantic validity.
7. Read [`ModalD.v`](ModalD.v).
8. Add the D axiom:
   `□ φ ⟶ ◇ φ`.
9. Restrict Kripke semantics to serial frames:
   every world has at least one accessible successor.
10. Prove soundness for D:
    reuse the K cases and add one new case for `ax_D`.
11. Read [`ModalT.v`](ModalT.v).
12. Add System T:
    add `□ φ ⟶ φ` and restrict frames to reflexive relations.
13. Prove soundness for T:
    reuse the K cases and add one new case for `ax_T`.
14. Add System K4:
    add `□ φ ⟶ □ □ φ` and restrict frames to transitive relations.
15. Add System S4:
    combine T and K4, using reflexive and transitive frames.
16. Add System S5:
    use equivalence frames, or equivalently combine standard axioms for
    reflexive, symmetric, and transitive behavior.
17. Add belief-style systems such as KD45:
    combine seriality, transitivity, and Euclidean behavior.

This order makes the extension pattern explicit. K is the base normal modal
logic. Each later system should be obtained by adding one or more axiom
schemas and the matching frame condition.

## Current System Comparison

| System | Proof system | Frame condition | Characteristic axiom |
| --- | --- | --- | --- |
| K | Classical propositional basis, `ax_K`, `mp`, `nec` | arbitrary frames | `□ (φ ⟶ ψ) ⟶ □ φ ⟶ □ ψ` |
| D | K plus `ax_D` | serial frames | `□ φ ⟶ ◇ φ` |
| T | K plus `ax_T` | reflexive frames | `□ φ ⟶ φ` |

## Common Modal Logics Roadmap

The following diagram is a roadmap for common normal modal logics. K, D, and
T are currently formalized in this project.

```text
                                  K
                arbitrary Kripke frames, normal modal base
                                  |
        -----------------------------------------------------
        |                    |              |              |
        v                    v              v              v
        D                    T              K4             K5
     serial              reflexive       transitive      Euclidean
   □φ ⟶ ◇φ              □φ ⟶ φ        □φ ⟶ □□φ       ◇φ ⟶ □◇φ
        |                    |              |
        |                    |              |
        |                    -------> S4 <--
        |                         reflexive + transitive
        |                         T + 4
        |
        v
      KD45
 serial + transitive + Euclidean
 common logic of belief

Other common branch:

        T -----> B -----> S5
   reflexive   symmetric   equivalence frames
               φ ⟶ □◇φ    reflexive + symmetric + transitive

Equivalent S5 presentations often use:

        S5 = K + T + 5
        S5 = K + T + B + 4
```

Frame conditions and their usual axiom schemas:

| Name | Frame condition | Axiom schema |
| --- | --- | --- |
| K | none | `□ (φ ⟶ ψ) ⟶ □ φ ⟶ □ ψ` |
| D | serial | `□ φ ⟶ ◇ φ` |
| T | reflexive | `□ φ ⟶ φ` |
| 4 | transitive | `□ φ ⟶ □ □ φ` |
| B | symmetric | `φ ⟶ □ ◇ φ` |
| 5 | Euclidean | `◇ φ ⟶ □ ◇ φ` |
| S4 | reflexive and transitive | T plus 4 |
| S5 | equivalence relation | T plus 5, or T plus B plus 4 |
| KD45 | serial, transitive, and Euclidean | D plus 4 plus 5 |

The intended formalization pattern is:

1. Keep the formula syntax and Unicode notation unchanged.
2. Add one file per system, for example `ModalT.v`, `ModalS4.v`, and
   `ModalS5.v`.
3. Add only the axiom constructors needed for that system.
4. Add exactly the corresponding frame-condition fields to the Kripke model.
5. Prove soundness by reusing the K proof shape and adding one proof case per
   new axiom.

## Why D Extends K

System K permits worlds with no accessible successors. At such a world,
`□ φ` is vacuously true because there are no accessible worlds where `φ`
could fail. But `◇ φ`, defined as `¬ □ ¬ φ`, is false there, because `□ ¬ φ`
is also vacuously true.

So the D axiom

```coq
□ φ ⟶ ◇ φ
```

is not valid on all K frames.

System D fixes exactly this by requiring seriality:

```coq
forall w, exists v, access w v
```

In the soundness proof of D, this is the only new semantic ingredient. The
proof of `ax_D_sound` chooses an accessible successor `v`; then `□ φ` gives
`φ` at `v`, while the contradiction assumption for `◇ φ` gives `¬ φ` at `v`.

## Why T Extends K

System K also permits worlds that do not access themselves. At such a world,
`□ φ` only says that `φ` holds at every accessible successor; it says nothing
about whether `φ` holds at the current world.

So the T axiom

```coq
□ φ ⟶ φ
```

is not valid on all K frames.

System T fixes exactly this by requiring reflexivity:

```coq
forall w, access w w
```

In the soundness proof of T, this is the only new semantic ingredient. The
proof of `ax_T_sound` applies `□ φ` to the current world `w` itself, using
`reflexive M w : access M w w`.
