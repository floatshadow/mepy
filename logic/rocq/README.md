# Logics Playground

Rocq formalizations of logics with interactive proof pages rendered by Alectryon.

- [Linear Logic](theories/LinearLogic/README.md) (`theories/LinearLogic/`)
- [Modal Logic](theories/ModalLogic/README.md) (`theories/ModalLogic/`)
- [Intuitionistic Propositional Logic](theories/IntuitionisticPropositionalLogic/README.md) (`theories/IntuitionisticPropositionalLogic/`)
- [Classical Propositional Logic](theories/ClassicalPropositionalLogic/README.md) (`theories/ClassicalPropositionalLogic/`)
- [Classical First-Order Logic](theories/ClassicalFirstOrderLogic/README.md) (`theories/ClassicalFirstOrderLogic/`)
- [Modal μ-Calculus](theories/ModalMuCalculus/README.md) (`theories/ModalMuCalculus/`)
- [Fixed-Point Logic](theories/FixedPointLogic/README.md) (`theories/FixedPointLogic/`)

## Build

Requires an opam switch with OCaml and the `rocq-released` repository:

```sh
opam repository add rocq-released https://rocq-prover.org/opam/released
opam install --deps-only ./logics-playground.opam
make
```

To update package metadata, edit `dune-project` and run `make opam`.

## Site

Rendering the reading site additionally requires `vsrocq-language-server` (`--with-doc`) and [uv](https://docs.astral.sh/uv/):

```sh
opam install --deps-only --with-doc ./logics-playground.opam
make site
make serve
```

`make site` applies [the VsRocq column-offset patch](site/alectryon-vsrocq-utf16.diff) to Alectryon in the project virtual environment before rendering the proofs.
Open `http://localhost:8000/logic/`.

## Adding a topic

1. Create `theories/<Topic>/` with `.v` files and a `dune` file:

   ```lisp
   (include_subdirs qualified)

   (rocq.theory
    (name MyLogic)
    (package logics-playground)
    (theories Stdlib))
   ```

   Add `-Q theories/<Topic> <Topic>` and the `.v` files to `_RocqProject`.
2. Optionally add `theories/<Topic>/README.md` for the topic overview (relative links to `.v` files resolve to source on GitHub and rendered pages on the site).
3. Optionally configure display title, summary, and chapter order under `[<Topic>]` in `site/topics.toml`.
