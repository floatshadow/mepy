(** * Prelude: UniMath foundations and the SSReflect proof language

    Every chapter starts with [Require Import CTS.Prelude.]  It provides
    UniMath's foundations (identity types, Σ- and Π-types, h-levels,
    propositions and sets) and the SSReflect tactic language.  Nothing from
    Rocq's own standard prelude is loaded: the project is compiled with
    [-noinit], exactly as UniMath is.  See [docs/design.md]. *)

Require Export UniMath.Foundations.All.
Require Export UniMath.MoreFoundations.All.

(** Only the tactic language is taken from SSReflect.  Its libraries
    ([ssrfun], [ssrbool]) are about Rocq's [eq] and [bool], which do not
    exist in this world. *)
From Corelib Require Export ssreflect.
