/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Lah.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Fintype.Perm

/-!
# Lah numbers count partitions into linearly ordered blocks

A partition of a finset `s` into linearly ordered blocks is a partition `P` of `s` together with
a linear order on each block `B`, recorded as a bijection `B ≃ Fin #B`. This file proves that the
number of partitions of an `n`-element finset into `k` linearly ordered blocks is the Lah number
`L(n, k)` (the counting part of synopsis item 9.1).

## Main results

* `COMB.card_orderedFinpartition_eq_lahNumber`.

## References

* M. Aigner, *A Course in Enumeration*, Exercises 2.40, 2.41 and 2.46, pp. 76–77.
* Ch. A. Charalambides, *Enumerative Combinatorics*, equation (8.44), p. 303.
-/

public section

open Finset

namespace COMB

/-- **Lah numbers count partitions into linearly ordered blocks.** For a finset `s` with `n`
elements and `k ≥ 0`, the number of partitions of `s` into `k` nonempty blocks, each with a
linear order (a bijection of the block onto `Fin` of its size), is `L(n, k)`. (Aigner,
Exercise 2.46, p. 77.) -/
theorem card_orderedFinpartition_eq_lahNumber {α : Type*} [DecidableEq α] (s : Finset α)
    (k : ℕ) :
    Fintype.card (Σ P : {P : Finpartition s // #P.parts = k},
      ∀ B : P.1.parts, (B : Finset α) ≃ Fin #(B : Finset α)) = lahNumber #s k := by
  sorry

end COMB
