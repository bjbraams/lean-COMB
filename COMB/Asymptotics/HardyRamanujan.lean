/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Hardy–Ramanujan asymptotic formula

The number `p(n)` of partitions of `n` satisfies `p(n) ∼ exp (π √(2n/3)) / (4 n √3)`.

## Main results

* `COMB.isEquivalent_card_partition`: the Hardy–Ramanujan formula.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Proposition VIII.6, equation (72), p. 578.
* NIST *Handbook of Mathematical Functions*, DLMF 27.14.8, p. 646.
-/

public section

open Filter Asymptotics Real

namespace COMB

/-- **Hardy–Ramanujan.** The number `p(n)` of partitions of `n` satisfies
`p(n) ∼ exp (π √(2n/3)) / (4 n √3)`. -/
theorem isEquivalent_card_partition :
    (fun n : ℕ => (Fintype.card (Nat.Partition n) : ℝ)) ~[atTop]
      fun n : ℕ => exp (π * √(2 * n / 3)) / (4 * n * √3) := by
  sorry

end COMB
