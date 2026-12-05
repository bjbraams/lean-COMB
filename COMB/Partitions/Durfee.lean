/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Partitions.QPochhammer
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# The Durfee-square identity

The Durfee square of a partition is the largest square `k × k` contained in its Young diagram.
Removing it leaves a partition with at most `k` parts below it and a partition with parts at
most `k` to its right, whence
`∑ₙ p(n) qⁿ = 1 / (q; q)_∞ = ∑_{k ≥ 0} q^{k²} / (q; q)ₖ²`.

We work over a commutative ring `R` with a topology, in `R⟦q⟧` with the coefficientwise
topology. The partition generating function `∑ₙ p(n) qⁿ` is the reciprocal of
`(q; q)_∞ = ∏_{i ≥ 1} (1 - qⁱ)`, by Euler's product formula, which Mathlib proves with the
factors written as geometric series (`Nat.Partition.hasProd_powerSeriesMk_card_restricted`).

## Main results

* `COMB.PowerSeries.mk_card_partition_mul_tprod_one_sub_X_pow`:
  `(∑ₙ p(n) qⁿ) (q; q)_∞ = 1`.
* `COMB.PowerSeries.hasSum_X_pow_sq_mul_inverse_qPochhammer_sq`:
  `∑_{k ≥ 0} q^{k²} / (q; q)ₖ² = ∑ₙ p(n) qⁿ`.
* `COMB.PowerSeries.hasSum_durfee`: `∑_{k ≥ 0} q^{k²} / (q; q)ₖ² = 1 / (q; q)_∞`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Proposition 1.8.6(b), p. 65.
* I. Pak, *Partition bijections, a survey*, §2.3.1, p. 13.
-/

public section

open Finset _root_.PowerSeries
open scoped PowerSeries.WithPiTopology

namespace COMB

namespace PowerSeries

variable (R : Type*) [CommRing R] [TopologicalSpace R]

/-- **Durfee-square identity, partition form.** In `R⟦q⟧`,
`∑_{k ≥ 0} q^{k²} / (q; q)ₖ² = ∑ₙ p(n) qⁿ`, with `p(n)` the number of partitions of `n`. -/
theorem hasSum_X_pow_sq_mul_inverse_qPochhammer_sq :
    HasSum (fun k : ℕ ↦ (X ^ (k ^ 2) * Ring.inverse (qPochhammer X X k ^ 2) : R⟦X⟧))
      (mk fun n ↦ (Fintype.card n.Partition : R)) := by
  sorry

variable [IsTopologicalRing R] [T2Space R]

/-- **Euler's product for the partition function.** In `R⟦q⟧`,
`(∑ₙ p(n) qⁿ) ∏_{i ≥ 1} (1 - qⁱ) = 1`. -/
theorem mk_card_partition_mul_tprod_one_sub_X_pow :
    mk (fun n ↦ (Fintype.card n.Partition : R)) * ∏' i : ℕ, (1 - X ^ (i + 1) : R⟦X⟧) = 1 := by
  have h := (_root_.Nat.Partition.hasProd_powerSeriesMk_card_restricted R fun _ ↦ True).mul
    (WithPiTopology.multipliable_one_sub_X_pow R).hasProd
  have h1 : (fun i : ℕ ↦ (if True then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1) *
      (1 - X ^ (i + 1))) = fun _ ↦ 1 := by
    ext1 i
    simp_rw [ite_true, pow_mul]
    exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  rw [h1] at h
  have h2 : (fun n ↦ (#(_root_.Nat.Partition.restricted n fun _ ↦ True) : R)) =
      fun n ↦ (Fintype.card n.Partition : R) := by
    ext n
    simp [_root_.Nat.Partition.restricted]
  rw [← h2]
  exact h.unique hasProd_one

/-- **Durfee-square identity.** In `R⟦q⟧`, `∑_{k ≥ 0} q^{k²} / (q; q)ₖ² = 1 / (q; q)_∞`. -/
theorem hasSum_durfee :
    HasSum (fun k : ℕ ↦ (X ^ (k ^ 2) * Ring.inverse (qPochhammer X X k ^ 2) : R⟦X⟧))
      (Ring.inverse (∏' i : ℕ, (1 - X ^ (i + 1) : R⟦X⟧))) := by
  have h := mk_card_partition_mul_tprod_one_sub_X_pow R
  have hE := IsUnit.of_mul_eq_one_right _ h
  rw [← one_mul (Ring.inverse _), ← (Ring.eq_mul_inverse_iff_mul_eq _ _ _ hE).mpr h]
  exact hasSum_X_pow_sq_mul_inverse_qPochhammer_sq R

end PowerSeries

end COMB
