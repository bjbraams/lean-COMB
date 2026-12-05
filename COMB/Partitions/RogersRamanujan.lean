/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Partitions.QPochhammer
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# The Rogers–Ramanujan identities

Over a commutative ring `R` with a Hausdorff topology, in `R⟦q⟧` with the coefficientwise
topology,
`∑ₙ q^{n²} / (q; q)ₙ = ∏_{n ≥ 0} 1 / ((1 - q^{5n+1})(1 - q^{5n+4}))` and
`∑ₙ q^{n²+n} / (q; q)ₙ = ∏_{n ≥ 0} 1 / ((1 - q^{5n+2})(1 - q^{5n+3}))`.
Combinatorially, the partitions of `n` whose parts differ pairwise by at least `2` are
equinumerous with the partitions of `n` into parts congruent to `±1` modulo `5`, and those of
them with every part at least `2` with the partitions of `n` into parts congruent to `±2`
modulo `5`.

## Main definitions

* `COMB.Nat.Partition.gapTwo n`: the partitions of `n` whose parts differ pairwise by at
  least `2` (in particular, are distinct).

## Main results

* `COMB.PowerSeries.hasProd_rogersRamanujan_first`,
  `COMB.PowerSeries.hasProd_rogersRamanujan_second`: the analytic (formal) identities.
* `COMB.Nat.Partition.card_gapTwo_eq_card_restricted`,
  `COMB.Nat.Partition.card_gapTwo_two_le_eq_card_restricted`: the combinatorial identities.

## References

* NIST Digital Library of Mathematical Functions, 17.2.49–17.2.50, p. 422, and
  26.10.13–26.10.14, p. 628.
* M. Aigner, *A Course in Enumeration*, "The Rogers–Ramanujan Identities", equations (1) and
  (1′), p. 506.
* I. Pak, *Partition bijections, a survey*, §7.1.1, p. 43.
-/

public section

open Finset _root_.PowerSeries
open scoped PowerSeries.WithPiTopology

namespace COMB

namespace Nat.Partition

/-- The partitions of `n` whose parts differ pairwise by at least `2`: any two parts, taken
from different positions of the multiset of parts, differ by at least `2`. Such partitions have
distinct parts. -/
def gapTwo (n : ℕ) : Finset n.Partition :=
  {p | ∀ a ∈ p.parts, ∀ b ∈ p.parts.erase a, a + 2 ≤ b ∨ b + 2 ≤ a}

theorem mem_gapTwo {n : ℕ} {p : n.Partition} :
    p ∈ gapTwo n ↔ ∀ a ∈ p.parts, ∀ b ∈ p.parts.erase a, a + 2 ≤ b ∨ b + 2 ≤ a := by
  simp [gapTwo]

/-- **First Rogers–Ramanujan identity, combinatorial form.** The partitions of `n` into parts
differing pairwise by at least `2` are equinumerous with the partitions of `n` into parts
congruent to `1` or `4` modulo `5`. -/
theorem card_gapTwo_eq_card_restricted (n : ℕ) :
    #(gapTwo n) = #(_root_.Nat.Partition.restricted n fun i ↦ i % 5 = 1 ∨ i % 5 = 4) := by
  sorry

/-- **Second Rogers–Ramanujan identity, combinatorial form.** The partitions of `n` into parts
that differ pairwise by at least `2` and are all at least `2` are equinumerous with the
partitions of `n` into parts congruent to `2` or `3` modulo `5`. -/
theorem card_gapTwo_two_le_eq_card_restricted (n : ℕ) :
    #{p ∈ gapTwo n | ∀ i ∈ p.parts, 2 ≤ i} =
      #(_root_.Nat.Partition.restricted n fun i ↦ i % 5 = 2 ∨ i % 5 = 3) := by
  sorry

end Nat.Partition

namespace PowerSeries

variable (R : Type*) [CommRing R] [TopologicalSpace R]

/-- The series `∑ₙ q^{n² + c n} / (q; q)ₙ` converges in `R⟦q⟧` for every `c`. -/
theorem summable_X_pow_mul_inverse_qPochhammer (c : ℕ) :
    Summable fun n : ℕ ↦ (X ^ (n ^ 2 + c * n) * Ring.inverse (qPochhammer X X n) : R⟦X⟧) := by
  nontriviality R using Subsingleton.eq_zero (α := R⟦X⟧)
  refine WithPiTopology.summable_of_tendsto_order_atTop_nhds_top R
    (ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun m ↦ Filter.eventually_atTop.mpr
      ⟨m + 1, fun n hn ↦ ?_⟩)
  grw [← le_order_mul, order_X_pow]
  refine lt_add_of_lt_of_nonneg ?_ (by simp)
  norm_cast
  nlinarith

variable [T2Space R]

/-- **First Rogers–Ramanujan identity.** In `R⟦q⟧`,
`∏_{n ≥ 0} 1 / ((1 - q^{5n+1})(1 - q^{5n+4})) = ∑ₙ q^{n²} / (q; q)ₙ`. -/
theorem hasProd_rogersRamanujan_first :
    HasProd (fun n : ℕ ↦ Ring.inverse ((1 - X ^ (5 * n + 1)) * (1 - X ^ (5 * n + 4)) : R⟦X⟧))
      (∑' n : ℕ, X ^ (n ^ 2) * Ring.inverse (qPochhammer X X n)) := by
  sorry

/-- **Second Rogers–Ramanujan identity.** In `R⟦q⟧`,
`∏_{n ≥ 0} 1 / ((1 - q^{5n+2})(1 - q^{5n+3})) = ∑ₙ q^{n²+n} / (q; q)ₙ`. -/
theorem hasProd_rogersRamanujan_second :
    HasProd (fun n : ℕ ↦ Ring.inverse ((1 - X ^ (5 * n + 2)) * (1 - X ^ (5 * n + 3)) : R⟦X⟧))
      (∑' n : ℕ, X ^ (n ^ 2 + n) * Ring.inverse (qPochhammer X X n)) := by
  sorry

end PowerSeries

end COMB
