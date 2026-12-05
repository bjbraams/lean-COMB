/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Partitions.QPochhammer
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology

import COMB.Partitions.QVandermonde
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

The identity is proved coefficientwise from the `q`-Vandermonde identity
`[2N N]_q = ∑_{k ≤ N} q^{k²} [N k]_q [N N-k]_q`: modulo `q^{n+1}` and for `N ≥ 2n`, the Gaussian
binomial coefficients `[N k]_q` and `[N N-k]_q` with `k ≤ n` agree with `1 / (q; q)ₖ`, and
`[2N N]_q` agrees with `1 / (q; q)_N`, whose coefficient of `qⁿ` is `p(n)`.

## Main results

* `COMB.PowerSeries.coeff_inverse_qPochhammer_of_le`: for `n ≤ N` the coefficient of `qⁿ` in
  `1 / (q; q)_N` is `p(n)`.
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
open _root_.Polynomial (aeval aeval_X)
open scoped PowerSeries.WithPiTopology

namespace COMB

namespace PowerSeries

variable (R : Type*) [CommRing R]

/-- **Partitions with bounded parts.** For `n ≤ N`, the coefficient of `qⁿ` in `1 / (q; q)_N` is
the number `p(n)` of partitions of `n`. -/
theorem coeff_inverse_qPochhammer_of_le {n N : ℕ} (h : n ≤ N) :
    coeff n (Ring.inverse (qPochhammer (X : R⟦X⟧) X N)) = Fintype.card n.Partition := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hP := (_root_.Nat.Partition.hasProd_powerSeriesMk_card_restricted R (· ≤ N)).unique
    (hasProd_prod_of_ne_finset_one (s := range N) fun i hi ↦
      ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hi)))
  have h1 : mk (fun m ↦ (#(_root_.Nat.Partition.restricted m (· ≤ N)) : R)) *
      qPochhammer X X N = 1 := by
    rw [hP, qPochhammer_def, ← prod_mul_distrib]
    refine prod_eq_one fun i hi ↦ ?_
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hi)), ← pow_succ']
    simp_rw [pow_mul]
    exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  have h2 := Ring.mul_inverse_cancel _ (isUnit_qPochhammer (constantCoeff_X (R := R)) X N)
  have h3 : Ring.inverse (qPochhammer (X : R⟦X⟧) X N) =
      mk (fun m ↦ (#(_root_.Nat.Partition.restricted m (· ≤ N)) : R)) := by
    linear_combination -Ring.inverse (qPochhammer (X : R⟦X⟧) X N) * h1 +
      mk (fun m ↦ (#(_root_.Nat.Partition.restricted m (· ≤ N)) : R)) * h2
  rw [h3, coeff_mk]
  congr
  ext p
  simpa [_root_.Nat.Partition.restricted] using fun i hi ↦
    (_root_.Nat.Partition.le_of_mem_parts hi).trans h

variable [TopologicalSpace R]

/-- **Durfee-square identity, partition form.** In `R⟦q⟧`,
`∑_{k ≥ 0} q^{k²} / (q; q)ₖ² = ∑ₙ p(n) qⁿ`, with `p(n)` the number of partitions of `n`. -/
theorem hasSum_X_pow_sq_mul_inverse_qPochhammer_sq :
    HasSum (fun k : ℕ ↦ (X ^ (k ^ 2) * Ring.inverse (qPochhammer X X k ^ 2) : R⟦X⟧))
      (mk fun n ↦ (Fintype.card n.Partition : R)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * n := ⟨_, rfl⟩
  have hz (l : ℕ) (hl : l ∉ range (N + 1)) :
      coeff n (X ^ (l ^ 2) * Ring.inverse (qPochhammer X X l ^ 2) : R⟦X⟧) = 0 := by
    rw [mem_range] at hl
    rw [coeff_X_pow_mul', ite_eq_right_of_eq_false _ _ (eq_false (by nlinarith))]
  suffices h : (Fintype.card n.Partition : R) =
      ∑ l ∈ range (N + 1), coeff n (X ^ (l ^ 2) * Ring.inverse (qPochhammer X X l ^ 2) : R⟦X⟧) by
    rw [coeff_mk, h]
    exact hasSum_sum_of_ne_finset_zero hz
  rw [← map_sum, ← coeff_inverse_qPochhammer_of_le R (show n ≤ N by omega)]
  refine coeff_eq_of_mk_eq ?_ (Nat.lt_succ_self n)
  set π := Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ (n + 1)})
  have hU (j : ℕ) : IsUnit (qPochhammer (X : R⟦X⟧) X j) :=
    isUnit_qPochhammer (constantCoeff_X (R := R)) X j
  have hinv (j : ℕ) : π (Ring.inverse (qPochhammer X X j)) * π (qPochhammer X X j) = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel _ (hU j), map_one]
  have hdvd {e : ℕ} (he : n + 1 ≤ e) : (X : R⟦X⟧) ^ (n + 1) ∣ X ^ e := pow_dvd_pow _ he
  have hπ {f : R⟦X⟧} (hf : (X : R⟦X⟧) ^ (n + 1) ∣ f - 1) : π f = 1 := by
    rw [← map_one π]
    exact mk_eq_mk_iff_dvd.mpr hf
  have hG1 {a l : ℕ} (hl : l ≤ a) (ha : n + l ≤ a) :
      π (aeval (X : R⟦X⟧) (Polynomial.gaussianBinomial R a l)) =
        π (Ring.inverse (qPochhammer X X l)) := by
    have h1 := hπ (dvd_qPochhammer_mul_aeval_gaussianBinomial_sub_one (R := R) (X : R⟦X⟧) hl (hU _)
      (hdvd (by omega)))
    rw [map_mul] at h1
    exact (left_inv_eq_right_inv (hinv l) h1).symm
  have hG2 {a l : ℕ} (hl : l ≤ a) (ha : n + l ≤ a) :
      π (aeval (X : R⟦X⟧) (Polynomial.gaussianBinomial R a (a - l))) =
        π (Ring.inverse (qPochhammer X X l)) := by
    have h1 := hπ (dvd_qPochhammer_sub_mul_aeval_gaussianBinomial_sub_one (R := R) (X : R⟦X⟧)
      (Nat.sub_le a l) (hU _) (hdvd (by omega)))
    rw [map_mul, Nat.sub_sub_self hl] at h1
    exact (left_inv_eq_right_inv (hinv l) h1).symm
  have hV := congrArg (aeval (X : R⟦X⟧)) (Polynomial.gaussianBinomial_add R N N N)
  simp only [map_sum, map_mul, map_pow, aeval_X] at hV
  rw [← sum_range_reflect] at hV
  rw [map_sum, ← hG1 (a := N + N) (l := N) (by omega) (by omega), hV, map_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [mem_range] at hl
  rw [show N + 1 - 1 - l = N - l by omega, Nat.sub_sub_self (by omega : l ≤ N), ← Ring.inverse_pow]
  simp only [map_mul, map_pow]
  rcases le_or_gt l n with hln | hln
  · rw [hG2 (a := N) (l := l) (by omega) (by omega), hG1 (a := N) (l := l) (by omega) (by omega),
      ← sq]
    ring
  · rw [← map_pow, mk_X_pow_eq_zero (by nlinarith), ← map_pow, mk_X_pow_eq_zero (by nlinarith)]
    ring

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
