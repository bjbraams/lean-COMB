/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The partition generating function as an analytic function

For every complex `x` with `‖x‖ < 1`,
`∑_{n ≥ 0} p(n) xⁿ = (∏_{n ≥ 0} (1 - x^{n+1}))⁻¹`, where `p(n)` is the number of partitions of
`n`. The formal identity `(∑ p(n) Xⁿ) · ∏ (1 - X^{n+1}) = 1` comes from Mathlib's generating
function for restricted partitions and the pentagonal number theorem for power series; the
analytic identity follows by a Cauchy product, once the series `∑ p(n) rⁿ` is known to converge
for `0 ≤ r < 1`. Convergence comes from the bound `∑_{n ≤ N} p(n) rⁿ ≤ exp (r / (1 - r)²)`,
obtained by evaluating a finite product of truncated geometric series at `r`.

## Main results

* `COMB.mk_card_partition_mul_pentagonalSeries`: the formal identity
  `(∑ p(n) Xⁿ) · ∏ (1 - X^{n+1}) = 1`.
* `COMB.sum_range_card_partition_mul_pow_le`: `∑_{n ≤ N} p(n) rⁿ ≤ exp (r / (1 - r)²)`.
* `COMB.hasSum_card_partition_mul_pow`: `∑ p(n) xⁿ = (∏ (1 - x^{n+1}))⁻¹` for `‖x‖ < 1`.
* `COMB.norm_inv_tprod_one_sub_pow_sub_one_le`: `‖(∏ (1 - x^{n+1}))⁻¹ - 1‖ ≤ 2 e² ‖x‖` for
  `‖x‖ ≤ 1/2`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, equations (1.76) and (1.77), pp. 61–62.
* NIST *Handbook of Mathematical Functions*, DLMF 27.14.3, p. 646.
-/

public section

open Finset PowerSeries Filter
open scoped PowerSeries.WithPiTopology

namespace COMB

variable (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]

/-- **Euler's identity for partitions, formal version.** In `R⟦X⟧`,
`(∑ p(n) Xⁿ) · ∏_{n ≥ 0} (1 - X^{n+1}) = 1`, with the product written as Mathlib's
`pentagonalSeries`. -/
theorem mk_card_partition_mul_pentagonalSeries :
    PowerSeries.mk (fun n ↦ (Fintype.card n.Partition : R)) * pentagonalSeries R = 1 := by
  have h1 := Nat.Partition.hasProd_powerSeriesMk_card_restricted R (fun _ ↦ True)
  have h2 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R
  have h := h1.mul h2
  have hrestr (n : ℕ) : (Nat.Partition.restricted n (fun _ ↦ True)).card =
      Fintype.card n.Partition := by
    simp [Nat.Partition.restricted, Finset.card_univ]
  simp only [hrestr, ite_true] at h
  refine h.unique ?_
  convert (hasProd_one : HasProd (fun _ : ℕ ↦ (1 : R⟦X⟧)) 1) with i
  simp_rw [pow_mul]
  exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

/-- Coefficientwise form of Euler's identity: `∑_{k ≤ n} p(k) e(n - k) = [n = 0]`, where `e(m)` is
the `m`-th coefficient of `∏ (1 - X^{n+1})`. -/
theorem sum_range_card_partition_mul_coeff_pentagonalSeries (n : ℕ) :
    ∑ k ∈ range (n + 1), (Fintype.card k.Partition : R) *
      (pentagonalSeries R).coeff (n - k) = if n = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff n) (mk_card_partition_mul_pentagonalSeries R)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (PowerSeries.mk fun n ↦ (Fintype.card n.Partition : R)).coeff i *
      (pentagonalSeries R).coeff j)] at h
  simpa [PowerSeries.coeff_one] using h

/-- For `0 ≤ r < 1`, the partial sums of `∑ p(n) rⁿ` are bounded by `exp (r / (1 - r)²)`. -/
theorem sum_range_card_partition_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ n ∈ range (N + 1), (Fintype.card n.Partition : ℝ) * r ^ n ≤ Real.exp (r / (1 - r) ^ 2) := by
  have h := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℕ (m := N + 1) N.succ_pos
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hev : ∀ᶠ s in atTop, ∀ n ∈ range (N + 1),
      PowerSeries.coeff n (∏ i ∈ s, ∑ j ∈ range (N + 1), (X : ℕ⟦X⟧) ^ ((i + 1) * j)) =
        Fintype.card n.Partition := by
    rw [Filter.eventually_all_finset]
    intro n hnN
    have hn := h n
    rw [nhds_discrete, tendsto_pure] at hn
    refine hn.mono fun s hs ↦ ?_
    rw [hs, PowerSeries.coeff_mk, Nat.Partition.countRestricted, Finset.filter_true_of_mem,
      Finset.card_univ, Nat.cast_id]
    intro x _ i _
    have hcard : x.parts.card ≤ n := by
      simpa [x.parts_sum] using Multiset.card_nsmul_le_sum (a := 1) fun i hi ↦ x.parts_pos hi
    have := Multiset.count_le_card i x.parts
    have := mem_range.1 hnN
    omega
  obtain ⟨s, hs⟩ := hev.exists
  set Q : Polynomial ℕ := ∏ i ∈ s, ∑ j ∈ range (N + 1), Polynomial.X ^ ((i + 1) * j) with hQ
  have hQc (n : ℕ) (hn : n ∈ range (N + 1)) : Q.coeff n = Fintype.card n.Partition := by
    rw [← hs n hn, ← Polynomial.coeff_coe, hQ, ← Polynomial.coeToPowerSeries.ringHom_apply]
    simp
  have hr1' : 0 < 1 - r := by linarith
  calc ∑ n ∈ range (N + 1), (Fintype.card n.Partition : ℝ) * r ^ n
      = ∑ n ∈ range (N + 1), ((Nat.castRingHom ℝ) (Q.coeff n)) * r ^ n :=
        Finset.sum_congr rfl fun n hn ↦ by simp [hQc n hn]
    _ ≤ ∑ n ∈ range (max (N + 1) (Q.natDegree + 1)), ((Nat.castRingHom ℝ) (Q.coeff n)) * r ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (le_max_left _ _))
          fun _ _ _ ↦ mul_nonneg (by simp) (pow_nonneg hr0 _)
    _ = Q.eval₂ (Nat.castRingHom ℝ) r :=
        (Polynomial.eval₂_eq_sum_range' _ (by omega) r).symm
    _ = ∏ i ∈ s, ∑ j ∈ range (N + 1), (r ^ (i + 1)) ^ j := by
        simp [hQ, Polynomial.eval₂_finsetProd, Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow,
          pow_mul]
    _ ≤ ∏ i ∈ s, Real.exp (r ^ (i + 1) / (1 - r)) := by
        refine Finset.prod_le_prod₀
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (pow_nonneg hr0 _) _) fun i _ ↦ ?_
        have hy0 : 0 ≤ r ^ (i + 1) := by positivity
        have hyr : r ^ (i + 1) ≤ r := pow_le_of_le_one hr0 hr1.le (Nat.succ_ne_zero i)
        have hy1 : r ^ (i + 1) < 1 := hyr.trans_lt hr1
        calc ∑ j ∈ range (N + 1), (r ^ (i + 1)) ^ j ≤ (r ^ (i + 1)) ^ 0 / (1 - r ^ (i + 1)) := by
              rw [range_eq_Ico]
              exact geom_sum_Ico_le_of_lt_one hy0 hy1
          _ = 1 + r ^ (i + 1) / (1 - r ^ (i + 1)) := by
              field_simp [(sub_pos.2 hy1).ne']
              ring
          _ ≤ r ^ (i + 1) / (1 - r) + 1 := by
              rw [add_comm]
              gcongr
          _ ≤ Real.exp (r ^ (i + 1) / (1 - r)) := Real.add_one_le_exp _
    _ = Real.exp (∑ i ∈ s, r ^ (i + 1) / (1 - r)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (r / (1 - r) ^ 2) := by
        gcongr
        have hsum : Summable fun i : ℕ ↦ r ^ (i + 1) / (1 - r) := by
          simp_rw [pow_succ]
          exact ((summable_geometric_of_lt_one hr0 hr1).mul_right r).div_const _
        refine (hsum.sum_le_tsum s (fun _ _ ↦ div_nonneg (pow_nonneg hr0 _) hr1'.le)).trans_eq ?_
        simp_rw [pow_succ, div_eq_mul_inv]
        rw [tsum_mul_right, tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]
        field_simp

/-- For `0 ≤ r < 1` the series `∑ p(n) rⁿ` converges. -/
theorem summable_card_partition_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n ↦ (Fintype.card n.Partition : ℝ) * r ^ n := by
  refine summable_of_sum_range_le (c := Real.exp (r / (1 - r) ^ 2))
    (fun n ↦ by positivity) fun N ↦ ?_
  rcases N with _ | N
  · simp [Real.exp_nonneg]
  · exact sum_range_card_partition_mul_pow_le hr0 hr1 N

/-- The coefficients of `∏ (1 - X^{n+1})` over `ℂ` have norm at most one. -/
lemma norm_coeff_pentagonalSeries_le (n : ℕ) : ‖(pentagonalSeries ℂ).coeff n‖ ≤ 1 := by
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    simp
  · simp [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ hn]

/-- **Euler's identity for partitions, analytic version.** For complex `x` with `‖x‖ < 1`,
`∑_{n ≥ 0} p(n) xⁿ = (∏_{n ≥ 0} (1 - x^{n+1}))⁻¹`. -/
theorem hasSum_card_partition_mul_pow {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n ↦ (Fintype.card n.Partition : ℂ) * x ^ n)
      (∏' n : ℕ, (1 - x ^ (n + 1)))⁻¹ := by
  have hf : Summable fun n ↦ ‖(Fintype.card n.Partition : ℂ) * x ^ n‖ := by
    simpa [norm_pow] using summable_card_partition_mul_pow (norm_nonneg x) hx
  have hg : Summable fun n ↦ ‖(pentagonalSeries ℂ).coeff n * x ^ n‖ := by
    refine (summable_geometric_of_lt_one (norm_nonneg x) hx).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (norm_coeff_pentagonalSeries_le n)
  have hprod := hasSum_sum_range_mul_of_summable_norm hf hg
  have hterm (n : ℕ) : ∑ k ∈ range (n + 1), (Fintype.card k.Partition : ℂ) * x ^ k *
      ((pentagonalSeries ℂ).coeff (n - k) * x ^ (n - k)) = if n = 0 then 1 else 0 := by
    have hs : ∑ k ∈ range (n + 1), (Fintype.card k.Partition : ℂ) * x ^ k *
        ((pentagonalSeries ℂ).coeff (n - k) * x ^ (n - k)) = x ^ n * ∑ k ∈ range (n + 1),
          (Fintype.card k.Partition : ℂ) * (pentagonalSeries ℂ).coeff (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k + (n - k) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hk))
      rw [← hk', pow_add, Nat.add_sub_cancel_left]
      ring
    rw [hs, sum_range_card_partition_mul_coeff_pentagonalSeries ℂ n]
    split_ifs with h <;> simp [h]
  simp_rw [hterm] at hprod
  have h1 : (∑' n, (Fintype.card n.Partition : ℂ) * x ^ n) * eulerFunction x = 1 := by
    rw [eulerFunction_def]
    exact ((hasSum_ite_eq 0 (1 : ℂ)).unique hprod).symm
  rw [← eulerFunction_eq_tprod hx, ← eq_inv_of_mul_eq_one_left h1]
  exact hf.of_norm.hasSum

/-- Near `x = 0` the partition generating function is close to one: for `‖x‖ ≤ 1/2`,
`‖(∏ (1 - x^{n+1}))⁻¹ - 1‖ ≤ 2 e² ‖x‖`. -/
theorem norm_inv_tprod_one_sub_pow_sub_one_le {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) :
    ‖(∏' n : ℕ, (1 - x ^ (n + 1)))⁻¹ - 1‖ ≤ 2 * Real.exp 2 * ‖x‖ := by
  have hx1 : ‖x‖ < 1 := hx.trans_lt (by norm_num)
  have hS := (hasSum_nat_add_iff' 1).2 (hasSum_card_partition_mul_pow hx1)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hS
  have hp0 : (Fintype.card (Nat.Partition 0) : ℂ) = 1 := by simp
  rw [hp0] at hS
  set f : ℕ → ℝ := fun n ↦ (Fintype.card (n + 1).Partition : ℝ) with hf
  have hsum : Summable fun n ↦ f n * ‖x‖ ^ (n + 1) :=
    (summable_nat_add_iff 1).2 (summable_card_partition_mul_pow (norm_nonneg x) hx1)
  have hhalf : Summable fun n ↦ f n * (1 / 2) ^ (n + 1) :=
    (summable_nat_add_iff 1).2 (summable_card_partition_mul_pow (by norm_num) (by norm_num))
  have hle : ∑' n, f n * (1 / 2) ^ (n + 1) ≤ Real.exp 2 := by
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
    have h := sum_range_card_partition_mul_pow_le (r := 1 / 2) (by norm_num) (by norm_num) N
    rw [Finset.sum_range_succ'] at h
    have h2 : (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 = 2 := by norm_num
    rw [h2] at h
    exact (le_add_of_nonneg_right (by positivity)).trans h
  have hterm (n : ℕ) : f n * ‖x‖ ^ (n + 1) ≤ 2 * ‖x‖ * (f n * (1 / 2) ^ (n + 1)) := by
    have h1 : ‖x‖ ^ n ≤ (1 / 2) ^ n := pow_le_pow_left₀ (norm_nonneg x) hx n
    have h2 : 0 ≤ f n * ‖x‖ := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    rw [pow_succ, pow_succ]
    linear_combination h3
  have hmain : ∑' n, f n * ‖x‖ ^ (n + 1) ≤ 2 * ‖x‖ * Real.exp 2 := by
    refine (hsum.tsum_le_tsum hterm (hhalf.mul_left _)).trans ?_
    rw [hhalf.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [← hS.tsum_eq]
  refine (norm_tsum_le_tsum_norm (by simpa [norm_pow] using hsum)).trans ?_
  simp only [norm_mul, norm_pow, Complex.norm_natCast]
  linarith

end COMB
