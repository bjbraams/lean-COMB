/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# The Stirling series

As `n → ∞`, for each `m ≥ 1`,

`log n! = n log n - n + ½ log (2πn) + ∑_{k=1}^{m-1} B_{2k} / (2k (2k - 1) n^{2k-1}) + O(n^{1-2m})`,

where `B_{2k}` are the Bernoulli numbers (the even-index values do not depend on the sign
convention for `B₁`).

## Main results

* `COMB.log_factorial_sub_stirling_mem_Icc`: for `n ≥ 1`, the explicit bound
  `0 ≤ log n! - (n log n - n + ½ log (2πn)) ≤ 1 / (12 n)`, deduced from Robbins' stepwise bound
  `Stirling.log_stirlingSeq_sdiff_le` (Mathlib).
* `COMB.isBigO_log_factorial_sub_stirling`: the case `m = 1`, with error `O(1 / n)`.
* `COMB.isBigO_log_factorial_sub_stirlingSeries`: the Stirling series with error
  `O(n^{1-2m})`.

## References

* NIST *Handbook of Mathematical Functions*, DLMF 5.11.1, p. 140.
* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., (9.91), p. 481, and
  p. 488.
-/

public section

open Filter Asymptotics Real Finset Topology

namespace COMB

/-- For `n ≥ 1`, `log n! - (n log n - n + ½ log (2πn)) = log sₙ - log √π`, where `sₙ` is
Mathlib's Stirling sequence `n! / (√(2n) (n / e)ⁿ)`. -/
theorem log_factorial_sub_stirling_eq {n : ℕ} (hn : n ≠ 0) :
    Real.log n.factorial - (n * Real.log n - n + Real.log (2 * π * n) / 2) =
      Real.log (Stirling.stirlingSeq n) - Real.log √π := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Stirling.log_stirlingSeq_formula, Real.log_div hn'.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_sqrt pi_pos.le, show (2 * π * n : ℝ) = 2 * n * π by ring,
    Real.log_mul (by positivity) pi_pos.ne']
  ring

/-- **Stirling's formula with error bound.** For `n ≥ 1`,
`0 ≤ log n! - (n log n - n + ½ log (2πn)) ≤ 1 / (12 n)`. -/
theorem log_factorial_sub_stirling_mem_Icc {n : ℕ} (hn : n ≠ 0) :
    Real.log n.factorial - (n * Real.log n - n + Real.log (2 * π * n) / 2) ∈
      Set.Icc (0 : ℝ) (1 / (12 * (n : ℝ))) := by
  rw [log_factorial_sub_stirling_eq hn]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hlim : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq (k + 1))) atTop
      (𝓝 (Real.log √π)) :=
    ((Real.continuousAt_log (Real.sqrt_pos.2 pi_pos).ne').tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi).comp (tendsto_add_atTop_nat 1)
  constructor
  · exact sub_nonneg.2 (Stirling.log_stirlingSeq'_antitone.le_of_tendsto hlim m)
  · -- `k ↦ log s_{k+1} - 1 / (12 (k + 1))` increases to `log √π`.
    have hmono : Monotone fun k : ℕ =>
        Real.log (Stirling.stirlingSeq (k + 1)) - 1 / (12 * ((k + 1 : ℕ) : ℝ)) := by
      refine monotone_nat_of_le_succ fun k => ?_
      have h := Stirling.log_stirlingSeq_sdiff_le (k + 1)
      have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have : 1 / (12 * ((k + 1 : ℕ) : ℝ)) - 1 / (12 * ((k + 1 + 1 : ℕ) : ℝ)) =
          1 / (12 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) := by
        push_cast
        field_simp
        ring
      linarith
    have hlim' : Tendsto (fun k : ℕ =>
        Real.log (Stirling.stirlingSeq (k + 1)) - 1 / (12 * ((k + 1 : ℕ) : ℝ))) atTop
        (𝓝 (Real.log √π)) := by
      have h0 : Tendsto (fun k : ℕ => 1 / (12 * ((k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 12 : ℝ)
        rw [mul_zero] at this
        refine this.congr fun k => ?_
        push_cast
        field_simp
      simpa using hlim.sub h0
    have := hmono.ge_of_tendsto hlim' m
    linarith

/-- **Stirling's formula, case `m = 1` of the Stirling series.** As `n → ∞`,
`log n! = n log n - n + ½ log (2πn) + O(1 / n)`. -/
theorem isBigO_log_factorial_sub_stirling :
    (fun n : ℕ => Real.log n.factorial - (n * Real.log n - n + Real.log (2 * π * n) / 2))
      =O[atTop] fun n : ℕ => (n : ℝ)⁻¹ := by
  refine IsBigO.of_bound (1 / 12) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  obtain ⟨h0, h1⟩ := log_factorial_sub_stirling_mem_Icc hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (inv_nonneg.2 hn'.le)]
  calc _ ≤ 1 / (12 * (n : ℝ)) := h1
    _ = 1 / 12 * (n : ℝ)⁻¹ := by field_simp

/-- **Stirling series.** For every `m ≥ 1`, as `n → ∞`,
`log n! = n log n - n + ½ log (2πn) + ∑_{k=1}^{m-1} B_{2k} / (2k (2k - 1) n^{2k-1}) + O(n^{1-2m})`.
-/
theorem isBigO_log_factorial_sub_stirlingSeries {m : ℕ} (hm : 1 ≤ m) :
    (fun n : ℕ => Real.log n.factorial - (n * Real.log n - n + Real.log (2 * π * n) / 2 +
      ∑ k ∈ Ico 1 m, (bernoulli (2 * k) : ℝ) / (2 * k * (2 * k - 1) * (n : ℝ) ^ (2 * k - 1))))
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 - 2 * (m : ℝ)) := by
  sorry

end COMB
