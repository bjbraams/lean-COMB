/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Asymptotics.HardyRamanujan.EulerProduct
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The partition numbers as Fourier coefficients

For every `t > 0`, the number `p(n)` of partitions of `n` is the Fourier coefficient
`p(n) = (2π)⁻¹ ∫_{-π}^{π} E(t + iθ)⁻¹ e^{n (t + iθ)} dθ`, where `E(z)⁻¹ = ∑ p(m) e^{-m z}` is the
partition generating function. This is Cauchy's coefficient formula on the circle `|q| = e^{-t}`.

## Main results

* `COMB.card_partition_eq_integral`: the coefficient formula above.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Proposition VIII.6, p. 578.
-/

public section

open Complex MeasureTheory intervalIntegral
open scoped Real

namespace COMB

/-- `∫_{-π}^{π} e^{i k θ} dθ = 2π [k = 0]` for an integer `k`. -/
lemma integral_cexp_int_mul_I (k : ℤ) :
    ∫ θ in -π..π, cexp (k * I * θ) = if k = 0 then 2 * (π : ℂ) else 0 := by
  split_ifs with hk
  · simp [hk, two_mul]
  · have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    rw [integral_exp_mul_complex hc, div_eq_zero_iff]
    left
    rw [sub_eq_zero]
    have h : cexp (k * I * π) = cexp (k * I * (-π : ℝ)) * cexp (k * (2 * π * I)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Coefficient formula.** For `t > 0` and every `n`,
`p(n) = (2π)⁻¹ ∫_{-π}^{π} E(t + iθ)⁻¹ e^{n (t + iθ)} dθ`, where `E(z)⁻¹ = ∑ p(m) e^{-m z}`. -/
theorem card_partition_eq_integral {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (Fintype.card n.Partition : ℂ) =
      (2 * (π : ℂ))⁻¹ * ∫ θ in -π..π, (eulerProd (t + θ * I))⁻¹ * cexp (n * (t + θ * I)) := by
  set F : ℕ → ℝ → ℂ := fun m θ ↦
    (Fintype.card m.Partition : ℂ) * cexp (-(t + θ * I)) ^ m * cexp (n * (t + θ * I)) with hF
  have hre (θ : ℝ) : (t + θ * I : ℂ).re = t := by simp
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := -π) (b := π) (F := F)
    (f := fun θ ↦ (eulerProd (t + θ * I))⁻¹ * cexp (n * (t + θ * I)))
    (fun m _ ↦ (Fintype.card m.Partition : ℝ) * Real.exp (-t) ^ m * Real.exp (n * t))
    (fun m ↦ by
      refine Continuous.aestronglyMeasurable ?_
      simp only [hF]
      fun_prop)
    (fun m ↦ Filter.Eventually.of_forall fun θ _ ↦ by
      simp only [hF, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_exp]
      simp)
    (Filter.Eventually.of_forall fun θ _ ↦
      (summable_card_partition_mul_pow (Real.exp_pos _).le
        (Real.exp_lt_one_iff.2 (by linarith))).mul_right _)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ ↦
      (hasSum_card_partition_mul_cexp (by rw [hre]; exact ht)).mul_right _)
  have hint (m : ℕ) : ∫ θ in -π..π, F m θ =
      if m = n then 2 * π * (Fintype.card n.Partition : ℂ) else 0 := by
    have hFm (θ : ℝ) : F m θ = ((Fintype.card m.Partition : ℂ) * cexp ((n - m : ℤ) * t)) *
        cexp ((n - m : ℤ) * I * θ) := by
      simp only [hF, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
      congr 1
      push_cast
      ring_nf
    simp_rw [hFm, intervalIntegral.integral_const_mul, integral_cexp_int_mul_I]
    by_cases h : m = n
    · subst h
      simp [mul_comm]
    · have h' : (n : ℤ) - m ≠ 0 := by omega
      simp [h, h']
  simp_rw [hint] at hsum
  rw [← (hasSum_ite_eq n _).unique hsum]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

end COMB
