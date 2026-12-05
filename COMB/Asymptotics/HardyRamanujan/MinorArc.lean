/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Asymptotics.HardyRamanujan.EulerProduct
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The minor-arc bound for the partition generating function

Write `F(z) = E(z)⁻¹ = ∑ p(n) e^{-n z}` for `Re z > 0`. Away from the real axis `F` is much
smaller than on it: with `q = e^{-z}`,

`‖F(z)‖ ≤ F(Re z) · exp (-(‖q‖ / (1 - ‖q‖) - Re (q / (1 - q))))`.

The proof compares the factors of the Euler product one by one, using
`(1 - ‖w‖) exp (‖w‖ - Re w) ≤ ‖1 - w‖` for `‖w‖ < 1`, which follows from the Taylor series of
`log (1 - w)`.

## Main results

* `COMB.one_sub_norm_mul_exp_le_norm_one_sub`: `(1 - ‖w‖) exp (‖w‖ - Re w) ≤ ‖1 - w‖`.
* `COMB.norm_inv_eulerProd_le`: the comparison of `‖F(z)‖` with `F(Re z)` displayed above.
* `COMB.norm_inv_eulerProd_le_of_le_abs`: for `0 < t ≤ 1/20` and `t ≤ |θ| ≤ π`,
  `‖F(t + iθ)‖ ≤ ‖F(t)‖ e^{1 - 1/(11 t)}`.
* `COMB.norm_inv_eulerProd_ofReal_le`: for `0 < t ≤ 1`,
  `‖F(t)‖ ≤ (1 + 2 e²) √(t / 2π) e^{π² / (6 t)}`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Proposition VIII.6, pp. 578–579.
-/

public section

open Complex Filter Topology Finset
open scoped Real

namespace COMB

/-- For `‖w‖ < 1`, `(1 - ‖w‖) · exp (‖w‖ - Re w) ≤ ‖1 - w‖`. -/
theorem one_sub_norm_mul_exp_le_norm_one_sub {w : ℂ} (hw : ‖w‖ < 1) :
    (1 - ‖w‖) * Real.exp (‖w‖ - w.re) ≤ ‖1 - w‖ := by
  have hw' : ‖(‖w‖ : ℂ)‖ < 1 := by simpa using hw
  have h1 := (Complex.hasSum_taylorSeries_neg_log hw).mapL Complex.reCLM
  have h2 := (Complex.hasSum_taylorSeries_neg_log hw').mapL Complex.reCLM
  have h := h2.sub h1
  simp only [Complex.reCLM_apply, neg_re, log_re] at h
  have hterm (n : ℕ) : ((‖w‖ : ℂ) ^ n / n).re - (w ^ n / n).re =
      (‖w‖ ^ n - (w ^ n).re) / n := by
    rw [Complex.div_natCast_re, Complex.div_natCast_re, ← ofReal_pow, ofReal_re]
    ring
  simp only [hterm] at h
  have hle := le_hasSum h 1 fun j _ ↦ by
    refine div_nonneg ?_ (Nat.cast_nonneg j)
    rw [sub_nonneg, ← norm_pow]
    exact re_le_norm _
  simp only [pow_one, Nat.cast_one, div_one] at hle
  have hpos : 0 < 1 - ‖w‖ := by linarith
  have hnorm : ‖(1 : ℂ) - (‖w‖ : ℂ)‖ = 1 - ‖w‖ := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg hpos.le]
  rw [hnorm] at hle
  have h1w : 0 < ‖1 - w‖ := by
    refine norm_pos_iff.2 fun h0 ↦ ?_
    rw [sub_eq_zero] at h0
    simp [← h0] at hw
  calc (1 - ‖w‖) * Real.exp (‖w‖ - w.re)
      ≤ (1 - ‖w‖) * Real.exp (Real.log ‖1 - w‖ - Real.log (1 - ‖w‖)) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hpos.le
    _ = ‖1 - w‖ := by
        rw [Real.exp_sub, Real.exp_log h1w, Real.exp_log hpos]
        field_simp

/-- Comparison of the Euler product off and on the real axis: for `Re z > 0` and `q = e^{-z}`,
`‖E(Re z)‖ · exp (‖q‖ / (1 - ‖q‖) - Re (q / (1 - q))) ≤ ‖E(z)‖`. -/
theorem norm_eulerProd_re_mul_exp_le {z : ℂ} (hz : 0 < z.re) :
    ‖eulerProd z.re‖ * Real.exp (‖cexp (-z)‖ / (1 - ‖cexp (-z)‖) -
      (cexp (-z) / (1 - cexp (-z))).re) ≤ ‖eulerProd z‖ := by
  set q := cexp (-z) with hq
  set Q := cexp (-(z.re : ℂ)) with hQ
  have hqn : ‖q‖ = Real.exp (-z.re) := norm_cexp_neg z
  have hQn : ‖Q‖ = Real.exp (-z.re) := by simpa using norm_cexp_neg (z.re : ℂ)
  have hr1 : Real.exp (-z.re) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq1 : ‖q‖ < 1 := hqn ▸ hr1
  have hQ1 : ‖Q‖ < 1 := hQn ▸ hr1
  have hQreal (k : ℕ) : ‖1 - Q ^ (k + 1)‖ = 1 - ‖q ^ (k + 1)‖ := by
    have : Q ^ (k + 1) = ((Real.exp (-z.re) ^ (k + 1) : ℝ) : ℂ) := by
      rw [hQ, ofReal_pow, ← ofReal_neg, ← ofReal_exp]
    rw [this, ← ofReal_one, ← ofReal_sub, norm_real, norm_pow, hqn, Real.norm_of_nonneg]
    exact sub_nonneg.2 (pow_le_one₀ (Real.exp_pos _).le hr1.le)
  -- limits of the three partial quantities
  have hA : Tendsto (fun N ↦ ∏ k ∈ range N, ‖1 - Q ^ (k + 1)‖) atTop (𝓝 ‖eulerProd z.re‖) := by
    simp_rw [← norm_prod]
    rw [eulerProd_def]
    exact ((ModularForm.multipliable_one_sub_pow hQ1).hasProd.tendsto_prod_nat).norm
  have hB : Tendsto (fun N ↦ ∏ k ∈ range N, ‖1 - q ^ (k + 1)‖) atTop (𝓝 ‖eulerProd z‖) := by
    simp_rw [← norm_prod]
    rw [eulerProd_def]
    exact ((ModularForm.multipliable_one_sub_pow hq1).hasProd.tendsto_prod_nat).norm
  have hS : HasSum (fun k : ℕ ↦ ‖q ^ (k + 1)‖ - (q ^ (k + 1)).re)
      (‖q‖ / (1 - ‖q‖) - (q / (1 - q)).re) := by
    have h1 := (hasSum_geometric_of_lt_one (norm_nonneg q) hq1).mul_right ‖q‖
    have h2 := ((hasSum_geometric_of_norm_lt_one hq1).mul_right q).mapL Complex.reCLM
    convert h1.sub h2 using 1
    · ext k
      simp [norm_pow, pow_succ]
    · simp [div_eq_mul_inv, mul_comm]
  have hC := (Real.continuous_exp.tendsto _).comp hS.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto' (hA.mul hC) hB fun N ↦ ?_
  simp only [Function.comp_apply, Real.exp_sum, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ ?_
  rw [hQreal]
  exact one_sub_norm_mul_exp_le_norm_one_sub
    ((norm_pow q (k + 1)).trans_lt (pow_lt_one₀ (norm_nonneg q) hq1 k.succ_ne_zero))

/-- **Minor-arc comparison.** For `Re z > 0` and `q = e^{-z}`,
`‖E(z)⁻¹‖ ≤ ‖E(Re z)⁻¹‖ · exp (-(‖q‖ / (1 - ‖q‖) - Re (q / (1 - q))))`, where `E(z)⁻¹` is the
partition generating function `∑ p(n) e^{-n z}`. -/
theorem norm_inv_eulerProd_le {z : ℂ} (hz : 0 < z.re) :
    ‖(eulerProd z)⁻¹‖ ≤ ‖(eulerProd z.re)⁻¹‖ * Real.exp (-(‖cexp (-z)‖ / (1 - ‖cexp (-z)‖) -
      (cexp (-z) / (1 - cexp (-z))).re)) := by
  have h := norm_eulerProd_re_mul_exp_le hz
  have h0 : 0 < ‖eulerProd z.re‖ := norm_pos_iff.2 (eulerProd_ne_zero (by simpa using hz))
  rw [norm_inv, norm_inv, Real.exp_neg, ← mul_inv]
  exact inv_anti₀ (by positivity) h

/-- `‖1 - e^{-(t + iθ)}‖² = (1 - e^{-t})² + 2 e^{-t} (1 - cos θ)`. -/
lemma norm_one_sub_cexp_sq (t θ : ℝ) :
    ‖1 - cexp (-(t + θ * I))‖ ^ 2 =
      (1 - Real.exp (-t)) ^ 2 + 2 * Real.exp (-t) * (1 - Real.cos θ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (cexp (-(t + θ * I))).re = Real.exp (-t) * Real.cos θ := by
    rw [Complex.exp_re]
    simp
  have him : (cexp (-(t + θ * I))).im = -(Real.exp (-t) * Real.sin θ) := by
    rw [Complex.exp_im]
    simp
  simp only [sub_re, one_re, sub_im, one_im, hre, him]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination Real.exp (-t) ^ 2 * this

/-- For `0 < t ≤ 1/20` and `t ≤ |θ| ≤ π`, `‖1 - e^{-(t + iθ)}‖ ≥ (11/10) t`. -/
lemma le_norm_one_sub_cexp {t θ : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 20) (hθ1 : t ≤ |θ|)
    (hθ2 : |θ| ≤ π) : 11 / 10 * t ≤ ‖1 - cexp (-(t + θ * I))‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [norm_one_sub_cexp_sq]
  set r := Real.exp (-t) with hr
  have hr1 : 1 - t ≤ r := by linarith [Real.add_one_le_exp (-t)]
  have hr2 : t * r ≤ 1 - r := by
    have := Real.add_one_le_exp t
    have h : Real.exp t * r = 1 := by rw [hr, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-t)]
  have hcos : 2 / π ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by
    linarith [Real.cos_le_one_sub_mul_cos_sq hθ2]
  have hθsq : t ^ 2 ≤ θ ^ 2 := by
    rw [← sq_abs θ]
    exact pow_le_pow_left₀ ht0.le hθ1 2
  have hπ2 : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hπ : 4 / 10 ≤ 2 * (2 / π ^ 2) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 10)]
    have : 0 < π ^ 2 := by positivity
    rw [show 2 * (2 / π ^ 2) * 10 = 40 / π ^ 2 by ring, le_div_iff₀ this]
    linarith
  have h1 : 2 / π ^ 2 * t ^ 2 ≤ 1 - Real.cos θ :=
    le_trans (mul_le_mul_of_nonneg_left hθsq (by positivity)) hcos
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have h2 : (t * r) ^ 2 ≤ (1 - r) ^ 2 := pow_le_pow_left₀ (by positivity) hr2 2
  have h3 : 2 * r * (2 / π ^ 2 * t ^ 2) ≤ 2 * r * (1 - Real.cos θ) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith [sq_nonneg t]

/-- **Explicit minor-arc bound.** For `0 < t ≤ 1/20` and `t ≤ |θ| ≤ π`,
`‖E(t + iθ)⁻¹‖ ≤ ‖E(t)⁻¹‖ · exp (1 - 1 / (11 t))`. -/
theorem norm_inv_eulerProd_le_of_le_abs {t θ : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 20)
    (hθ1 : t ≤ |θ|) (hθ2 : |θ| ≤ π) :
    ‖(eulerProd (t + θ * I))⁻¹‖ ≤ ‖(eulerProd t)⁻¹‖ * Real.exp (1 - 1 / (11 * t)) := by
  have hre : (t + θ * I : ℂ).re = t := by simp
  have h := norm_inv_eulerProd_le (z := t + θ * I) (by rw [hre]; exact ht0)
  rw [hre] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
  set q := cexp (-(t + θ * I)) with hq
  have hqn : ‖q‖ = Real.exp (-t) := by rw [hq, norm_cexp_neg, hre]
  have hq1 : ‖q‖ < 1 := hqn ▸ Real.exp_lt_one_iff.2 (by linarith)
  have hlow := le_norm_one_sub_cexp ht0 ht hθ1 hθ2
  rw [← hq] at hlow
  -- the real part is at most `1 / ((11/10) t)`
  have hA : (q / (1 - q)).re ≤ 1 / (11 / 10 * t) := by
    refine (re_le_norm _).trans ?_
    rw [norm_div]
    calc ‖q‖ / ‖1 - q‖ ≤ 1 / ‖1 - q‖ := by gcongr
      _ ≤ 1 / (11 / 10 * t) := by gcongr
  -- the real-axis term is at least `1 / t - 1`
  have hB : 1 / t - 1 ≤ ‖q‖ / (1 - ‖q‖) := by
    rw [hqn]
    have hr := Real.add_one_le_exp (-t)
    have he : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpos : 0 < 1 - Real.exp (-t) := by linarith [hqn ▸ hq1]
    rw [div_sub_one ht0.ne', div_le_div_iff₀ ht0 hpos]
    nlinarith [Real.add_one_le_exp t, Real.exp_pos (-t), Real.exp_pos t]
  have : 1 / t - 1 - 1 / (11 / 10 * t) = 1 / (11 * t) - 1 := by
    field_simp
    ring
  linarith

/-- The principal square root satisfies `‖√w‖ = √‖w‖`. -/
lemma norm_csqrt (w : ℂ) : ‖Complex.sqrt w‖ = √‖w‖ := by
  rw [Complex.sqrt, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real,
    Real.sqrt_eq_rpow, one_div]

/-- For `Re w ≥ log 2`, `‖E(w)⁻¹‖ ≤ 1 + 2 e²`. -/
lemma norm_inv_eulerProd_le_of_log_two_le {w : ℂ} (hw : Real.log 2 ≤ w.re) :
    ‖(eulerProd w)⁻¹‖ ≤ 1 + 2 * Real.exp 2 := by
  have h := norm_inv_eulerProd_sub_one_le hw
  have he : Real.exp (-w.re) ≤ 1 := Real.exp_le_one_iff.2 (by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
  calc ‖(eulerProd w)⁻¹‖ ≤ ‖(eulerProd w)⁻¹ - 1‖ + ‖(1 : ℂ)‖ := norm_le_norm_sub_add _ _
    _ ≤ 2 * Real.exp 2 * 1 + 1 := by
        rw [norm_one]
        gcongr
        exact h.trans (by gcongr)
    _ = 1 + 2 * Real.exp 2 := by ring

/-- `log 2 < 1`. -/
lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.add_one_lt_exp (one_ne_zero)
  linarith

/-- **Real-axis bound.** For `0 < t ≤ 1`,
`‖E(t)⁻¹‖ ≤ (1 + 2 e²) · √(t / 2π) · exp (π² / (6 t))`. -/
theorem norm_inv_eulerProd_ofReal_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ‖(eulerProd t)⁻¹‖ ≤ (1 + 2 * Real.exp 2) * √(t / (2 * π)) * Real.exp (π ^ 2 / (6 * t)) := by
  rw [inv_eulerProd_modular (by simpa using ht0), norm_mul, norm_mul, norm_csqrt, Complex.norm_exp]
  have h1 : ‖(t : ℂ) / (2 * π)‖ = t / (2 * π) := by
    rw [show (t : ℂ) / (2 * π) = ((t / (2 * π) : ℝ) : ℂ) by push_cast; rfl, norm_real,
      Real.norm_of_nonneg (by positivity)]
  have h2 : ((π : ℂ) ^ 2 / (6 * t) - t / 24).re = π ^ 2 / (6 * t) - t / 24 := by
    rw [show (π : ℂ) ^ 2 / (6 * t) - t / 24 = ((π ^ 2 / (6 * t) - t / 24 : ℝ) : ℂ) by
      push_cast; rfl, ofReal_re]
  have h3 : Real.log 2 ≤ ((4 * π ^ 2 / t : ℝ) : ℂ).re := by
    rw [ofReal_re]
    have : 1 ≤ 4 * π ^ 2 / t := by
      rw [le_div_iff₀ ht0]
      nlinarith [Real.pi_gt_three]
    linarith [log_two_lt_one]
  have h4 := norm_inv_eulerProd_le_of_log_two_le h3
  push_cast at h4
  rw [h1, h2]
  have h5 : Real.exp (π ^ 2 / (6 * t) - t / 24) ≤ Real.exp (π ^ 2 / (6 * t)) :=
    Real.exp_le_exp.2 (by linarith)
  calc √(t / (2 * π)) * Real.exp (π ^ 2 / (6 * t) - t / 24) * ‖(eulerProd (4 * π ^ 2 / t))⁻¹‖
      ≤ √(t / (2 * π)) * Real.exp (π ^ 2 / (6 * t)) * (1 + 2 * Real.exp 2) := by gcongr
    _ = _ := by ring

end COMB
