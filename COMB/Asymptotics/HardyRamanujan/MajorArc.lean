/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Asymptotics.HardyRamanujan.MinorArc
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The major arc of the partition generating function

Let `F(z) = E(z)⁻¹ = ∑ p(n) e^{-n z}`. On the major arc `z = t (1 + i ε u)`, with
`n t² = π² / 6` and `n t ε² = 1`, the modular transformation of `F` gives the exact formula

`F(z) e^{n z} = √(t / 2π) · e^{2 n t} · G(t, ε, u)`,

`G(t, ε, u) = √(1 + i ε u) · e^{-t (1 + i ε u) / 24} · F(4π² / (t (1 + i ε u))) ·
  exp (-u² / (1 + i ε u))`.

As `t → 0⁺` and `ε → 0` the function `G` tends to `e^{-u²}`, dominated by a multiple of
`e^{-u² / 2}` on `|ε u| ≤ 1`, so that `∫_{-1/ε}^{1/ε} G(t, ε, u) du → √π`.

## Main results

* `COMB.majorArcIntegrand`: the normalized integrand `G(t, ε, u)`.
* `COMB.inv_eulerProd_mul_cexp_eq`: the exact formula for `F(z) e^{n z}` on the major arc.
* `COMB.norm_majorArcIntegrand_le`: the Gaussian domination of `G`.
* `COMB.tendsto_majorArcIntegrand`: the pointwise limit `G → e^{-u²}`.
* `COMB.tendsto_integral_majorArcIntegrand`: `∫_{-1/ε}^{1/ε} G du → √π`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Proposition VIII.6, pp. 578–579.
-/

public section

open Complex Filter Topology MeasureTheory
open scoped Real

namespace COMB

/-- The normalized major-arc integrand
`G(t, ε, u) = √(1 + i ε u) · e^{-t (1 + i ε u) / 24} · E(4π² / (t (1 + i ε u)))⁻¹ ·
exp (-u² / (1 + i ε u))`. -/
noncomputable def majorArcIntegrand (t ε u : ℝ) : ℂ :=
  Complex.sqrt (1 + ε * u * I) * cexp (-(t * (1 + ε * u * I)) / 24) *
    (eulerProd (4 * π ^ 2 / (t * (1 + ε * u * I))))⁻¹ * cexp (-u ^ 2 / (1 + ε * u * I))

/-- `1 + i v ≠ 0` for real `v`. -/
lemma one_add_mul_I_ne_zero (v : ℝ) : (1 + v * I : ℂ) ≠ 0 := fun h ↦ by
  simpa using congrArg Complex.re h

/-- `Re (1 + i v)⁻¹ = 1 / (1 + v²)`. -/
lemma re_inv_one_add_mul_I (v : ℝ) : ((1 + v * I : ℂ)⁻¹).re = 1 / (1 + v ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  simp [sq]

/-- `‖1 + i v‖ ≤ 1 + |v|`. -/
lemma norm_one_add_mul_I_le (v : ℝ) : ‖(1 + v * I : ℂ)‖ ≤ 1 + |v| := by
  refine (norm_add_le _ _).trans ?_
  simp

/-- **Exact major-arc formula.** If `t > 0`, `n t² = π² / 6` and `n t ε² = 1`, then for every
real `u`, `F(t + i t ε u) e^{n (t + i t ε u)} = √(t / 2π) · e^{2 n t} · G(t, ε, u)`, where
`F = E⁻¹` is the partition generating function. -/
theorem inv_eulerProd_mul_cexp_eq {n : ℕ} {t ε : ℝ} (ht : 0 < t)
    (hnt : (n : ℝ) * t ^ 2 = π ^ 2 / 6) (hε : (n : ℝ) * t * ε ^ 2 = 1) (u : ℝ) :
    (eulerProd (t + t * ε * u * I))⁻¹ * cexp (n * (t + t * ε * u * I)) =
      ((√(t / (2 * π)) : ℝ) : ℂ) * cexp (2 * n * t) * majorArcIntegrand t ε u := by
  set w : ℂ := 1 + ε * u * I with hw
  have hw0 : w ≠ 0 := by simpa [hw] using one_add_mul_I_ne_zero (ε * u)
  have hz : (t : ℂ) + t * ε * u * I = t * w := by rw [hw]; ring
  have hre : 0 < ((t : ℂ) * w).re := by simp [hw, ht]
  rw [hz, inv_eulerProd_modular hre, majorArcIntegrand, ← hw]
  -- the square root factor
  have hsqrt : Complex.sqrt (t * w / (2 * π)) = ((√(t / (2 * π)) : ℝ) : ℂ) * Complex.sqrt w := by
    have h1 : (t : ℂ) * w / (2 * π) = ((t / (2 * π) : ℝ) : ℂ) * w := by push_cast; ring
    have hpos : 0 < t / (2 * π) := by positivity
    rw [h1, Complex.sqrt, mul_cpow, ← Complex.sqrt, ← Complex.sqrt,
      Complex.sqrt_of_nonneg (by exact_mod_cast hpos.le), ofReal_re]
    rw [arg_ofReal_of_nonneg hpos.le, zero_add]
    exact arg_mem_Ioc w
  -- the exponent
  have hexp : (π : ℂ) ^ 2 / (6 * (t * w)) + n * (t * w) = 2 * n * t - u ^ 2 / w := by
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hnt' : (n : ℂ) * t ^ 2 = π ^ 2 / 6 := by exact_mod_cast hnt
    have hε' : (n : ℂ) * t * ε ^ 2 = 1 := by exact_mod_cast hε
    have hπ : (π : ℂ) ^ 2 = 6 * n * t ^ 2 := by linear_combination -6 * hnt'
    have hw0' : (1 + ε * u * I : ℂ) ≠ 0 := hw ▸ hw0
    rw [hπ, hw]
    field_simp
    linear_combination (-(u : ℂ) ^ 2) * hε' + (n * t * ε ^ 2 * u ^ 2 : ℂ) * I_sq
  have hcomb : cexp ((π : ℂ) ^ 2 / (6 * (t * w)) - t * w / 24) * cexp (n * (t * w)) =
      cexp (2 * n * t) * cexp (-(t * w) / 24) * cexp (-u ^ 2 / w) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    linear_combination hexp
  rw [hsqrt]
  linear_combination (((√(t / (2 * π)) : ℝ) : ℂ) * Complex.sqrt w *
    (eulerProd (4 * π ^ 2 / (t * w)))⁻¹) * hcomb

/-- **Gaussian domination on the major arc.** For `0 < t ≤ 1` and `|ε u| ≤ 1`,
`‖G(t, ε, u)‖ ≤ 2 (1 + 2 e²) e^{-u² / 2}`. -/
theorem norm_majorArcIntegrand_le {t ε u : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hεu : |ε * u| ≤ 1) :
    ‖majorArcIntegrand t ε u‖ ≤ 2 * (1 + 2 * Real.exp 2) * Real.exp (-u ^ 2 / 2) := by
  have hw : (1 + ε * u * I : ℂ) = 1 + ((ε * u : ℝ) : ℂ) * I := by push_cast; ring
  have hw0 := one_add_mul_I_ne_zero (ε * u)
  have hv2 : (ε * u) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hεu
  have hre_inv : 1 / 2 ≤ ((1 + ((ε * u : ℝ) : ℂ) * I)⁻¹).re := by
    rw [re_inv_one_add_mul_I]
    gcongr
    linarith
  rw [majorArcIntegrand, hw, norm_mul, norm_mul, norm_mul]
  -- the square root
  have h1 : ‖Complex.sqrt (1 + ((ε * u : ℝ) : ℂ) * I)‖ ≤ 2 := by
    rw [norm_csqrt]
    calc √‖(1 + ((ε * u : ℝ) : ℂ) * I)‖ ≤ √(2 ^ 2) :=
          Real.sqrt_le_sqrt ((norm_one_add_mul_I_le _).trans (by nlinarith))
      _ = 2 := Real.sqrt_sq (by norm_num)
  -- the factor `e^{-t w / 24}`
  have h2 : ‖cexp (-(t * (1 + ((ε * u : ℝ) : ℂ) * I)) / 24)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [neg_div, neg_re, div_ofNat_re, mul_re, ofReal_re, add_re, one_re, I_re, mul_zero,
      add_zero, mul_one, ofReal_im, add_im, one_im, I_im, zero_add, mul_im, sub_zero]
    linarith
  -- the generating-function factor
  have h3 : ‖(eulerProd (4 * π ^ 2 / (t * (1 + ((ε * u : ℝ) : ℂ) * I))))⁻¹‖ ≤
      1 + 2 * Real.exp 2 := by
    refine norm_inv_eulerProd_le_of_log_two_le ?_
    have h : (4 * (π : ℂ) ^ 2 / (t * (1 + ((ε * u : ℝ) : ℂ) * I))) =
        ((4 * π ^ 2 / t : ℝ) : ℂ) * (1 + ((ε * u : ℝ) : ℂ) * I)⁻¹ := by
      push_cast
      field_simp
    rw [h, re_ofReal_mul]
    have hc : 1 ≤ 4 * π ^ 2 / t / 2 := by
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ ht0]
      nlinarith [Real.pi_gt_three]
    have := mul_le_mul_of_nonneg_left hre_inv (by positivity : (0 : ℝ) ≤ 4 * π ^ 2 / t)
    linarith [log_two_lt_one]
  -- the Gaussian factor
  have h4 : ‖cexp (-(u : ℂ) ^ 2 / (1 + ((ε * u : ℝ) : ℂ) * I))‖ ≤ Real.exp (-u ^ 2 / 2) := by
    rw [Complex.norm_exp, Real.exp_le_exp, div_eq_mul_inv,
      show -(u : ℂ) ^ 2 = ((-u ^ 2 : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left hre_inv (sq_nonneg u)
    linarith
  calc ‖Complex.sqrt (1 + ((ε * u : ℝ) : ℂ) * I)‖ *
        ‖cexp (-(t * (1 + ((ε * u : ℝ) : ℂ) * I)) / 24)‖ *
        ‖(eulerProd (4 * π ^ 2 / (t * (1 + ((ε * u : ℝ) : ℂ) * I))))⁻¹‖ *
        ‖cexp (-(u : ℂ) ^ 2 / (1 + ((ε * u : ℝ) : ℂ) * I))‖
      ≤ 2 * 1 * (1 + 2 * Real.exp 2) * Real.exp (-u ^ 2 / 2) := by gcongr
    _ = _ := by ring

/-- For `t > 0` and `|v| ≤ 1`, `Re (4π² / (t (1 + i v))) ≥ 2π² / t`. -/
lemma two_mul_pi_sq_div_le_re {t v : ℝ} (ht : 0 < t) (hv : |v| ≤ 1) :
    2 * π ^ 2 / t ≤ (4 * π ^ 2 / (t * (1 + v * I)) : ℂ).re := by
  have hv0 := one_add_mul_I_ne_zero v
  have h : (4 * (π : ℂ) ^ 2 / (t * (1 + v * I))) = ((4 * π ^ 2 / t : ℝ) : ℂ) * (1 + v * I)⁻¹ := by
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
  have hv2 : v ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hv
  rw [h, re_ofReal_mul, re_inv_one_add_mul_I]
  calc 2 * π ^ 2 / t = 4 * π ^ 2 / t * (1 / 2) := by ring
    _ ≤ 4 * π ^ 2 / t * (1 / (1 + v ^ 2)) := by gcongr; linarith

/-- For `t > 0` the major-arc integrand `G(t, ε, ·)` is continuous. -/
theorem continuous_majorArcIntegrand {t : ℝ} (ε : ℝ) (ht : 0 < t) :
    Continuous (majorArcIntegrand t ε) := by
  have hw0 (u : ℝ) : (1 + ε * u * I : ℂ) ≠ 0 := by
    simpa using one_add_mul_I_ne_zero (ε * u)
  have hcw : Continuous fun u : ℝ ↦ (1 + ε * u * I : ℂ) := by fun_prop
  refine continuous_iff_continuousAt.2 fun u ↦ ?_
  have hs : ContinuousAt (fun u : ℝ ↦ Complex.sqrt (1 + ε * u * I)) u :=
    (differentiableAt_sqrt (mem_slitPlane_iff.2 (Or.inl (by simp)))).continuousAt.comp
      hcw.continuousAt
  have hre : 0 < (4 * π ^ 2 / (t * (1 + ε * u * I)) : ℂ).re := by
    have := two_mul_pi_sq_div_le_re (v := 0) ht (by simp)
    have h2 : (4 * (π : ℂ) ^ 2 / (t * (1 + ε * u * I))) =
        ((4 * π ^ 2 / t : ℝ) : ℂ) * (1 + ((ε * u : ℝ) : ℂ) * I)⁻¹ := by
      have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      have := hw0 u
      push_cast
      field_simp
    rw [h2, re_ofReal_mul, re_inv_one_add_mul_I]
    positivity
  have hF : ContinuousAt (fun u : ℝ ↦ (eulerProd (4 * π ^ 2 / (t * (1 + ε * u * I))))⁻¹) u := by
    refine (continuousAt_inv_eulerProd hre).comp (f := fun u : ℝ ↦
      (4 * π ^ 2 / (t * (1 + ε * u * I)) : ℂ)) ?_
    have : (t : ℂ) * (1 + ε * u * I) ≠ 0 := mul_ne_zero (by exact_mod_cast ht.ne') (hw0 u)
    exact (continuous_const.continuousAt).div (by fun_prop) this
  have he1 : ContinuousAt (fun u : ℝ ↦ cexp (-(t * (1 + ε * u * I)) / 24)) u := by fun_prop
  have he2 : ContinuousAt (fun u : ℝ ↦ cexp (-u ^ 2 / (1 + ε * u * I))) u :=
    Complex.continuous_exp.continuousAt.comp
      ((by fun_prop : ContinuousAt (fun u : ℝ ↦ -(u : ℂ) ^ 2) u).div hcw.continuousAt (hw0 u))
  exact ((hs.mul he1).mul hF).mul he2

/-- **Pointwise limit on the major arc.** If `t → 0⁺` and `ε → 0`, then
`G(t, ε, u) → e^{-u²}` for every real `u`. -/
theorem tendsto_majorArcIntegrand {ι : Type*} {l : Filter ι} {t ε : ι → ℝ}
    (ht : Tendsto t l (𝓝[>] 0)) (hε : Tendsto ε l (𝓝 0)) (u : ℝ) :
    Tendsto (fun i ↦ majorArcIntegrand (t i) (ε i) u) l (𝓝 (cexp (-(u : ℂ) ^ 2))) := by
  have ht' : Tendsto t l (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have ht0 : Tendsto (fun i ↦ (t i : ℂ)) l (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_ofReal.tendsto 0).comp ht'
  have hw : Tendsto (fun i ↦ (1 + ε i * u * I : ℂ)) l (𝓝 1) := by
    have := (continuous_ofReal.tendsto 0).comp hε
    simpa using ((this.mul_const (u : ℂ)).mul_const I).const_add 1
  have h1 : Tendsto (fun i ↦ Complex.sqrt (1 + ε i * u * I)) l (𝓝 1) := by
    simpa [Function.comp_def] using
      ((differentiableAt_sqrt one_mem_slitPlane).continuousAt.tendsto).comp hw
  have h2 : Tendsto (fun i ↦ cexp (-(t i * (1 + ε i * u * I)) / 24)) l (𝓝 1) := by
    simpa [Function.comp_def] using
      (Complex.continuous_exp.tendsto _).comp ((ht0.mul hw).neg.div_const 24)
  have h4 : Tendsto (fun i ↦ cexp (-u ^ 2 / (1 + ε i * u * I))) l
      (𝓝 (cexp (-(u : ℂ) ^ 2))) := by
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds (x := -(u : ℂ) ^ 2)).div hw one_ne_zero)
  have h3 : Tendsto (fun i ↦ (eulerProd (4 * π ^ 2 / (t i * (1 + ε i * u * I))))⁻¹) l
      (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hev : ∀ᶠ i in l, 0 < t i ∧ t i < 1 ∧ |ε i * u| ≤ 1 := by
      have hεu : Tendsto (fun i ↦ ε i * u) l (𝓝 0) := by simpa using hε.mul_const u
      filter_upwards [ht self_mem_nhdsWithin, ht' (Iio_mem_nhds one_pos),
        hεu (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)] with i h1 h2 h3
      exact ⟨h1, h2, abs_le.2 h3⟩
    have hlim : Tendsto (fun i ↦ 2 * Real.exp 2 * Real.exp (-(2 * π ^ 2 * (t i)⁻¹))) l (𝓝 0) := by
      have h := ((tendsto_inv_nhdsGT_zero.comp ht).const_mul_atTop
        (by positivity : (0 : ℝ) < 2 * π ^ 2))
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).const_mul
        (2 * Real.exp 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [hev] with i ⟨hti, hti1, hεu⟩
    have hre := two_mul_pi_sq_div_le_re (v := ε i * u) hti hεu
    push_cast at hre
    have hlog : Real.log 2 ≤ (4 * π ^ 2 / (t i * (1 + ε i * u * I)) : ℂ).re := by
      have : 1 ≤ 2 * π ^ 2 / t i := by
        rw [le_div_iff₀ hti]
        nlinarith [Real.pi_gt_three]
      linarith [log_two_lt_one]
    refine (norm_inv_eulerProd_sub_one_le hlog).trans ?_
    gcongr
    rw [← div_eq_mul_inv]
    exact hre
  simp only [majorArcIntegrand]
  simpa using ((h1.mul h2).mul h3).mul h4

/-- `∫ e^{-u²} du = √π`, as a complex integral. -/
lemma integral_cexp_neg_sq : ∫ u : ℝ, cexp (-(u : ℂ) ^ 2) = (√π : ℂ) := by
  have h (u : ℝ) : cexp (-(u : ℂ) ^ 2) = ((Real.exp (-1 * u ^ 2) : ℝ) : ℂ) := by
    rw [ofReal_exp]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [integral_complex_ofReal, integral_gaussian, div_one]

/-- **Major-arc integral.** If `t → 0⁺` and `ε → 0⁺`, then
`∫_{-1/ε}^{1/ε} G(t, ε, u) du → √π`. -/
theorem tendsto_integral_majorArcIntegrand {t ε : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0))
    (hε : Tendsto ε atTop (𝓝[>] 0)) :
    Tendsto (fun n ↦ ∫ u in -(ε n)⁻¹..(ε n)⁻¹, majorArcIntegrand (t n) (ε n) u) atTop
      (𝓝 (√π : ℂ)) := by
  have ht' : Tendsto t atTop (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have hev : ∀ᶠ n in atTop, 0 < t n ∧ t n < 1 ∧ 0 < ε n := by
    filter_upwards [ht self_mem_nhdsWithin, ht' (Iio_mem_nhds one_pos),
      hε self_mem_nhdsWithin] with n h1 h2 h3
    exact ⟨h1, h2, h3⟩
  set C := 2 * (1 + 2 * Real.exp 2)
  set S : ℕ → Set ℝ := fun n ↦ Set.Ioc (-(ε n)⁻¹) (ε n)⁻¹
  have hS : ∀ᶠ n in atTop, ∫ u in -(ε n)⁻¹..(ε n)⁻¹, majorArcIntegrand (t n) (ε n) u =
      ∫ u, (S n).indicator (majorArcIntegrand (t n) (ε n)) u := by
    filter_upwards [hev] with n ⟨_, _, hεn⟩
    rw [intervalIntegral.integral_of_le (by
      have := inv_pos.2 hεn
      linarith), integral_indicator measurableSet_Ioc]
  rw [← integral_cexp_neg_sq]
  refine Tendsto.congr' (EventuallyEq.symm hS) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ C * Real.exp (-u ^ 2 / 2)) ?_
    ?_ ?_ ?_
  · filter_upwards [hev] with n ⟨htn, _, _⟩
    exact ((continuous_majorArcIntegrand (ε n) htn).aestronglyMeasurable).indicator
      measurableSet_Ioc
  · filter_upwards [hev] with n ⟨htn, htn1, hεn⟩
    refine Eventually.of_forall fun u ↦ ?_
    by_cases hu : u ∈ S n
    · rw [Set.indicator_of_mem hu]
      refine norm_majorArcIntegrand_le htn htn1.le ?_
      have hu' : |u| ≤ (ε n)⁻¹ := abs_le.2 ⟨hu.1.le, hu.2⟩
      rw [abs_mul, abs_of_pos hεn]
      calc ε n * |u| ≤ ε n * (ε n)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hεn.ne'
    · rw [Set.indicator_of_notMem hu, norm_zero]
      positivity
  · have := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
    refine this.congr (Eventually.of_forall fun u ↦ ?_)
    simp only
    ring_nf
  · refine Eventually.of_forall fun u ↦ ?_
    have hinv : Tendsto (fun n ↦ (ε n)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hε
    have hmem : ∀ᶠ n in atTop, u ∈ S n := by
      filter_upwards [hinv.eventually_gt_atTop |u|] with n hn
      exact ⟨by linarith [neg_abs_le u], (le_abs_self u).trans hn.le⟩
    refine Tendsto.congr' ?_ (tendsto_majorArcIntegrand ht (hε.mono_right nhdsWithin_le_nhds) u)
    filter_upwards [hmem] with n hn
    rw [Set.indicator_of_mem hn]

end COMB
