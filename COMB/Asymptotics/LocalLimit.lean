/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# A local limit theorem for the coefficients of large powers

Let `p₀, p₁, …` be a probability distribution on `ℕ` with mean `1`, finite third moment,
`p₀ ≠ 0` and aperiodic support, and put `P(u) = ∑ pₖ uᵏ` and `σ² = ∑ (k - 1)² pₖ`. Then
`√n [uⁿ⁻ʲ] P(u)ⁿ → 1 / √(2π σ²)` for every fixed `j`.

The proof is the Fourier-analytic proof of the lattice local limit theorem. With
`χ(t) = ∑ pₖ e^{i(k-1)t}` the coefficient is `(1/2π) ∫_{-π}^{π} χ(t)ⁿ e^{ijt} dt`. A third-order
Taylor bound gives `χ(t) = 1 - σ²t²/2 + O(|t|³)`, aperiodicity and `p₀ ≠ 0` give `|χ(t)| < 1` for
`0 < |t| ≤ π`, and together they give `|χ(t)| ≤ e^{-a t²}` on `[-π, π]` for some `a > 0`. After
the substitution `t = s / √n`, dominated convergence yields the Gaussian integral
`∫ e^{-σ² s² / 2} ds = √(2π / σ²)`.

## Main results

* `COMB.tendsto_sqrt_mul_coeff_pow`: `√n [uⁿ⁻ʲ] P(u)ⁿ → 1 / √(2π σ²)`.
-/

public section

open Filter Topology Complex Set MeasureTheory
open scoped Real

namespace COMB

/-- The trigonometric series `∑ₖ aₖ e^{ikt}`. -/
private noncomputable def trig (a : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑' k, (a k : ℂ) * cexp (↑((k : ℝ) * t) * I)

/-- The terms of `trig a t` have norm `|aₖ|`. -/
private theorem norm_trig_term (a : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    ‖(a k : ℂ) * cexp (↑((k : ℝ) * t) * I)‖ = |a k| := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The terms of `trig a t` are absolutely summable when `a` is summable. -/
private theorem summable_norm_trig_term {a : ℕ → ℝ} (ha : Summable a) (t : ℝ) :
    Summable fun k => ‖(a k : ℂ) * cexp (↑((k : ℝ) * t) * I)‖ := by
  simpa only [norm_trig_term] using ha.abs

/-- `trig a t` is the sum of its terms. -/
private theorem hasSum_trig {a : ℕ → ℝ} (ha : Summable a) (t : ℝ) :
    HasSum (fun k => (a k : ℂ) * cexp (↑((k : ℝ) * t) * I)) (trig a t) :=
  (summable_norm_trig_term ha t).of_norm.hasSum

/-- Cauchy product: `trig a · trig b = trig (a * b)` with the convolution `a * b`. -/
private theorem trig_mul {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b) (t : ℝ) :
    trig a t * trig b t = trig (fun m => ∑ kl ∈ Finset.antidiagonal m, a kl.1 * b kl.2) t := by
  unfold trig
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_trig_term ha t)
    (summable_norm_trig_term hb t)]
  refine tsum_congr fun m => ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.mem_antidiagonal] at hkl
  subst hkl
  push_cast
  rw [show ((kl.1 : ℂ) + kl.2) * t * I = kl.1 * t * I + kl.2 * t * I by ring, Complex.exp_add]
  ring

/-- The coefficients of `P(u)ⁿ` are nonnegative and summable, and their trigonometric
series is `trig p ^ n`. -/
private theorem coeff_pow_mk {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : Summable p) (n : ℕ) :
    (∀ m, 0 ≤ PowerSeries.coeff m (PowerSeries.mk p ^ n)) ∧
    Summable (fun m => PowerSeries.coeff m (PowerSeries.mk p ^ n)) ∧
    ∀ t, trig (fun m => PowerSeries.coeff m (PowerSeries.mk p ^ n)) t = trig p t ^ n := by
  induction n with
  | zero =>
    have h1 : ∀ m, PowerSeries.coeff m (PowerSeries.mk p ^ 0) = if m = 0 then 1 else 0 := by
      intro m
      rw [pow_zero, PowerSeries.coeff_one]
    simp_rw [h1]
    refine ⟨fun m => by split_ifs <;> norm_num, (hasSum_ite_eq 0 (1 : ℝ)).summable,
      fun t => ?_⟩
    rw [pow_zero, trig, tsum_eq_single 0 fun m hm => by simp [hm]]
    simp
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hc : ∀ m, PowerSeries.coeff m (PowerSeries.mk p ^ (n + 1)) =
        ∑ kl ∈ Finset.antidiagonal m,
          PowerSeries.coeff kl.1 (PowerSeries.mk p ^ n) * p kl.2 := by
      intro m
      rw [pow_succ, PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
    simp_rw [hc]
    refine ⟨fun m => Finset.sum_nonneg fun kl _ => mul_nonneg (h0 _) (hp _), ?_, fun t => ?_⟩
    · have hf : Summable fun i => ‖PowerSeries.coeff i (PowerSeries.mk p ^ n)‖ := by
        simpa only [Real.norm_eq_abs] using h1.abs
      have hg : Summable fun i => ‖p i‖ := by simpa only [Real.norm_eq_abs] using hs.abs
      exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm
    · rw [pow_succ, ← h2 t, trig_mul h1 hs]

/-- `∫_{-π}^{π} e^{ijt} dt` is `2π` for `j = 0` and `0` otherwise. -/
private theorem integral_exp_int_mul (j : ℤ) :
    ∫ t in -π..π, cexp (↑((j : ℝ) * t) * I) = if j = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hj
  · subst hj
    simp only [Int.cast_zero, zero_mul, ofReal_zero, Complex.exp_zero,
      intervalIntegral.integral_const,
      sub_neg_eq_add, real_smul, mul_one]
    push_cast
    ring
  · have hc : (j : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hj) I_ne_zero
    have h := integral_exp_mul_complex (a := -π) (b := π) hc
    have he : ∀ t : ℝ, ↑((j : ℝ) * t) * I = (j : ℂ) * I * t := by
      intro t
      push_cast
      ring
    simp_rw [he]
    rw [h, div_eq_zero_iff, sub_eq_zero]
    left
    have : (j : ℂ) * I * π = j * I * ↑(-π) + j * (2 * π * I) := by
      push_cast
      ring
    rw [this, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- Fourier coefficients: `∫_{-π}^{π} trig a t · e^{-iMt} dt = 2π a_M`. -/
private theorem integral_trig_mul_exp {a : ℕ → ℝ} (h0 : ∀ k, 0 ≤ a k) (ha : Summable a)
    (M : ℕ) :
    ∫ t in -π..π, trig a t * cexp (↑(-((M : ℝ) * t)) * I) = 2 * π * a M := by
  have key : HasSum (fun k => ∫ t in -π..π,
      (a k : ℂ) * cexp (↑((k : ℝ) * t) * I) * cexp (↑(-((M : ℝ) * t)) * I))
      (∫ t in -π..π, trig a t * cexp (↑(-((M : ℝ) * t)) * I)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => a k)
      (fun k => ?_) (fun k => ?_) ?_ intervalIntegrable_const ?_
    · exact (by fun_prop : Continuous _).aestronglyMeasurable
    · refine ae_of_all _ fun t _ => ?_
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_trig_term, abs_of_nonneg (h0 k)]
    · exact ae_of_all _ fun t _ => ha
    · exact ae_of_all _ fun t _ => (hasSum_trig ha t).mul_right _
  have hterm : ∀ k, (∫ t in -π..π,
      (a k : ℂ) * cexp (↑((k : ℝ) * t) * I) * cexp (↑(-((M : ℝ) * t)) * I)) =
      if k = M then (2 * π * a M : ℂ) else 0 := by
    intro k
    have he : ∀ t : ℝ, (a k : ℂ) * cexp (↑((k : ℝ) * t) * I) * cexp (↑(-((M : ℝ) * t)) * I) =
        a k * cexp (↑((((k : ℤ) - M : ℤ) : ℝ) * t) * I) := by
      intro t
      rw [mul_assoc, ← Complex.exp_add]
      push_cast
      ring_nf
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul]
    by_cases hk : k = M
    · subst hk
      simp
      ring
    · have : (k : ℤ) - M ≠ 0 := by omega
      simp [hk, this]
  simp_rw [hterm] at key
  exact key.unique (hasSum_ite_eq M _)

/-- `trig a` is continuous when `a` is summable. -/
private theorem continuous_trig {a : ℕ → ℝ} (ha : Summable a) : Continuous (trig a) :=
  continuous_tsum (fun k => by fun_prop) ha.abs fun k t => (norm_trig_term a t k).le

/-- `|∑ pₖ e^{ikt}| ≤ 1` for a probability distribution `p`. -/
private theorem norm_trig_le_one {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1) (t : ℝ) :
    ‖trig p t‖ ≤ 1 :=
  (hasSum_trig hsum.summable t).norm_le_of_bounded hsum fun k => by
    rw [norm_trig_term, abs_of_nonneg (hp k)]

/-- A complex number of norm one with real part one is one. -/
private theorem eq_one_of_norm_eq_one_of_re_eq_one {z : ℂ} (h1 : ‖z‖ = 1) (h2 : z.re = 1) :
    z = 1 := by
  have h := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply, h1, h2] at h
  refine Complex.ext h2 ?_
  simp only [one_im]
  nlinarith

/-- If `|∑ pₖ e^{ikt}| = 1` and `p₀ ≠ 0`, then `e^{ikt} = 1` whenever `pₖ ≠ 0`. -/
private theorem exp_eq_one_of_norm_trig_eq_one {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hsum : HasSum p 1) (hp0 : p 0 ≠ 0) {t : ℝ} (h : ‖trig p t‖ = 1) :
    ∀ k, p k ≠ 0 → cexp (↑((k : ℝ) * t) * I) = 1 := by
  set w := (starRingEnd ℂ) (trig p t) with hw
  have hwg : w * trig p t = 1 := by
    rw [mul_comm, hw, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
    simp
  have hnw : ‖w‖ = 1 := by rw [hw, Complex.norm_conj, h]
  have hS : HasSum (fun k => p k * (w * cexp (↑((k : ℝ) * t) * I)).re) 1 := by
    have := Complex.hasSum_re ((hasSum_trig hsum.summable t).mul_left w)
    rw [hwg, one_re] at this
    convert this using 2 with k
    rw [mul_left_comm, re_ofReal_mul]
  have hnorm : ∀ k, ‖w * cexp (↑((k : ℝ) * t) * I)‖ = 1 := fun k => by
    rw [norm_mul, hnw, norm_exp_ofReal_mul_I, one_mul]
  have hD : HasSum (fun k => p k * (1 - (w * cexp (↑((k : ℝ) * t) * I)).re)) 0 := by
    convert hsum.sub hS using 1
    · ext k
      ring
    · ring
  have hzero := (hasSum_zero_iff_of_nonneg fun k => mul_nonneg (hp k)
    (sub_nonneg.2 ((re_le_norm _).trans (hnorm k).le))).1 hD
  have hk : ∀ k, p k ≠ 0 → w * cexp (↑((k : ℝ) * t) * I) = 1 := by
    intro k hk
    have := congrFun hzero k
    simp only [Pi.zero_apply, mul_eq_zero, hk, false_or, sub_eq_zero] at this
    exact eq_one_of_norm_eq_one_of_re_eq_one (hnorm k) this.symm
  have hw1 : w = 1 := by simpa using hk 0 hp0
  intro k hpk
  simpa [hw1] using hk k hpk

/-- For aperiodic `p` and `0 < |t| ≤ π`, not every `k` with `pₖ ≠ 0` has `e^{ikt} = 1`. -/
private theorem false_of_forall_exp_eq_one {p : ℕ → ℝ}
    (hper : ∀ d, 2 ≤ d → ∃ k, p k ≠ 0 ∧ ¬ d ∣ k) {t : ℝ} (ht0 : t ≠ 0) (htπ : |t| ≤ π)
    (h : ∀ k, p k ≠ 0 → cexp (↑((k : ℝ) * t) * I) = 1) : False := by
  have hint : ∀ k, p k ≠ 0 → ∃ n : ℤ, (k : ℝ) * t = n * (2 * π) := by
    intro k hk
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h k hk)
    refine ⟨n, ?_⟩
    have : (((k : ℝ) * t : ℝ) : ℂ) * I = ((n * (2 * π) : ℝ) : ℂ) * I := by
      rw [hn]
      push_cast
      ring
    exact_mod_cast mul_right_cancel₀ I_ne_zero this
  obtain ⟨k₁, hk₁, h2k₁⟩ := hper 2 le_rfl
  have hk₁0 : k₁ ≠ 0 := by
    rintro rfl
    exact h2k₁ (dvd_zero 2)
  obtain ⟨n₁, hn₁⟩ := hint k₁ hk₁
  set q : ℚ := (n₁ : ℚ) / k₁ with hq
  have hk₁R : (k₁ : ℝ) ≠ 0 := by exact_mod_cast hk₁0
  have htq : t = 2 * π * q := by
    rw [hq]
    push_cast
    field_simp
    linarith
  have hdvd : ∀ k, p k ≠ 0 → q.den ∣ k := by
    intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · exact dvd_zero _
    obtain ⟨n, hn⟩ := hint k hk
    have hkq : (k : ℚ) * q = n := by
      have : ((k * q : ℚ) : ℝ) = (n : ℝ) := by
        push_cast
        rw [htq] at hn
        have hπ : (2 * π) ≠ 0 := by positivity
        apply mul_right_cancel₀ hπ
        linarith
      exact_mod_cast this
    have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
    have hqe : q = Rat.divInt n k := by
      rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast hk0), mul_comm]
      push_cast
      exact hkq
    have := Rat.den_dvd n k
    rw [← hqe] at this
    exact_mod_cast this
  have hden : 2 ≤ q.den := by
    by_contra hlt
    have h1 : q.den = 1 := by have := q.den_pos; omega
    rw [Rat.den_eq_one_iff] at h1
    rw [← h1] at htq
    have hnum : q.num ≠ 0 := by
      rintro h0
      rw [h0] at htq
      simp at htq
      exact ht0 htq
    have : (1 : ℝ) ≤ |(q.num : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hnum
    rw [htq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at htπ
    push_cast at htπ
    nlinarith [Real.pi_pos]
  obtain ⟨k, hk, hndvd⟩ := hper q.den hden
  exact hndvd (hdvd k hk)

/-- `|e^{ix} - 1 - ix + x²/2| ≤ 4 |x|³` for real `x`. -/
private theorem norm_exp_mul_I_sub_le (x : ℝ) :
    ‖cexp (↑x * I) - (1 + ↑x * I - ↑x ^ 2 / 2)‖ ≤ 4 * |x| ^ 3 := by
  rcases le_or_gt |x| 1 with hx | hx
  · have hz : ‖(x : ℂ) * I‖ ≤ 1 := by simpa using hx
    have h := Complex.exp_bound hz (n := 3) (by norm_num)
    have hs : ∑ m ∈ Finset.range 3, ((x : ℂ) * I) ^ m / m.factorial =
        1 + ↑x * I - ↑x ^ 2 / 2 := by
      simp [Finset.sum_range_succ, mul_pow, Nat.factorial]
      ring
    rw [hs] at h
    refine h.trans ?_
    have : ‖(x : ℂ) * I‖ = |x| := by simp
    rw [this]
    norm_num
    nlinarith [pow_nonneg (abs_nonneg x) 3]
  · have h1 : ‖(1 + ↑x * I - ↑x ^ 2 / 2 : ℂ)‖ ≤ 1 + |x| + |x| ^ 2 / 2 := by
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans ?_) ?_
      · simp
      · simp
    calc _ ≤ ‖cexp (↑x * I)‖ + ‖(1 + ↑x * I - ↑x ^ 2 / 2 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + (1 + |x| + |x| ^ 2 / 2) := by
        rw [norm_exp_ofReal_mul_I]
        exact add_le_add le_rfl h1
      _ ≤ 4 * |x| ^ 3 := by
        have h2 : |x| ≤ |x| ^ 2 := by nlinarith
        have h3 : |x| ^ 2 ≤ |x| ^ 3 := by nlinarith
        nlinarith

/-- The centred characteristic function `χ(t) = ∑ₖ pₖ e^{i(k-1)t}`. -/
private noncomputable def chi (p : ℕ → ℝ) (t : ℝ) : ℂ :=
  trig p t * cexp (↑(-t) * I)

/-- `χ(t) = ∑ pₖ e^{i(k-1)t}`. -/
private theorem hasSum_chi {p : ℕ → ℝ} (hs : Summable p) (t : ℝ) :
    HasSum (fun k => (p k : ℂ) * cexp (↑(((k : ℝ) - 1) * t) * I)) (chi p t) := by
  rw [chi]
  convert (hasSum_trig hs t).mul_right (cexp (↑(-t) * I)) using 1
  ext k
  rw [mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

/-- `|χ(t)| = |trig p t|`. -/
private theorem norm_chi (p : ℕ → ℝ) (t : ℝ) : ‖chi p t‖ = ‖trig p t‖ := by
  rw [chi, norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- `χ` is continuous. -/
private theorem continuous_chi {p : ℕ → ℝ} (hs : Summable p) : Continuous (chi p) :=
  (continuous_trig hs).mul (by fun_prop)

/-- Third-order Taylor bound for `χ` at `0`. -/
private theorem norm_chi_sub_le {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1)
    (hmean : HasSum (fun k : ℕ => ((k : ℝ) - 1) * p k) 0) {V : ℝ}
    (hV : HasSum (fun k : ℕ => ((k : ℝ) - 1) ^ 2 * p k) V) {K : ℝ}
    (hK : HasSum (fun k : ℕ => |(k : ℝ) - 1| ^ 3 * p k) K) (t : ℝ) :
    ‖chi p t - (1 - V * t ^ 2 / 2)‖ ≤ 4 * K * |t| ^ 3 := by
  have A := hasSum_chi hsum.summable t
  have B := Complex.hasSum_ofReal.2 hsum
  have C := (Complex.hasSum_ofReal.2 hmean).mul_left ((t : ℂ) * I)
  have D := (Complex.hasSum_ofReal.2 hV).mul_left ((t : ℂ) ^ 2 / 2)
  have E := ((A.sub B).sub C).add D
  have F := hK.mul_left (4 * |t| ^ 3)
  have := E.norm_le_of_bounded F fun k => by
    have h := norm_exp_mul_I_sub_le (((k : ℝ) - 1) * t)
    have he : (p k : ℂ) * cexp (↑(((k : ℝ) - 1) * t) * I) - (p k : ℂ) -
        (t : ℂ) * I * Complex.ofReal (((k : ℝ) - 1) * p k) +
          (t : ℂ) ^ 2 / 2 * Complex.ofReal (((k : ℝ) - 1) ^ 2 * p k) =
        (p k : ℂ) * (cexp (↑(((k : ℝ) - 1) * t) * I) -
          (1 + ↑(((k : ℝ) - 1) * t) * I - ↑(((k : ℝ) - 1) * t) ^ 2 / 2)) := by
      push_cast
      ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp k)]
    calc p k * _ ≤ p k * (4 * |((k : ℝ) - 1) * t| ^ 3) := mul_le_mul_of_nonneg_left h (hp k)
      _ = _ := by
        rw [abs_mul]
        ring
  have heq : chi p t - ((1 : ℝ) : ℂ) - (t : ℂ) * I * ((0 : ℝ) : ℂ) + (t : ℂ) ^ 2 / 2 * (V : ℂ) =
      chi p t - (1 - V * t ^ 2 / 2) := by
    push_cast
    ring
  rw [heq] at this
  linarith

/-- `|χ(t)| < 1` for `0 < |t| ≤ π` when `p` is aperiodic with `p₀ ≠ 0`. -/
private theorem norm_chi_lt_one {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1)
    (hp0 : p 0 ≠ 0) (hper : ∀ d, 2 ≤ d → ∃ k, p k ≠ 0 ∧ ¬ d ∣ k) {t : ℝ} (ht0 : t ≠ 0)
    (htπ : |t| ≤ π) : ‖chi p t‖ < 1 := by
  rw [norm_chi]
  refine (norm_trig_le_one hp hsum t).lt_of_ne fun h => ?_
  exact false_of_forall_exp_eq_one hper ht0 htπ (exp_eq_one_of_norm_trig_eq_one hp hsum hp0 h)

/-- Gaussian bound for `χ` near `0`. -/
private theorem exists_norm_chi_le_near_zero {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1)
    (hmean : HasSum (fun k : ℕ => ((k : ℝ) - 1) * p k) 0) {V : ℝ}
    (hV : HasSum (fun k : ℕ => ((k : ℝ) - 1) ^ 2 * p k) V) (hV0 : 0 < V) {K : ℝ}
    (hK : HasSum (fun k : ℕ => |(k : ℝ) - 1| ^ 3 * p k) K) :
    ∃ δ > 0, ∀ t, |t| ≤ δ → ‖chi p t‖ ≤ Real.exp (-(V / 4 * t ^ 2)) := by
  have hK0 : 0 ≤ K := hasSum_le (fun k => mul_nonneg (by positivity) (hp k)) hasSum_zero hK
  refine ⟨min (1 / (V + 1)) (V / (16 * (K + 1))), by positivity, fun t ht => ?_⟩
  have ht1 : |t| ≤ 1 / (V + 1) := ht.trans (min_le_left _ _)
  have ht2 : |t| ≤ V / (16 * (K + 1)) := ht.trans (min_le_right _ _)
  have hta : 0 ≤ |t| := abs_nonneg t
  have hVt : V * t ^ 2 ≤ 1 := by
    have h1 : |t| * (V + 1) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at ht1
    have h2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    nlinarith
  have hKt : 4 * K * |t| ≤ V / 4 := by
    have h1 : |t| * (16 * (K + 1)) ≤ V := by rwa [le_div_iff₀ (by positivity)] at ht2
    nlinarith
  have hT := norm_chi_sub_le hp hsum hmean hV hK t
  have h1 : ‖(1 - V * t ^ 2 / 2 : ℂ)‖ = 1 - V * t ^ 2 / 2 := by
    rw [show (1 - V * t ^ 2 / 2 : ℂ) = ((1 - V * t ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h2 : ‖chi p t‖ ≤ 1 - V * t ^ 2 / 2 + 4 * K * |t| ^ 3 := by
    have := norm_le_norm_add_norm_sub' (chi p t) (1 - V * t ^ 2 / 2 : ℂ)
    rw [h1] at this
    linarith
  have h3 : 4 * K * |t| ^ 3 ≤ V / 4 * t ^ 2 := by
    have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    rw [this]
    nlinarith [sq_nonneg |t|]
  have h4 := Real.add_one_le_exp (-(V / 4 * t ^ 2))
  linarith

/-- Strict bound for `χ` away from `0`. -/
private theorem exists_norm_chi_le_away {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1)
    (hp0 : p 0 ≠ 0) (hper : ∀ d, 2 ≤ d → ∃ k, p k ≠ 0 ∧ ¬ d ∣ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q < 1, ∀ t, δ ≤ |t| → |t| ≤ π → ‖chi p t‖ ≤ q := by
  set S := Icc (-π) π ∩ {t : ℝ | δ ≤ |t|}
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hmem : ∀ t, t ∈ S ↔ δ ≤ |t| ∧ |t| ≤ π := by
    intro t
    simp only [S, mem_inter_iff, mem_Icc, mem_ofPred_eq, abs_le]
    tauto
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨0, one_pos, fun t h1 h2 => ?_⟩
    have := (hmem t).2 ⟨h1, h2⟩
    simp [hS] at this
  obtain ⟨t₀, ht₀, hmax⟩ := hSc.exists_isMaxOn hS
    (continuous_norm.comp (continuous_chi hsum.summable)).continuousOn
  obtain ⟨h1, h2⟩ := (hmem t₀).1 ht₀
  refine ⟨‖chi p t₀‖, norm_chi_lt_one hp hsum hp0 hper ?_ h2, fun t ht1 ht2 => ?_⟩
  · rintro rfl
    simp only [abs_zero] at h1
    linarith
  · exact hmax ((hmem t).2 ⟨ht1, ht2⟩)

/-- Global Gaussian bound for `χ` on `[-π, π]`. -/
private theorem exists_norm_chi_le_exp {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1)
    (hp0 : p 0 ≠ 0) (hper : ∀ d, 2 ≤ d → ∃ k, p k ≠ 0 ∧ ¬ d ∣ k)
    (hmean : HasSum (fun k : ℕ => ((k : ℝ) - 1) * p k) 0) {V : ℝ}
    (hV : HasSum (fun k : ℕ => ((k : ℝ) - 1) ^ 2 * p k) V) (hV0 : 0 < V) {K : ℝ}
    (hK : HasSum (fun k : ℕ => |(k : ℝ) - 1| ^ 3 * p k) K) :
    ∃ a > 0, ∀ t, |t| ≤ π → ‖chi p t‖ ≤ Real.exp (-(a * t ^ 2)) := by
  obtain ⟨δ, hδ, hnear⟩ := exists_norm_chi_le_near_zero hp hsum hmean hV hV0 hK
  obtain ⟨q, hq, haway⟩ := exists_norm_chi_le_away hp hsum hp0 hper hδ
  set q' := max q (1 / 2)
  have hq'0 : 0 < q' := lt_max_of_lt_right (by norm_num)
  have hq'1 : q' < 1 := max_lt hq (by norm_num)
  have hlog : 0 < -Real.log q' := neg_pos.2 (Real.log_neg hq'0 hq'1)
  refine ⟨min (V / 4) (-Real.log q' / π ^ 2), by positivity, fun t ht => ?_⟩
  rcases le_or_gt |t| δ with htδ | htδ
  · refine (hnear t htδ).trans (Real.exp_le_exp.2 ?_)
    have := min_le_left (V / 4) (-Real.log q' / π ^ 2)
    nlinarith [sq_nonneg t]
  · refine (haway t htδ.le ht).trans ((le_max_left q (1 / 2)).trans
      ((Real.exp_log hq'0).symm.le.trans (Real.exp_le_exp.2 ?_)))
    have hm := min_le_right (V / 4) (-Real.log q' / π ^ 2)
    have ht2 : t ^ 2 ≤ π ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg t) ht 2
    have hπ : 0 < π ^ 2 := by positivity
    have : -Real.log q' / π ^ 2 * t ^ 2 ≤ -Real.log q' := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hπ]
      exact mul_le_mul_of_nonneg_left ht2 hlog.le
    nlinarith [sq_nonneg t, (by positivity : 0 ≤ min (V / 4) (-Real.log q' / π ^ 2))]

/-- Integral representation of `[uⁿ⁻ʲ] P(u)ⁿ` through `χ`. -/
private theorem two_pi_mul_coeff_eq_integral {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : Summable p)
    {n j : ℕ} (hjn : j ≤ n) :
    (2 * π : ℂ) * (PowerSeries.coeff (n - j) (PowerSeries.mk p ^ n) : ℝ) =
      ∫ t in -π..π, chi p t ^ n * cexp (↑((j : ℝ) * t) * I) := by
  obtain ⟨h0, h1, h2⟩ := coeff_pow_mk hp hs n
  have he : ∀ t, chi p t ^ n * cexp (↑((j : ℝ) * t) * I) =
      trig (fun m => PowerSeries.coeff m (PowerSeries.mk p ^ n)) t *
        cexp (↑(-(((n - j : ℕ) : ℝ) * t)) * I) := by
    intro t
    rw [h2 t, chi, mul_pow, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast [Nat.cast_sub hjn]
    ring
  simp_rw [he]
  rw [integral_trig_mul_exp h0 h1]

/-- The rescaled integrals converge to a Gaussian integral. -/
private theorem tendsto_sqrt_mul_integral {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1)
    (hp0 : p 0 ≠ 0) (hper : ∀ d, 2 ≤ d → ∃ k, p k ≠ 0 ∧ ¬ d ∣ k)
    (hmean : HasSum (fun k : ℕ => ((k : ℝ) - 1) * p k) 0) {V : ℝ}
    (hV : HasSum (fun k : ℕ => ((k : ℝ) - 1) ^ 2 * p k) V) (hV0 : 0 < V) {K : ℝ}
    (hK : HasSum (fun k : ℕ => |(k : ℝ) - 1| ^ 3 * p k) K) (j : ℕ) :
    Tendsto (fun n : ℕ => (√(n : ℝ) : ℂ) * ∫ t in -π..π, chi p t ^ n * cexp (↑((j : ℝ) * t) * I))
      atTop (𝓝 ((√(π / (V / 2)) : ℝ) : ℂ)) := by
  obtain ⟨a, ha, hbound⟩ := exists_norm_chi_le_exp hp hsum hp0 hper hmean hV hV0 hK
  set G : ℕ → ℝ → ℂ := fun n t => chi p t ^ n * cexp (↑((j : ℝ) * t) * I) with hG
  have hGc : ∀ n, Continuous (G n) := fun n =>
    ((continuous_chi hsum.summable).pow n).mul (by fun_prop)
  set F : ℕ → ℝ → ℂ := fun n => indicator (Ioc (-(π * √(n : ℝ))) (π * √(n : ℝ)))
    fun s => G n (s / √(n : ℝ)) with hF
  have hsq : ∀ n : ℕ, 1 ≤ n → (√(n : ℝ)) ^ 2 = n := fun n _ => Real.sq_sqrt (Nat.cast_nonneg n)
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < √(n : ℝ) := fun n hn =>
    Real.sqrt_pos.2 (by exact_mod_cast hn)
  -- Step 1: change of variables
  have h1 : ∀ n : ℕ, 1 ≤ n → (√(n : ℝ) : ℂ) * ∫ t in -π..π, G n t = ∫ s, F n s := by
    intro n hn
    have hr := hpos n hn
    have := intervalIntegral.integral_comp_div (a := -(π * √(n : ℝ))) (b := π * √(n : ℝ))
      (G n) hr.ne'
    rw [show -(π * √(n : ℝ)) / √(n : ℝ) = -π by field_simp,
      show π * √(n : ℝ) / √(n : ℝ) = π by field_simp, Complex.real_smul] at this
    rw [← this, intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos]),
      hF, integral_indicator measurableSet_Ioc]
  -- Step 2: dominated convergence
  have hmeas : ∀ n, AEStronglyMeasurable (F n) volume := fun n =>
    ((hGc n).comp (continuous_id.div_const _)).aestronglyMeasurable.indicator measurableSet_Ioc
  have hdom : ∀ n, ∀ᵐ s ∂volume, ‖F n s‖ ≤ Real.exp (-a * s ^ 2) := by
    intro n
    refine ae_of_all _ fun s => ?_
    by_cases hs : s ∈ Ioc (-(π * √(n : ℝ))) (π * √(n : ℝ))
    · have hn : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp at hs
        · exact hn
      have hr := hpos n hn
      simp only [hF, indicator_of_mem hs, hG, norm_mul, norm_pow, norm_exp_ofReal_mul_I, mul_one]
      have habs : |s / √(n : ℝ)| ≤ π := by
        rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, abs_le]
        exact ⟨by linarith [hs.1], hs.2⟩
      refine (pow_le_pow_left₀ (norm_nonneg _) (hbound _ habs) n).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul, div_pow, hsq n hn]
      congr 1
      field_simp
    · simp only [hF, indicator_of_notMem hs, norm_zero]
      positivity
  have hsqrt : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have hlim : ∀ s, Tendsto (fun n => F n s) atTop
      (𝓝 ((Real.exp (-(V / 2) * s ^ 2) : ℝ) : ℂ)) := by
    intro s
    have hev : ∀ᶠ n : ℕ in atTop, F n s = G n (s / √(n : ℝ)) := by
      filter_upwards [(hsqrt.const_mul_atTop Real.pi_pos).eventually_ge_atTop (|s| + 1)]
        with n hn
      have hmem : s ∈ Ioc (-(π * √(n : ℝ))) (π * √(n : ℝ)) :=
        ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
      exact indicator_of_mem hmem _
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    have hs0 : Tendsto (fun n : ℕ => s / √(n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul s
    have hexp : Tendsto (fun n : ℕ => cexp (↑((j : ℝ) * (s / √(n : ℝ))) * I)) atTop (𝓝 1) := by
      have := ((by fun_prop : Continuous fun x : ℝ => cexp (↑((j : ℝ) * x) * I)).tendsto 0).comp
        hs0
      simpa only [Function.comp_def, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero]
        using this
    have hchi : Tendsto (fun n : ℕ => chi p (s / √(n : ℝ)) ^ n) atTop
        (𝓝 (cexp ((-(V / 2 * s ^ 2) : ℝ) : ℂ))) := by
      have hg : Tendsto (fun n : ℕ => (n : ℂ) * (chi p (s / √(n : ℝ)) - 1)) atTop
          (𝓝 ((-(V / 2 * s ^ 2) : ℝ) : ℂ)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
          ((hinv.const_mul (4 * K * |s| ^ 3)).trans_eq (by rw [mul_zero]) : Tendsto _ _ _)
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hr := hpos n hn
        have hT := norm_chi_sub_le hp hsum hmean hV hK (s / √(n : ℝ))
        have heq : (n : ℂ) * (chi p (s / √(n : ℝ)) - 1) - ((-(V / 2 * s ^ 2) : ℝ) : ℂ) =
            (n : ℂ) * (chi p (s / √(n : ℝ)) - (1 - V * (s / √(n : ℝ) : ℝ) ^ 2 / 2)) := by
          have h' : ((√(n : ℝ) : ℝ) : ℂ) ^ 2 = n := by exact_mod_cast hsq n hn
          have hr' : ((√(n : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
          push_cast
          field_simp
          rw [h']
          ring
        rw [heq, norm_mul, Complex.norm_natCast]
        calc (n : ℝ) * ‖chi p (s / √(n : ℝ)) - (1 - V * (s / √(n : ℝ) : ℝ) ^ 2 / 2)‖
            ≤ n * (4 * K * |s / √(n : ℝ)| ^ 3) := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
              exact_mod_cast hT
          _ = (√(n : ℝ)) ^ 2 * (4 * K * (|s| / √(n : ℝ)) ^ 3) := by
              rw [hsq n hn, abs_div, abs_of_pos hr]
          _ = 4 * K * |s| ^ 3 * (√(n : ℝ))⁻¹ := by
              field_simp
      have := Complex.tendsto_one_add_pow_exp_of_tendsto hg
      simpa using this
    have := hchi.mul hexp
    rw [mul_one, ← Complex.ofReal_exp, show -(V / 2) * s ^ 2 = -(V / 2 * s ^ 2) by ring] at *
    exact this
  have hDCT := tendsto_integral_of_dominated_convergence _ hmeas (integrable_exp_neg_mul_sq ha)
    hdom (ae_of_all _ hlim)
  rw [integral_complex_ofReal, integral_gaussian] at hDCT
  refine hDCT.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (h1 n hn).symm

/-- **Local limit theorem for the coefficients of large powers.** Let `p₀, p₁, …` be
nonnegative with `∑ pₖ = 1` and `∑ k pₖ = 1`, with finite third moment `∑ k³ pₖ < ∞`, with
`p₀ ≠ 0`, and aperiodic (no `d ≥ 2` divides every `k` with `pₖ ≠ 0`). Let
`σ² = ∑ (k - 1)² pₖ` and `P(u) = ∑ pₖ uᵏ`. Then for every fixed `j`,
`√n [uⁿ⁻ʲ] P(u)ⁿ → 1 / √(2π σ²)`. In probabilistic terms, `[uᵐ] P(u)ⁿ` is the probability that
a sum of `n` independent copies of a random variable with law `p` equals `m`. -/
theorem tendsto_sqrt_mul_coeff_pow {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1)
    (hmean : HasSum (fun k : ℕ => (k : ℝ) * p k) 1)
    (h3 : Summable fun k : ℕ => (k : ℝ) ^ 3 * p k) (hp0 : p 0 ≠ 0)
    (hper : ∀ d, 2 ≤ d → ∃ k, p k ≠ 0 ∧ ¬ d ∣ k) (j : ℕ) :
    Tendsto (fun n : ℕ => √(n : ℝ) * PowerSeries.coeff (n - j) (PowerSeries.mk p ^ n)) atTop
      (𝓝 (√(2 * π * ∑' k : ℕ, ((k : ℝ) - 1) ^ 2 * p k))⁻¹) := by
  have hmean' : HasSum (fun k : ℕ => ((k : ℝ) - 1) * p k) 0 := by
    convert hmean.sub hsum using 1
    · ext k
      ring
    · ring
  have hdom : Summable fun k : ℕ => ((k : ℝ) ^ 3 + 1) * p k := by
    simpa only [add_mul, one_mul] using h3.add hsum.summable
  have hcube : ∀ k : ℕ,
      |(k : ℝ) - 1| ^ 3 ≤ (k : ℝ) ^ 3 + 1 ∧ ((k : ℝ) - 1) ^ 2 ≤ (k : ℝ) ^ 3 + 1 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]
      constructor
      · nlinarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ k - 1)
          (by linarith : (k : ℝ) - 1 ≤ k) 3]
      · nlinarith
  have hK : Summable fun k : ℕ => |(k : ℝ) - 1| ^ 3 * p k :=
    hdom.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hp k))
      fun k => mul_le_mul_of_nonneg_right (hcube k).1 (hp k)
  have hV : Summable fun k : ℕ => ((k : ℝ) - 1) ^ 2 * p k :=
    hdom.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hp k))
      fun k => mul_le_mul_of_nonneg_right (hcube k).2 (hp k)
  set V := ∑' k : ℕ, ((k : ℝ) - 1) ^ 2 * p k
  have hV0 : 0 < V := by
    have := le_hasSum hV.hasSum 0 fun k _ => mul_nonneg (by positivity) (hp k)
    have hp0' : 0 < p 0 := (hp 0).lt_of_ne' hp0
    simp only [CharP.cast_eq_zero, zero_sub, even_two, Even.neg_pow, one_pow, one_mul] at this
    linarith
  have hlim := tendsto_sqrt_mul_integral hp hsum hp0 hper hmean' hV.hasSum hV0 hK.hasSum j
  have hlim' := hlim.div_const (2 * π : ℂ)
  have h2π : (2 * π : ℂ) ≠ 0 := by
    have : (2 * π : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hre := (Complex.continuous_re.tendsto _).comp hlim'
  have hval : (((√(π / (V / 2)) : ℝ) : ℂ) / (2 * π : ℂ)).re = (√(2 * π * V))⁻¹ := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_div,
      Complex.ofReal_re]
    have h2 : (0 : ℝ) < 2 * π := by positivity
    rw [show π / (V / 2) = (2 * π) / V by field_simp, Real.sqrt_div h2.le,
      Real.sqrt_mul h2.le]
    have hs : (√(2 * π)) ^ 2 = 2 * π := Real.sq_sqrt h2.le
    have hs0 : 0 < √(2 * π) := Real.sqrt_pos.2 h2
    have hv0 : 0 < √V := Real.sqrt_pos.2 hV0
    field_simp
    rw [hs]
  rw [hval] at hre
  refine hre.congr' ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  have h := two_pi_mul_coeff_eq_integral hp hsum.summable hn
  simp only [Function.comp_apply]
  have hc : ∀ x : ℂ, (√(n : ℝ) : ℂ) * ((2 * π : ℂ) * x) / (2 * π : ℂ) = (√(n : ℝ) : ℂ) * x :=
    fun x => by field_simp
  rw [← h, hc, ← Complex.ofReal_mul, Complex.ofReal_re]

end COMB
