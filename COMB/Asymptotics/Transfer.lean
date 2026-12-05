/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Asymptotics.HankelContour
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Transfer theorems of singularity analysis

Let `R > 1`, `0 < φ < π / 2` and `α` real, and let `f` be analytic in the `Δ`-domain
`Δ(φ, R)` with power series `p` at `0`. If `f(z) = O((1 - z)^{-α})` as `z → 1` in `Δ(φ, R)`, then
`[zⁿ] f = O(n^{α-1})`; likewise with `o`; and `f(z) ∼ (1 - z)^{-α}` gives
`[zⁿ] f ∼ n^{α-1} / Γ(α)` for `α ∉ {0, -1, -2, …}`.

The proof evaluates `[zⁿ] f` along the Hankel-type contour of `COMB.Asymptotics.HankelContour`
in logarithmic coordinates, with the vertex of the rays at `-1/n`. On the rays the bound
`‖f(e^w)‖ ≤ c ‖w‖^{-α}` near `w = 0` and `|e^{-nw}| = e^{1 - n t μ}` give `O(c n^{α-1})`; the
rest of the contour lies in a compact part of the `Δ`-domain where `Re w` is bounded below by a
positive constant up to `1/n`, and contributes `O(e^{-ηn})`.

## Main results

* `COMB.exists_norm_coeff_le`: `‖[zⁿ] f‖ ≤ c K n^{α-1} + A e^{-ηn}`, with `K` independent of
  `f`, when `‖f z‖ ≤ c ‖1 - z‖^{-α}` near `1` in the `Δ`-domain.
* `COMB.isBigO_coeff_of_isBigO_one_sub_cpow`: the big-O transfer.
* `COMB.isLittleO_coeff_of_isLittleO_one_sub_cpow`: the little-o transfer.
* `COMB.isEquivalent_coeff_of_isEquivalent_one_sub_cpow`: the `∼`-transfer, deduced from the
  little-o transfer applied to `f(z) - (1 - z)^{-α}` and the coefficient asymptotics
  `COMB.isEquivalent_choose_add_sub_one` of the standard scale.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Theorem VI.3, p. 390, and
  Corollary VI.1, p. 392.
-/

public section

open Filter Asymptotics Topology Set Real

namespace COMB

/-! ### Elementary estimates -/

/-- If `y / k ≤ x ≤ k y` with `y > 0` and `k ≥ 1`, then `x ^ α ≤ k ^ |α| y ^ α`. -/
theorem rpow_le_pow_abs_mul_rpow {x y k α : ℝ} (hy : 0 < y) (hk : 1 ≤ k) (h1 : y ≤ k * x)
    (h2 : x ≤ k * y) : x ^ α ≤ k ^ |α| * y ^ α := by
  have hk0 : 0 < k := by linarith
  have hx : 0 < x := by
    by_contra h
    nlinarith
  have hxy : x = x / y * y := by field_simp
  rw [hxy, mul_rpow (div_pos hx hy).le hy.le]
  refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hy.le _)
  rcases le_total 0 α with hα | hα
  · rw [abs_of_nonneg hα]
    exact rpow_le_rpow (div_pos hx hy).le (by rw [div_le_iff₀ hy]; linarith) hα
  · rw [abs_of_nonpos hα, rpow_neg hk0.le, ← inv_rpow hk0.le]
    have h3 : k⁻¹ ≤ x / y := by
      rw [le_div_iff₀ hy, ← div_eq_inv_mul, div_le_iff₀ hk0]
      linarith
    exact rpow_le_rpow_of_nonpos (inv_pos.2 hk0) h3 hα

/-- For every `α` and `b > 0` there is `C ≥ 0` with `(1 + x) ^ (-α) ≤ C e^{bx}` for `x ≥ 0`. -/
theorem exists_one_add_rpow_le_mul_exp (α : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ C, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (-α) ≤ C * exp (b * x) := by
  rcases le_total 0 α with hα | hα
  · refine ⟨1, zero_le_one, fun x hx => ?_⟩
    rw [one_mul]
    exact (rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)).trans
      (one_le_exp (by positivity))
  · set β := -α
    have hβ0 : 0 ≤ β := by linarith
    rcases hβ0.eq_or_lt with h0 | h0
    · refine ⟨1, zero_le_one, fun x hx => ?_⟩
      rw [← h0, rpow_zero, one_mul]
      exact one_le_exp (by positivity)
    refine ⟨(β / b) ^ β * exp b, by positivity, fun x hx => ?_⟩
    have hy : 0 < (1 + x) * b / β := by positivity
    have key : ((1 + x) * b / β) ^ β ≤ exp (b * (1 + x)) := by
      rw [rpow_def_of_pos hy, exp_le_exp]
      have := log_le_sub_one_of_pos hy
      have e : (1 + x) * b / β * β = b * (1 + x) := by field_simp
      nlinarith
    have hsplit : (1 + x) ^ β = (β / b) ^ β * ((1 + x) * b / β) ^ β := by
      rw [← mul_rpow (by positivity) hy.le]
      congr 1
      field_simp
    rw [hsplit, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← exp_add]
    exact key.trans_eq (by ring_nf)

/-- `∫₀¹ e^{-kt} dt ≤ 1 / k` for `k > 0`. -/
theorem integral_exp_neg_mul_le {k : ℝ} (hk : 0 < k) :
    ∫ t in (0 : ℝ)..1, exp (-k * t) ≤ 1 / k := by
  rw [intervalIntegral.integral_comp_mul_left (fun t => exp t) (neg_ne_zero.2 hk.ne'),
    integral_exp, mul_zero, exp_zero, mul_one, smul_eq_mul]
  have := exp_pos (-k)
  rw [inv_neg, neg_mul, ← mul_neg, neg_sub, ← div_eq_inv_mul, div_le_div_iff_of_pos_right hk]
  linarith

/-- Two-sided bounds `‖w‖ / 2 ≤ ‖e^w - 1‖ ≤ 2 ‖w‖` for `‖w‖ ≤ 1 / 2`. -/
theorem norm_exp_sub_one_mem {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖w‖ / 2 ≤ ‖Complex.exp w - 1‖ ∧ ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := by
  have h1 := Complex.norm_exp_sub_one_le (x := w) (by linarith)
  have h2 := Complex.norm_exp_sub_one_sub_id_le (x := w) (by linarith)
  refine ⟨?_, h1⟩
  have h3 : ‖w‖ ≤ ‖Complex.exp w - 1‖ + ‖Complex.exp w - 1 - w‖ := by
    have := norm_sub_le (Complex.exp w - 1) (Complex.exp w - 1 - w)
    rwa [sub_sub_cancel] at this
  nlinarith [norm_nonneg w]

/-- On the ray `w = -a + τ d` with `a > 0`, `τ ≥ 0`, `Re d = μ ≥ 0` and `|Im d| = 1`,
`(a + τ) / (2 + μ) ≤ ‖w‖ ≤ (1 + μ) (a + τ)`. -/
theorem norm_neg_add_mul_mem {a τ μ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) (hμ : 0 ≤ μ) {d : ℂ}
    (hdre : d.re = μ) (hdim : |d.im| = 1) :
    a + τ ≤ (2 + μ) * ‖-(a : ℂ) + τ * d‖ ∧ ‖-(a : ℂ) + τ * d‖ ≤ (1 + μ) * (a + τ) := by
  set w : ℂ := -(a : ℂ) + τ * d
  have hre : w.re = -a + τ * μ := by simp [w, hdre]
  have him : |w.im| = τ := by simp [w, abs_mul, hdim, abs_of_nonneg hτ]
  have h1 := Complex.abs_re_le_norm w
  have h2 := Complex.abs_im_le_norm w
  have h3 := Complex.norm_le_abs_re_add_abs_im w
  rw [hre] at h1 h3
  rw [him] at h2 h3
  constructor
  · rcases le_total (τ * (1 + μ)) a with h | h
    · have := neg_abs_le (-a + τ * μ)
      nlinarith [h]
    · nlinarith [h]
  · have := abs_le.1 (le_refl |(-a + τ * μ)|)
    rcases le_total 0 (-a + τ * μ) with h | h
    · rw [abs_of_nonneg h] at h3
      nlinarith
    · rw [abs_of_nonpos h] at h3
      nlinarith

/-! ### Estimates of the contour integrals -/

/-- If `‖F‖ ≤ B` and `Re w ≥ x₀` along the segment `[a, b]`, then the integral of
`F(w) e^{-nw}` along `[a, b]` is at most `‖b - a‖ B e^{-n x₀}`. -/
theorem norm_segmentIntegral_le {F : ℂ → ℂ} (n : ℕ) {a b : ℂ} {B x₀ : ℝ}
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖F (a + t * (b - a))‖ ≤ B)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, x₀ ≤ (a + t * (b - a)).re) :
    ‖segmentIntegral (fun w => F w * Complex.exp (-(n : ℂ) * w)) a b‖ ≤
      ‖b - a‖ * B * exp (-n * x₀) := by
  rw [segmentIntegral_def]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t : ℝ => (b - a) * (F (a + t * (b - a)) *
      Complex.exp (-(n : ℂ) * (a + t * (b - a))))) (C := ‖b - a‖ * B * exp (-n * x₀))
    fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at ht
        exact Ioc_subset_Icc_self ht
      rw [norm_mul, norm_mul, Complex.norm_exp, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (hB t ht') ?_ (exp_pos _).le
        ((norm_nonneg _).trans (hB t ht'))) (norm_nonneg _)
      rw [exp_le_exp]
      have : (-(n : ℂ) * (a + t * (b - a))).re = -n * (a + t * (b - a)).re := by simp
      rw [this]
      exact mul_le_mul_of_nonpos_left (hx t ht') (by simp)
  simpa using this

/-- **The rays of the Hankel contour.** Let `μ > 0`. There is a constant `K`, depending only on
`α` and `μ`, with the following property. Let `n ≥ 1`, `L > 0`, `Re d = μ`, `|Im d| = 1` and
`2 (1 + μ) / n ≤ δ'`, and let `F` satisfy `‖F w‖ ≤ c C ‖w‖^{-α}` at the points `w` of the ray from
`-1/n` to `-1/n + L d` with `‖w‖ < δ'` and `‖F w‖ ≤ B` at those with `‖w‖ ≥ δ'`. Then the
integral of `F(w) e^{-nw}` along the ray is at most
`c C K n^{α-1} + L (1 + μ) B e^{1 - n μ δ' / (2 (1 + μ))}`. -/
theorem exists_norm_segmentIntegral_ray_le (α : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ K, 0 ≤ K ∧ ∀ (F : ℂ → ℂ) (n : ℕ) (L c C B δ' : ℝ) (d : ℂ), 0 < n → 0 < L → 0 ≤ c →
      0 ≤ C → 0 ≤ B → d.re = μ → |d.im| = 1 → 2 * (1 + μ) / n ≤ δ' →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖-((1 / n : ℝ) : ℂ) + t * (L * d)‖ < δ' →
        ‖F (-((1 / n : ℝ) : ℂ) + t * (L * d))‖ ≤
          c * C * ‖-((1 / n : ℝ) : ℂ) + t * (L * d)‖ ^ (-α)) →
      (∀ t ∈ Icc (0 : ℝ) 1, δ' ≤ ‖-((1 / n : ℝ) : ℂ) + t * (L * d)‖ →
        ‖F (-((1 / n : ℝ) : ℂ) + t * (L * d))‖ ≤ B) →
      ‖segmentIntegral (fun w => F w * Complex.exp (-(n : ℂ) * w)) (-((1 / n : ℝ) : ℂ))
          (-((1 / n : ℝ) : ℂ) + L * d)‖ ≤
        c * C * K * (n : ℝ) ^ (α - 1) +
          L * (1 + μ) * B * exp (1 - n * μ * δ' / (2 * (1 + μ))) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_one_add_rpow_le_mul_exp α (b := μ / 2) (by positivity)
  refine ⟨2 * exp 1 * (1 + μ) * (2 + μ) ^ |α| * C₁ / μ, by positivity, ?_⟩
  intro F n L c C B δ' d hn hL hc hC hB hdre hdim hδ' hnear hfar
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set E := exp (1 - n * μ * δ' / (2 * (1 + μ))) with hE
  set A := ‖(L : ℂ) * d‖ * (c * C * (2 + μ) ^ |α| * (n : ℝ) ^ α * C₁ * exp 1) with hAdef
  set k := n * L * μ / 2 with hk
  have hk0 : 0 < k := by positivity
  have hd : ‖d‖ ≤ 1 + μ := by
    have := Complex.norm_le_abs_re_add_abs_im d
    rwa [hdre, hdim, abs_of_pos hμ, add_comm] at this
  have hLd : ‖(L : ℂ) * d‖ ≤ L * (1 + μ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
    exact mul_le_mul_of_nonneg_left hd hL.le
  rw [segmentIntegral_def, show -((1 / n : ℝ) : ℂ) + L * d - -((1 / n : ℝ) : ℂ) = L * d by ring]
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖(L : ℂ) * d * (F (-((1 / n : ℝ) : ℂ) + t * (L * d)) *
      Complex.exp (-(n : ℂ) * (-((1 / n : ℝ) : ℂ) + t * (L * d))))‖ ≤
        A * exp (-k * t) + ‖(L : ℂ) * d‖ * B * E := by
    intro t ht
    set w := -((1 / n : ℝ) : ℂ) + t * (L * d) with hw
    have ht0 : 0 ≤ t * L := mul_nonneg ht.1.le hL.le
    have hgeom := norm_neg_add_mul_mem (a := 1 / n) (τ := t * L) (by positivity) ht0 hμ.le hdre
      hdim
    rw [show -((1 / n : ℝ) : ℂ) + ((t * L : ℝ) : ℂ) * d = w by rw [hw]; push_cast; ring] at hgeom
    have hre : w.re = -(1 / n) + t * L * μ := by simp [hw, hdre]; ring
    have hexp : ‖Complex.exp (-(n : ℂ) * w)‖ = exp (1 - n * (t * L * μ)) := by
      rw [Complex.norm_exp]
      congr 1
      simp only [Complex.mul_re, Complex.neg_re, Complex.natCast_re, Complex.neg_im,
        Complex.natCast_im, neg_zero, zero_mul, sub_zero, hre]
      field_simp
      ring
    rw [norm_mul ((L : ℂ) * d), norm_mul (F w), hexp]
    have hA : 0 ≤ A * exp (-k * t) := by positivity
    by_cases hδw : ‖w‖ < δ'
    · have hrp := rpow_le_pow_abs_mul_rpow (x := ‖w‖) (y := 1 / n + t * L) (k := 2 + μ) (α := -α)
        (by positivity) (by linarith) hgeom.1
        (hgeom.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
      have hsplit : (1 / n + t * L) ^ (-α) = (n : ℝ) ^ α * (1 + n * (t * L)) ^ (-α) := by
        rw [show 1 / (n : ℝ) + t * L = (n : ℝ)⁻¹ * (1 + n * (t * L)) by field_simp,
          mul_rpow (by positivity) (by positivity), inv_rpow hn'.le, rpow_neg hn'.le, inv_inv]
      have hF : ‖F w‖ ≤ c * C * ((2 + μ) ^ |α| * ((n : ℝ) ^ α *
          (C₁ * exp (μ / 2 * (n * (t * L)))))) := by
        refine (hnear t (Ioc_subset_Icc_self ht) hδw).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [abs_neg, hsplit] at hrp
        refine hrp.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hC₁ _ (by positivity)) (by positivity)) (by positivity))
      have hexp2 : exp (μ / 2 * (n * (t * L))) * exp (1 - n * (t * L * μ)) =
          exp 1 * exp (-k * t) := by
        rw [← exp_add, ← exp_add, hk]
        ring_nf
      calc ‖(L : ℂ) * d‖ * (‖F w‖ * exp (1 - n * (t * L * μ)))
          ≤ ‖(L : ℂ) * d‖ * (c * C * ((2 + μ) ^ |α| * ((n : ℝ) ^ α *
              (C₁ * exp (μ / 2 * (n * (t * L)))))) * exp (1 - n * (t * L * μ))) := by gcongr
        _ = ‖(L : ℂ) * d‖ * (c * C * (2 + μ) ^ |α| * (n : ℝ) ^ α * C₁) *
              (exp (μ / 2 * (n * (t * L))) * exp (1 - n * (t * L * μ))) := by ring
        _ = A * exp (-k * t) := by rw [hexp2, hAdef]; ring
        _ ≤ A * exp (-k * t) + ‖(L : ℂ) * d‖ * B * E :=
          le_add_of_nonneg_right (by positivity)
    · have hδ'' : 2 * (1 + μ) ≤ δ' * n := by rwa [div_le_iff₀ hn'] at hδ'
      have h1 : δ' ≤ 2 * (1 + μ) * (t * L) := by
        have h3 : (1 + μ) * (1 / n) ≤ δ' / 2 := by
          rw [mul_one_div, div_le_iff₀ hn']
          linarith
        nlinarith [hgeom.2]
      have hexpE : exp (1 - n * (t * L * μ)) ≤ E := by
        rw [hE, exp_le_exp, sub_le_sub_iff_left, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ n * μ)
        nlinarith
      calc ‖(L : ℂ) * d‖ * (‖F w‖ * exp (1 - n * (t * L * μ)))
          ≤ ‖(L : ℂ) * d‖ * (B * E) := by
            gcongr
            · exact hfar t (Ioc_subset_Icc_self ht) (not_lt.1 hδw)
        _ ≤ A * exp (-k * t) + ‖(L : ℂ) * d‖ * B * E := by linarith
  have hint : IntervalIntegrable (fun t : ℝ => A * exp (-k * t) + ‖(L : ℂ) * d‖ * B * E)
      MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (MeasureTheory.ae_of_all _ hbound) hint).trans ?_
  rw [intervalIntegral.integral_add (by
      refine Continuous.intervalIntegrable ?_ _ _
      fun_prop) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul]
  have hI := integral_exp_neg_mul_le hk0
  have hA0 : 0 ≤ A := by positivity
  have h1 : A * ∫ t in (0 : ℝ)..1, exp (-k * t) ≤ A * (1 / k) :=
    mul_le_mul_of_nonneg_left hI hA0
  have h2 : ‖(L : ℂ) * d‖ * B * E ≤ L * (1 + μ) * B * E := by gcongr
  have h3 : A * (1 / k) ≤ c * C * (2 * exp 1 * (1 + μ) * (2 + μ) ^ |α| * C₁ / μ) *
      (n : ℝ) ^ (α - 1) := by
    rw [rpow_sub_one hn'.ne', hk]
    have : A ≤ L * (1 + μ) * (c * C * (2 + μ) ^ |α| * (n : ℝ) ^ α * C₁ * exp 1) :=
      mul_le_mul_of_nonneg_right hLd (by positivity)
    calc A * (1 / (n * L * μ / 2))
        ≤ L * (1 + μ) * (c * C * (2 + μ) ^ |α| * (n : ℝ) ^ α * C₁ * exp 1) *
            (1 / (n * L * μ / 2)) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by field_simp
  linarith

/-! ### The coefficient estimate -/

/-- **The sides of the Hankel contour.** Let `‖F w‖ ≤ B` at the points `w` with
`-1 ≤ Re w ≤ x₂` and `L ≤ |Im w| ≤ π`, and let `e^{-n x₀} ≤ e · e^{-ηn}` for `x₀ ≥ η - 1/n`. Then
the integrals of `F(w) e^{-nw}` along the horizontal segments between `v + μ L ± i L` and
`x₂ ± i L` are at most `(x₂ + 1) B e e^{-ηn}`, and those along the vertical segments between
`x₂ ± i L` and `x₂ ± πi` are at most `π B e e^{-ηn}`. -/
theorem norm_segmentIntegral_sides_le {F : ℂ → ℂ} (n : ℕ) {B η v μ L x₂ : ℝ} (hB0 : 0 ≤ B)
    (hL0 : 0 < L) (hLπ : L ≤ π) (hv1 : -1 ≤ v + μ * L) (hvμ : v + μ * L ≤ x₂)
    (hexpb : ∀ x₀ : ℝ, η - 1 / n ≤ x₀ → exp (-n * x₀) ≤ exp 1 * exp (-η * n))
    (hηv : η - 1 / n ≤ v + μ * L) (hηx : η - 1 / n ≤ x₂)
    (hKmem : ∀ w : ℂ, -1 ≤ w.re → w.re ≤ x₂ → L ≤ |w.im| → |w.im| ≤ π → ‖F w‖ ≤ B) :
    ‖segmentIntegral (fun w => F w * Complex.exp (-(n : ℂ) * w)) (v + μ * L + L * Complex.I)
        (x₂ + L * Complex.I)‖ ≤ (x₂ + 1) * B * (exp 1 * exp (-η * n)) ∧
    ‖segmentIntegral (fun w => F w * Complex.exp (-(n : ℂ) * w)) (x₂ - L * Complex.I)
        (v + μ * L - L * Complex.I)‖ ≤ (x₂ + 1) * B * (exp 1 * exp (-η * n)) ∧
    ‖segmentIntegral (fun w => F w * Complex.exp (-(n : ℂ) * w)) (x₂ + L * Complex.I)
        (x₂ + π * Complex.I)‖ ≤ π * B * (exp 1 * exp (-η * n)) ∧
    ‖segmentIntegral (fun w => F w * Complex.exp (-(n : ℂ) * w)) (x₂ - π * Complex.I)
        (x₂ - L * Complex.I)‖ ≤ π * B * (exp 1 * exp (-η * n)) := by
  have hpL : 0 ≤ π - L := by linarith
  have hd0 : 0 ≤ x₂ - (v + μ * L) := by linarith
  have hseg : ∀ a b : ℂ, ∀ x₀ ℓ : ℝ, ‖b - a‖ ≤ ℓ → η - 1 / n ≤ x₀ →
      (∀ t ∈ Icc (0 : ℝ) 1, -1 ≤ (a + t * (b - a)).re ∧ (a + t * (b - a)).re ≤ x₂ ∧
        L ≤ |(a + t * (b - a)).im| ∧ |(a + t * (b - a)).im| ≤ π ∧ x₀ ≤ (a + t * (b - a)).re) →
      ‖segmentIntegral (fun w => F w * Complex.exp (-(n : ℂ) * w)) a b‖ ≤
        ℓ * B * (exp 1 * exp (-η * n)) := by
    intro a b x₀ ℓ hℓ hx₀ hpts
    have := norm_segmentIntegral_le (F := F) n (a := a) (b := b)
      (B := B) (x₀ := x₀) (fun t ht => hKmem _ (hpts t ht).1 (hpts t ht).2.1 (hpts t ht).2.2.1
        (hpts t ht).2.2.2.1) fun t ht => (hpts t ht).2.2.2.2
    exact this.trans (mul_le_mul (mul_le_mul_of_nonneg_right hℓ hB0) (hexpb x₀ hx₀)
      (exp_pos _).le (mul_nonneg ((norm_nonneg _).trans hℓ) hB0))
  have hoP := hseg (x₂ + L * Complex.I) (x₂ + π * Complex.I) x₂ π (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp [abs_of_nonneg hpL, hL0.le]) hηx fun t ht => by
    have h1 : 0 ≤ t * (π - L) := mul_nonneg ht.1 hpL
    have h2 : t * (π - L) ≤ π - L := mul_le_of_le_one_left hpL ht.2
    have him : ((x₂ : ℂ) + L * Complex.I + t * (x₂ + π * Complex.I - (x₂ + L * Complex.I))).im
        = L + t * (π - L) := by simp
    have hre : ((x₂ : ℂ) + L * Complex.I + t * (x₂ + π * Complex.I - (x₂ + L * Complex.I))).re
        = x₂ := by simp
    rw [him, hre, abs_of_nonneg (by linarith)]
    exact ⟨by linarith, le_rfl, by linarith, by linarith, le_rfl⟩
  have hoM := hseg (x₂ - π * Complex.I) (x₂ - L * Complex.I) x₂ π (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp [abs_of_nonneg hpL, hL0.le]) hηx fun t ht => by
    have h1 : 0 ≤ t * (π - L) := mul_nonneg ht.1 hpL
    have h2 : t * (π - L) ≤ π - L := mul_le_of_le_one_left hpL ht.2
    have him : ((x₂ : ℂ) - π * Complex.I + t * (x₂ - L * Complex.I - (x₂ - π * Complex.I))).im
        = -π + t * (π - L) := by simp
    have hre : ((x₂ : ℂ) - π * Complex.I + t * (x₂ - L * Complex.I - (x₂ - π * Complex.I))).re
        = x₂ := by simp
    rw [him, hre, abs_of_neg (by linarith)]
    exact ⟨by linarith, le_rfl, by linarith, by linarith, le_rfl⟩
  have hcP := hseg (v + μ * L + L * Complex.I) (x₂ + L * Complex.I) (v + μ * L) (x₂ + 1) (by
      rw [show (x₂ : ℂ) + L * Complex.I - (v + μ * L + L * Complex.I) =
        ((x₂ - (v + μ * L) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg hd0]
      linarith
      ) hηv fun t ht => by
    have h1 : 0 ≤ t * (x₂ - (v + μ * L)) := mul_nonneg ht.1 hd0
    have h2 : t * (x₂ - (v + μ * L)) ≤ x₂ - (v + μ * L) := mul_le_of_le_one_left hd0 ht.2
    have him : ((v : ℂ) + μ * L + L * Complex.I +
        t * (x₂ + L * Complex.I - (v + μ * L + L * Complex.I))).im = L := by simp
    have hre : ((v : ℂ) + μ * L + L * Complex.I +
        t * (x₂ + L * Complex.I - (v + μ * L + L * Complex.I))).re =
          v + μ * L + t * (x₂ - (v + μ * L)) := by simp
    rw [him, hre, abs_of_pos hL0]
    exact ⟨by linarith, by linarith, le_rfl, hLπ, by linarith⟩
  have hcM := hseg (x₂ - L * Complex.I) (v + μ * L - L * Complex.I) (v + μ * L) (x₂ + 1) (by
      rw [show (v : ℂ) + μ * L - L * Complex.I - (x₂ - L * Complex.I) =
        ((-(x₂ - (v + μ * L)) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, norm_neg,
        Real.norm_of_nonneg hd0]
      linarith
      ) hηv fun t ht => by
    have h1 : 0 ≤ t * (x₂ - (v + μ * L)) := mul_nonneg ht.1 hd0
    have h2 : t * (x₂ - (v + μ * L)) ≤ x₂ - (v + μ * L) := mul_le_of_le_one_left hd0 ht.2
    have him : ((x₂ : ℂ) - L * Complex.I +
        t * (v + μ * L - L * Complex.I - (x₂ - L * Complex.I))).im = -L := by simp
    have hre : ((x₂ : ℂ) - L * Complex.I +
        t * (v + μ * L - L * Complex.I - (x₂ - L * Complex.I))).re =
          x₂ - t * (x₂ - (v + μ * L)) := by simp; ring
    rw [him, hre, abs_neg, abs_of_pos hL0]
    exact ⟨by linarith, by linarith, le_rfl, hLπ, by linarith⟩
  exact ⟨hcP, hcM, hoP, hoM⟩


/-- `‖a - b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖`. -/
theorem norm_sub_add_add_add_add_le (a b c d e f : ℂ) :
    ‖a - b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  have h1 := norm_add_le (a - b + c + d + e) f
  have h2 := norm_add_le (a - b + c + d) e
  have h3 := norm_add_le (a - b + c) d
  have h4 := norm_add_le (a - b) c
  have h5 := norm_sub_le a b
  linarith

/-- The real and imaginary parts and a lower bound for the norm of the point
`-1/n + t L d` of a ray with `Re d = μ ≥ 0` and `|Im d| = 1`. -/
theorem ray_point_props {n : ℕ} (hn : (0 : ℝ) < n) {L μ t : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ)
    (ht : t ∈ Icc (0 : ℝ) 1) {d : ℂ} (hdre : d.re = μ) (hdim : |d.im| = 1) :
    (-((1 / n : ℝ) : ℂ) + t * (L * d)).re = -(1 / n) + t * L * μ ∧
      |(-((1 / n : ℝ) : ℂ) + t * (L * d)).im| = t * L ∧
      1 / n + t * L ≤ (2 + μ) * ‖-((1 / n : ℝ) : ℂ) + t * (L * d)‖ := by
  have ht0 : 0 ≤ t * L := mul_nonneg ht.1 hL.le
  refine ⟨by simp [hdre]; ring, by simp [abs_mul, hdim, abs_of_nonneg ht.1,
    abs_of_pos hL], ?_⟩
  have := (norm_neg_add_mul_mem (a := 1 / n) (τ := t * L) (by positivity) ht0 hμ hdre hdim).1
  convert this using 3
  push_cast
  ring

/-- **Coefficient estimate behind the transfer theorems.** Let `R > 1`, `0 < φ < π / 2` and `α`
real. There is a constant `K`, depending only on `φ`, `R` and `α`, with the following property.
If `f` is analytic in the `Δ`-domain `Δ(φ, R)` with power series `p` at `0`, and
`‖f z‖ ≤ c ‖1 - z‖^{-α}` for `z ∈ Δ(φ, R)` with `‖z - 1‖ < δ`, then
`‖[zⁿ] f‖ ≤ c K n^{α-1} + A e^{-ηn}` for all large `n`, for some `A` and `η > 0`. -/
theorem exists_norm_coeff_le {φ R : ℝ} (hR : 1 < R) (hφ : 0 < φ) (hφ' : φ < π / 2) (α : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ), HasFPowerSeriesAt f p 0 →
      DifferentiableOn ℂ f (deltaDomain φ R) → ∀ c δ : ℝ, 0 ≤ c → 0 < δ →
      (∀ z ∈ deltaDomain φ R, ‖z - 1‖ < δ → ‖f z‖ ≤ c * ‖1 - z‖ ^ (-α)) →
      ∃ A η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
        ‖p.coeff n‖ ≤ c * K * (n : ℝ) ^ (α - 1) + A * exp (-η * n) := by
  have hπ := pi_pos
  have hφπ : φ < π := by linarith
  have hsin : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ hφπ
  have hcos : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, hφ'⟩
  set m := cos φ / sin φ with hm
  have hm0 : 0 < m := div_pos hcos hsin
  -- `x < m |y|` places `e^{x + iy}` in the `Δ`-domain
  have hcrit : ∀ w : ℂ, |w.im| ≤ π → exp w.re < R → w.re < m * |w.im| →
      Complex.exp w ∈ deltaDomain φ R := fun w h1 h2 h3 => by
    refine exp_mem_deltaDomain hφ hφ' h1 h2 ?_
    rw [hm, div_mul_eq_mul_div, lt_div_iff₀ hsin] at h3
    linarith
  set μ := m / 3 with hμ
  have hμ0 : 0 < μ := by positivity
  have hlogR : 0 < log R := log_pos hR
  set L := min (1 / (4 * (1 + μ))) (log R / m) with hL
  have hL0 : 0 < L := lt_min (by positivity) (by positivity)
  have hL1 : L * (1 + μ) ≤ 1 / 4 := by
    have := min_le_left (1 / (4 * (1 + μ))) (log R / m)
    rw [← hL, le_div_iff₀ (by positivity)] at this
    linarith
  have hLm : L * m ≤ log R := by
    have := min_le_right (1 / (4 * (1 + μ))) (log R / m)
    rwa [← hL, le_div_iff₀ hm0] at this
  have hLπ : L ≤ π := by nlinarith [Real.two_le_pi]
  set x₂ := L * m / 2 with hx₂
  have hx₂0 : 0 < x₂ := by positivity
  have hx₂R : exp x₂ < R := by
    rw [← exp_log (by linarith : 0 < R), exp_lt_exp]
    linarith
  obtain ⟨K₀, hK₀, hray⟩ := exists_norm_segmentIntegral_ray_le α hμ0
  refine ⟨2 * 2 ^ |α| * K₀ / (2 * π), by positivity, ?_⟩
  intro f p hp hf c δ hc hδ hbound
  have hΔ := isOpen_deltaDomain hφ hφπ R
  set δ' := min (min L (δ / 2)) (1 / 2)
  have hδ'0 : 0 < δ' := lt_min (lt_min hL0 (by positivity)) (by norm_num)
  have hδ'L : δ' ≤ L := (min_le_left _ _).trans (min_le_left _ _)
  have hδ'δ : δ' ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ'h : δ' ≤ 1 / 2 := min_le_right _ _
  -- the bound away from the singularity
  set Kset := {w : ℂ | -1 ≤ w.re ∧ w.re ≤ x₂ ∧ |w.im| ≤ π ∧ w.re ≤ 2 * μ * |w.im| ∧
    δ' ≤ ‖w‖}
  have hKΔ : ∀ w ∈ Kset, Complex.exp w ∈ deltaDomain φ R := by
    rintro w ⟨-, h2, h3, h4, h5⟩
    refine hcrit w h3 (lt_of_le_of_lt (exp_le_exp.2 h2) hx₂R) ?_
    rcases (abs_nonneg w.im).eq_or_lt with h | h
    · have hn := Complex.norm_le_abs_re_add_abs_im w
      rw [← h] at h4 hn ⊢
      rw [mul_zero] at h4 ⊢
      rw [abs_of_nonpos h4] at hn
      linarith
    · nlinarith
  have hKc : IsCompact Kset := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine (isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le (Complex.continuous_im.abs) continuous_const).inter
        ((isClosed_le Complex.continuous_re (continuous_const.mul Complex.continuous_im.abs)).inter
        (isClosed_le continuous_const continuous_norm))))
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + x₂ + π)).subset ?_
      rintro w ⟨h1, h2, h3, -, -⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
      have : |w.re| ≤ 1 + x₂ := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
  obtain ⟨B₀, hB₀⟩ := hKc.exists_bound_of_continuousOn (f := fun w => f (Complex.exp w))
    (hf.continuousOn.comp Complex.continuous_exp.continuousOn hKΔ)
  set B := max B₀ 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hBK : ∀ w ∈ Kset, ‖f (Complex.exp w)‖ ≤ B := fun w hw => (hB₀ w hw).trans (le_max_left _ _)
  have hKmem : ∀ w : ℂ, -1 ≤ w.re → w.re ≤ x₂ → L ≤ |w.im| → |w.im| ≤ π →
      ‖f (Complex.exp w)‖ ≤ B := fun w h1 h2 h3 h4 =>
    hBK w ⟨h1, h2, h4, by nlinarith, hδ'L.trans (h3.trans (Complex.abs_im_le_norm w))⟩
  -- the exponential rate
  set η := min x₂ (min (μ * L) (μ * δ' / (2 * (1 + μ))))
  have hη0 : 0 < η := lt_min hx₂0 (lt_min (by positivity) (by positivity))
  have hηx : η ≤ x₂ := min_le_left _ _
  have hημ : η ≤ μ * L := (min_le_right _ _).trans (min_le_left _ _)
  have hηδ : η ≤ μ * δ' / (2 * (1 + μ)) := (min_le_right _ _).trans (min_le_right _ _)
  set A' := 2 * (L * (1 + μ) * B * exp 1) + 2 * ((x₂ + 1) * B * exp 1) + 2 * (π * B * exp 1)
    with hA'
  refine ⟨A' / (2 * π), η, hη0, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ⌈2 * (1 + μ) / δ'⌉₊] with n hn2 hnδ
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn' : (0 : ℝ) < n := by linarith
  have hn0 : 0 < n := by omega
  have hδn : 2 * (1 + μ) / n ≤ δ' := by
    have := (Nat.le_ceil (2 * (1 + μ) / δ')).trans (Nat.cast_le.2 hnδ)
    rw [div_le_iff₀ hδ'0] at this
    rw [div_le_iff₀ hn']
    linarith
  have h1n : 1 / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn' two_pos]
    linarith
  have h1n0 : 0 < 1 / (n : ℝ) := by positivity
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = -(1 / n) := ⟨_, rfl⟩
  have hμm : μ ≤ m := by linarith
  have hμL : μ * L = L * m / 3 := by rw [hμ]; ring
  set h : ℂ → ℂ := fun w => f (Complex.exp w) * Complex.exp (-(n : ℂ) * w)
  have hcauchy := two_pi_I_mul_coeff_eq_segmentIntegral hp
    (hf.mono (ball_subset_deltaDomain hR.le hφ')) (s := -1) (by norm_num) n
  have hdecomp := segmentIntegral_eq_hankel (h := h)
    (fun w => exp_add_two_pi_mul_I_mul_exp f n w) (s := -1) (v := v) (μ := μ) (L := L)
    (x₂ := x₂) (by linarith) hμ0.le hL0 hLπ (by linarith) (fun w _ h2 h3 h4 => by
      have hmem : Complex.exp w ∈ deltaDomain φ R := by
        refine hcrit w h3 (lt_of_le_of_lt (exp_le_exp.2 h2) hx₂R) ?_
        rcases h4 with h4 | h4
        · have := mul_le_mul_of_nonneg_right hμm (abs_nonneg w.im)
          linarith
        · have := mul_le_mul_of_nonneg_left h4 hm0.le
          linarith
      exact ((hf.differentiableAt (hΔ.mem_nhds hmem)).comp w
        Complex.differentiableAt_exp).mul
        (Complex.differentiable_exp.differentiableAt.comp w
          ((differentiableAt_const _).mul differentiableAt_id)))
  -- the rays
  have hrayb : ∀ d : ℂ, d.re = μ → |d.im| = 1 →
      ‖segmentIntegral h (-((1 / n : ℝ) : ℂ)) (-((1 / n : ℝ) : ℂ) + L * d)‖ ≤
        c * 2 ^ |α| * K₀ * (n : ℝ) ^ (α - 1) + L * (1 + μ) * B * (exp 1 * exp (-η * n)) := by
    intro d hdre hdim
    have hgeo : ∀ t ∈ Icc (0 : ℝ) 1, _ := fun t ht =>
      ray_point_props (n := n) hn' hL0 hμ0.le ht hdre hdim
    have hb := hray (fun w => f (Complex.exp w)) n L c (2 ^ |α|) B δ' d hn0 hL0 hc
      (by positivity) hB0 hdre hdim hδn ?_ ?_
    · refine hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      rw [← exp_add, exp_le_exp]
      have := mul_le_mul_of_nonneg_left hηδ hn'.le
      have e : n * (μ * δ' / (2 * (1 + μ))) = n * μ * δ' / (2 * (1 + μ)) := by ring
      linarith
    · intro t ht hw
      obtain ⟨hre, him, hlow⟩ := hgeo t ht
      set w := -((1 / n : ℝ) : ℂ) + t * (L * d)
      have hwpos : 0 < ‖w‖ := pos_of_mul_pos_right (lt_of_lt_of_le
        (add_pos_of_pos_of_nonneg h1n0 (mul_nonneg ht.1 hL0.le)) hlow) (by positivity)
      have htL : t * L ≤ L := mul_le_of_le_one_left hL0.le ht.2
      have hmem : Complex.exp w ∈ deltaDomain φ R := by
        refine hcrit w (by rw [him]; linarith) (lt_of_le_of_lt (exp_le_exp.2 ?_) hx₂R) ?_
        · rw [hre]
          linarith [mul_le_mul_of_nonneg_right htL hμ0.le]
        · rw [hre, him]
          linarith [mul_le_mul_of_nonneg_left hμm (mul_nonneg ht.1 hL0.le)]
      have hwh : ‖w‖ ≤ 1 / 2 := by linarith
      obtain ⟨he1, he2⟩ := norm_exp_sub_one_mem hwh
      have hclose : ‖Complex.exp w - 1‖ < δ := by linarith
      have hbd := hbound _ hmem hclose
      have hrp := rpow_le_pow_abs_mul_rpow (x := ‖1 - Complex.exp w‖) (y := ‖w‖) (k := 2)
        (α := -α) hwpos (by norm_num) (by rw [norm_sub_rev]; linarith)
        (by rw [norm_sub_rev]; linarith)
      rw [abs_neg] at hrp
      calc ‖f (Complex.exp w)‖ ≤ c * ‖1 - Complex.exp w‖ ^ (-α) := hbd
        _ ≤ c * (2 ^ |α| * ‖w‖ ^ (-α)) := mul_le_mul_of_nonneg_left hrp hc
        _ = c * 2 ^ |α| * ‖w‖ ^ (-α) := by ring
    · intro t ht hw
      obtain ⟨hre, him, -⟩ := hgeo t ht
      have htL : t * L ≤ L := mul_le_of_le_one_left hL0.le ht.2
      refine hBK _ ⟨?_, ?_, ?_, ?_, hw⟩
      · rw [hre]
        linarith [mul_nonneg (mul_nonneg ht.1 hL0.le) hμ0.le]
      · rw [hre]
        linarith [mul_le_mul_of_nonneg_right htL hμ0.le]
      · rw [him]
        linarith
      · rw [hre, him]
        linarith [mul_nonneg (mul_nonneg ht.1 hL0.le) hμ0.le]
  have erP : segmentIntegral h v (v + μ * L + L * Complex.I) =
      segmentIntegral h (-((1 / n : ℝ) : ℂ)) (-((1 / n : ℝ) : ℂ) + L * (μ + Complex.I)) := by
    rw [hv]
    congr 1 <;> push_cast <;> ring
  have erM : segmentIntegral h v (v + μ * L - L * Complex.I) =
      segmentIntegral h (-((1 / n : ℝ) : ℂ)) (-((1 / n : ℝ) : ℂ) + L * (μ - Complex.I)) := by
    rw [hv]
    congr 1 <;> push_cast <;> ring
  have hRP := hrayb (μ + Complex.I) (by simp) (by simp)
  have hRM := hrayb (μ - Complex.I) (by simp) (by simp)
  -- the segments away from the singularity
  have hexpb : ∀ x₀ : ℝ, η - 1 / n ≤ x₀ → exp (-n * x₀) ≤ exp 1 * exp (-η * n) := by
    intro x₀ hx₀
    rw [← exp_add, exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left hx₀ hn'.le
    have h2 : (n : ℝ) * (1 / n) = 1 := by field_simp
    rw [mul_sub, h2] at h1
    linarith
  have hvμ : v + μ * L ≤ x₂ := by linarith
  have hv1 : -1 ≤ v + μ * L := by
    have : 0 ≤ μ * L := by positivity
    linarith
  obtain ⟨hcP, hcM, hoP, hoM⟩ := norm_segmentIntegral_sides_le (F := fun w => f (Complex.exp w))
    n hB0 hL0 hLπ hv1 hvμ hexpb (by linarith [hημ]) (by linarith [hηx]) hKmem
  -- assembling the estimate
  have hmain : 2 * π * ‖p.coeff n‖ ≤ 2 * (c * 2 ^ |α| * K₀ * (n : ℝ) ^ (α - 1)) +
      A' * exp (-η * n) := by
    have hn2π : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
      simp [abs_of_pos hπ]
    rw [← hn2π, ← norm_mul, hcauchy, hdecomp, erP, erM]
    refine (norm_sub_add_add_add_add_le _ _ _ _ _ _).trans ?_
    rw [hA']
    linarith
  rw [show c * (2 * 2 ^ |α| * K₀ / (2 * π)) * (n : ℝ) ^ (α - 1) + A' / (2 * π) * exp (-η * n) =
    (2 * (c * 2 ^ |α| * K₀ * (n : ℝ) ^ (α - 1)) + A' * exp (-η * n)) / (2 * π) by ring,
    le_div_iff₀ (by positivity)]
  linarith


/-! ### The transfer theorems -/

/-- A bound `f = O((1 - z)^{-α})` with constant `c` as `z → 1` in the `Δ`-domain holds on
`{z ∈ Δ | ‖z - 1‖ < δ}` for some `δ > 0`. -/
theorem exists_bound_near_one {f : ℂ → ℂ} {φ R α c : ℝ}
    (h : IsBigOWith c (𝓝[deltaDomain φ R] 1) f fun z => (1 - z) ^ (-(α : ℂ))) :
    ∃ δ > 0, ∀ z ∈ deltaDomain φ R, ‖z - 1‖ < δ → ‖f z‖ ≤ c * ‖1 - z‖ ^ (-α) := by
  rw [isBigOWith_iff, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, hδ'⟩ := h
  refine ⟨δ, hδ, fun z hz hz1 => ?_⟩
  have := hδ' (by rwa [dist_eq_norm]) hz
  rwa [show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real] at this

/-- `e^{-ηn} = o(n^b)` for `η > 0`. -/
theorem isLittleO_exp_neg_mul_natCast {η : ℝ} (hη : 0 < η) (b : ℝ) :
    (fun n : ℕ => exp (-η * n)) =o[atTop] fun n : ℕ => (n : ℝ) ^ b :=
  (isLittleO_exp_neg_mul_rpow_atTop hη b).comp_tendsto tendsto_natCast_atTop_atTop

/-- **Big-O transfer.** Let `R > 1`, `0 < φ < π / 2` and `α` real, and let `f` be analytic in the
`Δ`-domain `Δ(φ, R)` with power series `p` at `0`. If `f(z) = O((1 - z)^{-α})` as `z → 1` in
`Δ(φ, R)`, then `[zⁿ] f = O(n^{α-1})`. -/
theorem isBigO_coeff_of_isBigO_one_sub_cpow {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {φ R : ℝ} (hR : 1 < R) (hφ : 0 < φ) (hφ' : φ < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain φ R)) (α : ℝ)
    (h : f =O[𝓝[deltaDomain φ R] 1] fun z => (1 - z) ^ (-(α : ℂ))) :
    (fun n : ℕ => p.coeff n) =O[atTop] fun n : ℕ => (n : ℝ) ^ (α - 1) := by
  obtain ⟨K, -, hK⟩ := exists_norm_coeff_le hR hφ hφ' α
  obtain ⟨c, hc0, hc⟩ := h.exists_nonneg
  obtain ⟨δ, hδ, hb⟩ := exists_bound_near_one hc
  obtain ⟨A, η, hη, hev⟩ := hK f p hp hf c δ hc0 hδ hb
  have hsum := ((isBigO_refl (fun n : ℕ => (n : ℝ) ^ (α - 1)) atTop).const_mul_left
    (c * K)).add ((isLittleO_exp_neg_mul_natCast hη (α - 1)).isBigO.const_mul_left A)
  refine IsBigO.trans ?_ hsum
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hev] with n hn
  rw [one_mul]
  exact hn.trans (Real.le_norm_self _)

/-- **Little-o transfer.** Let `R > 1`, `0 < φ < π / 2` and `α` real, and let `f` be analytic in
the `Δ`-domain `Δ(φ, R)` with power series `p` at `0`. If `f(z) = o((1 - z)^{-α})` as `z → 1` in
`Δ(φ, R)`, then `[zⁿ] f = o(n^{α-1})`. -/
theorem isLittleO_coeff_of_isLittleO_one_sub_cpow {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p 0) {φ R : ℝ} (hR : 1 < R)
    (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) (hf : DifferentiableOn ℂ f (deltaDomain φ R)) (α : ℝ)
    (h : f =o[𝓝[deltaDomain φ R] 1] fun z => (1 - z) ^ (-(α : ℂ))) :
    (fun n : ℕ => p.coeff n) =o[atTop] fun n : ℕ => (n : ℝ) ^ (α - 1) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_coeff_le hR hφ hφ' α
  rw [isLittleO_iff]
  intro ε hε
  set c := ε / (2 * (K + 1)) with hcdef
  have hc0 : 0 < c := by positivity
  have hcK : c * K ≤ ε / 2 := by
    rw [hcdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  obtain ⟨δ, hδ, hb⟩ := exists_bound_near_one (h.def' hc0)
  obtain ⟨A, η, hη, hev⟩ := hK f p hp hf c δ hc0.le hδ hb
  have hE := ((isLittleO_exp_neg_mul_natCast hη (α - 1)).const_mul_left A).def
    (half_pos hε)
  filter_upwards [hev, hE] with n hn hEn
  have hpos : 0 ≤ (n : ℝ) ^ (α - 1) := rpow_nonneg (Nat.cast_nonneg n) _
  rw [Real.norm_of_nonneg hpos] at hEn ⊢
  have h1 : A * exp (-η * n) ≤ ‖A * exp (-η * n)‖ := Real.le_norm_self _
  nlinarith

/-- **`∼`-transfer.** Let `R > 1`, `0 < φ < π / 2` and `α` real with `α ∉ {0, -1, -2, …}`, and
let `f` be analytic in the `Δ`-domain `Δ(φ, R)` with power series `p` at `0`. If
`f(z) ∼ (1 - z)^{-α}` as `z → 1` in `Δ(φ, R)`, then `[zⁿ] f ∼ n^{α-1} / Γ(α)`. -/
theorem isEquivalent_coeff_of_isEquivalent_one_sub_cpow {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p 0) {φ R : ℝ} (hR : 1 < R)
    (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) (hf : DifferentiableOn ℂ f (deltaDomain φ R)) {α : ℝ}
    (hα : ∀ m : ℕ, α ≠ -m) (h : f ~[𝓝[deltaDomain φ R] 1] fun z => (1 - z) ^ (-(α : ℂ))) :
    (fun n : ℕ => p.coeff n) ~[atTop]
      fun n : ℕ => (n : ℂ) ^ ((α : ℂ) - 1) / Complex.Gamma α := by
  have hα' : ∀ m : ℕ, (α : ℂ) ≠ -m := fun m h => hα m (by exact_mod_cast h)
  have hΓ : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero hα'
  -- the standard function `(1 - z)^{-α}` and its coefficients
  have hg : HasFPowerSeriesAt (fun z : ℂ => (1 - z) ^ (-(α : ℂ)))
      (FormalMultilinearSeries.ofScalars ℂ fun n => Ring.choose ((α : ℂ) + n - 1) n) 0 := by
    refine (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero
      (α : ℂ)).hasFPowerSeriesAt.congr (Eventually.of_forall fun z => ?_)
    simp only [Complex.cpow_neg, one_div]
  have hgd : DifferentiableOn ℂ (fun z : ℂ => (1 - z) ^ (-(α : ℂ))) (deltaDomain φ R) :=
    fun z hz => ((differentiableAt_const _).sub differentiableAt_id).cpow_const
      (one_sub_mem_slitPlane_of_mem_deltaDomain hφ hz) |>.differentiableWithinAt
  have ho := isLittleO_coeff_of_isLittleO_one_sub_cpow (hp.sub hg) hR hφ hφ' (hf.sub hgd) α
    h.isLittleO
  have hcoeff : ∀ n : ℕ, (p - FormalMultilinearSeries.ofScalars ℂ
      fun n => Ring.choose ((α : ℂ) + n - 1) n).coeff n =
      p.coeff n - Ring.choose ((α : ℂ) + n - 1) n := by
    intro n
    rw [← FormalMultilinearSeries.coeff_ofScalars (p := fun n => Ring.choose ((α : ℂ) + n - 1) n)]
    rfl
  simp only [hcoeff] at ho
  have hv : (fun n : ℕ => (n : ℝ) ^ (α - 1)) =O[atTop]
      fun n : ℕ => (n : ℂ) ^ ((α : ℂ) - 1) / Complex.Gamma α := by
    refine IsBigO.of_bound ‖Complex.Gamma α‖ ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [norm_div, Complex.norm_natCast_cpow_of_pos hn, Real.norm_of_nonneg (by positivity)]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    rw [mul_div_cancel₀ _ (norm_ne_zero_iff.2 hΓ)]
  have := (isEquivalent_choose_add_sub_one hα').add_isLittleO (ho.trans_isBigO hv)
  refine this.congr_left (Eventually.of_forall fun n => ?_)
  simp only [Pi.add_apply]
  ring

end COMB
