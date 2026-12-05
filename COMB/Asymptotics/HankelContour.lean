/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Asymptotics.SingularityAnalysis
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Hankel-type contours for singularity analysis

The transfer theorems of singularity analysis evaluate the Cauchy coefficient integral
`[zⁿ] f = (2πi)⁻¹ ∮ f(z) z^{-n-1} dz` along a contour that leaves the unit disc everywhere except
near the singularity `1`. This file works in logarithmic coordinates `z = e^w`, where the Cauchy
circle `|z| = eˢ` becomes the vertical segment from `s - πi` to `s + πi`, the integrand becomes
the `2πi`-periodic function `f(e^w) e^{-nw}`, and the `Δ`-domain contains the image of the
region `x sin φ < |y| cos φ` of the strip `|y| ≤ π`. The contour is deformed by Cauchy's
theorem on five convex polygons (the primitive on a convex set comes from Mathlib's
`Convex.exists_forall_hasDerivWithinAt`) into a Hankel-type contour: two rays from `v` near `0`,
two horizontal segments and two vertical segments on the line `Re w = x₂ > 0`.

## Main definitions

* `COMB.segmentIntegral h a b`: the integral `∫₀¹ (b - a) h(a + t (b - a)) dt` of `h` along the
  oriented segment `[a, b]`.

## Main results

* `COMB.lt_abs_arg_iff`, `COMB.deltaDomain_eq`, `COMB.isOpen_deltaDomain`: the `Δ`-domain by
  inequalities; it is open.
* `COMB.exp_mem_deltaDomain`: the exponential map into the `Δ`-domain.
* `COMB.exists_segmentIntegral_eq_sub`: Cauchy's theorem on convex sets.
* `COMB.two_pi_I_mul_coeff_eq_segmentIntegral`: Cauchy's coefficient formula in logarithmic
  coordinates.
* `COMB.segmentIntegral_eq_hankel`: the deformation to the Hankel-type contour.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Theorem VI.3, p. 390, and its proof.
-/

public section

open Filter Asymptotics Topology Set Real

namespace COMB

/-- For `0 < φ < π`, a complex number `u` satisfies `φ < |arg u|` if and only if
`Re u · sin φ < |Im u| · cos φ`. -/
theorem lt_abs_arg_iff {φ : ℝ} (hφ : 0 < φ) (hφ' : φ < π) {u : ℂ} :
    φ < |Complex.arg u| ↔ u.re * sin φ < |u.im| * cos φ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [hφ.le]
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  set ψ := Complex.arg u with hψ
  have hre : u.re = ‖u‖ * cos |ψ| := by rw [cos_abs, Complex.norm_mul_cos_arg]
  have him : |u.im| = ‖u‖ * sin |ψ| := by
    rw [← Complex.norm_mul_sin_arg, abs_mul, abs_of_pos hn, ← hψ]
    rcases le_total 0 ψ with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h (Complex.arg_le_pi u))]
    · rw [abs_of_nonpos h, abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le h
        (Complex.neg_pi_lt_arg u).le), sin_neg]
  have key : u.re * sin φ < |u.im| * cos φ ↔ 0 < sin (|ψ| - φ) := by
    rw [hre, him, sin_sub]
    constructor <;> intro h <;> nlinarith
  rw [key]
  have h1 : |ψ| ≤ π := Complex.abs_arg_le_pi u
  constructor
  · intro h
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [abs_nonneg ψ])
  · intro h
    by_contra h'
    exact (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [abs_nonneg ψ])).not_gt h

/-- For `0 < φ < π`, the `Δ`-domain is `{z | |z| < R, Re (z - 1) · sin φ < |Im z| · cos φ}`. -/
theorem deltaDomain_eq {φ : ℝ} (hφ : 0 < φ) (hφ' : φ < π) (R : ℝ) :
    deltaDomain φ R = {z | ‖z‖ < R ∧ (z - 1).re * sin φ < |z.im| * cos φ} := by
  ext z
  have him : (z - 1).im = z.im := by simp
  rw [mem_deltaDomain, Set.mem_ofPred_eq, ← him, ← lt_abs_arg_iff hφ hφ']
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · refine fun h => ⟨h.1, fun h1 => ?_, h.2⟩
    rw [h1, sub_self, Complex.arg_zero, abs_zero] at h
    exact h.2.not_gt hφ

/-- For `0 < φ < π`, the `Δ`-domain is open. -/
theorem isOpen_deltaDomain {φ : ℝ} (hφ : 0 < φ) (hφ' : φ < π) (R : ℝ) :
    IsOpen (deltaDomain φ R) := by
  rw [deltaDomain_eq hφ hφ']
  exact (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt ((Complex.continuous_re.comp (continuous_id.sub continuous_const)).mul
      continuous_const) ((Complex.continuous_im.abs).mul continuous_const))

/-- For `|y| ≤ π`, `|sin y| = sin |y|`. -/
theorem abs_sin_eq_sin_abs {y : ℝ} (hy : |y| ≤ π) : |sin y| = sin |y| := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hy ⊢
    exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h hy)
  · rw [abs_of_nonpos h] at hy ⊢
    rw [sin_neg, abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith))]

/-- For `0 < φ < π` and `0 ≤ t ≤ φ`, `exp (t cot φ) sin (φ - t) ≤ sin φ`: the function
`t ↦ exp (t cot φ) sin (φ - t)` has derivative `-exp (t cot φ) sin t / sin φ ≤ 0`. -/
theorem exp_mul_cot_mul_sin_sub_le {φ t : ℝ} (hφ : 0 < φ) (hφ' : φ < π) (ht : 0 ≤ t)
    (htφ : t ≤ φ) : exp (t * (cos φ / sin φ)) * sin (φ - t) ≤ sin φ := by
  set m := cos φ / sin φ with hm
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ hφ'
  set F : ℝ → ℝ := fun x => exp (x * m) * sin (φ - x) with hF
  have hd : ∀ x, HasDerivAt F (exp (x * m) * (m * sin (φ - x) - cos (φ - x))) x := by
    intro x
    have h1 := ((hasDerivAt_id x).mul_const m).exp
    have h2 := ((hasDerivAt_id x).const_sub φ).sin
    have h3 := h1.fun_mul h2
    simp only [id] at h3
    convert h3 using 1
    ring
  have hanti : AntitoneOn F (Icc 0 φ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 φ)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
      fun x hx => ?_
    rw [interior_Icc] at hx
    have e : sin (φ - x - φ) = sin (φ - x) * cos φ - cos (φ - x) * sin φ := sin_sub _ _
    rw [show φ - x - φ = -x by ring, sin_neg] at e
    have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2])
    have key : sin φ * (m * sin (φ - x) - cos (φ - x)) = -sin x := by
      rw [mul_sub, ← mul_assoc, hm, mul_div_cancel₀ _ hs.ne']
      linarith
    have : m * sin (φ - x) - cos (φ - x) ≤ 0 := by
      by_contra h
      have := mul_pos hs (not_le.1 h)
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le this
  have := hanti ⟨le_rfl, hφ.le⟩ ⟨ht, htφ⟩ ht
  simpa [hF] using this

/-- **The exponential map into a `Δ`-domain.** Let `0 < φ < π / 2`. If `w = x + iy` satisfies
`|y| ≤ π`, `eˣ < R` and `x sin φ < |y| cos φ`, then `e^w` lies in the `Δ`-domain `Δ(φ, R)`. -/
theorem exp_mem_deltaDomain {φ R : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2) {w : ℂ}
    (hy : |w.im| ≤ π) (hR : exp w.re < R) (hw : w.re * sin φ < |w.im| * cos φ) :
    Complex.exp w ∈ deltaDomain φ R := by
  have hφπ : φ < π := by linarith [pi_pos]
  rw [deltaDomain_eq hφ hφπ]
  refine ⟨by rwa [Complex.norm_exp], ?_⟩
  set x := w.re
  set t := |w.im| with ht
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ hφπ
  rw [Complex.sub_re, Complex.exp_re, Complex.exp_im, Complex.one_re, abs_mul,
    abs_of_pos (exp_pos _), abs_sin_eq_sin_abs hy, ← cos_abs w.im, ← ht]
  suffices exp x * sin (φ - t) < sin φ by
    rw [sin_sub] at this
    nlinarith
  rcases le_or_gt φ t with h | h
  · have : sin (φ - t) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    nlinarith [exp_pos x]
  · have hx : x < t * (cos φ / sin φ) := by
      rw [← mul_div_assoc, lt_div_iff₀ hs]
      exact hw
    have hsin : 0 < sin (φ - t) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [abs_nonneg w.im])
    calc exp x * sin (φ - t) < exp (t * (cos φ / sin φ)) * sin (φ - t) :=
          mul_lt_mul_of_pos_right (exp_lt_exp.2 hx) hsin
      _ ≤ sin φ := exp_mul_cot_mul_sin_sub_le hφ hφπ (abs_nonneg _) h.le

/-! ### Integrals along segments -/

/-- The integral `∫_{[a, b]} h(w) dw = ∫₀¹ (b - a) h(a + t (b - a)) dt` of `h` along the oriented
segment from `a` to `b`. -/
noncomputable def segmentIntegral (h : ℂ → ℂ) (a b : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (b - a) * h (a + t * (b - a))

/-- The defining formula of `segmentIntegral`. -/
theorem segmentIntegral_def (h : ℂ → ℂ) (a b : ℂ) :
    segmentIntegral h a b = ∫ t in (0 : ℝ)..1, (b - a) * h (a + t * (b - a)) := by
  rw [segmentIntegral]

/-- The points `a + t (b - a)`, `0 ≤ t ≤ 1`, of the segment from `a` to `b` lie in every convex
set containing `a` and `b`. -/
theorem add_mul_sub_mem_of_convex {K : Set ℂ} (hK : Convex ℝ K) {a b : ℂ} (ha : a ∈ K)
    (hb : b ∈ K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : a + t * (b - a) ∈ K := by
  have := hK ha hb (sub_nonneg.2 ht.2) ht.1 (by ring)
  convert this using 1
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- **Cauchy's theorem on convex sets.** If `h` is complex differentiable on a convex set `K`,
then `h` has a primitive `G` on `K`, and the integral of `h` along every segment `[a, b]` in `K`
is `G b - G a`. -/
theorem exists_segmentIntegral_eq_sub {h : ℂ → ℂ} {K : Set ℂ} (hK : Convex ℝ K)
    (hh : DifferentiableOn ℂ h K) :
    ∃ G : ℂ → ℂ, ∀ a ∈ K, ∀ b ∈ K, segmentIntegral h a b = G b - G a := by
  obtain ⟨G, hG⟩ := hK.exists_forall_hasDerivWithinAt hh
  refine ⟨G, fun a ha b hb => ?_⟩
  set γ : ℝ → ℂ := fun t => a + t * (b - a) with hγ
  have hmaps : MapsTo γ (Icc 0 1) K := fun t ht => add_mul_sub_mem_of_convex hK ha hb ht
  have hγd : ∀ t, HasDerivAt γ (b - a) t := fun t => by
    convert (((hasDerivAt_id t).ofReal_comp).mul_const (b - a)).const_add a using 1
    · exact hγ
    · simp
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (G ∘ γ) (h (γ t) * (b - a)) (Icc 0 1) t := fun t ht =>
    (hG (γ t) (hmaps ht)).comp t (hγd t).hasDerivWithinAt hmaps
  have hc : ContinuousOn (fun t => (b - a) * h (γ t)) (Icc 0 1) :=
    continuousOn_const.mul (hh.continuousOn.comp (by fun_prop) hmaps)
  rw [segmentIntegral_def, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => ?_) (hc.intervalIntegrable_of_Icc zero_le_one)]
  · simp [γ]
  · rw [mul_comm]
    exact (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-! ### Cauchy's coefficient formula in logarithmic coordinates -/

/-- The integrand `f(e^w) e^{-nw}` is `2πi`-periodic. -/
theorem exp_add_two_pi_mul_I_mul_exp (f : ℂ → ℂ) (n : ℕ) (w : ℂ) :
    f (Complex.exp (w + 2 * π * Complex.I)) * Complex.exp (-(n : ℂ) * (w + 2 * π * Complex.I)) =
      f (Complex.exp w) * Complex.exp (-(n : ℂ) * w) := by
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
    show -(n : ℂ) * (w + 2 * π * Complex.I) = -(n : ℂ) * w + -(n * (2 * π * Complex.I)) by ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one, mul_one]

/-- **Cauchy's coefficient formula in logarithmic coordinates.** Let `f` be complex differentiable
on the open unit disc, with power series `p` at `0`, and let `s < 0`. Then
`2πi [zⁿ] f = ∫_{[s - πi, s + πi]} f(e^w) e^{-nw} dw`: the circle `|z| = eˢ` written as the
image of the vertical segment from `s - πi` to `s + πi` under `w ↦ e^w`. -/
theorem two_pi_I_mul_coeff_eq_segmentIntegral {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {s : ℝ}
    (hs : s < 0) (n : ℕ) :
    2 * π * Complex.I * p.coeff n = segmentIntegral (fun w => f (Complex.exp w) *
      Complex.exp (-(n : ℂ) * w)) (s - π * Complex.I) (s + π * Complex.I) := by
  set h : ℂ → ℂ := fun w => f (Complex.exp w) * Complex.exp (-(n : ℂ) * w) with hh
  set ρ : NNReal := (exp s).toNNReal
  have hρc : (ρ : ℝ) = exp s := Real.coe_toNNReal _ (exp_pos s).le
  have hρ1 : (ρ : ℝ) < 1 := by rw [hρc]; exact Real.exp_lt_one_iff.2 hs
  have hd : DifferentiableOn ℂ f (Metric.closedBall 0 ρ) :=
    hf.mono (Metric.closedBall_subset_ball hρ1)
  have hps := hd.hasFPowerSeriesOnBall (by rw [← NNReal.coe_pos, hρc]; exact exp_pos s)
  rw [hp.eq_formalMultilinearSeries hps.hasFPowerSeriesAt]
  have hcoeff : (cauchyPowerSeries f 0 ρ).coeff n = cauchyPowerSeries f 0 ρ n fun _ => 1 := by
    rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff]
    simp
  set g : ℝ → ℂ := fun θ => h (s + θ * Complex.I) with hg
  -- the circle integral as an integral over `[0, 2π]`
  have hcirc : (∮ z in C(0, ρ), (1 / (z - 0)) ^ n • (z - 0)⁻¹ • f z) =
      ∫ θ in (0 : ℝ)..2 * π, Complex.I * g θ := by
    rw [circleIntegral]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have he : circleMap 0 ρ θ = Complex.exp (s + θ * Complex.I) := by
      rw [circleMap_zero, Complex.exp_add, hρc, Complex.ofReal_exp]
    simp only [deriv_circleMap, sub_zero, smul_eq_mul]
    rw [he]
    simp only [hg, hh, one_div, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    set w : ℂ := s + θ * Complex.I
    have h1 : Complex.exp (-w) * Complex.exp w = 1 := by rw [← Complex.exp_add]; simp
    rw [show (n : ℂ) * -w = -n * w by ring]
    linear_combination (Complex.exp (-n * w) * f (Complex.exp w) * Complex.I) * h1
  have hper : Function.Periodic (fun θ : ℝ => Complex.I * g θ) (2 * π) := fun θ => by
    simp only [hg, hh]
    rw [show (s : ℂ) + ((θ + 2 * π : ℝ) : ℂ) * Complex.I = s + θ * Complex.I + 2 * π * Complex.I
      by push_cast; ring]
    rw [exp_add_two_pi_mul_I_mul_exp]
  have h2π : ∫ θ in (0 : ℝ)..2 * π, Complex.I * g θ = ∫ θ in (-π)..π, Complex.I * g θ := by
    have := hper.intervalIntegral_add_eq 0 (-π)
    rwa [zero_add, show -π + 2 * π = π by ring] at this
  have hseg : segmentIntegral h (s - π * Complex.I) (s + π * Complex.I) =
      (2 * π : ℝ) * ∫ t in (0 : ℝ)..1, Complex.I * g (2 * π * t - π) := by
    rw [segmentIntegral_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hg]
    rw [show (s : ℂ) - π * Complex.I + t * ((s + π * Complex.I) - (s - π * Complex.I)) =
      s + ((2 * π * t - π : ℝ) : ℂ) * Complex.I by push_cast; ring]
    push_cast
    ring
  rw [hcoeff, cauchyPowerSeries_apply, hcirc, h2π, hseg,
    intervalIntegral.integral_comp_mul_sub (fun θ => Complex.I * g θ)
      (mul_ne_zero two_ne_zero pi_ne_zero) π]
  have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [pi_ne_zero, Complex.I_ne_zero]
  simp only [mul_zero, zero_sub, mul_one, show 2 * π - π = π by ring, smul_eq_mul,
    Complex.real_smul]
  push_cast
  field_simp [hπ]

/-! ### Deformation to a Hankel-type contour -/

/-- Membership of an explicit point in a polygon `{w | x₁ ≤ Re w ≤ x₂, …}`. -/
local macro "polygon_mem" : tactic =>
  `(tactic| (refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try simp) <;> linarith))

/-- The convex polygon `{w | x₁ ≤ Re w ≤ x₂, y₁ ≤ Im w ≤ y₂, Re w - μ Im w ≤ v}`. -/
theorem convex_polygon (x₁ x₂ y₁ y₂ μ v : ℝ) :
    Convex ℝ {w : ℂ | x₁ ≤ w.re ∧ w.re ≤ x₂ ∧ y₁ ≤ w.im ∧ w.im ≤ y₂ ∧ w.re - μ * w.im ≤ v} := by
  have hl : ∀ a b : ℝ, IsLinearMap ℝ fun w : ℂ => a * w.re + b * w.im := fun a b =>
    ⟨fun x y => by simp only [Complex.add_re, Complex.add_im]; ring,
      fun c x => by simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        smul_eq_mul]; ring⟩
  have h := ((((convex_halfSpace_ge (hl 1 0) x₁).inter (convex_halfSpace_le (hl 1 0) x₂)).inter
    (convex_halfSpace_ge (hl 0 1) y₁)).inter (convex_halfSpace_le (hl 0 1) y₂)).inter
    (convex_halfSpace_le (hl 1 (-μ)) v)
  convert h using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, one_mul, zero_mul, add_zero, zero_add,
    neg_mul, ← sub_eq_add_neg, and_assoc]

/-- **Deformation of the Cauchy contour.** Let `s < v`, `μ ≥ 0`, `0 < L ≤ π` and
`v + μ L ≤ x₂`, and let `h` be `2πi`-periodic and complex differentiable at every `w` with
`s ≤ Re w ≤ x₂`, `|Im w| ≤ π` and either `Re w ≤ v + μ |Im w|` or `L ≤ |Im w|`. Then the integral
of `h` along the vertical segment from `s - πi` to `s + πi` equals its integral along the contour
made of the two rays from `v` to `P± = v + μ L ± i L`, the horizontal segments from `P±` to
`x₂ ± i L`, and the vertical segments from `x₂ + i L` to `x₂ + πi` and from `x₂ - πi` to
`x₂ - i L`. -/
theorem segmentIntegral_eq_hankel {h : ℂ → ℂ} (hper : ∀ w, h (w + 2 * π * Complex.I) = h w)
    {s v μ L x₂ : ℝ} (hsv : s < v) (hμ : 0 ≤ μ) (hL : 0 < L) (hLπ : L ≤ π)
    (hx₂ : v + μ * L ≤ x₂)
    (hd : ∀ w : ℂ, s ≤ w.re → w.re ≤ x₂ → |w.im| ≤ π → (w.re ≤ v + μ * |w.im| ∨ L ≤ |w.im|) →
      DifferentiableAt ℂ h w) :
    segmentIntegral h (s - π * Complex.I) (s + π * Complex.I) =
      segmentIntegral h v (v + μ * L + L * Complex.I) -
        segmentIntegral h v (v + μ * L - L * Complex.I) +
      segmentIntegral h (v + μ * L + L * Complex.I) (x₂ + L * Complex.I) +
      segmentIntegral h (x₂ - L * Complex.I) (v + μ * L - L * Complex.I) +
      segmentIntegral h (x₂ + L * Complex.I) (x₂ + π * Complex.I) +
      segmentIntegral h (x₂ - π * Complex.I) (x₂ - L * Complex.I) := by
  have hπ := pi_pos
  have hdiff : ∀ {x₁ x₂' y₁ y₂ μ' v' : ℝ}, s ≤ x₁ → x₂' ≤ x₂ → -π ≤ y₁ → y₂ ≤ π →
      (∀ w : ℂ, x₁ ≤ w.re → w.re ≤ x₂' → y₁ ≤ w.im → w.im ≤ y₂ → w.re - μ' * w.im ≤ v' →
        w.re ≤ v + μ * |w.im| ∨ L ≤ |w.im|) →
      ∃ G : ℂ → ℂ, ∀ a ∈ {w : ℂ | x₁ ≤ w.re ∧ w.re ≤ x₂' ∧ y₁ ≤ w.im ∧ w.im ≤ y₂ ∧
        w.re - μ' * w.im ≤ v'}, ∀ b ∈ {w : ℂ | x₁ ≤ w.re ∧ w.re ≤ x₂' ∧ y₁ ≤ w.im ∧
        w.im ≤ y₂ ∧ w.re - μ' * w.im ≤ v'}, segmentIntegral h a b = G b - G a := by
    intro x₁ x₂' y₁ y₂ μ' v' h1 h2 h3 h4 h5
    refine exists_segmentIntegral_eq_sub (convex_polygon _ _ _ _ _ _) fun w hw => ?_
    obtain ⟨hw1, hw2, hw3, hw4, hw5⟩ := hw
    exact (hd w (h1.trans hw1) (hw2.trans h2) (abs_le.2 ⟨by linarith, by linarith⟩)
      (h5 w hw1 hw2 hw3 hw4 hw5)).differentiableWithinAt
  -- the five convex pieces
  obtain ⟨G₀, hG₀⟩ := hdiff (x₁ := s) (x₂' := s) (y₁ := -π) (y₂ := π) (μ' := 0) (v' := s)
    le_rfl (by linarith [mul_nonneg hμ hL.le]) le_rfl le_rfl fun w _ h2 _ _ _ =>
      Or.inl (by linarith [h2, mul_nonneg hμ (abs_nonneg w.im)])
  obtain ⟨G₁, hG₁⟩ := hdiff (x₁ := s) (x₂' := x₂) (y₁ := L) (y₂ := π) (μ' := 0) (v' := x₂)
    le_rfl le_rfl (by linarith) le_rfl fun w _ _ h3 _ _ => Or.inr (h3.trans (le_abs_self _))
  obtain ⟨G₂, hG₂⟩ := hdiff (x₁ := s) (x₂' := v + μ * L) (y₁ := 0) (y₂ := L) (μ' := μ)
    (v' := v) le_rfl hx₂ (by linarith) hLπ fun w _ _ h3 _ h5 =>
      Or.inl (by rw [abs_of_nonneg h3]; linarith)
  obtain ⟨G₃, hG₃⟩ := hdiff (x₁ := s) (x₂' := v + μ * L) (y₁ := -L) (y₂ := 0) (μ' := -μ)
    (v' := v) le_rfl hx₂ (by linarith) hπ.le fun w _ _ _ h4 h5 =>
      Or.inl (by rw [abs_of_nonpos h4]; linarith)
  obtain ⟨G₄, hG₄⟩ := hdiff (x₁ := s) (x₂' := x₂) (y₁ := -π) (y₂ := -L) (μ' := 0) (v' := x₂)
    le_rfl le_rfl le_rfl (by linarith) fun w _ _ _ h4 _ =>
      Or.inr (by rw [abs_of_neg (by linarith)]; linarith)
  have hμL := mul_nonneg hμ hL.le
  -- the segments
  have eA0 := hG₀ (s - π * Complex.I) (by polygon_mem)
    (s + π * Complex.I) (by polygon_mem)
  have eA1 := hG₀ (s + L * Complex.I) (by polygon_mem)
    (s + π * Complex.I) (by polygon_mem)
  have eA2 := hG₀ (s : ℂ) (by polygon_mem)
    (s + L * Complex.I) (by polygon_mem)
  have eA3 := hG₀ (s - L * Complex.I) (by polygon_mem)
    (s : ℂ) (by polygon_mem)
  have eA4 := hG₀ (s - π * Complex.I) (by polygon_mem)
    (s - L * Complex.I) (by polygon_mem)
  have eB1 := hG₁ (s + L * Complex.I) (by polygon_mem)
    (s + π * Complex.I) (by polygon_mem)
  have eB2 := hG₁ (s + L * Complex.I) (by polygon_mem)
    (v + μ * L + L * Complex.I) (by polygon_mem)
  have eB3 := hG₁ (v + μ * L + L * Complex.I) (by polygon_mem)
    (x₂ + L * Complex.I) (by polygon_mem)
  have eB4 := hG₁ (x₂ + L * Complex.I) (by polygon_mem)
    (x₂ + π * Complex.I) (by polygon_mem)
  have eB5 := hG₁ (x₂ + π * Complex.I) (by polygon_mem)
    (s + π * Complex.I) (by polygon_mem)
  have eC1 := hG₂ (s : ℂ) (by polygon_mem)
    (s + L * Complex.I) (by polygon_mem)
  have eC2 := hG₂ (s : ℂ) (by polygon_mem)
    (v : ℂ) (by polygon_mem)
  have eC3 := hG₂ (v : ℂ) (by polygon_mem)
    (v + μ * L + L * Complex.I) (by polygon_mem)
  have eC4 := hG₂ (s + L * Complex.I) (by polygon_mem)
    (v + μ * L + L * Complex.I) (by polygon_mem)
  have eD1 := hG₃ (s - L * Complex.I) (by polygon_mem)
    (s : ℂ) (by polygon_mem)
  have eD2 := hG₃ (s - L * Complex.I) (by polygon_mem)
    (v + μ * L - L * Complex.I) (by polygon_mem)
  have eD3 := hG₃ (v : ℂ) (by polygon_mem)
    (v + μ * L - L * Complex.I) (by polygon_mem)
  have eD4 := hG₃ (s : ℂ) (by polygon_mem)
    (v : ℂ) (by polygon_mem)
  have eE1 := hG₄ (s - π * Complex.I) (by polygon_mem)
    (s - L * Complex.I) (by polygon_mem)
  have eE2 := hG₄ (s - π * Complex.I) (by polygon_mem)
    (x₂ - π * Complex.I) (by polygon_mem)
  have eE3 := hG₄ (x₂ - π * Complex.I) (by polygon_mem)
    (x₂ - L * Complex.I) (by polygon_mem)
  have eE4 := hG₄ (x₂ - L * Complex.I) (by polygon_mem)
    (v + μ * L - L * Complex.I) (by polygon_mem)
  have eE5 := hG₄ (s - L * Complex.I) (by polygon_mem)
    (v + μ * L - L * Complex.I) (by polygon_mem)
  have eE6 := hG₄ (x₂ - π * Complex.I) (by polygon_mem)
    (s - π * Complex.I) (by polygon_mem)
  have eper : segmentIntegral h (x₂ + π * Complex.I) (s + π * Complex.I) =
      segmentIntegral h (x₂ - π * Complex.I) (s - π * Complex.I) := by
    simp only [segmentIntegral_def]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [show (x₂ : ℂ) + π * Complex.I + t * ((s + π * Complex.I) - (x₂ + π * Complex.I)) =
      (x₂ - π * Complex.I) + t * ((s - π * Complex.I) - (x₂ - π * Complex.I)) +
        2 * π * Complex.I by ring, hper]
    ring_nf
  linear_combination eA0 - eA1 - eA2 - eA3 - eA4 + (eB1 - eB2 - eB3 - eB4 - eB5) +
    (eC1 - eC2 - eC3 + eC4) + (eD1 - eD2 + eD3 + eD4) + (eE1 - eE2 - eE3 - eE4 + eE5) +
    (eE2 + eE6) + eper

end COMB
