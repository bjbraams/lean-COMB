/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.FormalMultilinearSeries
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Binomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Singularity analysis

The coefficients of the standard function `(1 - z)^{-α}` are
`[zⁿ](1 - z)^{-α} = (α + n - 1 choose n)`
(Mathlib's `Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero`), and for complex
`α ∉ {0, -1, -2, …}` they satisfy `[zⁿ](1 - z)^{-α} ∼ n^{α-1} / Γ(α)`.

The transfer theorems pass from the behaviour of a function near its dominant singularity `1` to
its coefficients. They require analyticity in a `Δ`-domain at `1`,
`Δ(φ, R) = {z | |z| < R, z ≠ 1, |arg (z - 1)| > φ}` with `R > 1` and `0 < φ < π / 2`, which
contains the open unit disc. For real `α`, if `f(z) = O((1 - z)^{-α})` as `z → 1` in `Δ`, then
`fₙ = O(n^{α-1})`; likewise with `o`; and `f(z) ∼ (1 - z)^{-α}` gives `fₙ ∼ n^{α-1} / Γ(α)` for
`α ∉ {0, -1, -2, …}`. Powers are principal complex powers; on `Δ` the base `1 - z` avoids the
branch cut `(-∞, 0]`.

## Main definitions

* `COMB.deltaDomain φ R`: the `Δ`-domain `{z | |z| < R, z ≠ 1, |arg (z - 1)| > φ}`.

## Main results

* `COMB.isEquivalent_choose_add_sub_one`: `(α + n - 1 choose n) ∼ n^{α-1} / Γ(α)`.
* `COMB.isBigO_coeff_of_isBigO_one_sub_cpow`: the big-O transfer.
* `COMB.isLittleO_coeff_of_isLittleO_one_sub_cpow`: the little-o transfer.
* `COMB.isEquivalent_coeff_of_isEquivalent_one_sub_cpow`: the `∼`-transfer, deduced from the
  little-o transfer applied to `f(z) - (1 - z)^{-α}` and the coefficient asymptotics of the
  standard scale.
* `COMB.ball_subset_deltaDomain`, `COMB.one_sub_mem_slitPlane_of_mem_deltaDomain`: the `Δ`-domain
  contains the unit disc, and `(1 - z)^{-α}` is analytic on it.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Theorem VI.1, p. 381, Definition VI.1,
  p. 389, Theorem VI.3, p. 390, and Corollary VI.1, p. 392.
-/

public section

open Filter Asymptotics Topology

namespace COMB

/-- The `Δ`-domain `Δ(φ, R) = {z | |z| < R, z ≠ 1, |arg (z - 1)| > φ}` at `1`. -/
def deltaDomain (φ R : ℝ) : Set ℂ := {z | ‖z‖ < R ∧ z ≠ 1 ∧ φ < |Complex.arg (z - 1)|}

theorem mem_deltaDomain {φ R : ℝ} {z : ℂ} :
    z ∈ deltaDomain φ R ↔ ‖z‖ < R ∧ z ≠ 1 ∧ φ < |Complex.arg (z - 1)| := Iff.rfl

/-- For `R ≥ 1` and `φ < π / 2`, the `Δ`-domain `Δ(φ, R)` contains the open unit disc. -/
theorem ball_subset_deltaDomain {φ R : ℝ} (hR : 1 ≤ R) (hφ : φ < Real.pi / 2) :
    Metric.ball (0 : ℂ) 1 ⊆ deltaDomain φ R := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hre : (z - 1).re < 0 := by
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm z]
  refine ⟨hz.trans_le hR, fun h => by simp [h] at hz, hφ.trans ?_⟩
  exact lt_of_not_ge fun h => hre.not_ge (Complex.abs_arg_le_pi_div_two_iff.1 h)

/-- The rising factorial `(α)ₙ = α (α + 1) ⋯ (α + n - 1)` is `n! (α + n - 1 choose n)`. -/
theorem factorial_mul_choose_add_sub_one (α : ℂ) (n : ℕ) :
    (n.factorial : ℂ) * Ring.choose (α + n - 1) n = ∏ j ∈ Finset.range n, (α + j) := by
  rw [← Ring.multichoose_eq, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- For `α ∉ {0, -1, -2, …}`, `(α + n - 1 choose n) (α + n) Γₙ(α) = n^α`, where
`Γₙ(α) = n^α n! / ∏_{j=0}^{n} (α + j)` is Euler's sequence `Complex.GammaSeq`. -/
theorem choose_add_sub_one_mul_GammaSeq {α : ℂ} (hα : ∀ m : ℕ, α ≠ -m) (n : ℕ) :
    Ring.choose (α + n - 1) n * (α + n) * Complex.GammaSeq α n = (n : ℂ) ^ α := by
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hprod : ∏ j ∈ Finset.range (n + 1), (α + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ h => hα j (eq_neg_of_add_eq_zero_left h)
  have hc : Ring.choose (α + n - 1) n = (∏ j ∈ Finset.range n, (α + j)) / n.factorial := by
    rw [← factorial_mul_choose_add_sub_one, mul_div_cancel_left₀ _ hfac]
  rw [Complex.GammaSeq, hc, Finset.prod_range_succ] at *
  field_simp
  exact mul_div_cancel_left₀ _ hprod

/-- **Coefficients of the standard scale.** For complex `α ∉ {0, -1, -2, …}`, the coefficients
`(α + n - 1 choose n)` of `(1 - z)^{-α}` satisfy `(α + n - 1 choose n) ∼ n^{α-1} / Γ(α)`. -/
theorem isEquivalent_choose_add_sub_one {α : ℂ} (hα : ∀ m : ℕ, α ≠ -m) :
    (fun n : ℕ => Ring.choose (α + n - 1) n) ~[atTop]
      fun n : ℕ => (n : ℂ) ^ (α - 1) / Complex.Gamma α := by
  have hΓ : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero hα
  refine isEquivalent_of_tendsto_one ?_
  have h1 : Tendsto (fun n : ℕ => (n : ℂ) / (n + α)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop α
  have h2 : Tendsto (fun n : ℕ => Complex.Gamma α / Complex.GammaSeq α n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := Complex.Gamma α)).div (Complex.GammaSeq_tendsto_Gamma α) hΓ
    rw [div_self hΓ] at h
    exact h
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hαn : (n : ℂ) + α ≠ 0 := fun h => hα n (eq_neg_of_add_eq_zero_left (by rwa [add_comm]))
  have hpow0 : ∀ s : ℂ, (n : ℂ) ^ s ≠ 0 := fun s => by
    rw [Complex.cpow_def_of_ne_zero hn']
    exact Complex.exp_ne_zero _
  have key := choose_add_sub_one_mul_GammaSeq hα n
  have hG : Complex.GammaSeq α n ≠ 0 := by
    intro h
    rw [h, mul_zero] at key
    exact hpow0 α key.symm
  have hpow : (n : ℂ) ^ α = (n : ℂ) ^ (α - 1) * n := by
    rw [Complex.cpow_sub _ _ hn', Complex.cpow_one, div_mul_cancel₀ _ hn']
  have hc : Ring.choose (α + n - 1) n = (n : ℂ) ^ α / ((α + n) * Complex.GammaSeq α n) := by
    rw [eq_div_iff (mul_ne_zero (by rwa [add_comm]) hG), ← mul_assoc, key]
  simp only [Pi.div_apply]
  rw [hc, hpow]
  have := hpow0 (α - 1)
  have hαn' : α + (n : ℂ) ≠ 0 := by rwa [add_comm]
  field_simp
  ring

/-- For `φ > 0`, the base `1 - z` of `(1 - z)^{-α}` lies in the slit plane for every `z` in the
`Δ`-domain `Δ(φ, R)`. -/
theorem one_sub_mem_slitPlane_of_mem_deltaDomain {φ R : ℝ} (hφ : 0 < φ) {z : ℂ}
    (hz : z ∈ deltaDomain φ R) : 1 - z ∈ Complex.slitPlane := by
  by_contra h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im] at h
  have hz1 : z - 1 = ((z.re - 1 : ℝ) : ℂ) := Complex.ext (by simp)
    (by simp only [Complex.sub_im, Complex.one_im, Complex.ofReal_im]; linarith [h.2])
  have := hz.2.2
  rw [hz1, Complex.arg_ofReal_of_nonneg (by linarith [h.1]), abs_zero] at this
  linarith

/-- **Big-O transfer.** Let `R > 1`, `0 < φ < π / 2` and `α` real, and let `f` be analytic in the
`Δ`-domain `Δ(φ, R)` with power series `p` at `0`. If `f(z) = O((1 - z)^{-α})` as `z → 1` in
`Δ(φ, R)`, then `[zⁿ] f = O(n^{α-1})`. -/
theorem isBigO_coeff_of_isBigO_one_sub_cpow {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {φ R : ℝ} (hR : 1 < R) (hφ : 0 < φ) (hφ' : φ < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain φ R)) (α : ℝ)
    (h : f =O[𝓝[deltaDomain φ R] 1] fun z => (1 - z) ^ (-(α : ℂ))) :
    (fun n : ℕ => p.coeff n) =O[atTop] fun n : ℕ => (n : ℝ) ^ (α - 1) := by
  sorry

/-- **Little-o transfer.** Let `R > 1`, `0 < φ < π / 2` and `α` real, and let `f` be analytic in
the `Δ`-domain `Δ(φ, R)` with power series `p` at `0`. If `f(z) = o((1 - z)^{-α})` as `z → 1` in
`Δ(φ, R)`, then `[zⁿ] f = o(n^{α-1})`. -/
theorem isLittleO_coeff_of_isLittleO_one_sub_cpow {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p 0) {φ R : ℝ} (hR : 1 < R)
    (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) (hf : DifferentiableOn ℂ f (deltaDomain φ R)) (α : ℝ)
    (h : f =o[𝓝[deltaDomain φ R] 1] fun z => (1 - z) ^ (-(α : ℂ))) :
    (fun n : ℕ => p.coeff n) =o[atTop] fun n : ℕ => (n : ℝ) ^ (α - 1) := by
  sorry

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
