/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Pringsheim's theorem

Let `f(z) = ∑ fₙ zⁿ` be a power series with nonnegative real coefficients and radius of
convergence `R` with `0 < R < ∞`. Then `z = R` is a singularity of `f`: there is no function
analytic at `R` that agrees with `f` on the part of a neighbourhood of `R` inside the disc of
convergence. The exponential growth formula `limsup |fₙ|^{1/n} = 1 / R` (Cauchy–Hadamard) is
Mathlib's `FormalMultilinearSeries.radius_inv_eq_limsup`.

## Main results

* `COMB.hasFPowerSeriesOnBall_ofScalars_tsum_choose`: for `0 ≤ x < R`, the expansion of `f` at
  `x` has the nonnegative coefficients `bₖ = ∑ₙ (n choose k) aₙ x^{n-k}`.
* `COMB.not_exists_analyticAt_eventuallyEq_tsum`: Pringsheim's theorem.

The proof is the classical one: an analytic continuation `g` near `R` has at a real point
`x < R` close to `R` a power series of radius exceeding `R - x`; by uniqueness its coefficients
are the `bₖ`, and since all terms are nonnegative, the rearrangement
`∑ₖ bₖ sᵏ = ∑ₙ aₙ (x + s)ⁿ` for some `s > R - x` contradicts the radius of convergence.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Theorem IV.6, p. 240, and Theorem IV.7,
  p. 244.
* S. Melczer, *An Invitation to Analytic Combinatorics*, Proposition 2.4, p. 32.
-/

public section

open Filter Topology Finset

namespace COMB

/-- `c (x + t)ⁿ = ∑ₖ (n choose k) c x^{n-k} tᵏ`, as a finitely supported sum over `k`. -/
theorem hasSum_choose_mul_pow_mul_pow {𝕜 : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    (c x t : 𝕜) (n : ℕ) :
    HasSum (fun k => (n.choose k : 𝕜) * c * x ^ (n - k) * t ^ k) (c * (x + t) ^ n) := by
  have h : c * (x + t) ^ n = ∑ k ∈ range (n + 1), (n.choose k : 𝕜) * c * x ^ (n - k) * t ^ k := by
    rw [add_comm x t, add_pow, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [h]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  rw [mem_range, not_lt] at hk
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- For `a ≥ 0` and `x, s ≥ 0`, the double series `∑_{n,k} (n choose k) aₙ x^{n-k} sᵏ` converges
if and only if `∑ₙ aₙ (x + s)ⁿ` does. -/
theorem summable_choose_mul_pow_mul_pow_iff {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {x s : ℝ}
    (hx : 0 ≤ x) (hs : 0 ≤ s) :
    Summable (fun p : ℕ × ℕ => (p.1.choose p.2 : ℝ) * a p.1 * x ^ (p.1 - p.2) * s ^ p.2) ↔
      Summable fun n => a n * (x + s) ^ n := by
  rw [summable_prod_of_nonneg fun p => by positivity [ha p.1]]
  simp only [fun n => (hasSum_choose_mul_pow_mul_pow (a n) x s n).tsum_eq,
    fun n => (hasSum_choose_mul_pow_mul_pow (a n) x s n).summable, implies_true, true_and]

/-- Under the hypotheses of `summable_choose_mul_pow_mul_pow_iff`, when the double series
converges, so does each column `∑ₙ (n choose k) aₙ x^{n-k} sᵏ` and the series of column sums. -/
theorem summable_choose_mul_pow_mul_pow_swap {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {x s : ℝ}
    (hx : 0 ≤ x) (hs : 0 ≤ s)
    (h : Summable (fun p : ℕ × ℕ => (p.1.choose p.2 : ℝ) * a p.1 * x ^ (p.1 - p.2) * s ^ p.2)) :
    (∀ k, Summable fun n => (n.choose k : ℝ) * a n * x ^ (n - k) * s ^ k) ∧
      Summable fun k => ∑' n, (n.choose k : ℝ) * a n * x ^ (n - k) * s ^ k :=
  (summable_prod_of_nonneg fun p => by have := ha p.2; dsimp; positivity).1 h.prod_symm

/-- `‖aₙ‖ = aₙ` for the power series with nonnegative real coefficients `aₙ`. -/
theorem norm_ofScalars_ofReal {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (n : ℕ) :
    ‖FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ)) n‖ = a n := by
  rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_of_nonneg (ha n)]

/-- If `∑ aₙ yⁿ` converges for some `y ≥ 0` (with `aₙ ≥ 0`), then the radius of convergence of
`∑ aₙ zⁿ` is at least `y`. -/
theorem ofReal_le_radius_of_summable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {y : ℝ} (hy : 0 ≤ y)
    (h : Summable fun n => a n * y ^ n) :
    ENNReal.ofReal y ≤ (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).radius := by
  refine FormalMultilinearSeries.le_radius_of_summable _ ?_
  simpa only [norm_ofScalars_ofReal ha, Real.coe_toNNReal _ hy] using h

/-- If `0 ≤ y` is smaller than the radius of convergence of `∑ aₙ zⁿ`, then `∑ aₙ yⁿ`
converges. -/
theorem summable_of_ofReal_lt_radius {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {y : ℝ} (hy : 0 ≤ y)
    (h : ENNReal.ofReal y < (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).radius) :
    Summable fun n => a n * y ^ n := by
  have := FormalMultilinearSeries.summable_norm_mul_pow _ h
  simpa only [norm_ofScalars_ofReal ha, Real.coe_toNNReal _ hy] using this

/-- **Re-expansion at a real point.** Let `aₙ ≥ 0`, `x ≥ 0`, and let `t` be complex with
`∑ aₙ (x + |t|)ⁿ` convergent. Then `∑ₙ aₙ (x + t)ⁿ = ∑ₖ bₖ tᵏ` with
`bₖ = ∑ₙ (n choose k) aₙ x^{n-k}`. -/
theorem hasSum_tsum_choose_mul_pow {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {x : ℝ} (hx : 0 ≤ x)
    {t : ℂ} (hs : Summable fun n => a n * (x + ‖t‖) ^ n) :
    HasSum (fun k => ((∑' n, (n.choose k : ℝ) * a n * x ^ (n - k) : ℝ) : ℂ) * t ^ k)
      (∑' n, (a n : ℂ) * ((x : ℂ) + t) ^ n) := by
  have hu := (summable_choose_mul_pow_mul_pow_iff ha hx (norm_nonneg t)).2 hs
  have hv : Summable fun p : ℕ × ℕ =>
      (p.1.choose p.2 : ℂ) * a p.1 * x ^ (p.1 - p.2) * t ^ p.2 := by
    refine Summable.of_norm (hu.congr fun p => ?_)
    simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (ha _), Real.norm_of_nonneg hx]
  have h1 : HasSum (fun n => (a n : ℂ) * ((x : ℂ) + t) ^ n)
      (∑' p : ℕ × ℕ, (p.1.choose p.2 : ℂ) * a p.1 * x ^ (p.1 - p.2) * t ^ p.2) :=
    hv.hasSum.prod_fiberwise fun n => hasSum_choose_mul_pow_mul_pow (a n : ℂ) (x : ℂ) t n
  have h2 : HasSum (fun k => ∑' n, (n.choose k : ℂ) * a n * x ^ (n - k) * t ^ k)
      (∑' p : ℕ × ℕ, (p.1.choose p.2 : ℂ) * a p.1 * x ^ (p.1 - p.2) * t ^ p.2) := by
    have := hv.prod_symm.hasSum.prod_fiberwise fun k => (hv.prod_symm.prod_factor k).hasSum
    convert this using 1
    · rfl
    exact ((Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ =>
      (p.1.choose p.2 : ℂ) * a p.1 * x ^ (p.1 - p.2) * t ^ p.2)).symm
  rw [h1.tsum_eq.symm] at h2
  refine h2.congr_fun fun k => ?_
  rw [Complex.ofReal_tsum, ← tsum_mul_right]
  push_cast
  rfl

/-- **Taylor expansion at a real point.** Let `aₙ ≥ 0` and `0 ≤ x` with `x` smaller than the
radius of convergence `R` of `f(z) = ∑ aₙ zⁿ`. Then `f` has at `x` the power series
`∑ₖ bₖ (z - x)ᵏ`, `bₖ = ∑ₙ (n choose k) aₙ x^{n-k}`, on the ball of radius `R - x`. -/
theorem hasFPowerSeriesOnBall_ofScalars_tsum_choose {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {x : ℝ}
    (hx : 0 ≤ x)
    (hxR : ENNReal.ofReal x < (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).radius) :
    HasFPowerSeriesOnBall (fun z : ℂ => ∑' n, (a n : ℂ) * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ
        fun k => ((∑' n, (n.choose k : ℝ) * a n * x ^ (n - k) : ℝ) : ℂ)) (x : ℂ)
      ((FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).radius - ENNReal.ofReal x) := by
  have key : ∀ y : ℝ, 0 ≤ y → ENNReal.ofReal x + ENNReal.ofReal y <
      (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).radius →
      Summable fun n => a n * (x + y) ^ n := fun y hy h =>
    summable_of_ofReal_lt_radius ha (by positivity) (by rwa [ENNReal.ofReal_add hx hy])
  have hb0 : ∀ k, 0 ≤ ∑' n, (n.choose k : ℝ) * a n * x ^ (n - k) :=
    fun k => tsum_nonneg fun n => by positivity [ha n]
  refine ⟨?_, tsub_pos_of_lt hxR, ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun y hy => ?_
    have hs := key y y.coe_nonneg (by rw [ENNReal.ofReal_coe_nnreal]; exact lt_tsub_iff_left.1 hy)
    have h2 := (summable_choose_mul_pow_mul_pow_swap ha hx y.coe_nonneg
      ((summable_choose_mul_pow_mul_pow_iff ha hx y.coe_nonneg).2 hs)).2
    refine FormalMultilinearSeries.le_radius_of_summable _ (h2.congr fun k => ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_of_nonneg (hb0 k),
      tsum_mul_right]
  · intro y hy
    rw [Metric.mem_eball, edist_zero_right] at hy
    have hs := key ‖y‖ (norm_nonneg y) (by rw [ofReal_norm]; exact lt_tsub_iff_left.1 hy)
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      hasSum_tsum_choose_mul_pow ha hx hs

/-- **Pringsheim's theorem.** Let `a : ℕ → ℝ` be nonnegative and let the power series
`f(z) = ∑ aₙ zⁿ` have radius of convergence `R` with `0 < R < ∞`. Then `f` has no analytic
continuation to a neighbourhood of `z = R`: no function `g` analytic at `R` agrees with `f` on
the intersection of a neighbourhood of `R` with the open disc `|z| < R`. -/
theorem not_exists_analyticAt_eventuallyEq_tsum {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hR₀ : 0 < (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).radius)
    (hR : (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).radius < ⊤) :
    ¬ ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g ((FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).radius.toReal) ∧
      g =ᶠ[𝓝[Metric.ball 0 (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).radius.toReal]
        ((FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).radius.toReal : ℂ)]
        fun z => ∑' n, (a n : ℂ) * z ^ n := by
  rintro ⟨g, ⟨q, ε, hq⟩, heq⟩
  set R := (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).radius with hRdef
  set r := R.toReal with hrdef
  have hr0 : 0 < r := ENNReal.toReal_pos hR₀.ne' hR.ne
  have hRr : R = ENNReal.ofReal r := (ENNReal.ofReal_toReal hR.ne).symm
  obtain ⟨e', he'0, he'ε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq.r_pos
  have hq' := hq.mono he'0 he'ε.le
  have he0 : (0 : ℝ) < e' := by exact_mod_cast he'0
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 heq
  set d := min (min ((e' : ℝ) / 3) (δ / 2)) (r / 2) with hd
  have hd0 : 0 < d := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hde : d ≤ e' / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hdδ : d ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hdr : d ≤ r / 2 := min_le_right _ _
  set x := r - d with hxdef
  have hx0 : 0 ≤ x := by linarith
  have hxR : ENNReal.ofReal x < R := by
    rw [hRr]; exact (ENNReal.ofReal_lt_ofReal_iff hr0).2 (by linarith)
  have hf := hasFPowerSeriesOnBall_ofScalars_tsum_choose ha hx0 hxR
  -- `g = f` near `x`
  have heqx : g =ᶠ[𝓝 (x : ℂ)] fun z => ∑' n, (a n : ℂ) * z ^ n := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (x : ℂ) (half_pos hd0)) fun z hz => ?_
    rw [Metric.mem_ball, dist_eq_norm] at hz
    refine hsub ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      calc ‖z - r‖ = ‖(z - x) + ((x : ℂ) - r)‖ := by ring_nf
        _ ≤ ‖z - x‖ + ‖((x - r : ℝ) : ℂ)‖ := by push_cast; exact norm_add_le _ _
        _ < δ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
    · rw [Metric.mem_ball, dist_zero_right]
      calc ‖z‖ = ‖(z - x) + ((x : ℝ) : ℂ)‖ := by ring_nf
        _ ≤ ‖z - x‖ + ‖((x : ℝ) : ℂ)‖ := norm_add_le _ _
        _ < r := by rw [Complex.norm_real, Real.norm_of_nonneg hx0]; linarith
  -- the power series of `g` at `x`
  set y : ℂ := ((x - r : ℝ) : ℂ) with hy
  have hyn : ‖y‖ = d := by
    rw [hy, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
  have hyl : (‖y‖₊ : ENNReal) < e' := by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, hyn]; linarith
  have hg := hq'.changeOrigin hyl
  rw [show (r : ℂ) + y = x by rw [hy]; push_cast; ring] at hg
  have huniq := (hg.hasFPowerSeriesAt.congr heqx).eq_formalMultilinearSeries hf.hasFPowerSeriesAt
  have hrad := hg.r_le
  rw [huniq] at hrad
  -- the coefficients `bₖ` at `x` are summable against `(e' / 2)ᵏ`
  set s : ℝ := (e' : ℝ) / 2 with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hsl : ENNReal.ofReal s < (e' : ENNReal) - ‖y‖₊ := by
    rw [← eNorm_eq_nnNorm, ← ofReal_norm, hyn, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_sub _ hd0.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hb0 : ∀ k, 0 ≤ ∑' n, (n.choose k : ℝ) * a n * x ^ (n - k) :=
    fun k => tsum_nonneg fun n => by positivity [ha n]
  have hbs : Summable fun k => (∑' n, (n.choose k : ℝ) * a n * x ^ (n - k)) * s ^ k := by
    have := FormalMultilinearSeries.summable_norm_mul_pow _ (hsl.trans_le hrad)
    refine this.congr fun k => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_of_nonneg (hb0 k),
      Real.coe_toNNReal _ hs0]
  -- the columns `∑ₙ (n choose k) aₙ x^{n-k}` converge
  have hcol : ∀ k, Summable fun n => (n.choose k : ℝ) * a n * x ^ (n - k) := by
    have hd2 : 0 ≤ d / 2 := by positivity
    have h0 := summable_of_ofReal_lt_radius ha (by positivity : 0 ≤ x + d / 2)
      (by rw [← hRdef, hRr]; exact (ENNReal.ofReal_lt_ofReal_iff hr0).2 (by linarith))
    have h1 := (summable_choose_mul_pow_mul_pow_swap ha hx0 hd2
      ((summable_choose_mul_pow_mul_pow_iff ha hx0 hd2).2 h0)).1
    intro k
    have hk : (d / 2) ^ k ≠ 0 := by positivity
    refine ((h1 k).mul_right ((d / 2) ^ k)⁻¹).congr fun n => ?_
    field_simp
  have hu : Summable fun p : ℕ × ℕ =>
      (p.1.choose p.2 : ℝ) * a p.1 * x ^ (p.1 - p.2) * s ^ p.2 := by
    have hc : ∀ k, Summable fun n => (n.choose k : ℝ) * a n * x ^ (n - k) * s ^ k :=
      fun k => (hcol k).mul_right (s ^ k)
    have hb : Summable fun k => ∑' n, (n.choose k : ℝ) * a n * x ^ (n - k) * s ^ k :=
      hbs.congr fun k => by rw [tsum_mul_right]
    have := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ =>
      (p.2.choose p.1 : ℝ) * a p.2 * x ^ (p.2 - p.1) * s ^ p.1)
      fun p => by have := ha p.2; dsimp; positivity).2 ⟨hc, hb⟩
    exact this.prod_symm
  have hfin := (summable_choose_mul_pow_mul_pow_iff ha hx0 hs0).1 hu
  have hle := ofReal_le_radius_of_summable ha (by positivity) hfin
  rw [← hRdef, hRr, ENNReal.ofReal_le_ofReal_iff hr0.le] at hle
  linarith


end COMB
