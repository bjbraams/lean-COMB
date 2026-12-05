/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Pringsheim's theorem

Let `f(z) = ∑ fₙ zⁿ` be a power series with nonnegative real coefficients and radius of
convergence `R` with `0 < R < ∞`. Then `z = R` is a singularity of `f`: there is no function
analytic at `R` that agrees with `f` on the part of a neighbourhood of `R` inside the disc of
convergence. The exponential growth formula `limsup |fₙ|^{1/n} = 1 / R` (Cauchy–Hadamard) is
Mathlib's `FormalMultilinearSeries.radius_inv_eq_limsup`.

## Main results

* `COMB.not_exists_analyticAt_eventuallyEq_tsum`: Pringsheim's theorem.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Theorem IV.6, p. 240, and Theorem IV.7,
  p. 244.
* S. Melczer, *An Invitation to Analytic Combinatorics*, Proposition 2.4, p. 32.
-/

public section

open Filter Topology

namespace COMB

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
  sorry

end COMB
