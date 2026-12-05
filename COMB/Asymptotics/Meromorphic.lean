/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Calculus.FormalMultilinearSeries
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Coefficient asymptotics of meromorphic functions

Let `f` be meromorphic in the closed disc `|z| ≤ R`, analytic on the circle `|z| = R` and at `0`,
with poles `α₁, …, α_m` in `|z| < R` of orders `r₁, …, r_m`. Then the Taylor coefficients of `f`
at `0` satisfy `fₙ = ∑ⱼ Πⱼ(n) αⱼ⁻ⁿ + O(R⁻ⁿ)` with polynomials `Πⱼ` of degree `rⱼ - 1`.

The Taylor coefficients are those of a power series `p` of `f` at `0`
(`HasFPowerSeriesAt f p 0`), read off with `FormalMultilinearSeries.coeff`. The pole at `α` of
order `r` is expressed by `MeromorphicAt f α` and `meromorphicOrderAt f α = -r`.

## Main results

* `COMB.exists_isBigO_coeff_sub_sum_eval_mul_inv_pow`: the coefficient asymptotics.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Theorem IV.10, p. 258.
* S. Melczer, *An Invitation to Analytic Combinatorics*, Proposition 2.3, p. 30.
-/

public section

open Filter Asymptotics Polynomial

namespace COMB

/-- **Coefficients of a meromorphic function.** Let `R > 0`, let `f` have the power series `p` at
`0`, and let `S` be a finite set of points of the open disc `|z| < R` such that `f` is analytic at
every point of the closed disc `|z| ≤ R` outside `S` and has at each `α ∈ S` a pole of order
`r α ≥ 1`. Then there are polynomials `Π α` of degree `r α - 1` with
`[zⁿ] f = ∑_{α ∈ S} (Π α)(n) α⁻ⁿ + O(R⁻ⁿ)`. -/
theorem exists_isBigO_coeff_sub_sum_eval_mul_inv_pow {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p 0) {R : ℝ} (hR : 0 < R)
    (S : Finset ℂ) (hS : ∀ α ∈ S, ‖α‖ < R)
    (hf : ∀ z : ℂ, ‖z‖ ≤ R → z ∉ S → AnalyticAt ℂ f z) (r : ℂ → ℕ) (hr : ∀ α ∈ S, 1 ≤ r α)
    (hpole : ∀ α ∈ S, MeromorphicAt f α ∧ meromorphicOrderAt f α = ((-(r α : ℤ) : ℤ) : WithTop ℤ)) :
    ∃ P : ℂ → ℂ[X], (∀ α ∈ S, (P α).natDegree = r α - 1) ∧
      (fun n : ℕ => p.coeff n - ∑ α ∈ S, (P α).eval (n : ℂ) * α⁻¹ ^ n) =O[atTop]
        fun n : ℕ => R⁻¹ ^ n := by
  sorry

end COMB
