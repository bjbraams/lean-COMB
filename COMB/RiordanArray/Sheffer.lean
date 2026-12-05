/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.UmbralCalculus.Composition

/-!
# Exponential Riordan arrays and Sheffer sequences

Let `K` be a field of characteristic `0` and `[g, f]` a proper exponential Riordan array:
`g(0) ≠ 0`, `f(0) = 0` and `f'(0) ≠ 0`. Its row polynomials `sₙ(x) = ∑ₖ dₙₖ xᵏ` form the Sheffer
sequence for the delta operator `f̄(D)`, with generating function
`∑ sₙ(x) tⁿ/n! = g(t) e^{x f(t)}`. The correspondence `[g, f] ↦ (sₙ)` is an isomorphism of the
exponential Riordan group with the group of Sheffer sequences under umbral composition
(synopsis item 12.5); it is `COMB.RiordanGroup.shefferEquiv`.

## Main results

* `COMB.egf_rowPolynomial_expRiordanArray`: `∑ sₙ(x) tⁿ/n! = g(t) e^{x f(t)}`.
* `COMB.isShefferSequence_rowPolynomial_expRiordanArray`: the row polynomials of `[g, f]` form the
  Sheffer sequence for `f̄(D)`.
* `COMB.RiordanGroup.seq_shefferEquiv_eq_rowPolynomial`: the isomorphism of the exponential
  Riordan group with the Sheffer group sends `x` to the row polynomials of `[x.d, x.h]`.
* `COMB.RiordanGroup.rowPolynomial_toExpArray_mul`: the row polynomials of a product are the
  umbral composition of the row polynomials.

## References

* L. W. Shapiro, R. Sprugnoli, P. Barry, G.-S. Cheon, T.-X. He, D. Merlini, W. Wang,
  *The Riordan Group and Applications*, Springer, 2022, Theorem 6.12, p. 140, and Theorem 6.13,
  p. 141.
* F. A. Costabile, M. I. Gualtieri, A. Napoli, *Polynomial sequences: elementary basic
  methods and application hints. A survey*, RACSAM 113 (2019), Section 4, pp. 10–11.
-/

public section

open Polynomial Finset Nat
open PowerSeries (coeff constantCoeff mk exp rescale)
open scoped PowerSeries

namespace COMB

open _root_.COMB.PowerSeries

variable {K : Type*} [Field K] [CharZero K]

/-- The row polynomials of the exponential Riordan array `[g, f]`, `f(0) = 0`, have generating
function `∑ sₙ(x) tⁿ/n! = g(t) e^{x f(t)}`. Shapiro et al., Theorem 6.12, p. 140. -/
theorem egf_rowPolynomial_expRiordanArray (g : K⟦X⟧) {f : K⟦X⟧} (hf : constantCoeff f = 0)
    (x : K) :
    egf (rowPolynomial (expRiordanArray g f)) x = g * (rescale x (exp K)).subst f := by
  rw [← shefferPoly_def]
  exact egf_shefferPoly g hf x

/-- **Sheffer correspondence.** If `g(0) ≠ 0`, `f(0) = 0` and `f'(0) ≠ 0`, the row polynomials of
the exponential Riordan array `[g, f]` form the Sheffer sequence for the delta operator `f̄(D)`,
where `f̄` is the compositional inverse of `f`. Shapiro et al., Theorem 6.12, p. 140. -/
theorem isShefferSequence_rowPolynomial_expRiordanArray {g f : K⟦X⟧} (hg : constantCoeff g ≠ 0)
    (hf : constantCoeff f = 0) (hf₁ : coeff 1 f ≠ 0) :
    IsShefferSequence (evalDeriv (f.substInvOfIsUnit hf₁.isUnit))
      (rowPolynomial (expRiordanArray g f)) := by
  set ψ := f.substInvOfIsUnit hf₁.isUnit
  have hφ : constantCoeff ψ = 0 := PowerSeries.constantCoeff_substInvOfIsUnit f _
  have hφ₁ : coeff 1 ψ ≠ 0 := by
    rw [PowerSeries.coeff_one_substInvOfIsUnit]
    exact Units.ne_zero _
  have hQ := (isDeltaOperator_evalDeriv_iff ψ).mpr ⟨hφ, hφ₁⟩
  have hind : (indicator (evalDeriv ψ)).substInvOfIsUnit
      hQ.coeff_one_indicator_ne_zero.isUnit = f := by
    have h1 : indicator (evalDeriv ψ) = ψ := indicator_evalDeriv ψ
    refine (PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X _ hQ.constantCoeff_indicator
      hQ.coeff_one_indicator_ne_zero.isUnit (PowerSeries.HasSubst.of_constantCoeff_zero' hf)
      ?_).symm
    rw [h1]
    exact PowerSeries.subst_substInvOfIsUnit_left f hf hf₁.isUnit
  have := isShefferSequence_shefferPoly hQ hg
  rwa [hind, shefferPoly_def] at this

namespace RiordanGroup

/-- The isomorphism of the exponential Riordan group with the Sheffer group sends `x` to the row
polynomials of the exponential Riordan array of `x`. Shapiro et al., Theorem 6.13, p. 141. -/
theorem seq_shefferEquiv_eq_rowPolynomial (x : RiordanGroup K) :
    (shefferEquiv K x).seq = rowPolynomial x.toExpArray := by
  rw [seq_shefferEquiv, toExpArray_def, shefferPoly_def]

/-- The row polynomials of the exponential Riordan array of a product are the umbral composition
of the row polynomials of the factors. Shapiro et al., Theorem 6.13, p. 141. -/
theorem rowPolynomial_toExpArray_mul (x y : RiordanGroup K) :
    rowPolynomial (x * y).toExpArray =
      umbralComp (rowPolynomial x.toExpArray) (rowPolynomial y.toExpArray) := by
  rw [← seq_shefferEquiv_eq_rowPolynomial, ← seq_shefferEquiv_eq_rowPolynomial,
    ← seq_shefferEquiv_eq_rowPolynomial, map_mul, ShefferGroup.seq_mul]

/-- Every element of the exponential Riordan group is the Sheffer sequence of its row
polynomials: for `x = [g, f]`, the row polynomials form the Sheffer sequence for `f̄(D)`. -/
theorem isShefferSequence_rowPolynomial_toExpArray (x : RiordanGroup K) :
    IsShefferSequence (evalDeriv (x.h.substInvOfIsUnit x.isUnit_coeff_one_h))
      (rowPolynomial x.toExpArray) := by
  rw [toExpArray_def]
  exact isShefferSequence_rowPolynomial_expRiordanArray x.isUnit_constantCoeff_d.ne_zero
    x.constantCoeff_h x.isUnit_coeff_one_h.ne_zero

end RiordanGroup

end COMB
