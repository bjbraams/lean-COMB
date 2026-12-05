/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Multivariate Lagrange inversion (Good)

Let `R` be a commutative ring, `σ` a finite index set, and `φᵢ ∈ R⟦xⱼ : j ∈ σ⟧` power series with
unit constant coefficients. There is a unique family `f = (fᵢ)` of power series with zero
constant coefficients such that `fᵢ = xᵢ φᵢ(f)` for every `i`, and for every power series `H`
and every multi-index `n`,
`[xⁿ] H(f) = [xⁿ] H(x) φ(x)ⁿ det (δᵢⱼ - (xⱼ / φᵢ(x)) ∂φᵢ(x)/∂xⱼ)`, where `φⁿ = ∏ᵢ φᵢ^{nᵢ}`.

## Main results

* `COMB.MvPowerSeries.existsUnique_eq_X_mul_subst`: existence and uniqueness of `f`.
* `COMB.MvPowerSeries.coeff_subst_eq_coeff_mul_det`: the Lagrange–Good formula.

## References

* I. P. Goulden and D. M. Jackson, *Combinatorial Enumeration*, Theorem 1.2.9(1), p. 21.
* I. J. Good, *Generalizations to several variables of Lagrange's expansion, with applications
  to stochastic processes*, Proc. Cambridge Philos. Soc. 56 (1960), Theorem 9, p. 373, and
  Theorem 10, p. 374.
-/

public section

namespace COMB

namespace MvPowerSeries

open _root_.MvPowerSeries

variable {σ R : Type*} [CommRing R]

/-- The equations `fᵢ = xᵢ φᵢ(f)` have a unique solution `f` with zero constant coefficients,
for any family of power series `φᵢ` over a commutative ring. -/
theorem existsUnique_eq_X_mul_subst [Finite σ] (φ : σ → MvPowerSeries σ R) :
    ∃! f : σ → MvPowerSeries σ R,
      (∀ i, constantCoeff (f i) = 0) ∧ ∀ i, f i = X i * (φ i).subst f := by
  sorry

variable [DecidableEq σ]

/-- The matrix `δᵢⱼ - (xⱼ / φᵢ) ∂φᵢ/∂xⱼ` of the Lagrange–Good formula, for power series `φᵢ` with
unit constant coefficients. -/
noncomputable def lagrangeGoodMatrix (φ : σ → MvPowerSeries σ R)
    (hφ : ∀ i, IsUnit (constantCoeff (φ i))) : Matrix σ σ (MvPowerSeries σ R) :=
  Matrix.of fun i j ↦
    (if i = j then 1 else 0) - X j * (φ i).invOfUnit (hφ i).unit * pderiv j (φ i)

/-- The entries of `lagrangeGoodMatrix`. -/
theorem lagrangeGoodMatrix_apply (φ : σ → MvPowerSeries σ R)
    (hφ : ∀ i, IsUnit (constantCoeff (φ i))) (i j : σ) :
    lagrangeGoodMatrix φ hφ i j =
      (if i = j then 1 else 0) - X j * (φ i).invOfUnit (hφ i).unit * pderiv j (φ i) := by
  simp only [lagrangeGoodMatrix, Matrix.of_apply]

variable [Fintype σ]

/-- **Multivariate Lagrange inversion (Good)** (Goulden–Jackson, Theorem 1.2.9(1), p. 21).
Let `φᵢ` be power series in the variables `xⱼ`, `j ∈ σ`, with unit constant coefficients, and
let `f` be the family of power series with zero constant coefficients such that
`fᵢ = xᵢ φᵢ(f)`. Then for every power series `H` and every multi-index `n`,
`[xⁿ] H(f) = [xⁿ] H ∏ᵢ φᵢ^{nᵢ} det (δᵢⱼ - (xⱼ / φᵢ) ∂φᵢ/∂xⱼ)`. -/
theorem coeff_subst_eq_coeff_mul_det (φ : σ → MvPowerSeries σ R)
    (hφ : ∀ i, IsUnit (constantCoeff (φ i))) {f : σ → MvPowerSeries σ R}
    (hf : ∀ i, constantCoeff (f i) = 0) (hfφ : ∀ i, f i = X i * (φ i).subst f)
    (H : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (H.subst f) =
      coeff n (H * (∏ i, φ i ^ n i) * (lagrangeGoodMatrix φ hφ).det) := by
  sorry

end MvPowerSeries

end COMB
