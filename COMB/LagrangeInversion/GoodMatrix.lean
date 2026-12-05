/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.MvPolynomial.Basic
import COMB.LagrangeInversion.Piola

/-!
# The Lagrange–Good matrix

Let `R` be a commutative ring, `σ` a finite index set and `φᵢ ∈ R⟦Xⱼ : j ∈ σ⟧` power series with
unit constant coefficients. The Lagrange–Good matrix is `δᵢⱼ - (Xⱼ / φᵢ) ∂φᵢ/∂Xⱼ`. Writing
`Lⱼ = Xⱼ ∂/∂Xⱼ` for the Euler operators, its entries are `δᵢⱼ - Lⱼ φᵢ / φᵢ`, formally
`Lⱼ (log Xᵢ - log φᵢ)`. This file proves the constant term identity

`[Xᵖ] φᵖ det (δᵢⱼ - (Xⱼ / φᵢ) ∂φᵢ/∂Xⱼ) = δ_{p, 0}`,

which is the Lagrange–Good formula for the series `H = 1`. The proof shows, over any commutative
ring, that `pₖ [Xᵖ] φᵖ det(…) = 0`: by the Piola identity
(`COMB.Matrix.sum_derivation_adjugate_eq_zero`) the series `pₖ φᵖ det(…)` is a sum
`∑ⱼ (pⱼ - Lⱼ) (φᵖ adj(…)ⱼₖ)`, and `Lⱼ - pⱼ` kills the coefficient of `Xᵖ`. The factor `pₖ` is
removed by passing to a universal coefficient ring without torsion.

## Main definitions

* `COMB.MvPowerSeries.lagrangeGoodMatrix`: the matrix `δᵢⱼ - (Xⱼ / φᵢ) ∂φᵢ/∂Xⱼ`.
* `COMB.MvPowerSeries.eulerDeriv`: the Euler operator `Xⱼ ∂/∂Xⱼ` as a derivation.

## Main results

* `COMB.MvPowerSeries.coeff_prod_pow_mul_det_lagrangeGoodMatrix`: the constant term identity.

## References

* I. P. Goulden and D. M. Jackson, *Combinatorial Enumeration*, Theorem 1.2.8, p. 19, and
  Theorem 1.2.9, p. 21.
* I. M. Gessel, *A combinatorial proof of the multivariable Lagrange inversion formula*,
  J. Combin. Theory Ser. A 45 (1987), 178–195.
-/

public section

open Finset

namespace COMB

namespace MvPowerSeries

open _root_.MvPowerSeries

variable {σ R : Type*} [CommRing R]

section Euler

/-- The Euler operator `Xⱼ ∂/∂Xⱼ`, a derivation of `R⟦Xᵢ : i ∈ σ⟧`. -/
noncomputable def eulerDeriv (j : σ) : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) :=
  (X j : MvPowerSeries σ R) • pderiv j

/-- The Euler operator `Lⱼ f = Xⱼ ∂f/∂Xⱼ`. -/
theorem eulerDeriv_apply (j : σ) (f : MvPowerSeries σ R) :
    eulerDeriv j f = X j * pderiv j f := by
  rw [eulerDeriv, smul_apply, smul_eq_mul]

/-- The Euler operator `Xⱼ ∂/∂Xⱼ` multiplies the coefficient of `Xᵉ` by `eⱼ`. -/
theorem coeff_eulerDeriv (j : σ) (f : MvPowerSeries σ R) (e : σ →₀ ℕ) :
    coeff e (eulerDeriv j f) = e j * coeff e f := by
  classical
  rw [eulerDeriv_apply, X_def, coeff_monomial_mul, one_mul]
  split_ifs with h
  · rw [coeff_pderiv, tsub_add_cancel_of_le h, Finsupp.tsub_apply, Finsupp.single_eq_same,
      mul_comm]
    have : 1 ≤ e j := by simpa using h j
    rw [Nat.cast_sub this, Nat.cast_one, sub_add_cancel]
  · have : e j = 0 := by
      by_contra h'
      exact h (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h'))
    simp [this]

/-- The Euler operators commute. -/
theorem eulerDeriv_comm (j l : σ) (f : MvPowerSeries σ R) :
    eulerDeriv j (eulerDeriv l f) = eulerDeriv l (eulerDeriv j f) := by
  ext e
  simp only [coeff_eulerDeriv]
  ring

/-- The coefficient of `Xᵖ` in `Lⱼ f - pⱼ f` vanishes, for the Euler operator `Lⱼ`. -/
theorem coeff_eulerDeriv_sub_nsmul (j : σ) (f : MvPowerSeries σ R) (p : σ →₀ ℕ) :
    coeff p (eulerDeriv j f - p j • f) = 0 := by
  rw [map_sub, map_nsmul, coeff_eulerDeriv, nsmul_eq_mul, sub_self]

end Euler

section Derivation

variable {S : Type*} [CommRing S] [Algebra R S] (D : Derivation R S S)

/-- The logarithmic derivative of a power: if `x y = 1`, then `D (xⁿ) = xⁿ (n y D x)`. -/
theorem derivation_pow_of_mul_eq_one {x y : S} (h : x * y = 1) (n : ℕ) :
    D (x ^ n) = x ^ n * (n • (y * D x)) := by
  rcases n with _ | m
  · simp
  · rw [D.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    linear_combination (-((m + 1 : ℕ) : S) * x ^ m * D x) * h

/-- The logarithmic derivative of a product of powers: if `xᵢ yᵢ = 1` for all `i`, then
`D (∏ᵢ xᵢ^{nᵢ}) = (∏ᵢ xᵢ^{nᵢ}) ∑ᵢ nᵢ yᵢ D xᵢ`. -/
theorem derivation_prod_pow_of_mul_eq_one {ι : Type*} (s : Finset ι) {x y : ι → S}
    (h : ∀ i, x i * y i = 1) (n : ι → ℕ) :
    D (∏ i ∈ s, x i ^ n i) = (∏ i ∈ s, x i ^ n i) * ∑ i ∈ s, n i • (y i * D (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, D.leibniz, ih, derivation_pow_of_mul_eq_one D (h a),
      smul_eq_mul, smul_eq_mul]
    ring

end Derivation


section GoodMatrix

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

omit [DecidableEq σ] in
/-- The inverses `φᵢ⁻¹` of the series `φᵢ`. -/
theorem mul_invOfUnit_unit (φ : σ → MvPowerSeries σ R) (hφ : ∀ i, IsUnit (constantCoeff (φ i)))
    (i : σ) : φ i * (φ i).invOfUnit (hφ i).unit = 1 :=
  mul_invOfUnit _ _ (hφ i).unit_spec.symm

/-- The entries of `lagrangeGoodMatrix` are `δᵢⱼ - ψᵢ Lⱼ φᵢ`, for the Euler operator `Lⱼ` and any
inverses `ψᵢ` of `φᵢ`. -/
theorem lagrangeGoodMatrix_apply_of_mul_eq_one (φ : σ → MvPowerSeries σ R)
    (hφ : ∀ i, IsUnit (constantCoeff (φ i))) {ψ : σ → MvPowerSeries σ R}
    (hψ : ∀ i, φ i * ψ i = 1) (i j : σ) :
    lagrangeGoodMatrix φ hφ i j = (if i = j then 1 else 0) - ψ i * eulerDeriv j (φ i) := by
  have h : (φ i).invOfUnit (hφ i).unit = ψ i := by
    calc _ = (φ i).invOfUnit (hφ i).unit * (φ i * ψ i) := by rw [hψ, mul_one]
      _ = ψ i := by rw [← mul_assoc, mul_comm _ (φ i), mul_invOfUnit_unit, one_mul]
  rw [lagrangeGoodMatrix_apply, h, eulerDeriv_apply]
  ring

/-- The rows of `lagrangeGoodMatrix` are gradients for the Euler operators:
`Lⱼ Mₗᵣ = Lᵣ Mₗⱼ`. -/
theorem eulerDeriv_lagrangeGoodMatrix_comm (φ : σ → MvPowerSeries σ R)
    (hφ : ∀ i, IsUnit (constantCoeff (φ i))) (l j r : σ) :
    eulerDeriv j (lagrangeGoodMatrix φ hφ l r) = eulerDeriv r (lagrangeGoodMatrix φ hφ l j) := by
  have hψ := mul_invOfUnit_unit φ hφ
  have hite (c : Prop) [Decidable c] (k : σ) :
      eulerDeriv k (if c then (1 : MvPowerSeries σ R) else 0) = 0 := by
    split_ifs <;> simp
  have hinv (k : σ) : eulerDeriv k ((φ l).invOfUnit (hφ l).unit) =
      -((φ l).invOfUnit (hφ l).unit) ^ 2 • eulerDeriv k (φ l) :=
    Derivation.leibniz_of_mul_eq_one _ (by rw [mul_comm]; exact hψ l)
  simp only [lagrangeGoodMatrix_apply_of_mul_eq_one φ hφ hψ, map_sub, hite, Derivation.leibniz,
    hinv, smul_eq_mul, eulerDeriv_comm j r]
  ring

variable [Fintype σ]

/-- The Euler derivatives of `φᵖ = ∏ᵢ φᵢ^{pᵢ}`: `Lⱼ φᵖ = φᵖ (pⱼ - ∑ᵢ pᵢ Mᵢⱼ)` for the
Lagrange–Good matrix `M`. -/
theorem eulerDeriv_prod_pow (φ : σ → MvPowerSeries σ R)
    (hφ : ∀ i, IsUnit (constantCoeff (φ i))) (p : σ →₀ ℕ) (j : σ) :
    eulerDeriv j (∏ i, φ i ^ p i) =
      (∏ i, φ i ^ p i) * (p j • 1 - ∑ i, p i • lagrangeGoodMatrix φ hφ i j) := by
  have hψ := mul_invOfUnit_unit φ hφ
  rw [derivation_prod_pow_of_mul_eq_one _ _ hψ]
  congr 1
  simp_rw [lagrangeGoodMatrix_apply_of_mul_eq_one φ hφ hψ, smul_sub, sum_sub_distrib,
    smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true, sub_sub_cancel]

/-- **The divergence identity.** For the Lagrange–Good matrix `M` and `φᵖ = ∏ᵢ φᵢ^{pᵢ}`,
`∑ⱼ (Lⱼ - pⱼ) (φᵖ (adj M)ⱼₖ) = -pₖ φᵖ det M`. -/
theorem sum_eulerDeriv_sub_nsmul (φ : σ → MvPowerSeries σ R)
    (hφ : ∀ i, IsUnit (constantCoeff (φ i))) (p : σ →₀ ℕ) (k : σ) :
    ∑ j, (eulerDeriv j ((∏ i, φ i ^ p i) * Matrix.adjugate (lagrangeGoodMatrix φ hφ) j k) -
      p j • ((∏ i, φ i ^ p i) * Matrix.adjugate (lagrangeGoodMatrix φ hφ) j k)) =
      -(p k • ((∏ i, φ i ^ p i) * (lagrangeGoodMatrix φ hφ).det)) := by
  set M := lagrangeGoodMatrix φ hφ
  set P := ∏ i, φ i ^ p i
  have hterm (j : σ) : eulerDeriv j (P * M.adjugate j k) - p j • (P * M.adjugate j k) =
      P * eulerDeriv j (M.adjugate j k) - P * ∑ i, p i • (M i j * M.adjugate j k) := by
    rw [Derivation.leibniz, eulerDeriv_prod_pow φ hφ, smul_eq_mul, smul_eq_mul]
    simp_rw [← smul_mul_assoc]
    rw [← sum_mul]
    ring
  have hadj (i : σ) : ∑ j, M i j * M.adjugate j k = if i = k then M.det else 0 := by
    have h := congrFun (congrFun (Matrix.mul_adjugate M) i) k
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero] at h
    exact h
  simp_rw [hterm, sum_sub_distrib, ← mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← smul_sum, hadj, smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [COMB.Matrix.sum_derivation_adjugate_eq_zero (fun j ↦ eulerDeriv j) M
    (eulerDeriv_lagrangeGoodMatrix_comm φ hφ) k, mul_zero, zero_sub, mul_smul_comm]

/-- Over any commutative ring, `pₖ [Xᵖ] φᵖ det M = 0` for the Lagrange–Good matrix `M`. -/
theorem nsmul_coeff_prod_pow_mul_det (φ : σ → MvPowerSeries σ R)
    (hφ : ∀ i, IsUnit (constantCoeff (φ i))) (p : σ →₀ ℕ) (k : σ) :
    p k • coeff p ((∏ i, φ i ^ p i) * (lagrangeGoodMatrix φ hφ).det) = 0 := by
  have h := congrArg (coeff p) (sum_eulerDeriv_sub_nsmul φ hφ p k)
  rw [map_sum, sum_eq_zero fun j _ ↦ coeff_eulerDeriv_sub_nsmul j _ p, map_neg, map_nsmul]
    at h
  exact neg_eq_zero.1 h.symm

end GoodMatrix

section Transfer

variable [DecidableEq σ]

omit [DecidableEq σ] in
/-- The Euler operators commute with ring homomorphisms applied to coefficients. -/
theorem map_eulerDeriv {S : Type*} [CommRing S] (h : R →+* S) (j : σ) (f : MvPowerSeries σ R) :
    map h (eulerDeriv j f) = eulerDeriv j (map h f) := by
  ext e
  simp [coeff_map, coeff_eulerDeriv]

/-- The Lagrange–Good matrix is natural under ring homomorphisms applied to coefficients. -/
theorem map_lagrangeGoodMatrix {S : Type*} [CommRing S] (h : R →+* S)
    (φ : σ → MvPowerSeries σ R) (hφ : ∀ i, IsUnit (constantCoeff (φ i)))
    (hφ' : ∀ i, IsUnit (constantCoeff (map h (φ i)))) (i j : σ) :
    map h (lagrangeGoodMatrix φ hφ i j) = lagrangeGoodMatrix (fun i ↦ map h (φ i)) hφ' i j := by
  have hψ := mul_invOfUnit_unit φ hφ
  rw [lagrangeGoodMatrix_apply_of_mul_eq_one φ hφ hψ,
    lagrangeGoodMatrix_apply_of_mul_eq_one _ hφ' (ψ := fun i ↦ map h _)
      (fun i ↦ by rw [← map_mul, hψ, map_one]),
    map_sub, map_mul, map_eulerDeriv]
  split_ifs <;> simp

variable [Fintype σ]

/-- The series `φᵖ det M` is natural under ring homomorphisms applied to coefficients. -/
theorem map_prod_pow_mul_det {S : Type*} [CommRing S] (h : R →+* S)
    (φ : σ → MvPowerSeries σ R) (hφ : ∀ i, IsUnit (constantCoeff (φ i)))
    (hφ' : ∀ i, IsUnit (constantCoeff (map h (φ i)))) (p : σ →₀ ℕ) :
    map h ((∏ i, φ i ^ p i) * (lagrangeGoodMatrix φ hφ).det) =
      (∏ i, map h (φ i) ^ p i) * (lagrangeGoodMatrix (fun i ↦ map h (φ i)) hφ').det := by
  rw [map_mul, map_prod, RingHom.map_det]
  simp_rw [map_pow]
  congr 2
  exact Matrix.ext fun i j ↦ map_lagrangeGoodMatrix h φ hφ hφ' i j

omit [Fintype σ] in
/-- The Lagrange–Good matrix does not change when the series `φᵢ` are multiplied by units of
`R`. -/
theorem lagrangeGoodMatrix_C_mul (φ : σ → MvPowerSeries σ R)
    (hφ : ∀ i, IsUnit (constantCoeff (φ i))) (u : σ → Rˣ)
    (hφ' : ∀ i, IsUnit (constantCoeff (C (u i : R) * φ i))) :
    lagrangeGoodMatrix (fun i ↦ C (u i : R) * φ i) hφ' = lagrangeGoodMatrix φ hφ := by
  have hψ := mul_invOfUnit_unit φ hφ
  refine Matrix.ext fun i j ↦ ?_
  have hE : eulerDeriv j (C (u i : R) * φ i) = C (u i : R) * eulerDeriv j (φ i) := by
    rw [← smul_eq_C_mul, Derivation.map_smul, smul_eq_C_mul]
  rw [lagrangeGoodMatrix_apply_of_mul_eq_one φ hφ hψ,
    lagrangeGoodMatrix_apply_of_mul_eq_one _ hφ'
      (ψ := fun i ↦ C (↑(u i)⁻¹ : R) * (φ i).invOfUnit (hφ i).unit) fun i ↦ by
        rw [mul_mul_mul_comm, ← map_mul, Units.mul_inv, map_one, one_mul, hψ],
    hE, mul_mul_mul_comm, ← map_mul, Units.inv_mul, map_one, one_mul]

end Transfer

section ConstantTerm

variable [DecidableEq σ]

/-- The Lagrange–Good matrix has constant term the identity matrix. -/
theorem constantCoeff_det_lagrangeGoodMatrix [Fintype σ] (φ : σ → MvPowerSeries σ R)
    (hφ : ∀ i, IsUnit (constantCoeff (φ i))) :
    constantCoeff (lagrangeGoodMatrix φ hφ).det = 1 := by
  have h : constantCoeff.mapMatrix (lagrangeGoodMatrix φ hφ) = 1 :=
    Matrix.ext fun i j ↦ by simp [lagrangeGoodMatrix_apply, Matrix.one_apply]
  rw [RingHom.map_det, h, Matrix.det_one]

/-- The universal family of power series with constant coefficients `1`, over the polynomial ring
over `ℤ` in the indeterminates `a_{i, e}`, `e ≠ 0`: `Φᵢ = 1 + ∑_{e ≠ 0} a_{i, e} Xᵉ`. -/
noncomputable def universalSeries (i : σ) :
    MvPowerSeries σ (MvPolynomial (σ × (σ →₀ ℕ)) ℤ) :=
  fun e ↦ if e = 0 then 1 else MvPolynomial.X (i, e)

/-- The coefficients of the universal series. -/
theorem coeff_universalSeries (i : σ) (e : σ →₀ ℕ) :
    coeff e (universalSeries i) = if e = 0 then 1 else MvPolynomial.X (i, e) := by
  rw [coeff_apply, universalSeries]

/-- The universal series have constant coefficients `1`. -/
theorem constantCoeff_universalSeries (i : σ) :
    constantCoeff (universalSeries i) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_universalSeries]
  simp

variable [Fintype σ]

/-- The constant term identity for `p ≠ 0`, when the series `φᵢ` have constant coefficients `1`.
It is deduced from the universal case, where the factor `pₖ` of
`nsmul_coeff_prod_pow_mul_det` can be cancelled. -/
theorem coeff_prod_pow_mul_det_of_constantCoeff_eq_one (φ : σ → MvPowerSeries σ R)
    (hφ : ∀ i, IsUnit (constantCoeff (φ i))) (hφ₁ : ∀ i, constantCoeff (φ i) = 1)
    {p : σ →₀ ℕ} (hp : p ≠ 0) :
    coeff p ((∏ i, φ i ^ p i) * (lagrangeGoodMatrix φ hφ).det) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, p k ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (Finsupp.ext h)
  have hU (i : σ) : IsUnit (constantCoeff (universalSeries (σ := σ) i)) := by
    rw [constantCoeff_universalSeries]
    exact isUnit_one
  have huniv : coeff p ((∏ i, universalSeries i ^ p i) *
      (lagrangeGoodMatrix universalSeries hU).det) = 0 := by
    have h := nsmul_coeff_prod_pow_mul_det universalSeries hU p k
    rw [nsmul_eq_mul, mul_eq_zero] at h
    exact h.resolve_left (Nat.cast_ne_zero.2 hk)
  set ev : MvPolynomial (σ × (σ →₀ ℕ)) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) fun ie ↦ coeff ie.2 (φ ie.1)
  have hev : φ = fun i ↦ map ev (universalSeries i) := funext fun i ↦ ext fun e ↦ by
    rw [coeff_map, coeff_universalSeries]
    split_ifs with he
    · rw [he, map_one, coeff_zero_eq_constantCoeff_apply, hφ₁]
    · simp [ev]
  clear_value ev
  subst hev
  rw [← map_prod_pow_mul_det ev universalSeries hU hφ p, coeff_map, huniv, map_zero]

/-- **The constant term identity.** For power series `φᵢ` with unit constant coefficients and
every multi-index `p`, `[Xᵖ] φᵖ det (δᵢⱼ - (Xⱼ / φᵢ) ∂φᵢ/∂Xⱼ) = δ_{p, 0}`. This is the
Lagrange–Good formula for the series `H = 1`. -/
theorem coeff_prod_pow_mul_det_lagrangeGoodMatrix (φ : σ → MvPowerSeries σ R)
    (hφ : ∀ i, IsUnit (constantCoeff (φ i))) (p : σ →₀ ℕ) :
    coeff p ((∏ i, φ i ^ p i) * (lagrangeGoodMatrix φ hφ).det) = if p = 0 then 1 else 0 := by
  split_ifs with hp
  · subst hp
    simp [constantCoeff_det_lagrangeGoodMatrix]
  set u : σ → Rˣ := fun i ↦ (hφ i).unit
  set φ' : σ → MvPowerSeries σ R := fun i ↦ C (↑(u i)⁻¹ : R) * φ i
  have hφ'₁ (i : σ) : constantCoeff (φ' i) = 1 := by
    simp only [φ', u, map_mul, constantCoeff_C]
    exact (hφ i).val_inv_mul
  have hφ' (i : σ) : IsUnit (constantCoeff (φ' i)) := by
    rw [hφ'₁]
    exact isUnit_one
  have hP : ∏ i, φ i ^ p i = C (∏ i, (u i : R) ^ p i) * ∏ i, φ' i ^ p i := by
    simp only [φ', mul_pow, prod_mul_distrib, ← mul_assoc, ← map_pow]
    rw [← map_prod C, ← map_mul, ← prod_mul_distrib]
    simp_rw [← mul_pow, Units.mul_inv, one_pow, prod_const_one, map_one, one_mul]
  rw [hP, ← lagrangeGoodMatrix_C_mul φ hφ (fun i ↦ (u i)⁻¹) hφ', mul_assoc, coeff_C_mul,
    coeff_prod_pow_mul_det_of_constantCoeff_eq_one φ' hφ' hφ'₁ hp, mul_zero]

end ConstantTerm

end MvPowerSeries

end COMB
