/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Substitution commutes with inversion

Over a field `K`, a power series `σ` with `σ(0) ≠ 0` is invertible, and substituting a series `ψ`
with `ψ(0) = 0` is a ring homomorphism that fixes constant coefficients. Hence it commutes with
inversion.

## Main results

* `COMB.PowerSeries.subst_inv`: `σ⁻¹(ψ) = σ(ψ)⁻¹` for `σ(0) ≠ 0` and `ψ(0) = 0`.
-/

public section

open PowerSeries

namespace COMB

namespace PowerSeries

variable {K : Type*} [Field K]

/-- Over a field, substituting a series `ψ` with `ψ(0) = 0` commutes with inverting a series `σ`
with `σ(0) ≠ 0`: `σ⁻¹(ψ) = σ(ψ)⁻¹`. -/
theorem subst_inv {σ ψ : K⟦X⟧} (hσ : constantCoeff σ ≠ 0) (hψ : constantCoeff ψ = 0) :
    σ⁻¹.subst ψ = (σ.subst ψ)⁻¹ := by
  have hs : HasSubst ψ := HasSubst.of_constantCoeff_zero' hψ
  have h := congrArg (subst ψ) (PowerSeries.inv_mul_cancel _ hσ)
  rw [subst_mul hs, ← coe_substAlgHom hs, map_one, coe_substAlgHom] at h
  refine (PowerSeries.eq_inv_iff_mul_eq_one ?_).2 h
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hs, finsum_eq_single _ 0]
  · simpa using hσ
  · intro t ht
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, hψ, zero_pow ht, smul_zero]

end PowerSeries

end COMB
