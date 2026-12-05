/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.LagrangeInversion.General

/-!
# Lagrange inversion for Laurent series and integer powers

Let `φ` be a power series whose constant coefficient is a unit, and `f` the solution of
`f = X φ(f)` with `f(0) = 0`. Then `f = X u` with `u` a unit, so `f` is a unit in the ring of
Laurent series, and the Lagrange inversion formula extends to all integer powers of `f` and, over
a field, to Laurent series `H`:

* over a `ℚ`-algebra, `[Xⁿ] fᵏ = (k/n) [Xⁿ⁻ᵏ] φⁿ` for every integer `k` and every `n ≥ 1`;
* over a field, `n [Xⁿ] H(f) = [Xⁿ⁻¹] H' φⁿ` for every Laurent series `H` and every integer `n`.

Laurent substitution `H ↦ H(f)` is TauCeti's `TauCeti.LaurentSeries.substAlgHom`, which is
defined over a field.

## Main results

* `COMB.PowerSeries.isUnit_coe_of_eq_X_mul_subst`: `f` is a unit in `R⸨X⸩`.
* `COMB.PowerSeries.coeff_zpow_of_eq_X_mul_subst`: the formula for integer powers of `f`.
* `COMB.PowerSeries.zsmul_coeff_substAlgHom_of_eq_X_mul_subst`: the formula for Laurent `H`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Theorem 5.4.2, (5.55), p. 39, and
  Corollary 5.4.3, (5.65), p. 43.
* I. M. Gessel, *Lagrange inversion*, J. Combin. Theory Ser. A 144 (2016), (2.2.1), p. 216.
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries PowerSeries

namespace COMB

namespace PowerSeries

section CommRing

variable {R : Type*} [CommRing R]

/-- If `φ(0)` is a unit and `f = X φ(f)` with `f(0) = 0`, then `f` is a unit in the ring of
Laurent series. -/
theorem isUnit_coe_of_eq_X_mul_subst {φ f : R⟦X⟧} (hφ : IsUnit (constantCoeff φ))
    (hf : constantCoeff f = 0) (hfφ : f = X * φ.subst f) : IsUnit (f : R⸨X⸩) := by
  have hu : IsUnit (φ.subst f) := by
    have h : constantCoeff (φ.subst f) = constantCoeff φ :=
      constantCoeff_subst_of_constantCoeff_zero hf φ
    rw [isUnit_iff_constantCoeff, h]
    exact hφ
  have hX : IsUnit (single (1 : ℤ) (1 : R)) :=
    IsUnit.of_mul_eq_one (single (-1 : ℤ) 1) (by rw [single_mul_single]; simp)
  rw [hfφ, _root_.PowerSeries.coe_mul, ofPowerSeries_X]
  exact hX.mul (hu.map (HahnSeries.ofPowerSeries ℤ R))

/-- The power rule for integer powers of a unit power series:
`D (vᵏ) = k vᵏ⁻¹ D v` for every integer `k`. -/
theorem derivative_val_zpow (v : R⟦X⟧ˣ) (k : ℤ) :
    d⁄dX (↑(v ^ k) : R⟦X⟧) = (k : R⟦X⟧) * ↑(v ^ (k - 1)) * d⁄dX (v : R⟦X⟧) := by
  have hv : ∀ a b : ℤ, (↑(v ^ a) : R⟦X⟧) * ↑(v ^ b) = ↑(v ^ (a + b)) := fun a b ↦ by
    rw [← Units.val_mul, ← zpow_add]
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have h1 : (↑(v ^ ((i : ℤ) + 1)) : R⟦X⟧) = ↑(v ^ (i : ℤ)) * ↑(v ^ (1 : ℤ)) := (hv _ _).symm
    have h2 := hv 1 ((i : ℤ) - 1)
    rw [zpow_one] at h1 h2
    rw [h1, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul, add_sub_cancel_right,
      show (1 : ℤ) + (i - 1) = i by ring] at *
    rw [← h2]
    push_cast
    ring
  | pred i ih =>
    have h1 : (↑(v ^ (-(i : ℤ))) : R⟦X⟧) = ↑(v ^ (-(i : ℤ) - 1)) * ↑v := by
      have h := hv (-(i : ℤ) - 1) 1
      rw [zpow_one, sub_add_cancel] at h
      exact h.symm
    have e1 : (↑(v ^ (-1 : ℤ)) : R⟦X⟧) * ↑v = 1 := by
      have h := hv (-1) 1
      rwa [zpow_one, neg_add_cancel, zpow_zero, Units.val_one] at h
    have e2 := hv (-1) (-(i : ℤ) - 1)
    rw [h1, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at ih
    rw [show -(i : ℤ) - 1 - 1 = -1 + (-(i : ℤ) - 1) by ring, ← e2]
    push_cast at ih ⊢
    linear_combination (↑(v ^ (-1 : ℤ)) : R⟦X⟧) * ih -
      d⁄dX (↑(v ^ (-(i : ℤ) - 1)) : R⟦X⟧) * e1

/-- **Lagrange inversion for integer powers** (Stanley EC2, Theorem 5.4.2, (5.55), p. 39). Let
`K` be a `ℚ`-algebra, `φ` a power series over `K` whose constant coefficient is a unit, and `f`
the power series with `f(0) = 0` and `f = X φ(f)`. Then for every integer `k` and every `n ≥ 1`,
the coefficient of `Xⁿ` in the Laurent series `fᵏ` is `(k/n) [Xⁿ⁻ᵏ] φⁿ` (zero when
`n < k`). -/
theorem coeff_zpow_of_eq_X_mul_subst {K : Type*} [CommRing K] [Algebra ℚ K] {φ f : K⟦X⟧}
    (hφ : IsUnit (constantCoeff φ)) (hf : constantCoeff f = 0) (hfφ : f = X * φ.subst f)
    (k : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (((isUnit_coe_of_eq_X_mul_subst hφ hf hfφ).unit ^ k : K⸨X⸩ˣ) : K⸨X⸩).coeff n =
      ((k : ℚ) / n) • ((φ ^ n : K⟦X⟧) : K⸨X⸩).coeff (n - k) := by
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  have hφu : IsUnit φ := isUnit_iff_constantCoeff.mpr hφ
  set v := hφu.unit with hv
  -- The unit `X` of the Laurent series ring and its integer powers.
  let x1 : K⸨X⸩ˣ := ⟨single 1 1, single (-1) 1, by simp [single_mul_single],
    by simp [single_mul_single]⟩
  have hx1 : ∀ j : ℤ, ((x1 ^ j : K⸨X⸩ˣ) : K⸨X⸩) = single j 1 := fun j ↦ by
    induction j using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one, Units.val_mul, ih, Units.val_mk, single_mul_single, mul_one]
    | pred i ih =>
      rw [zpow_sub_one, Units.val_mul, ih]
      simp [x1, single_mul_single, sub_eq_add_neg]
  set σ : K⟦X⟧ →+* K⸨X⸩ := (HahnSeries.ofPowerSeries ℤ K).comp (substAlgHom hsf).toRingHom
  have hσ : ∀ g : K⟦X⟧, σ g = ((g.subst f : K⟦X⟧) : K⸨X⸩) := fun g ↦ by
    simp [σ, coe_substAlgHom]
  have hU : (isUnit_coe_of_eq_X_mul_subst hφ hf hfφ).unit = x1 * Units.map σ.toMonoidHom v := by
    refine Units.ext ?_
    simp only [IsUnit.unit_spec, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass,
      RingHom.toMonoidHom_eq_coe, hv, x1]
    rw [hσ]
    conv_lhs => rw [hfφ]
    rw [_root_.PowerSeries.coe_mul, ofPowerSeries_X]
  rw [hU, mul_zpow, Units.val_mul, hx1, ← map_zpow, Units.coe_map, coeff_single_mul, one_mul,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, hσ, _root_.PowerSeries.coeff_coe,
    _root_.PowerSeries.coeff_coe]
  split_ifs with hneg
  · rw [smul_zero]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hneg)
  rw [hm, Int.natAbs_natCast]
  have hvφ : (v : K⟦X⟧) = φ := by rw [hv, IsUnit.unit_spec]
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · obtain rfl : k = n := by omega
    have h0 : constantCoeff ((φ ^ n).subst f) = constantCoeff (φ ^ n) :=
      constantCoeff_subst_of_constantCoeff_zero hf _
    rw [zpow_natCast, Units.val_pow_eq_pow_val, hvφ, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, h0, Int.cast_natCast, div_self hn0, one_smul]
  have hpow : (↑(v ^ (k - 1)) : K⟦X⟧) * φ ^ m = φ ^ (n - 1) := by
    rw [← hvφ, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
      ← Units.val_pow_eq_pow_val, ← zpow_natCast, Nat.cast_sub hn]
    congr 2
    omega
  have hD : (k : K⟦X⟧) * ↑(v ^ (k - 1)) * d⁄dX (v : K⟦X⟧) * φ ^ m =
      C (k : K) * (φ ^ (n - 1) * d⁄dX φ) := by
    rw [map_intCast, ← hpow, hvφ]
    ring
  have hd : (n : K) * coeff (m - 1) (φ ^ (n - 1) * d⁄dX φ) = m * coeff m (φ ^ n) := by
    have h := coeff_derivative (φ ^ n) (m - 1)
    rw [derivative_pow, Nat.sub_add_cancel hm1, ← map_natCast (C (R := K)), mul_assoc,
      coeff_C_mul] at h
    rw [h, mul_comm]
    push_cast [Nat.cast_sub hm1]
    ring
  rw [coeff_subst_of_eq_X_mul_subst hf hfφ _ hm1, derivative_val_zpow, hD, coeff_C_mul]
  set c' := coeff (m - 1) (φ ^ (n - 1) * d⁄dX φ)
  have hn' : algebraMap ℚ K ((n : ℚ)⁻¹) * (n : K) = 1 := by
    rw [← map_natCast (algebraMap ℚ K), ← map_mul, inv_mul_cancel₀ hn0, map_one]
  have hc' : c' = algebraMap ℚ K ((m : ℚ) / n) * coeff m (φ ^ n) := by
    calc c' = algebraMap ℚ K ((n : ℚ)⁻¹) * ((n : K) * c') := by rw [← mul_assoc, hn', one_mul]
      _ = _ := by
        rw [hd, ← map_natCast (algebraMap ℚ K) m, ← mul_assoc, ← map_mul, div_eq_inv_mul]
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [hc', Algebra.smul_def, Algebra.smul_def, ← map_intCast (algebraMap ℚ K) k, ← mul_assoc,
    ← mul_assoc, ← map_mul, ← map_mul]
  congr 2
  field_simp

end CommRing

section Field

variable {K : Type*} [Field K]

/-- If `φ(0) ≠ 0` and `f = X φ(f)` with `f(0) = 0`, then `f ≠ 0`. -/
theorem ne_zero_of_eq_X_mul_subst {φ f : K⟦X⟧} (hφ : constantCoeff φ ≠ 0)
    (hf : constantCoeff f = 0) (hfφ : f = X * φ.subst f) : f ≠ 0 :=
  ne_zero_of_coeff_ne_zero (coeff_one_eq_constantCoeff hf hfφ ▸ hφ)

/-- In a Laurent series ring over a field, `(X φ⁻¹)⁻ⁿ = X⁻ⁿ φⁿ` for `φ(0) ≠ 0` and every
integer `n`. -/
theorem coe_X_mul_inv_zpow_neg_int {φ : K⟦X⟧} (hφ : constantCoeff φ ≠ 0) (n : ℤ) :
    ((X * φ⁻¹ : K⟦X⟧) : K⸨X⸩) ^ (-n) = single (-n) 1 * (φ : K⸨X⸩) ^ n := by
  have hinv : ((φ⁻¹ : K⟦X⟧) : K⸨X⸩) = (φ : K⸨X⸩)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      rw [← _root_.PowerSeries.coe_mul, PowerSeries.inv_mul_cancel _ hφ,
        _root_.PowerSeries.coe_one])
  rw [_root_.PowerSeries.coe_mul, hinv, mul_zpow, inv_zpow', neg_neg, ofPowerSeries_X,
    ← RatFunc.single_zpow]

/-- **Lagrange inversion for Laurent series** (Stanley EC2, Corollary 5.4.3, (5.65), p. 43).
Let `K` be a field, `φ` a power series with `φ(0) ≠ 0`, and `f` the power series with
`f(0) = 0` and `f = X φ(f)`. Then for every Laurent series `H` and every integer `n`,
`n [Xⁿ] H(f) = [Xⁿ⁻¹] H' φⁿ`, where `φⁿ` is taken in the field of Laurent series. -/
theorem zsmul_coeff_substAlgHom_of_eq_X_mul_subst {φ f : K⟦X⟧} (hφ : constantCoeff φ ≠ 0)
    (hf : constantCoeff f = 0) (hfφ : f = X * φ.subst f) (H : K⸨X⸩) (n : ℤ) :
    n • (TauCeti.LaurentSeries.substAlgHom hf (ne_zero_of_eq_X_mul_subst hφ hf hfφ) H).coeff n =
      (_root_.LaurentSeries.derivative K H * (φ : K⸨X⸩) ^ n).coeff (n - 1) := by
  have hg : constantCoeff (X * φ⁻¹ : K⟦X⟧) = 0 := by simp
  have hg₁ : coeff 1 (X * φ⁻¹ : K⟦X⟧) ≠ 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_inv]
    exact inv_ne_zero hφ
  rw [zsmul_coeff_substAlgHom_eq_residue hf (ne_zero_of_eq_X_mul_subst hφ hf hfφ) hg hg₁
    (subst_X_mul_inv_eq_X hφ hf hfφ) H n, coe_X_mul_inv_zpow_neg_int hφ, mul_left_comm,
    coeff_single_mul, one_mul, show (-1 : ℤ) - -n = n - 1 by ring]

end Field

end PowerSeries

end COMB
