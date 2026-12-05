/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.RingTheory.LaurentSeries.Substitution.Basic

/-!
# Lagrange inversion over a field

Let `K` be a field. This file proves the Lagrange inversion formula in its residue form
(Lagrange–Bürmann, synopsis item 3.3) and in its classical form for the solution of
`f = X φ(f)` (synopsis item 3.1, field case).

The proof is the residue argument: the coefficient `n [Xⁿ] F` is the residue of `X⁻ⁿ F'`, and
substituting the inverse series `g` of `f` into this residue, by TauCeti's coordinate-change
invariance of residues `TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative` and the
chain rule `TauCeti.LaurentSeries.derivative_substAlgHom`, turns it into the residue of
`g⁻ⁿ H'`.

Throughout, `H.subst f` is Mathlib's substitution `H(f)` of `f` into `H`, and
`TauCeti.LaurentSeries.substAlgHom` extends it to Laurent series `H`.

## Main results

* `COMB.LaurentSeries.zsmul_coeff_eq_residue`: `n • [Xⁿ] F = res (X⁻ⁿ F')`.
* `COMB.PowerSeries.zsmul_coeff_substAlgHom_eq_residue`: if `f(g) = X` and `g` has order one,
  then `n • [Xⁿ] H(f) = res (H' g⁻ⁿ)` for every Laurent series `H` and integer `n`.
* `COMB.PowerSeries.lagrange_burmann`: the same with `f` the compositional inverse of `g`.
* `COMB.PowerSeries.lagrange_inversion`: if `φ(0) ≠ 0` and `f = X φ(f)` with `f(0) = 0`, then
  `n [Xⁿ] H(f) = [Xⁿ⁻¹] H' φⁿ` for every power series `H` and `n ≥ 1`.
* `COMB.PowerSeries.lagrange_inversion_pow`: `n [Xⁿ] fᵏ = k [Xⁿ⁻ᵏ] φⁿ` for `1 ≤ k ≤ n`.

## References

* I. M. Gessel, *Lagrange inversion*, J. Combin. Theory Ser. A 144 (2016), Theorem 2.1.1,
  p. 214, (2.1.7) and (2.1.9), p. 215, and the residue proof on pp. 238–239.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Theorem 5.4.2, p. 39, and
  Corollary 5.4.3, p. 43.
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries PowerSeries

namespace COMB

namespace LaurentSeries

variable {K : Type*} [Field K]

/-- The coefficient `n • [Xⁿ] F` is the residue of `X⁻ⁿ F'`. -/
theorem zsmul_coeff_eq_residue (F : K⸨X⸩) (n : ℤ) :
    n • F.coeff n =
      (single (-n) (1 : K) * _root_.LaurentSeries.derivative K F).coeff (-1) := by
  rw [coeff_single_mul, one_mul, show (-1 : ℤ) - -n = n - 1 by ring,
    _root_.LaurentSeries.coeff_derivative_sub_one]

end LaurentSeries

namespace PowerSeries

variable {K : Type*} [Field K]

/-- A power series with zero constant coefficient and nonzero linear coefficient has order one. -/
theorem order_eq_one {g : K⟦X⟧} (hg : constantCoeff g = 0) (hg₁ : coeff 1 g ≠ 0) :
    g.order = 1 := by
  have h := (order_eq_nat (φ := g) (n := 1)).mpr ⟨hg₁, fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    simpa using hg⟩
  exact_mod_cast h

/-- A power series with a nonzero coefficient is nonzero. -/
theorem ne_zero_of_coeff_ne_zero {g : K⟦X⟧} {n : ℕ} (hg : coeff n g ≠ 0) : g ≠ 0 := by
  rintro rfl
  simp at hg

/-- Laurent substitution of a series equal to `X` is the identity. -/
theorem substAlgHom_eq_self_of_eq_X {ψ : K⟦X⟧} (hψ : constantCoeff ψ = 0) (hψ₀ : ψ ≠ 0)
    (h : ψ = X) (F : K⸨X⸩) : TauCeti.LaurentSeries.substAlgHom hψ hψ₀ F = F := by
  subst h
  simp

/-- **Residue form of Lagrange inversion, for an inverse pair.** Let `f` and `g` be power series
with zero constant coefficients, `f ≠ 0`, `g` of order one, and `f(g) = X`. Then for every
Laurent series `H` and every integer `n`, `n • [Xⁿ] H(f) = res (H' g⁻ⁿ)`. -/
theorem zsmul_coeff_substAlgHom_eq_residue {f g : K⟦X⟧} (hf : constantCoeff f = 0)
    (hf₀ : f ≠ 0) (hg : constantCoeff g = 0) (hg₁ : coeff 1 g ≠ 0) (hfg : f.subst g = X)
    (H : K⸨X⸩) (n : ℤ) :
    n • (TauCeti.LaurentSeries.substAlgHom hf hf₀ H).coeff n =
      (_root_.LaurentSeries.derivative K H * (g : K⸨X⸩) ^ (-n)).coeff (-1) := by
  have hg₀ : g ≠ 0 := ne_zero_of_coeff_ne_zero hg₁
  set F := TauCeti.LaurentSeries.substAlgHom hf hf₀ H
  -- Substituting `g` into `F = H(f)` gives back `H`.
  have hgF : TauCeti.LaurentSeries.substAlgHom hg hg₀ F = H := by
    simp only [F, TauCeti.LaurentSeries.substAlgHom_comp_substAlgHom_apply]
    exact substAlgHom_eq_self_of_eq_X _ _ hfg H
  rw [LaurentSeries.zsmul_coeff_eq_residue,
    ← TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative hg hg₀
      (order_eq_one hg hg₁),
    map_mul, mul_assoc, ← TauCeti.LaurentSeries.derivative_substAlgHom, hgF,
    TauCeti.LaurentSeries.substAlgHom_single, HahnSeries.C_one, one_mul, mul_comm]

/-- The compositional inverse of a series with nonzero linear coefficient is nonzero. -/
theorem substInvOfIsUnit_ne_zero {g : K⟦X⟧} (hu : IsUnit (coeff 1 g)) :
    g.substInvOfIsUnit hu ≠ 0 := by
  intro h
  have h1 := coeff_one_substInvOfIsUnit g hu
  rw [h, map_zero] at h1
  exact (hu.unit⁻¹).ne_zero h1.symm

/-- **Lagrange–Bürmann formula.** Let `g` have zero constant coefficient and
nonzero linear coefficient, with compositional inverse `ḡ`. Then for every Laurent series `H` and
every integer `n`, `n • [Xⁿ] H(ḡ) = res (H' g⁻ⁿ)`. -/
theorem lagrange_burmann {g : K⟦X⟧} (hg : constantCoeff g = 0) (hg₁ : coeff 1 g ≠ 0)
    (H : K⸨X⸩) (n : ℤ) :
    n • (TauCeti.LaurentSeries.substAlgHom (constantCoeff_substInvOfIsUnit g hg₁.isUnit)
        (substInvOfIsUnit_ne_zero hg₁.isUnit) H).coeff n =
      (_root_.LaurentSeries.derivative K H * (g : K⸨X⸩) ^ (-n)).coeff (-1) :=
  zsmul_coeff_substAlgHom_eq_residue _ _ hg hg₁
    (subst_substInvOfIsUnit_left g hg hg₁.isUnit) H n

/-- If `f = X φ(f)` with `f(0) = 0`, then the linear coefficient of `f` is `φ(0)`. -/
theorem coeff_one_eq_constantCoeff {φ f : K⟦X⟧} (hf : constantCoeff f = 0)
    (hfφ : f = X * φ.subst f) : coeff 1 f = constantCoeff φ := by
  rw [hfφ, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_subst_of_constantCoeff_zero hf φ

/-- If `f = X φ(f)` with `f(0) = 0` and `φ(0) ≠ 0`, then `g = X φ⁻¹` satisfies `f(g) = X`. -/
theorem subst_X_mul_inv_eq_X {φ f : K⟦X⟧} (hφ : constantCoeff φ ≠ 0)
    (hf : constantCoeff f = 0) (hfφ : f = X * φ.subst f) :
    f.subst (X * φ⁻¹) = X := by
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  -- First `g(f) = X`, where `g = X φ⁻¹`.
  have hφf : φ.subst f * (φ⁻¹).subst f = 1 := by
    rw [← subst_mul hsf, PowerSeries.mul_inv_cancel _ hφ, ← coe_substAlgHom hsf, map_one]
  have hgf : (X * φ⁻¹ : K⟦X⟧).subst f = X := by
    rw [subst_mul hsf, subst_X hsf]
    calc f * (φ⁻¹).subst f = X * (φ.subst f * (φ⁻¹).subst f) := by
          nth_rewrite 1 [hfφ]
          ring
      _ = X := by rw [hφf, mul_one]
  have hg₁ : IsUnit (coeff 1 (X * φ⁻¹ : K⟦X⟧)) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_inv]
    exact (inv_ne_zero hφ).isUnit
  exact subst_eq_X_of_subst_eq_X _ (by simp) hg₁ hsf hgf

/-- In a Laurent series ring, `(X φ⁻¹)⁻ⁿ = X⁻ⁿ φⁿ` for `φ(0) ≠ 0`. -/
theorem coe_X_mul_inv_zpow_neg {φ : K⟦X⟧} (hφ : constantCoeff φ ≠ 0) (n : ℕ) :
    ((X * φ⁻¹ : K⟦X⟧) : K⸨X⸩) ^ (-(n : ℤ)) = single (-(n : ℤ)) 1 * ((φ ^ n : K⟦X⟧) : K⸨X⸩) := by
  rw [zpow_neg, zpow_natCast]
  refine inv_eq_of_mul_eq_one_right ?_
  have hX : ((X ^ n : K⟦X⟧) : K⸨X⸩) * single (-(n : ℤ)) 1 = 1 := by
    rw [ofPowerSeries_X_pow, single_mul_single, add_neg_cancel, one_mul]
    rfl
  have hφ' : ((φ⁻¹ ^ n * φ ^ n : K⟦X⟧) : K⸨X⸩) = 1 := by
    rw [← mul_pow, PowerSeries.inv_mul_cancel _ hφ, one_pow, _root_.PowerSeries.coe_one]
  calc ((X * φ⁻¹ : K⟦X⟧) : K⸨X⸩) ^ n * (single (-(n : ℤ)) 1 * ((φ ^ n : K⟦X⟧) : K⸨X⸩))
      = (((X ^ n : K⟦X⟧) : K⸨X⸩) * single (-(n : ℤ)) 1) *
          ((φ⁻¹ ^ n * φ ^ n : K⟦X⟧) : K⸨X⸩) := by
        simp only [← _root_.PowerSeries.coe_pow, mul_pow, _root_.PowerSeries.coe_mul]
        ring
    _ = 1 := by rw [hX, hφ', one_mul]

/-- **Lagrange inversion formula.** Let `φ` be a power series with
`φ(0) ≠ 0` and `f` a power series with `f(0) = 0` and `f = X φ(f)`. Then for every power series
`H` and every `n ≥ 1`, `n [Xⁿ] H(f) = [Xⁿ⁻¹] H' φⁿ`. -/
theorem lagrange_inversion {φ f : K⟦X⟧} (hφ : constantCoeff φ ≠ 0) (hf : constantCoeff f = 0)
    (hfφ : f = X * φ.subst f) (H : K⟦X⟧) {n : ℕ} (hn : 1 ≤ n) :
    (n : K) * coeff n (H.subst f) = coeff (n - 1) ((d⁄dX H : K⟦X⟧) * φ ^ n) := by
  have hf₀ : f ≠ 0 :=
    ne_zero_of_coeff_ne_zero (coeff_one_eq_constantCoeff hf hfφ ▸ hφ)
  have hg : constantCoeff (X * φ⁻¹ : K⟦X⟧) = 0 := by simp
  have hg₁ : coeff 1 (X * φ⁻¹ : K⟦X⟧) ≠ 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_inv]
    exact inv_ne_zero hφ
  have key := zsmul_coeff_substAlgHom_eq_residue hf hf₀ hg hg₁
    (subst_X_mul_inv_eq_X hφ hf hfφ) (H : K⸨X⸩) n
  rw [TauCeti.LaurentSeries.substAlgHom_coe, ← _root_.PowerSeries.coe_derivative,
    coe_X_mul_inv_zpow_neg hφ, mul_left_comm, ← _root_.PowerSeries.coe_mul, coeff_single_mul,
    one_mul, show (-1 : ℤ) - -(n : ℤ) = ((n - 1 : ℕ) : ℤ) by omega,
    _root_.LaurentSeries.coeff_coe_powerSeries, natCast_zsmul,
    _root_.LaurentSeries.coeff_coe_powerSeries, nsmul_eq_mul] at key
  rw [key, mul_comm]

/-- **Lagrange inversion for powers.** Under the hypotheses of `lagrange_inversion`,
`n [Xⁿ] fᵏ = k [Xⁿ⁻ᵏ] φⁿ` for `1 ≤ k ≤ n`. -/
theorem lagrange_inversion_pow {φ f : K⟦X⟧} (hφ : constantCoeff φ ≠ 0)
    (hf : constantCoeff f = 0) (hfφ : f = X * φ.subst f) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    (n : K) * coeff n (f ^ k) = k * coeff (n - k) (φ ^ n) := by
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  have h := lagrange_inversion hφ hf hfφ (X ^ k) (hk.trans hkn)
  rw [subst_pow hsf, subst_X hsf] at h
  rw [h, derivative_X_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_left (by omega), show n - 1 - (k - 1) = n - k by omega]

end PowerSeries

end COMB
