/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.LagrangeInversion.Basic
public import COMB.LagrangeInversion.Existence
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Lagrange inversion over a commutative ring

Let `R` be a commutative ring, `φ ∈ R⟦X⟧` arbitrary, and `f` the unique power series with
`f(0) = 0` and `f = X φ(f)` (`COMB.PowerSeries.lagrangeSolution`). This file proves the Lagrange
inversion formula in its two classical forms without any hypothesis on `φ(0)` and without
dividing:

* first form: `n [Xⁿ] H(f) = [Xⁿ⁻¹] H' φⁿ` for `n ≥ 1`, hence `n [Xⁿ] fᵏ = k [Xⁿ⁻ᵏ] φⁿ`;
* second form: `[Xⁿ] H(f) / (1 - X φ'(f)) = [Xⁿ] H φⁿ` for all `n`.

Over a `ℚ`-algebra this gives `[Xⁿ] H(f) = (1/n) [Xⁿ⁻¹] H' φⁿ` (synopsis item 3.1) and the
second form (synopsis item 3.2).

The proof passes through the universal case. The coefficients of `φ` and `H` are replaced by
indeterminates over `ℤ`; in the fraction field of that polynomial ring `φ(0)` is nonzero, and the
field case `COMB.PowerSeries.lagrange_inversion` applies. The identity descends to the
polynomial ring because it embeds in its fraction field, and then specializes to `R`. The second
form over a field of characteristic zero follows from the first applied to an antiderivative of
`H / φ`, since `H(f) / (1 - X φ'(f)) = (H / φ)(f) f'`.

## Main results

* `COMB.PowerSeries.natCast_mul_coeff_subst_of_eq_X_mul_subst`: the first form over a
  commutative ring.
* `COMB.PowerSeries.coeff_subst_of_eq_X_mul_subst`: the first form over a `ℚ`-algebra.
* `COMB.PowerSeries.natCast_mul_coeff_pow_of_eq_X_mul_subst`,
  `COMB.PowerSeries.coeff_pow_of_eq_X_mul_subst`: the formula for powers `fᵏ`, `1 ≤ k ≤ n`.
* `COMB.PowerSeries.coeff_subst_mul_of_eq_X_mul_subst`: the second form over a commutative ring.

## References

* I. M. Gessel, *Lagrange inversion*, J. Combin. Theory Ser. A 144 (2016), Theorem 2.1.1,
  (2.1.1) and (2.1.4), p. 214.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Theorem 5.4.2, p. 39.
* I. P. Goulden and D. M. Jackson, *Combinatorial Enumeration*, Theorem 1.2.4, p. 17.
-/

public section

open PowerSeries

namespace COMB

namespace PowerSeries

section Transfer

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The coefficients of `H(f)`, for `f` the solution of `f = X φ(f)`, are natural under ring
homomorphisms applied to the coefficients of `φ` and `H`. -/
theorem map_coeff_subst_lagrangeSolution (h : A →+* B) (φ H : A⟦X⟧) (n : ℕ) :
    h (coeff n (H.subst (lagrangeSolution φ))) =
      coeff n ((map h H).subst (lagrangeSolution (map h φ))) := by
  rw [← coeff_map, map_subst_powerSeries h (HasSubst.of_constantCoeff_zero'
    (constantCoeff_lagrangeSolution φ)), map_lagrangeSolution]

/-- The coefficients of `H' φⁿ` are natural under ring homomorphisms. -/
theorem map_coeff_derivative_mul_pow (h : A →+* B) (φ H : A⟦X⟧) (n m : ℕ) :
    h (coeff m (d⁄dX H * φ ^ n)) = coeff m (d⁄dX (map h H) * map h φ ^ n) := by
  rw [← coeff_map, map_mul, map_pow, derivative_map]

/-- The series `1 - X φ'(f)`, for `f` the solution of `f = X φ(f)`, is natural under ring
homomorphisms. -/
theorem map_one_sub_X_mul_subst_lagrangeSolution (h : A →+* B) (φ : A⟦X⟧) :
    map h (1 - X * (d⁄dX φ).subst (lagrangeSolution φ)) =
      1 - X * (d⁄dX (map h φ)).subst (lagrangeSolution (map h φ)) := by
  rw [map_sub, map_one, map_mul, map_X, map_subst_powerSeries h (HasSubst.of_constantCoeff_zero'
    (constantCoeff_lagrangeSolution φ)), map_lagrangeSolution, derivative_map]

end Transfer

section Universal

/-- The universal coefficient ring: polynomials over `ℤ` in the coefficients of `φ` (left) and
of `H` (right). -/
private abbrev Univ := MvPolynomial (ℕ ⊕ ℕ) ℤ

/-- The universal series `φ`. -/
private noncomputable def univPhi : Univ⟦X⟧ := mk fun i ↦ MvPolynomial.X (Sum.inl i)

/-- The universal series `H`. -/
private noncomputable def univH : Univ⟦X⟧ := mk fun i ↦ MvPolynomial.X (Sum.inr i)

/-- Specialization of the universal coefficients to those of `φ` and `H`. -/
private noncomputable def univEval {R : Type*} [CommRing R] (φ H : R⟦X⟧) : Univ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim (fun i ↦ coeff i φ) (fun i ↦ coeff i H))

/-- The specialization sends the universal `φ` to `φ`. -/
private theorem map_univEval_univPhi {R : Type*} [CommRing R] (φ H : R⟦X⟧) :
    map (univEval φ H) univPhi = φ := by
  ext i
  simp [univPhi, univEval]

/-- The specialization sends the universal `H` to `H`. -/
private theorem map_univEval_univH {R : Type*} [CommRing R] (φ H : R⟦X⟧) :
    map (univEval φ H) univH = H := by
  ext i
  simp [univH, univEval]

/-- The embedding of the universal ring into its fraction field. -/
private noncomputable abbrev univι : Univ →+* FractionRing Univ := algebraMap _ _

/-- The universal coefficient ring embeds into its fraction field. -/
private theorem univι_injective : Function.Injective univι :=
  IsFractionRing.injective Univ (FractionRing Univ)

/-- The universal `φ` has nonzero constant coefficient in the fraction field. -/
private theorem constantCoeff_map_univPhi : constantCoeff (map univι univPhi) ≠ 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, univPhi, coeff_mk]
  exact (map_ne_zero_iff _ univι_injective).mpr (MvPolynomial.X_ne_zero _)

/-- The first form in the universal case. -/
private theorem univ_first {n : ℕ} (hn : 1 ≤ n) :
    (n : Univ) * coeff n (univH.subst (lagrangeSolution univPhi)) =
      coeff (n - 1) (d⁄dX univH * univPhi ^ n) := by
  apply univι_injective
  have key := lagrange_inversion constantCoeff_map_univPhi (constantCoeff_lagrangeSolution _)
    (lagrangeSolution_eq _) (map univι univH) hn
  rw [map_mul, map_natCast, map_coeff_subst_lagrangeSolution, key,
    map_coeff_derivative_mul_pow]

end Universal

variable {R : Type*} [CommRing R]

/-- **Lagrange inversion formula, division-free form.** Let `R` be a commutative ring, `φ` any
power series over `R`, and `f` a power series with `f(0) = 0` and `f = X φ(f)`. Then for every
power series `H` and every `n ≥ 1`, `n [Xⁿ] H(f) = [Xⁿ⁻¹] H' φⁿ`. -/
theorem natCast_mul_coeff_subst_of_eq_X_mul_subst {φ f : R⟦X⟧} (hf : constantCoeff f = 0)
    (hfφ : f = X * φ.subst f) (H : R⟦X⟧) {n : ℕ} (hn : 1 ≤ n) :
    (n : R) * coeff n (H.subst f) = coeff (n - 1) (d⁄dX H * φ ^ n) := by
  have h := congrArg (univEval φ H) (univ_first hn)
  rw [map_mul, map_natCast, map_coeff_subst_lagrangeSolution, map_coeff_derivative_mul_pow,
    map_univEval_univPhi, map_univEval_univH, ← eq_lagrangeSolution hf hfφ] at h
  exact h

/-- **Lagrange inversion formula** (Stanley EC2, Theorem 5.4.2, p. 39; Gessel, Theorem 2.1.1,
(2.1.1), p. 214). Let `K` be a `ℚ`-algebra, `φ` any power series over `K`, and `f` a power
series with `f(0) = 0` and `f = X φ(f)`. Then for every power series `H` and every `n ≥ 1`,
`[Xⁿ] H(f) = (1/n) [Xⁿ⁻¹] H' φⁿ`. -/
theorem coeff_subst_of_eq_X_mul_subst {K : Type*} [CommRing K] [Algebra ℚ K] {φ f : K⟦X⟧}
    (hf : constantCoeff f = 0) (hfφ : f = X * φ.subst f) (H : K⟦X⟧) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (H.subst f) = (n : ℚ)⁻¹ • coeff (n - 1) (d⁄dX H * φ ^ n) := by
  rw [← natCast_mul_coeff_subst_of_eq_X_mul_subst hf hfφ H hn, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (by omega : n ≠ 0)),
    one_smul]

/-- **Lagrange inversion for powers, division-free form.** Under the hypotheses of
`natCast_mul_coeff_subst_of_eq_X_mul_subst`, `n [Xⁿ] fᵏ = k [Xⁿ⁻ᵏ] φⁿ` for `1 ≤ k ≤ n`. -/
theorem natCast_mul_coeff_pow_of_eq_X_mul_subst {φ f : R⟦X⟧} (hf : constantCoeff f = 0)
    (hfφ : f = X * φ.subst f) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n : R) * coeff n (f ^ k) = k * coeff (n - k) (φ ^ n) := by
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  have h := natCast_mul_coeff_subst_of_eq_X_mul_subst hf hfφ (X ^ k) (hk.trans hkn)
  rw [subst_pow hsf, subst_X hsf] at h
  rw [h, derivative_X_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_left (by omega), show n - 1 - (k - 1) = n - k by omega]

/-- **Lagrange inversion for powers** (Stanley EC2, Theorem 5.4.2, (5.55), p. 39). Let `K` be a
`ℚ`-algebra, `φ` any power series over `K`, and `f` a power series with `f(0) = 0` and
`f = X φ(f)`. Then `[Xⁿ] fᵏ = (k/n) [Xⁿ⁻ᵏ] φⁿ` for `1 ≤ k ≤ n`. -/
theorem coeff_pow_of_eq_X_mul_subst {K : Type*} [CommRing K] [Algebra ℚ K] {φ f : K⟦X⟧}
    (hf : constantCoeff f = 0) (hfφ : f = X * φ.subst f) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    coeff n (f ^ k) = ((k : ℚ) / n) • coeff (n - k) (φ ^ n) := by
  have h := natCast_mul_coeff_pow_of_eq_X_mul_subst hf hfφ hk hkn
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [div_eq_inv_mul, mul_smul, Nat.cast_smul_eq_nsmul ℚ, nsmul_eq_mul, ← h, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- **Second form of Lagrange inversion over a field of characteristic zero.** Let `φ(0) ≠ 0`,
`f(0) = 0`, `f = X φ(f)`, and let `D` be the inverse of `1 - X φ'(f)`. Then
`[Xⁿ] H(f) D = [Xⁿ] H φⁿ` for every power series `H` and every `n`. -/
theorem coeff_subst_mul_of_eq_X_mul_subst_of_field {K : Type*} [Field K] [CharZero K]
    {φ f : K⟦X⟧} (hφ : constantCoeff φ ≠ 0) (hf : constantCoeff f = 0)
    (hfφ : f = X * φ.subst f) (H : K⟦X⟧) {D : K⟦X⟧}
    (hD : D * (1 - X * (d⁄dX φ).subst f) = 1) (n : ℕ) :
    coeff n (H.subst f * D) = coeff n (H * φ ^ n) := by
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  set L := H * φ⁻¹ with hL
  -- An antiderivative `M` of `L = H / φ`.
  set M : K⟦X⟧ := mk fun m ↦ if m = 0 then 0 else coeff (m - 1) L / m with hM
  have hdM : d⁄dX M = L := by
    ext m
    rw [coeff_derivative, hM, coeff_mk]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    push_cast
    field_simp
  have hLφ : L * φ = H := by rw [hL, mul_assoc, PowerSeries.inv_mul_cancel _ hφ, mul_one]
  -- Differentiating `f = X φ(f)` gives `f' = φ(f) D`.
  have h1 : d⁄dX f = φ.subst f + X * ((d⁄dX φ).subst f * d⁄dX f) := by
    conv_lhs => rw [hfφ]
    rw [Derivation.leibniz, derivative_X, derivative_subst hsf, smul_eq_mul, smul_eq_mul]
    ring
  have hdf : d⁄dX f = φ.subst f * D := by
    linear_combination D * h1 - d⁄dX f * hD
  have hA : H.subst f * D = d⁄dX (M.subst f) := by
    rw [derivative_subst hsf, hdM, ← hLφ, subst_mul hsf, mul_assoc, ← hdf]
  have key := lagrange_inversion hφ hf hfφ M (n := n + 1) (by omega)
  rw [Nat.add_sub_cancel, hdM, pow_succ', ← mul_assoc, hLφ] at key
  push_cast at key
  rw [hA, coeff_derivative, mul_comm, key]

/-- **Second form of Lagrange inversion** (Gessel, Theorem 2.1.1, (2.1.4), p. 214;
Goulden–Jackson, Theorem 1.2.4(2), p. 17). Let `R` be a commutative ring, `φ` any power series
over `R`, `f` a power series with `f(0) = 0` and `f = X φ(f)`, and `D` the inverse of
`1 - X φ'(f)`. Then `[Xⁿ] H(f) D = [Xⁿ] H φⁿ` for every power series `H` and every `n ≥ 0`. -/
theorem coeff_subst_mul_of_eq_X_mul_subst {φ f : R⟦X⟧} (hf : constantCoeff f = 0)
    (hfφ : f = X * φ.subst f) (H : R⟦X⟧) {D : R⟦X⟧}
    (hD : D * (1 - X * (d⁄dX φ).subst f) = 1) (n : ℕ) :
    coeff n (H.subst f * D) = coeff n (H * φ ^ n) := by
  set a := 1 - X * (d⁄dX univPhi).subst (lagrangeSolution univPhi)
  have ha : constantCoeff a = ((1 : Univˣ) : Univ) := by simp [a]
  have hU : coeff n (univH.subst (lagrangeSolution univPhi) * invOfUnit a 1) =
      coeff n (univH * univPhi ^ n) := by
    apply univι_injective
    have hD' : map univι (invOfUnit a 1) *
        (1 - X * (d⁄dX (map univι univPhi)).subst (lagrangeSolution (map univι univPhi))) = 1 := by
      rw [← map_one_sub_X_mul_subst_lagrangeSolution, ← map_mul, mul_comm, mul_invOfUnit a 1 ha,
        map_one]
    rw [← coeff_map, ← coeff_map, map_mul (map univι), map_mul (map univι), map_pow,
      map_subst_powerSeries univι (HasSubst.of_constantCoeff_zero'
        (constantCoeff_lagrangeSolution univPhi)), map_lagrangeSolution,
      coeff_subst_mul_of_eq_X_mul_subst_of_field constantCoeff_map_univPhi
        (constantCoeff_lagrangeSolution _) (lagrangeSolution_eq _) _ hD']
  set ψ := univEval φ H
  have hfU : map ψ (lagrangeSolution univPhi) = f := by
    rw [map_lagrangeSolution, map_univEval_univPhi, ← eq_lagrangeSolution hf hfφ]
  have hφU : map ψ univPhi = φ := map_univEval_univPhi φ H
  have hHU : map ψ univH = H := map_univEval_univH φ H
  have hDU : map ψ (invOfUnit a 1) = D := by
    have h1 : map ψ (invOfUnit a 1) * (1 - X * (d⁄dX φ).subst f) = 1 := by
      rw [← hfU, ← hφU, map_lagrangeSolution, ← map_one_sub_X_mul_subst_lagrangeSolution,
        ← map_mul, mul_comm, mul_invOfUnit a 1 ha, map_one]
    calc map ψ (invOfUnit a 1) = map ψ (invOfUnit a 1) * (D * (1 - X * (d⁄dX φ).subst f)) := by
          rw [hD, mul_one]
      _ = D * (map ψ (invOfUnit a 1) * (1 - X * (d⁄dX φ).subst f)) := by ring
      _ = D := by rw [h1, mul_one]
  have h := congrArg ψ hU
  rw [← coeff_map, ← coeff_map, map_mul (map ψ), map_mul (map ψ), map_pow, map_subst_powerSeries ψ
    (HasSubst.of_constantCoeff_zero' (constantCoeff_lagrangeSolution univPhi)), hfU, hDU,
    hφU, hHU] at h
  exact h

end PowerSeries

end COMB
