/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.LagrangeInversion.Laurent

/-!
# Lagrange inversion for Laurent series over a `ℚ`-algebra

Let `R` be a commutative ring and `f` a power series with `f(0) = 0` that is a unit in the ring of
Laurent series `R⸨X⸩`. Every Laurent series is `H = X⁻ᴺ P` with `N ≥ 0` and `P` a power series,
and `H(f) := f⁻ᴺ P(f)` is well defined (`COMB.LaurentSeries.substOfIsUnit`). This substitution
needs no field, unlike TauCeti's `TauCeti.LaurentSeries.substAlgHom`.

If `φ(0)` is a unit and `f = X φ(f)`, then `f` is such a unit, and over a `ℚ`-algebra the
Lagrange inversion formula `[Xⁿ] H(f) = (1/n) [Xⁿ⁻¹] H' φⁿ` holds for every Laurent series `H`
and every `n ≥ 1` (synopsis item 3.1, Laurent case). The proof splits `H` into finitely many
negative powers of `X`, handled by the formula for integer powers of `f`, and a power series,
handled by the power series formula.

## Main results

* `COMB.LaurentSeries.substOfIsUnit`: the substitution `H ↦ H(f)`.
* `COMB.LaurentSeries.substOfIsUnit_single_mul`: `(Xᵐ P)(f) = fᵐ P(f)` for every integer `m`.
* `COMB.LaurentSeries.substOfIsUnit_add`, `COMB.LaurentSeries.substOfIsUnit_coe`,
  `COMB.LaurentSeries.substOfIsUnit_single`: additivity and values on power series and monomials.
* `COMB.PowerSeries.coeff_substOfIsUnit_of_eq_X_mul_subst`: the Lagrange inversion formula for
  Laurent series over a `ℚ`-algebra.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Theorem 5.4.2, (5.55), p. 39, and
  Corollary 5.4.3, (5.65), p. 43.
* I. M. Gessel, *Lagrange inversion*, J. Combin. Theory Ser. A 144 (2016), Theorem 2.1.1,
  (2.1.1), p. 214, with (2.2.1), p. 216.
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries PowerSeries

namespace COMB

namespace LaurentSeries

variable {R : Type*} [CommRing R]

/-- Substitution of a power series `f` that is a unit in `R⸨X⸩` into a Laurent series `H`:
writing `H = Xᵐ P` with `m` the order of `H` and `P` its power series part, `H(f) = fᵐ P(f)`.
For `f(0) = 0` this is the composition `∑ₖ hₖ fᵏ`. -/
@[expose] noncomputable def substOfIsUnit {f : R⟦X⟧} (hu : IsUnit (f : R⸨X⸩)) (H : R⸨X⸩) : R⸨X⸩ :=
  ((hu.unit ^ H.order : R⸨X⸩ˣ) : R⸨X⸩) * ((H.powerSeriesPart.subst f : R⟦X⟧) : R⸨X⸩)

/-- Unfolding lemma for `substOfIsUnit`. -/
theorem substOfIsUnit_def {f : R⟦X⟧} (hu : IsUnit (f : R⸨X⸩)) (H : R⸨X⸩) :
    substOfIsUnit hu H =
      ((hu.unit ^ H.order : R⸨X⸩ˣ) : R⸨X⸩) * ((H.powerSeriesPart.subst f : R⟦X⟧) : R⸨X⸩) :=
  rfl

/-- `X⁻ᵃ Xᵃ = 1` in `R⸨X⸩`. -/
theorem single_neg_mul_single (a : ℤ) : (single (-a) 1 : R⸨X⸩) * single a 1 = 1 := by
  rw [single_mul_single, neg_add_cancel, mul_one, single_zero_one]

/-- Every Laurent series is `X⁻ᴺ P` for some `N : ℕ` and power series `P`. -/
theorem exists_eq_single_neg_mul_coe (H : R⸨X⸩) :
    ∃ (N : ℕ) (P : R⟦X⟧), H = single (-(N : ℤ)) 1 * (P : R⸨X⸩) := by
  refine ⟨(-H.order).toNat, X ^ (H.order + (-H.order).toNat).toNat * H.powerSeriesPart, ?_⟩
  rw [_root_.PowerSeries.coe_mul, ofPowerSeries_X_pow, ← mul_assoc, single_mul_single, mul_one,
    Int.toNat_of_nonneg (show 0 ≤ H.order + ((-H.order).toNat : ℤ) by omega),
    show -((-H.order).toNat : ℤ) + (H.order + (-H.order).toNat) = H.order by ring,
    _root_.LaurentSeries.single_order_mul_powerSeriesPart]

/-- `X⁻ᴺ P = X⁻⁽ᴺ⁺ᴹ⁾ (Xᴹ P)`. -/
theorem single_neg_mul_coe_eq (N M : ℕ) (P : R⟦X⟧) :
    (single (-(N : ℤ)) 1 : R⸨X⸩) * (P : R⸨X⸩) =
      single (-((N + M : ℕ) : ℤ)) 1 * ((_root_.PowerSeries.X ^ M * P : R⟦X⟧) : R⸨X⸩) := by
  rw [_root_.PowerSeries.coe_mul, ofPowerSeries_X_pow, ← mul_assoc, single_mul_single, mul_one]
  congr 3
  push_cast
  omega

variable {f : R⟦X⟧} (hu : IsUnit (f : R⸨X⸩))

/-- The substitution is well defined: if `Xᵃ A = Xᵇ B` with power series `A`, `B`, then
`fᵃ A(f) = fᵇ B(f)`. -/
theorem zpow_mul_subst_eq_of_single_mul_eq (hf : constantCoeff f = 0) {a b : ℤ} {A B : R⟦X⟧}
    (h : (single a 1 : R⸨X⸩) * (A : R⸨X⸩) = single b 1 * (B : R⸨X⸩)) :
    ((hu.unit ^ a : R⸨X⸩ˣ) : R⸨X⸩) * ((A.subst f : R⟦X⟧) : R⸨X⸩) =
      ((hu.unit ^ b : R⸨X⸩ˣ) : R⸨X⸩) * ((B.subst f : R⟦X⟧) : R⸨X⸩) := by
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  wlog hab : a ≤ b generalizing a b A B
  · exact (this h.symm (by omega)).symm
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + d := ⟨(b - a).toNat, by omega⟩
  have hA : A = X ^ d * B := by
    refine ofPowerSeries_injective (Γ := ℤ) ?_
    have := congrArg ((single (-a) 1 : R⸨X⸩) * ·) h
    simp only [← mul_assoc, single_neg_mul_single, one_mul] at this
    rw [this, single_mul_single, mul_one, neg_add_cancel_left, ← ofPowerSeries_X_pow,
      _root_.PowerSeries.coe_mul]
  have hfd : (f : R⸨X⸩) ^ d = ((hu.unit ^ (d : ℤ) : R⸨X⸩ˣ) : R⸨X⸩) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, hu.unit_spec]
  rw [hA, subst_mul hsf, subst_pow hsf, subst_X hsf, _root_.PowerSeries.coe_mul,
    _root_.PowerSeries.coe_pow, hfd, ← mul_assoc, ← Units.val_mul, ← zpow_add]

/-- **Defining property of the substitution**: `(Xᵐ P)(f) = fᵐ P(f)` for every integer `m` and
every power series `P`, when `f(0) = 0`. -/
theorem substOfIsUnit_single_mul (hf : constantCoeff f = 0) (m : ℤ) (P : R⟦X⟧) :
    substOfIsUnit hu (single m 1 * (P : R⸨X⸩)) =
      ((hu.unit ^ m : R⸨X⸩ˣ) : R⸨X⸩) * ((P.subst f : R⟦X⟧) : R⸨X⸩) :=
  zpow_mul_subst_eq_of_single_mul_eq hu hf (_root_.LaurentSeries.single_order_mul_powerSeriesPart _)

/-- On power series the substitution is the power series substitution: `P(f)`. -/
theorem substOfIsUnit_coe (hf : constantCoeff f = 0) (P : R⟦X⟧) :
    substOfIsUnit hu (P : R⸨X⸩) = ((P.subst f : R⟦X⟧) : R⸨X⸩) := by
  simpa using substOfIsUnit_single_mul hu hf 0 P

/-- The substitution into `0` is `0`. -/
theorem substOfIsUnit_zero (hf : constantCoeff f = 0) : substOfIsUnit hu 0 = 0 := by
  simpa using substOfIsUnit_coe hu hf 0

/-- The substitution is additive: `(H₁ + H₂)(f) = H₁(f) + H₂(f)`, when `f(0) = 0`. -/
theorem substOfIsUnit_add (hf : constantCoeff f = 0) (H₁ H₂ : R⸨X⸩) :
    substOfIsUnit hu (H₁ + H₂) = substOfIsUnit hu H₁ + substOfIsUnit hu H₂ := by
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  obtain ⟨N₁, P₁, rfl⟩ := exists_eq_single_neg_mul_coe H₁
  obtain ⟨N₂, P₂, rfl⟩ := exists_eq_single_neg_mul_coe H₂
  rw [single_neg_mul_coe_eq N₁ N₂, single_neg_mul_coe_eq N₂ N₁, add_comm N₂ N₁, ← mul_add,
    ← _root_.PowerSeries.coe_add, substOfIsUnit_single_mul hu hf, substOfIsUnit_single_mul hu hf,
    substOfIsUnit_single_mul hu hf, subst_add hsf, _root_.PowerSeries.coe_add, mul_add]

/-- The substitution into a monomial: `(c Xᵏ)(f) = c fᵏ` for every integer `k`, when
`f(0) = 0`. -/
theorem substOfIsUnit_single (hf : constantCoeff f = 0) (k : ℤ) (c : R) :
    substOfIsUnit hu (single k c) = c • ((hu.unit ^ k : R⸨X⸩ˣ) : R⸨X⸩) := by
  have h : (single k c : R⸨X⸩) = single k 1 * ((PowerSeries.C c : R⟦X⟧) : R⸨X⸩) := by
    rw [ofPowerSeries_C, HahnSeries.C_apply, single_mul_single, add_zero, one_mul]
  rw [h, substOfIsUnit_single_mul hu hf, subst_C, ← C_mul_eq_smul, mul_comm]
  congr 1
  exact ofPowerSeries_C c

end LaurentSeries

namespace PowerSeries

open COMB.LaurentSeries

/-- **Lagrange inversion for Laurent series, division-free form.** Let `K` be a `ℚ`-algebra, `φ`
a power series over `K` whose constant coefficient is a unit, and `f` the power series with
`f(0) = 0` and `f = X φ(f)`, a unit in `K⸨X⸩`. Then for every Laurent series `H` and every
`n ≥ 1`, `n [Xⁿ] H(f) = [Xⁿ⁻¹] H' φⁿ`. -/
theorem natCast_mul_coeff_substOfIsUnit_of_eq_X_mul_subst {K : Type*} [CommRing K]
    [Algebra ℚ K] {φ f : K⟦X⟧} (hφ : IsUnit (constantCoeff φ)) (hf : constantCoeff f = 0)
    (hfφ : f = X * φ.subst f) (H : K⸨X⸩) {n : ℕ} (hn : 1 ≤ n) :
    (n : K) * (substOfIsUnit (isUnit_coe_of_eq_X_mul_subst hφ hf hfφ) H).coeff n =
      (_root_.LaurentSeries.derivative K H * ((φ ^ n : K⟦X⟧) : K⸨X⸩)).coeff ((n : ℤ) - 1) := by
  set hu := isUnit_coe_of_eq_X_mul_subst hφ hf hfφ
  -- The identity is additive in `H`.
  let Q : K⸨X⸩ → Prop := fun H ↦ (n : K) * (substOfIsUnit hu H).coeff n =
      (_root_.LaurentSeries.derivative K H * ((φ ^ n : K⟦X⟧) : K⸨X⸩)).coeff ((n : ℤ) - 1)
  have hadd : ∀ H₁ H₂, Q H₁ → Q H₂ → Q (H₁ + H₂) := fun H₁ H₂ h₁ h₂ ↦ by
    simp only [Q, substOfIsUnit_add hu hf, coeff_add, map_add, add_mul, mul_add] at h₁ h₂ ⊢
    rw [h₁, h₂]
  -- Power series.
  have hcoe : ∀ P : K⟦X⟧, Q P := fun P ↦ by
    simp only [Q]
    rw [substOfIsUnit_coe hu hf, ← _root_.PowerSeries.coe_derivative,
      ← _root_.PowerSeries.coe_mul, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
      _root_.LaurentSeries.coeff_coe_powerSeries,
      _root_.LaurentSeries.coeff_coe_powerSeries,
      natCast_mul_coeff_subst_of_eq_X_mul_subst hf hfφ P hn]
  -- Monomials, by the formula for integer powers of `f`.
  have hsingle : ∀ (k : ℤ) (c : K), Q (single k c) := fun k c ↦ by
    simp only [Q]
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [substOfIsUnit_single hu hf, HahnSeries.coeff_smul,
      coeff_zpow_of_eq_X_mul_subst hφ hf hfφ k hn,
      _root_.LaurentSeries.derivative_apply, _root_.LaurentSeries.hasseDeriv_single,
      coeff_single_mul, Ring.choose_one_right, Nat.cast_one,
      show (n : ℤ) - 1 - (k - 1) = n - k by ring, smul_eq_mul, zsmul_eq_mul,
      ← map_natCast (algebraMap ℚ K), Algebra.smul_def, ← map_intCast (algebraMap ℚ K)]
    rw [show ∀ x : K, algebraMap ℚ K n * (c * (algebraMap ℚ K (k / n) * x)) =
        algebraMap ℚ K (n * (k / n)) * c * x from fun x ↦ by rw [map_mul]; ring,
      mul_div_cancel₀ _ hn0]
  -- Induction on the number of negative powers of `X`.
  have hneg : ∀ (N : ℕ) (P : K⟦X⟧), Q (single (-(N : ℤ)) 1 * (P : K⸨X⸩)) := by
    intro N
    induction N with
    | zero => intro P; simpa using hcoe P
    | succ N ih =>
      intro P
      have hP : (single (-((N + 1 : ℕ) : ℤ)) 1 : K⸨X⸩) * (P : K⸨X⸩) =
          single (-(N : ℤ)) 1 * ((mk fun p ↦ coeff (p + 1) P : K⟦X⟧) : K⸨X⸩) +
            single (-((N + 1 : ℕ) : ℤ)) (constantCoeff P) := by
        conv_lhs => rw [eq_X_mul_shift_add_const P]
        rw [_root_.PowerSeries.coe_add, _root_.PowerSeries.coe_mul, ofPowerSeries_X,
          ofPowerSeries_C, HahnSeries.C_apply, mul_add, ← mul_assoc, single_mul_single,
          single_mul_single, mul_one, add_zero, one_mul]
        rw [show -((N + 1 : ℕ) : ℤ) + 1 = -(N : ℤ) by omega]
      rw [hP]
      exact hadd _ _ (ih _) (hsingle _ _)
  obtain ⟨N, P, rfl⟩ := exists_eq_single_neg_mul_coe H
  exact hneg N P

/-- **Lagrange inversion for Laurent series over a `ℚ`-algebra** (Stanley EC2, Theorem 5.4.2,
p. 39, and Corollary 5.4.3, (5.65), p. 43; Gessel, Theorem 2.1.1, (2.1.1), p. 214). Let `K` be
a `ℚ`-algebra, `φ` a power series over `K` whose constant coefficient is a unit, and `f` the
power series with `f(0) = 0` and `f = X φ(f)`, a unit in `K⸨X⸩`. Then for every Laurent series
`H` and every `n ≥ 1`, `[Xⁿ] H(f) = (1/n) [Xⁿ⁻¹] H' φⁿ`, where `H(f)` is
`COMB.LaurentSeries.substOfIsUnit`. -/
theorem coeff_substOfIsUnit_of_eq_X_mul_subst {K : Type*} [CommRing K] [Algebra ℚ K]
    {φ f : K⟦X⟧} (hφ : IsUnit (constantCoeff φ)) (hf : constantCoeff f = 0)
    (hfφ : f = X * φ.subst f) (H : K⸨X⸩) {n : ℕ} (hn : 1 ≤ n) :
    (substOfIsUnit (isUnit_coe_of_eq_X_mul_subst hφ hf hfφ) H).coeff n =
      (n : ℚ)⁻¹ •
        (_root_.LaurentSeries.derivative K H * ((φ ^ n : K⟦X⟧) : K⸨X⸩)).coeff ((n : ℤ) - 1) := by
  rw [← natCast_mul_coeff_substOfIsUnit_of_eq_X_mul_subst hφ hf hfφ H hn, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (by omega : n ≠ 0)),
    one_smul]

end PowerSeries

end COMB
