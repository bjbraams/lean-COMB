/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Exponential generating functions

For a sequence `a : ℕ → A` with values in a `ℚ`-algebra `A`, the exponential generating function
is the formal power series `∑ aₙ Xⁿ / n!`. This file defines it and proves the two operational
rules that the rest of the generating-function development uses: the product of exponential
generating functions is the exponential generating function of the binomial convolution, and the
formal derivative shifts the sequence.

## Main definitions

* `COMB.PowerSeries.egf a`: the exponential generating function `∑ aₙ Xⁿ / n!`.

## Main results

* `COMB.PowerSeries.egf_mul`: `egf a * egf b = egf c` with `cₙ = ∑ₖ (n choose k) aₖ bₙ₋ₖ`.
* `COMB.PowerSeries.derivative_egf`: the derivative of `egf a` is `egf (n ↦ aₙ₊₁)`.
* `COMB.PowerSeries.egf_one`: `egf 1` is Mathlib's `PowerSeries.exp`.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., (7.73), p. 365,
  and (7.75), p. 366.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Proposition 5.1.1, pp. 1–2.
-/

public section

open scoped PowerSeries
open PowerSeries Finset Nat

namespace COMB

namespace PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The exponential generating function `∑ aₙ Xⁿ / n!` of a sequence `a` in a `ℚ`-algebra. -/
noncomputable def egf (a : ℕ → A) : A⟦X⟧ :=
  mk fun n ↦ algebraMap ℚ A (n ! : ℚ)⁻¹ * a n

/-- The coefficient of `Xⁿ` in `egf a` is `aₙ / n!`. -/
@[simp]
theorem coeff_egf (a : ℕ → A) (n : ℕ) :
    coeff n (egf a) = algebraMap ℚ A (n ! : ℚ)⁻¹ * a n := by
  simp [egf]

/-- The constant coefficient of `egf a` is `a₀`. -/
@[simp]
theorem constantCoeff_egf (a : ℕ → A) : constantCoeff (egf a) = a 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf]
  simp

/-- Multiplying the coefficient of `Xⁿ` in `egf a` by `n!` recovers `aₙ`. -/
theorem factorial_mul_coeff_egf (a : ℕ → A) (n : ℕ) : (n ! : A) * coeff n (egf a) = a n := by
  rw [coeff_egf, ← mul_assoc, ← map_natCast (algebraMap ℚ A), ← map_mul,
    mul_inv_cancel₀ (by exact_mod_cast n.factorial_ne_zero), map_one, one_mul]

/-- Every power series over a `ℚ`-algebra is the exponential generating function of the
sequence `n ↦ n! [Xⁿ] P`. -/
theorem egf_factorial_mul_coeff (P : A⟦X⟧) : egf (fun n ↦ (n ! : A) * coeff n P) = P := by
  ext n
  rw [coeff_egf, ← mul_assoc, ← map_natCast (algebraMap ℚ A), ← map_mul,
    inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), map_one, one_mul]

/-- A sequence is determined by its exponential generating function. -/
theorem egf_injective : Function.Injective (egf : (ℕ → A) → A⟦X⟧) := by
  intro a b h
  funext n
  rw [← factorial_mul_coeff_egf a n, ← factorial_mul_coeff_egf b n, h]

/-- Two sequences agree if and only if their exponential generating functions agree. -/
theorem egf_inj {a b : ℕ → A} : egf a = egf b ↔ a = b :=
  egf_injective.eq_iff

/-- The exponential generating function of the constant sequence `1` is `exp`. -/
@[simp]
theorem egf_one : egf (1 : ℕ → A) = exp A := by
  ext n
  simp [coeff_exp]

/-- The exponential generating function is additive. -/
@[simp]
theorem egf_add (a b : ℕ → A) : egf (a + b) = egf a + egf b := by
  ext n
  simp [mul_add]

/-- The exponential generating function commutes with scalar multiplication. -/
@[simp]
theorem egf_smul (c : A) (a : ℕ → A) : egf (c • a) = C c * egf a := by
  ext n
  simp [coeff_C_mul]
  ring

/-- The rational identity `(i! j!)⁻¹ = ((i+j)!)⁻¹ (i+j choose i)`. -/
theorem inv_factorial_mul_inv_factorial (i j : ℕ) :
    ((i ! : ℚ)⁻¹ * (j ! : ℚ)⁻¹) = ((i + j) ! : ℚ)⁻¹ * ((i + j).choose i : ℚ) := by
  rw [Nat.choose_symm_add, ← Nat.add_choose_mul_factorial_mul_factorial i j, Nat.cast_mul,
    Nat.cast_mul]
  have hi : (i ! : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hj : (j ! : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hc : ((i + j).choose j : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left j i)).ne'
  generalize ((i + j).choose j : ℚ) = c at hc ⊢
  field_simp

/-- **Binomial convolution.** The product of two exponential generating functions is the
exponential generating function of the binomial convolution
`cₙ = ∑_{i + j = n} (n choose i) aᵢ bⱼ`. -/
theorem egf_mul (a b : ℕ → A) :
    egf a * egf b =
      egf fun n ↦ ∑ p ∈ antidiagonal n, (n.choose p.1 : A) * a p.1 * b p.2 := by
  ext n
  rw [coeff_mul, coeff_egf, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [mem_antidiagonal] at hp
  subst hp
  simp only [coeff_egf]
  have h := congrArg (algebraMap ℚ A) (inv_factorial_mul_inv_factorial p.1 p.2)
  rw [map_mul, map_mul, map_natCast] at h
  calc algebraMap ℚ A (p.1 ! : ℚ)⁻¹ * a p.1 * (algebraMap ℚ A (p.2 ! : ℚ)⁻¹ * b p.2)
      = (algebraMap ℚ A (p.1 ! : ℚ)⁻¹ * algebraMap ℚ A (p.2 ! : ℚ)⁻¹) * (a p.1 * b p.2) := by
        ring
    _ = _ := by rw [h]; ring

/-- **Shift rule.** The formal derivative of `egf a` is the exponential generating function of
the shifted sequence `n ↦ aₙ₊₁`. -/
theorem derivative_egf (a : ℕ → A) : d⁄dX (egf a) = egf fun n ↦ a (n + 1) := by
  ext n
  rw [coeff_derivative, coeff_egf, coeff_egf]
  have h : ((n + 1 : ℕ) ! : ℚ)⁻¹ * ((n + 1 : ℕ) : ℚ) = (n ! : ℚ)⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    have : (n ! : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
  rw [← h, map_mul, map_natCast]
  push_cast
  ring

end PowerSeries

end COMB
