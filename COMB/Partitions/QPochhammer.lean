/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The `q`-Pochhammer symbol

For elements `a` and `q` of a commutative ring this file defines the finite `q`-Pochhammer
symbol `(a; q)ₙ = ∏_{i < n} (1 - a qⁱ)` and records its basic algebra. In the ring of formal
power series in `q`, the symbol `(q; q)ₙ = (1 - q)(1 - q²) ⋯ (1 - qⁿ)` has constant coefficient
`1` and is therefore a unit; its inverse is written `Ring.inverse (qPochhammer X X n)`.

## Main definitions

* `COMB.qPochhammer a q n`: the finite `q`-Pochhammer symbol `(a; q)ₙ`.

## Main results

* `COMB.qPochhammer_succ`, `COMB.qPochhammer_succ'`: the two recursions of `(a; q)ₙ₊₁`.
* `COMB.qPochhammer_add`: `(a; q)ₘ₊ₙ = (a; q)ₘ (a qᵐ; q)ₙ`.
* `COMB.map_qPochhammer`: compatibility with ring homomorphisms.
* `COMB.PowerSeries.inverse_qPochhammer_succ_mul`: `(1 - Xⁿ⁺¹) / (X; X)ₙ₊₁ = 1 / (X; X)ₙ`.
* `COMB.PowerSeries.isUnit_qPochhammer`: `(a; q)ₙ` is a unit of `R⟦X⟧` when `a` has
  constant coefficient zero; in particular `(q; q)ₙ` is.

## References

* NIST Digital Library of Mathematical Functions, §17.2, p. 421.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., §1.8, p. 65.
-/

public section

open Finset

namespace COMB

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The finite `q`-Pochhammer symbol `(a; q)ₙ = (1 - a)(1 - a q) ⋯ (1 - a qⁿ⁻¹)`, the empty
product `1` when `n = 0`. -/
def qPochhammer (a q : A) (n : ℕ) : A :=
  ∏ i ∈ range n, (1 - a * q ^ i)

/-- The defining formula `(a; q)ₙ = ∏_{i < n} (1 - a qⁱ)` of the `q`-Pochhammer symbol. -/
theorem qPochhammer_def (a q : A) (n : ℕ) :
    qPochhammer a q n = ∏ i ∈ range n, (1 - a * q ^ i) := by
  simp only [qPochhammer]

/-- `(a; q)₀ = 1`: the empty product. -/
@[simp]
theorem qPochhammer_zero (a q : A) : qPochhammer a q 0 = 1 := by
  simp [qPochhammer]

/-- The recursion `(a; q)ₙ₊₁ = (a; q)ₙ (1 - a qⁿ)`. -/
theorem qPochhammer_succ (a q : A) (n : ℕ) :
    qPochhammer a q (n + 1) = qPochhammer a q n * (1 - a * q ^ n) := by
  simp [qPochhammer, prod_range_succ]

/-- The recursion `(a; q)ₙ₊₁ = (1 - a) (a q; q)ₙ`. -/
theorem qPochhammer_succ' (a q : A) (n : ℕ) :
    qPochhammer a q (n + 1) = (1 - a) * qPochhammer (a * q) q n := by
  simp only [qPochhammer, prod_range_succ', pow_zero, mul_one, pow_succ, mul_assoc]
  rw [mul_comm]
  simp only [mul_comm q]

/-- `(0; q)ₙ = 1`: every factor equals one. -/
@[simp]
theorem qPochhammer_zero_left (q : A) (n : ℕ) : qPochhammer 0 q n = 1 := by
  simp [qPochhammer]

/-- `(a; q)₁ = 1 - a`. -/
@[simp]
theorem qPochhammer_one (a q : A) : qPochhammer a q 1 = 1 - a := by
  simp [qPochhammer]

/-- The splitting `(a; q)ₘ₊ₙ = (a; q)ₘ (a qᵐ; q)ₙ`. -/
theorem qPochhammer_add (a q : A) (m n : ℕ) :
    qPochhammer a q (m + n) = qPochhammer a q m * qPochhammer (a * q ^ m) q n := by
  simp only [qPochhammer, prod_range_add, mul_assoc, ← pow_add]

/-- If `d` divides `a` then `d` divides `(a; q)ₙ - 1`. -/
theorem dvd_qPochhammer_sub_one {a d : A} (h : d ∣ a) (q : A) (n : ℕ) :
    d ∣ qPochhammer a q n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ, show qPochhammer a q n * (1 - a * q ^ n) - 1 =
      (qPochhammer a q n - 1) * (1 - a * q ^ n) - a * q ^ n by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_left h _)

/-- A ring homomorphism maps `(a; q)ₙ` to `(f a; f q)ₙ`. -/
theorem map_qPochhammer (f : A →+* B) (a q : A) (n : ℕ) :
    f (qPochhammer a q n) = qPochhammer (f a) (f q) n := by
  simp [qPochhammer, map_prod]

namespace PowerSeries

open _root_.PowerSeries

variable {R : Type*} [CommRing R]

/-- The constant coefficient of `(a; q)ₙ` in `R⟦X⟧` is `(a₀; q₀)ₙ`. -/
theorem constantCoeff_qPochhammer (a q : R⟦X⟧) (n : ℕ) :
    constantCoeff (qPochhammer a q n) = qPochhammer (constantCoeff a) (constantCoeff q) n :=
  map_qPochhammer _ a q n

/-- If `a` has constant coefficient zero then `(a; q)ₙ` is a unit of `R⟦X⟧`; in particular
`(X; X)ₙ = (1 - X) ⋯ (1 - Xⁿ)` is a unit. -/
theorem isUnit_qPochhammer {a : R⟦X⟧} (ha : constantCoeff a = 0) (q : R⟦X⟧) (n : ℕ) :
    IsUnit (qPochhammer a q n) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_qPochhammer, ha]
  simp [qPochhammer]

/-- The constant coefficient of the inverse of `(X; X)ₙ` is `1`. -/
theorem constantCoeff_inverse_qPochhammer (n : ℕ) :
    constantCoeff (Ring.inverse (qPochhammer (X : R⟦X⟧) X n)) = 1 := by
  have h := Ring.inverse_mul_cancel _ (isUnit_qPochhammer (constantCoeff_X (R := R)) X n)
  have h' := congrArg constantCoeff h
  rw [map_mul, constantCoeff_qPochhammer, constantCoeff_X, map_one] at h'
  simpa [qPochhammer] using h'

/-- The inverses of `(X; X)ₙ` satisfy `(1 - Xⁿ⁺¹) / (X; X)ₙ₊₁ = 1 / (X; X)ₙ`. -/
theorem inverse_qPochhammer_succ_mul (n : ℕ) :
    Ring.inverse (qPochhammer (X : R⟦X⟧) X (n + 1)) * (1 - X ^ (n + 1)) =
      Ring.inverse (qPochhammer (X : R⟦X⟧) X n) := by
  have h1 := Ring.inverse_mul_cancel _ (isUnit_qPochhammer (constantCoeff_X (R := R)) X (n + 1))
  have h2 := Ring.mul_inverse_cancel _ (isUnit_qPochhammer (constantCoeff_X (R := R)) X n)
  have h3 := qPochhammer_succ (X : R⟦X⟧) X n
  linear_combination Ring.inverse (qPochhammer (X : R⟦X⟧) X n) * h1 -
    Ring.inverse (qPochhammer (X : R⟦X⟧) X n) * Ring.inverse (qPochhammer (X : R⟦X⟧) X (n + 1)) *
      h3 - Ring.inverse (qPochhammer (X : R⟦X⟧) X (n + 1)) * (1 - X ^ (n + 1)) * h2

end PowerSeries

end COMB
