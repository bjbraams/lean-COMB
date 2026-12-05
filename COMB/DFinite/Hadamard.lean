/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Hadamard products and diagonals of power series

The **Hadamard product** of two power series `f = ∑ aₙ Xⁿ` and `g = ∑ bₙ Xⁿ` is the coefficientwise
product `f ⊙ g = ∑ aₙ bₙ Xⁿ`. The **diagonal** of a power series `F = ∑ aₘₙ Xᵐ Yⁿ` in two
variables is the one-variable series `diag F = ∑ aₙₙ Xⁿ`. Both operations are used in synopsis
items 2.5 and 2.6 on algebraic and D-finite series.

## Main definitions

* `COMB.PowerSeries.hadamard f g`: the Hadamard product of `f` and `g`, and
  `COMB.PowerSeries.hadamardBilin`, the same as a bilinear map.
* `COMB.PowerSeries.divX`: the backward shift `f ↦ (f - f(0)) / X`, which commutes with Hadamard
  products.
* `COMB.MvPowerSeries.diagonal F`: the diagonal of a power series in two variables.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, 2nd ed., §6.1, p. 182, and §6.3, p. 194.
-/

public section

open scoped PowerSeries

namespace COMB

namespace PowerSeries

open _root_.PowerSeries

variable {R : Type*} [CommSemiring R]

/-- The Hadamard product `∑ aₙ bₙ Xⁿ` of `f = ∑ aₙ Xⁿ` and `g = ∑ bₙ Xⁿ`. -/
@[expose] noncomputable def hadamard (f g : R⟦X⟧) : R⟦X⟧ :=
  mk fun n ↦ coeff n f * coeff n g

/-- The coefficients of the Hadamard product are the products of the coefficients. -/
@[simp]
theorem coeff_hadamard (f g : R⟦X⟧) (n : ℕ) :
    coeff n (hadamard f g) = coeff n f * coeff n g :=
  coeff_mk _ _

/-- The Hadamard product is commutative. -/
theorem hadamard_comm (f g : R⟦X⟧) : hadamard f g = hadamard g f := by
  ext n
  simp [mul_comm]

/-- The Hadamard product is associative. -/
theorem hadamard_assoc (f g h : R⟦X⟧) :
    hadamard (hadamard f g) h = hadamard f (hadamard g h) := by
  ext n
  simp [mul_assoc]

/-- The Hadamard product with the zero series is zero. -/
@[simp]
theorem hadamard_zero (f : R⟦X⟧) : hadamard f 0 = 0 := by
  ext n
  simp

/-- The Hadamard product of the zero series with any series is zero. -/
@[simp]
theorem zero_hadamard (f : R⟦X⟧) : hadamard 0 f = 0 := by
  ext n
  simp

/-- The Hadamard product distributes over addition in the second factor. -/
theorem hadamard_add (f g h : R⟦X⟧) : hadamard f (g + h) = hadamard f g + hadamard f h := by
  ext n
  simp [mul_add]

/-- The Hadamard product distributes over addition in the first factor. -/
theorem add_hadamard (f g h : R⟦X⟧) : hadamard (f + g) h = hadamard f h + hadamard g h := by
  ext n
  simp [add_mul]

/-- Scalars pull out of the first factor of a Hadamard product. -/
theorem smul_hadamard (c : R) (f g : R⟦X⟧) : hadamard (c • f) g = c • hadamard f g := by
  ext n
  simp [mul_assoc]

/-- Scalars pull out of the second factor of a Hadamard product. -/
theorem hadamard_smul (c : R) (f g : R⟦X⟧) : hadamard f (c • g) = c • hadamard f g := by
  ext n
  simp [mul_left_comm]

/-- The Hadamard product as an `R`-bilinear map. -/
@[expose] noncomputable def hadamardBilin : R⟦X⟧ →ₗ[R] R⟦X⟧ →ₗ[R] R⟦X⟧ :=
  LinearMap.mk₂ R hadamard add_hadamard smul_hadamard hadamard_add hadamard_smul

/-- The bilinear map `hadamardBilin` evaluates to the Hadamard product. -/
@[simp]
theorem hadamardBilin_apply (f g : R⟦X⟧) : hadamardBilin f g = hadamard f g := rfl

/-- The backward shift `∑ aₙ Xⁿ ↦ ∑ aₙ₊₁ Xⁿ`, that is `f ↦ (f - f(0)) / X`, as a linear map. -/
@[expose] noncomputable def divX : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun f := mk fun n ↦ coeff (n + 1) f
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp

/-- The coefficient of `Xⁿ` in the backward shift of `f` is the coefficient of `Xⁿ⁺¹`
in `f`. -/
@[simp]
theorem coeff_divX (f : R⟦X⟧) (n : ℕ) : coeff n (divX f) = coeff (n + 1) f := by
  simp [divX]

/-- The coefficient of `Xⁿ` in the `k`-fold backward shift of `f` is the coefficient of
`Xⁿ⁺ᵏ` in `f`. -/
theorem coeff_iterate_divX (f : R⟦X⟧) (k n : ℕ) : coeff n (divX^[k] f) = coeff (n + k) f := by
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', coeff_divX, ih, add_right_comm, add_assoc]

/-- A power series is `X` times its backward shift plus its constant term. -/
theorem X_mul_divX_add_C (f : R⟦X⟧) : X * divX f + C (constantCoeff f) = f := by
  ext (_ | n) <;> simp [coeff_succ_X_mul]

/-- The backward shift commutes with Hadamard products. -/
theorem divX_hadamard (f g : R⟦X⟧) : divX (hadamard f g) = hadamard (divX f) (divX g) := by
  ext n
  simp

/-- Iterated backward shifts commute with Hadamard products. -/
theorem iterate_divX_hadamard (f g : R⟦X⟧) (k : ℕ) :
    divX^[k] (hadamard f g) = hadamard (divX^[k] f) (divX^[k] g) := by
  ext n
  simp [coeff_iterate_divX]

/-- The Hadamard product with the geometric series `∑ cⁿ Xⁿ` is the rescaling `f(c X)`. -/
theorem hadamard_mk_pow (c : R) (f : R⟦X⟧) : hadamard (mk (c ^ ·)) f = rescale c f := by
  ext n
  simp [coeff_rescale]

end PowerSeries

namespace MvPowerSeries

open _root_.MvPowerSeries

variable {R : Type*} [CommSemiring R]

/-- The diagonal `∑ₙ aₙₙ Xⁿ` of a power series `F = ∑ aₘₙ Xᵐ Yⁿ` in two variables. -/
@[expose] noncomputable def diagonal (F : MvPowerSeries (Fin 2) R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff (Finsupp.single 0 n + Finsupp.single 1 n) F

/-- The `n`-th coefficient of the diagonal is the coefficient of `Xⁿ Yⁿ`. -/
@[simp]
theorem coeff_diagonal (F : MvPowerSeries (Fin 2) R) (n : ℕ) :
    PowerSeries.coeff n (diagonal F) = coeff (Finsupp.single 0 n + Finsupp.single 1 n) F :=
  PowerSeries.coeff_mk _ _

end MvPowerSeries

end COMB
