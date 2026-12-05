/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import COMB.FormalSeries.SubstCoeff
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Formal differential equations

Let `A` be a commutative `ℚ`-algebra. This file treats two existence and uniqueness theorems
for formal differential equations (synopsis item 1.8).

* The linear equation `y' = a y`, for `a ∈ A⟦X⟧`, has for every `c ∈ A` the unique solution
  `y = c exp (∫ a)` with `y(0) = c`, where `∫ a` is the antiderivative of `a` with constant
  term zero, `COMB.PowerSeries.integral a`.
* The equation `y' = F(X, y)`, for a power series `F ∈ A⟦X, Y⟧` in two variables, has a unique
  solution `y` with `y(0) = 0`.

The antiderivative uses TauCeti's derivative formula for `∑ₙ sₙ Xⁿ / n`
(`PowerSeries.derivative_mk_inv_smul`, in `TauCeti.RingTheory.PowerSeries.Log`).

## Main definitions

* `COMB.PowerSeries.integral a`: the antiderivative `∫ a` of `a` with constant term zero.

## Main results

* `COMB.PowerSeries.derivative_integral`: `(∫ a)' = a`.
* `COMB.PowerSeries.eq_integral_iff`: `∫ a` is the only series with derivative `a` and constant
  term zero.
* `COMB.PowerSeries.derivative_eq_mul_iff`: `y' = a y` and `y(0) = c` if and only if
  `y = c exp (∫ a)`.
* `COMB.PowerSeries.existsUnique_derivative_eq_mul`: existence and uniqueness for `y' = a y`.
* `COMB.PowerSeries.existsUnique_derivative_eq_subst`: existence and uniqueness of the solution of
  `y' = F(X, y)` with `y(0) = 0` (`COMB.PowerSeries.exists_derivative_eq_subst`,
  `COMB.PowerSeries.eq_of_derivative_eq_subst`).

## References

* I. P. Goulden and D. M. Jackson, *Combinatorial Enumeration*, 1.1.5 (3), p. 4.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Example 1.1.11, p. 9.
* S. K. Lando, *Lectures on Generating Functions*, Theorem 5.10, p. 82 (the equation
  `y' = F(x, y)` for `F` polynomial in `y`).
-/

public section

open PowerSeries
open scoped PowerSeries

namespace COMB

namespace PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The formal antiderivative `∫ a = ∑ₙ [Xⁿ⁻¹] a Xⁿ / n` of a power series `a` over a
`ℚ`-algebra, the antiderivative with constant term zero. -/
@[expose] noncomputable def integral (a : A⟦X⟧) : A⟦X⟧ :=
  mk fun n ↦ (n : ℚ)⁻¹ • coeff (n - 1) a

/-- The coefficient of `Xⁿ` in the formal antiderivative of `a` is `aₙ₋₁/n` (and zero for
`n = 0`). -/
theorem coeff_integral (a : A⟦X⟧) (n : ℕ) :
    coeff n (integral a) = (n : ℚ)⁻¹ • coeff (n - 1) a := by
  simp [integral]

/-- The antiderivative has constant term zero. -/
@[simp]
theorem constantCoeff_integral (a : A⟦X⟧) : constantCoeff (integral a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_integral, Nat.cast_zero, inv_zero, zero_smul]

/-- The derivative of the antiderivative `∫ a` is `a`. -/
@[simp]
theorem derivative_integral (a : A⟦X⟧) : d⁄dX (integral a) = a := by
  rw [integral, derivative_mk_inv_smul]
  ext n
  simp

/-- `∫ a` is the unique series with derivative `a` and constant term zero. -/
theorem eq_integral_iff {a y : A⟦X⟧} : y = integral a ↔ d⁄dX y = a ∧ constantCoeff y = 0 := by
  have : HasUniqueDiv A := .of_module_rat A
  refine ⟨by rintro rfl; simp, fun ⟨h₁, h₂⟩ ↦ derivative.ext ?_ ?_⟩ <;> simp [h₁, h₂]

/-- The series `exp (∫ a)` satisfies `y' = a y`. -/
theorem derivative_exp_integral (a : A⟦X⟧) :
    d⁄dX ((exp A).subst (integral a)) = a * (exp A).subst (integral a) := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' (constantCoeff_integral a)),
    derivative_exp, derivative_integral, mul_comm]

/-- **Linear formal differential equations.** Over a `ℚ`-algebra, a power series `y` satisfies
`y' = a y` and `y(0) = c` if and only if `y = c exp (∫ a)`. -/
theorem derivative_eq_mul_iff {a y : A⟦X⟧} {c : A} :
    d⁄dX y = a * y ∧ constantCoeff y = c ↔ y = C c * (exp A).subst (integral a) := by
  have : HasUniqueDiv A := .of_module_rat A
  set E := (exp A).subst (integral a)
  have hE₀ : constantCoeff E = 1 := constantCoeff_subst_exp (constantCoeff_integral a)
  have hE : d⁄dX E = a * E := derivative_exp_integral a
  refine ⟨fun ⟨hy, hc⟩ ↦ ?_, ?_⟩
  · let u : A⟦X⟧ˣ := (isUnit_iff_constantCoeff.mpr (hE₀ ▸ isUnit_one)).unit
    have hu : (u : A⟦X⟧) = E := rfl
    have hu₀ : constantCoeff (↑u⁻¹ : A⟦X⟧) = 1 := by
      have h := congrArg constantCoeff u.inv_mul
      rwa [map_mul, hu, hE₀, mul_one, map_one] at h
    have key : y * ↑u⁻¹ = C c := by
      refine derivative.ext ?_ ?_
      · rw [Derivation.leibniz, derivative_inv, hy, hu, hE, derivative_C, smul_eq_mul,
          smul_eq_mul]
        linear_combination (-(a * y) * ↑u⁻¹ : A⟦X⟧) * congrArg (· * (1 : A⟦X⟧))
          (show (↑u⁻¹ : A⟦X⟧) * E = 1 from hu ▸ u.inv_mul)
      · simp [hu₀, hc]
    rw [← key, mul_assoc, ← hu, u.inv_mul, mul_one]
  · rintro rfl
    refine ⟨?_, by simp [hE₀]⟩
    rw [Derivation.leibniz, hE, derivative_C, smul_zero, add_zero, smul_eq_mul]
    ring

/-- **Linear formal differential equations.** Over a `ℚ`-algebra, for `a ∈ A⟦X⟧` and `c ∈ A`
the equation `y' = a y` has a unique solution with `y(0) = c`. -/
theorem existsUnique_derivative_eq_mul (a : A⟦X⟧) (c : A) :
    ∃! y : A⟦X⟧, d⁄dX y = a * y ∧ constantCoeff y = c :=
  ⟨_, derivative_eq_mul_iff.2 rfl, fun _ hy ↦ derivative_eq_mul_iff.1 hy⟩

/-- Uniqueness for `y' = F(X, y)`: over a `ℚ`-algebra there is at most one solution `y` with
`y(0) = 0`. -/
theorem eq_of_derivative_eq_subst (F : MvPowerSeries (Fin 2) A) {y z : A⟦X⟧}
    (hy : d⁄dX y = F.subst ![(X : A⟦X⟧), y]) (hy₀ : constantCoeff y = 0)
    (hz : d⁄dX z = F.subst ![(X : A⟦X⟧), z]) (hz₀ : constantCoeff z = 0) : z = y := by
  have : HasUniqueDiv A := .of_module_rat A
  refine eq_of_coeff_eq_of_forall_lt fun n ih ↦ ?_
  rcases n with _ | m
  · simp [hz₀, hy₀]
  have h : coeff m (d⁄dX z) = coeff m (d⁄dX y) := by
    rw [hz, hy]
    refine coeff_subst_eq_coeff_subst F (constantCoeff_pair hz₀) (constantCoeff_pair hy₀)
      (n := m + 1) (fun i k hk ↦ ?_) (by omega)
    fin_cases i
    · rfl
    · exact ih k hk
  rw [coeff_derivative, coeff_derivative, ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul, mul_comm,
    ← nsmul_eq_mul] at h
  exact (smul_right_inj (Nat.succ_ne_zero m)).mp h

/-- Existence for `y' = F(X, y)`: over a `ℚ`-algebra there is a solution `y` with `y(0) = 0`. -/
theorem exists_derivative_eq_subst (F : MvPowerSeries (Fin 2) A) :
    ∃ y : A⟦X⟧, d⁄dX y = F.subst ![(X : A⟦X⟧), y] ∧ constantCoeff y = 0 := by
  -- The degree-by-degree approximations.
  let g : ℕ → A⟦X⟧ := fun n ↦ Nat.rec 0
    (fun n gn ↦ gn + C (((n + 1 : ℕ) : ℚ)⁻¹ • coeff n (F.subst ![X, gn])) * X ^ (n + 1)) n
  have hg_succ (n : ℕ) : g (n + 1) =
      g n + C (((n + 1 : ℕ) : ℚ)⁻¹ • coeff n (F.subst ![X, g n])) * X ^ (n + 1) := rfl
  have hg₀ (n : ℕ) : constantCoeff (g n) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [hg_succ, ih]
  have hcoeff_succ (n k : ℕ) (hk : k ≠ n + 1) : coeff k (g (n + 1)) = coeff k (g n) := by
    rw [hg_succ, map_add, coeff_C_mul_X_pow, ite_eq_right hk, add_zero]
  have hhigh (n : ℕ) : ∀ k, n < k → coeff k (g n) = 0 := by
    induction n with
    | zero => simp [g]
    | succ n ih => intro k hk; rw [hcoeff_succ n k (by omega), ih k (by omega)]
  -- The approximations stabilize; their limit is the solution.
  obtain ⟨y, hy⟩ := exists_coeff_eq_of_coeff_succ_eq g hcoeff_succ
  have hy₀ : constantCoeff y = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hy 0 0 le_rfl, coeff_zero_eq_constantCoeff_apply,
      hg₀]
  refine ⟨y, ?_, hy₀⟩
  ext n
  have h1 : coeff n (F.subst ![X, y]) = coeff n (F.subst ![X, g n]) :=
    coeff_subst_eq_coeff_subst F (constantCoeff_pair hy₀) (constantCoeff_pair (hg₀ n))
      (n := n + 1) (fun i k hk ↦ by fin_cases i <;> simp [hy n k (by omega)]) (by omega)
  rw [h1, coeff_derivative, hy (n + 1) (n + 1) le_rfl, hg_succ, map_add, coeff_C_mul_X_pow,
    ite_eq_left rfl, hhigh n (n + 1) (by omega), zero_add, ← Nat.cast_add_one, mul_comm,
    ← map_natCast (algebraMap ℚ A), ← Algebra.smul_def, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

/-- **Formal differential equations.** Over a `ℚ`-algebra, for every power series `F(X, Y)` in
two variables the equation `y' = F(X, y)` has a unique solution `y` with `y(0) = 0`. Here
`F(X, y)` is the substitution of `X` and `y` for the two variables of `F`. -/
theorem existsUnique_derivative_eq_subst (F : MvPowerSeries (Fin 2) A) :
    ∃! y : A⟦X⟧, d⁄dX y = F.subst ![(X : A⟦X⟧), y] ∧ constantCoeff y = 0 :=
  let ⟨y, hy, hy₀⟩ := exists_derivative_eq_subst F
  ⟨y, ⟨hy, hy₀⟩, fun _ ⟨hz, hz₀⟩ ↦ eq_of_derivative_eq_subst F hy hy₀ hz hz₀⟩

end PowerSeries

end COMB
