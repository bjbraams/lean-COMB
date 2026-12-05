/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Lah.Basic
public import COMB.RiordanArray.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Log
import COMB.Stirling.GeneratingFunction
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Exponential Riordan arrays

Let `R` be a `ℚ`-algebra. For power series `g` and `f` over `R` with `f(0) = 0`, the
*exponential Riordan array* `[g, f]` is the lower triangular matrix with entries
`n! [tⁿ] g(t) f(t)ᵏ / k!`, so that column `k` has exponential generating function `g fᵏ / k!`.
These arrays multiply by the law of the ordinary Riordan arrays,
`[g, f] [h, l] = [g · h(f), l(f)]`, so the proper exponential Riordan arrays, with `g(0)` and
`f'(0)` units, form a group isomorphic to the Riordan group (part of synopsis item 12.5).

The standard examples are Pascal's triangle `[eᵗ, t]`, the Stirling arrays `[1, eᵗ - 1]` and
`[1, log (1/(1 - t))]`, and the Lah array `[1, t/(1 - t)]`. The series `log (1/(1 - t))` is
written `-rescale (-1) (log R)`, since Mathlib's `PowerSeries.log R` is `log (1 + t)`, and
`t/(1 - t)` is written `X * mk 1`. The Sheffer correspondence of item 12.5 is in
`COMB.RiordanArray.Sheffer`.

## Main definitions

* `COMB.expRiordanArray g f`: the array with entries `n! [tⁿ] g fᵏ / k!`.
* `COMB.RiordanGroup.toExpArray`: the exponential Riordan array of an element of the Riordan
  group.

## Main results

* `COMB.sum_expRiordanArray_mul`: the fundamental theorem
  `∑ₖ [g, f]_{n,k} aₖ = n! [tⁿ] g(t) A(f(t))` with `A = ∑ aₖ tᵏ / k!`.
* `COMB.sum_expRiordanArray_mul_expRiordanArray`: `[g, f] [h, l] = [g · h(f), l(f)]`.
* `COMB.RiordanGroup.toExpArray_mul`, `COMB.RiordanGroup.toExpArray_one`,
  `COMB.RiordanGroup.toExpArray_injective`: the exponential Riordan arrays form a group of
  lower triangular matrices under matrix multiplication.
* `COMB.expRiordanArray_exp_X`: Pascal's triangle `[eᵗ, t]` has entries `C(n, k)`.
* `COMB.expRiordanArray_one_exp_sub_one`: `[1, eᵗ - 1]` has entries `S(n, k)`.
* `COMB.expRiordanArray_one_neg_rescale_log`: `[1, log (1/(1 - t))]` has the unsigned Stirling
  numbers of the first kind as entries.
* `COMB.expRiordanArray_one_X_mul_mk_one`, `COMB.expRiordanArray_one_X_mul_mk_one_eq_lahNumber`:
  the Lah array `[1, t/(1 - t)]` has entries `L(n, k) = C(n - 1, k - 1) n!/k!` for `n, k ≥ 1`.

## References

* L. W. Shapiro, R. Sprugnoli, P. Barry, G.-S. Cheon, T.-X. He, D. Merlini, W. Wang,
  *The Riordan Group and Applications*, Springer, 2022, Section 6.1: (6.1.1), p. 124, (6.1.2)
  and the group law, p. 125, Example 6.1, p. 125; Section 6.4, pp. 153–154, and p. 170.
-/

public section

open PowerSeries Finset Nat

namespace COMB

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The **exponential Riordan array** `[g, f]`: the matrix with entries
`n! [tⁿ] g(t) f(t)ᵏ / k!`. When `f(0) = 0` it is lower triangular. Shapiro et al., (6.1.1),
p. 124. -/
noncomputable def expRiordanArray (g f : R⟦X⟧) (n k : ℕ) : R :=
  algebraMap ℚ R (n ! / k !) * coeff n (g * f ^ k)

/-- Unfolding lemma for `COMB.expRiordanArray`: the entry is `n!/k! [tⁿ] g(t) f(t)ᵏ`.
Shapiro et al., (6.1.1), p. 124. -/
theorem expRiordanArray_def (g f : R⟦X⟧) (n k : ℕ) :
    expRiordanArray g f n k = algebraMap ℚ R (n ! / k !) * coeff n (g * f ^ k) :=
  (rfl)

/-- The exponential Riordan array `[g, f]` is the Riordan array `(g, f)` conjugated by the
diagonal matrix of factorials. -/
theorem expRiordanArray_eq (g f : R⟦X⟧) (n k : ℕ) :
    expRiordanArray g f n k = algebraMap ℚ R (n ! / k !) * riordanArray g f n k := by
  rw [expRiordanArray_def, riordanArray_def]

/-- An exponential Riordan array `[g, f]` with `f(0) = 0` is lower triangular. -/
theorem expRiordanArray_eq_zero_of_lt (g : R⟦X⟧) {f : R⟦X⟧} (hf : constantCoeff f = 0)
    {n k : ℕ} (hnk : n < k) : expRiordanArray g f n k = 0 := by
  rw [expRiordanArray_eq, riordanArray_eq_zero_of_lt g hf hnk, mul_zero]

/-- Column `0` of `[g, f]` lists the coefficients `n! [tⁿ] g`. -/
@[simp]
theorem expRiordanArray_zero_right (g f : R⟦X⟧) (n : ℕ) :
    expRiordanArray g f n 0 = algebraMap ℚ R (n !) * coeff n g := by
  simp [expRiordanArray_def]

/-- **Fundamental theorem for exponential Riordan arrays.** If `f(0) = 0`, then for every
sequence `(aₖ)` with exponential generating function `A = ∑ aₖ tᵏ / k!`, we have
`∑ₖ [g, f]_{n,k} aₖ = n! [tⁿ] g(t) A(f(t))`. Shapiro et al., (6.1.2), p. 125. -/
theorem sum_expRiordanArray_mul (g : R⟦X⟧) {f : R⟦X⟧} (hf : constantCoeff f = 0)
    (a : ℕ → R) (n : ℕ) :
    ∑ k ∈ range (n + 1), expRiordanArray g f n k * a k =
      algebraMap ℚ R (n !) * coeff n (g * (mk fun k ↦ algebraMap ℚ R (1 / k !) * a k).subst f) := by
  rw [← sum_riordanArray_mul_coeff _ _ hf, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [expRiordanArray_eq, coeff_mk, div_eq_mul_one_div (n ! : ℚ), map_mul]
  ring

/-- **Product of exponential Riordan arrays.** If `f(0) = 0`, the matrix product of `[g, f]`
and `[h, l]` is `[g · h(f), l(f)]`. Shapiro et al., p. 125. -/
theorem sum_expRiordanArray_mul_expRiordanArray (g h l : R⟦X⟧) {f : R⟦X⟧}
    (hf : constantCoeff f = 0) (n k : ℕ) :
    ∑ j ∈ range (n + 1), expRiordanArray g f n j * expRiordanArray h l j k =
      expRiordanArray (g * h.subst f) (l.subst f) n k := by
  rw [expRiordanArray_eq, ← sum_riordanArray_mul_riordanArray _ _ _ hf, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hj : (j ! : ℚ) ≠ 0 := by positivity
  have e : algebraMap ℚ R (n ! / k !) =
      algebraMap ℚ R (n ! / j !) * algebraMap ℚ R (j ! / k !) := by
    rw [← map_mul, div_mul_div_cancel₀ hj]
  rw [expRiordanArray_eq, expRiordanArray_eq, e]
  ring

namespace RiordanGroup

/-- The exponential Riordan array `[d, h]` of an element `(d, h)` of the Riordan group. -/
noncomputable def toExpArray (x : RiordanGroup R) : ℕ → ℕ → R :=
  expRiordanArray x.d x.h

/-- The exponential Riordan array of `(d, h)` is `[d, h]`. Shapiro et al., (6.1.1), p. 124. -/
theorem toExpArray_def (x : RiordanGroup R) : x.toExpArray = expRiordanArray x.d x.h :=
  (rfl)

/-- The proper exponential Riordan arrays multiply by the law of the Riordan group:
`[g, f] [h, l] = [g · h(f), l(f)]`. Shapiro et al., p. 125. -/
theorem toExpArray_mul (x y : RiordanGroup R) (n k : ℕ) :
    (x * y).toExpArray n k = ∑ j ∈ range (n + 1), x.toExpArray n j * y.toExpArray j k := by
  rw [toExpArray, toExpArray, toExpArray,
    sum_expRiordanArray_mul_expRiordanArray _ _ _ x.constantCoeff_h, d_mul, h_mul]

/-- The exponential Riordan array of the identity `[1, t]` is the identity matrix. -/
theorem toExpArray_one (n k : ℕ) :
    (1 : RiordanGroup R).toExpArray n k = if n = k then 1 else 0 := by
  rw [toExpArray, expRiordanArray_eq, ← toArray_def, toArray_one]
  split_ifs with h
  · subst h
    simp [div_self (by positivity : (n ! : ℚ) ≠ 0)]
  · rw [mul_zero]

/-- A proper Riordan array is determined by its exponential Riordan array. -/
theorem toExpArray_injective :
    Function.Injective (toExpArray : RiordanGroup R → ℕ → ℕ → R) := by
  intro x y hxy
  refine toArray_injective (funext fun n ↦ funext fun k ↦ ?_)
  have h := congrFun (congrFun hxy n) k
  rw [toExpArray, toExpArray, expRiordanArray_eq, expRiordanArray_eq] at h
  have hu : algebraMap ℚ R (k ! / n !) * algebraMap ℚ R (n ! / k !) = 1 := by
    rw [← map_mul, div_mul_div_cancel₀ (by positivity : (n ! : ℚ) ≠ 0),
      div_self (by positivity : (k ! : ℚ) ≠ 0), map_one]
  calc x.toArray n k = algebraMap ℚ R (k ! / n !) * (algebraMap ℚ R (n ! / k !) * x.toArray n k)
        := by rw [← mul_assoc, hu, one_mul]
    _ = _ := by rw [toArray_def, h, ← mul_assoc, hu, one_mul, toArray_def]

end RiordanGroup

/-- **Pascal's triangle** is the exponential Riordan array `[eᵗ, t]`: its entries are the
binomial coefficients `C(n, k)`. Shapiro et al., Example 6.1, p. 125. -/
theorem expRiordanArray_exp_X (n k : ℕ) : expRiordanArray (exp R) X n k = (n.choose k : R) := by
  rw [expRiordanArray_def, coeff_mul_X_pow', coeff_exp]
  split_ifs with h
  · rw [← map_mul, ← map_natCast (algebraMap ℚ R), Nat.cast_choose ℚ h]
    congr 1
    field_simp
  · rw [mul_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- The **Stirling array of the second kind** is `[1, eᵗ - 1]`: its entries are the Stirling
numbers of the second kind `S(n, k)`. Shapiro et al., Section 6.4, pp. 153–154. -/
theorem expRiordanArray_one_exp_sub_one (n k : ℕ) :
    expRiordanArray 1 (exp R - 1) n k = (Nat.stirlingSecond n k : R) := by
  have h := congrArg (coeff n) (COMB.PowerSeries.mk_stirlingSecond_eq (A := R) k)
  rw [coeff_mk, coeff_smul] at h
  rw [expRiordanArray_def, one_mul, div_eq_mul_inv, map_mul, mul_assoc,
    ← Algebra.smul_def ((k ! : ℚ)⁻¹), ← h, ← Algebra.smul_def, smul_smul]
  rw [mul_inv_cancel₀ (by positivity : (n ! : ℚ) ≠ 0), one_smul]

/-- The **Stirling array of the first kind** is `[1, log (1/(1 - t))]`: its entries are the
unsigned Stirling numbers of the first kind. Here `log (1/(1 - t)) = -log (1 - t)` is
`-rescale (-1) (log R)`. Shapiro et al., Section 6.4, pp. 153–154, in signed form. -/
theorem expRiordanArray_one_neg_rescale_log (n k : ℕ) :
    expRiordanArray 1 (-rescale (-1 : R) (log R)) n k = (Nat.stirlingFirst n k : R) := by
  have h := congrArg (coeff n) (COMB.PowerSeries.mk_stirlingFirst_eq (A := R) k)
  rw [coeff_mk, coeff_smul] at h
  rw [expRiordanArray_def, one_mul, div_eq_mul_inv, map_mul, mul_assoc,
    ← Algebra.smul_def ((k ! : ℚ)⁻¹), ← h, ← Algebra.smul_def, smul_smul]
  rw [mul_inv_cancel₀ (by positivity : (n ! : ℚ) ≠ 0), one_smul]

/-- The **Lah array** is `[1, t/(1 - t)]`, with `t/(1 - t) = X * mk 1`: for `n, k ≥ 0` its
entry in row `n + 1` and column `k + 1` is the Lah number `C(n, k) (n + 1)!/(k + 1)!`.
Shapiro et al., p. 170, in signed form. -/
theorem expRiordanArray_one_X_mul_mk_one (n k : ℕ) :
    expRiordanArray 1 (X * mk 1) (n + 1) (k + 1) =
      algebraMap ℚ R ((n + 1)! / (k + 1)!) * (n.choose k : R) := by
  rw [expRiordanArray_def, one_mul, mul_pow, coeff_X_pow_mul', mk_one_pow_eq_mk_choose_add]
  split_ifs with h
  · have e : k + (n + 1 - (k + 1)) = n := by omega
    rw [coeff_mk, e]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- The **Lah array** `[1, t/(1 - t)]` has the Lah numbers `L(n, k)` as entries. Shapiro et al.,
p. 170, in signed form. -/
theorem expRiordanArray_one_X_mul_mk_one_eq_lahNumber (n k : ℕ) :
    expRiordanArray (1 : R⟦X⟧) (X * mk 1) n k = (lahNumber n k : R) := by
  have hc : constantCoeff (X * mk 1 : R⟦X⟧) = 0 := by simp
  rcases n with _ | n <;> rcases k with _ | k
  · simp [expRiordanArray_def]
  · rw [expRiordanArray_eq_zero_of_lt _ hc (Nat.succ_pos k), lahNumber_zero_succ, Nat.cast_zero]
  · rw [expRiordanArray_def, pow_zero, mul_one, coeff_one, ite_eq_right (Nat.succ_ne_zero n),
      mul_zero, lahNumber_succ_zero, Nat.cast_zero]
  · have h := lahNumber_mul_factorial n k
    have hq : ((n + 1)! / (k + 1)! : ℚ) * n.choose k = lahNumber (n + 1) (k + 1) := by
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      exact_mod_cast (Nat.mul_comm _ _).trans h.symm
    rw [expRiordanArray_one_X_mul_mk_one, ← map_natCast (algebraMap ℚ R), ← map_mul, hq,
      map_natCast]

end COMB
