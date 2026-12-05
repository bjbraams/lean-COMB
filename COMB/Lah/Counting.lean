/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Lah.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Fintype.Perm
public import COMB.Bell.Polynomial
public import Mathlib.RingTheory.PowerSeries.Basic
import COMB.Bell.FaaDiBruno
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Lah numbers count partitions into linearly ordered blocks

A partition of a finset `s` into linearly ordered blocks is a partition `P` of `s` together with
a linear order on each block `B`, recorded as a bijection `B ≃ Fin #B`. This file proves that the
number of partitions of an `n`-element finset into `k` linearly ordered blocks is the Lah number
`L(n, k)` (the counting part of synopsis item 9.1).

## Main results

* `COMB.PowerSeries.mk_lahNumber_eq`: `∑ₙ L(n, k) tⁿ/n! = (t/(1 - t))ᵏ/k!`.
* `COMB.MvPolynomial.aeval_factorial_partialBell`: `B_{n,k}(1!, 2!, 3!, …) = L(n, k)`.
* `COMB.card_orderedFinpartition_eq_lahNumber`.

## References

* M. Aigner, *A Course in Enumeration*, Exercises 2.40, 2.41 and 2.46, pp. 76–77.
* Ch. A. Charalambides, *Enumerative Combinatorics*, equation (8.44), p. 303.
* L. Comtet, *Advanced Combinatorics*, Theorem 3.3B, [3h], p. 135.
-/

public section

open Finset

namespace COMB

/-- **Exponential generating function of the Lah numbers.** Over a `ℚ`-algebra, for `k ≥ 0`,
`∑ₙ L(n, k) tⁿ/n! = (t/(1 - t))ᵏ/k!`, where `t/(1 - t) = t ∑ₙ tⁿ`. It is derived from the closed
form of Charalambides 2002, equation (8.44), p. 303. -/
theorem PowerSeries.mk_lahNumber_eq (A : Type*) [CommRing A] [Algebra ℚ A] (k : ℕ) :
    _root_.PowerSeries.mk (fun n ↦ (n.factorial : ℚ)⁻¹ • (lahNumber n k : A)) =
      (k.factorial : ℚ)⁻¹ • (_root_.PowerSeries.X * _root_.PowerSeries.mk 1) ^ k := by
  ext n
  rw [_root_.PowerSeries.coeff_mk, _root_.PowerSeries.coeff_smul]
  rcases k with _ | j
  · rw [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      _root_.PowerSeries.coeff_one]
    rcases n with _ | n
    · rw [lahNumber_zero, ite_eq_left rfl, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
        Nat.cast_one]
    · rw [lahNumber_succ_zero, ite_eq_right n.succ_ne_zero, Nat.cast_zero, smul_zero]
  rw [mul_pow, _root_.PowerSeries.coeff_X_pow_mul', _root_.PowerSeries.mk_one_pow_eq_mk_choose_add]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [_root_.PowerSeries.coeff_mk, Nat.add_sub_cancel_left]
    have hL := lahNumber_mul_factorial (j + m) j
    rw [show j + 1 + m = j + m + 1 by ring]
    rw [Algebra.smul_def, Algebra.smul_def,
      ← map_natCast (algebraMap ℚ A) (lahNumber (j + m + 1) (j + 1)),
      ← map_natCast (algebraMap ℚ A) ((j + m).choose j), ← map_mul, ← map_mul]
    congr 1
    have h1 : ((j + 1).factorial : ℚ) ≠ 0 := by positivity
    have h2 : ((j + m + 1).factorial : ℚ) ≠ 0 := by positivity
    have hL' : (lahNumber (j + m + 1) (j + 1) : ℚ) =
        (j + m).choose j * (j + m + 1).factorial / (j + 1).factorial := by
      rw [eq_div_iff h1]
      exact_mod_cast hL
    rw [hL']
    field_simp
  · rw [lahNumber_eq_zero_of_lt (by omega), Nat.cast_zero, smul_zero, smul_zero]

/-- **Partial Bell polynomials at the factorials.** For `n, k ≥ 0`,
`B_{n,k}(1!, 2!, 3!, …) = L(n, k)`. (Comtet, Theorem 3.3B, [3h], p. 135.) -/
theorem MvPolynomial.aeval_factorial_partialBell (n k : ℕ) :
    _root_.MvPolynomial.aeval (fun m ↦ (m.factorial : ℚ)) (MvPolynomial.partialBell ℚ n k) =
      lahNumber n k := by
  refine PowerSeries.aeval_partialBell_eq_of_mk_eq (A := ℚ)
    (a := fun n ↦ (lahNumber n k : ℚ)) ?_ n
  rw [PowerSeries.mk_lahNumber_eq]
  congr 2
  ext m
  rw [PowerSeries.coeff_egfFromOne]
  rcases m with _ | m
  · simp
  · rw [ite_eq_right m.succ_ne_zero, _root_.PowerSeries.coeff_succ_X_mul,
      _root_.PowerSeries.coeff_mk, Pi.one_apply, smul_eq_mul, inv_mul_cancel₀ (by positivity)]

/-- **Lah numbers count partitions into linearly ordered blocks.** For a finset `s` with `n`
elements and `k ≥ 0`, the number of partitions of `s` into `k` nonempty blocks, each with a
linear order (a bijection of the block onto `Fin` of its size), is `L(n, k)`. (Aigner,
Exercise 2.46, p. 77.) -/
theorem card_orderedFinpartition_eq_lahNumber {α : Type*} [DecidableEq α] (s : Finset α)
    (k : ℕ) :
    Fintype.card (Σ P : {P : Finpartition s // #P.parts = k},
      ∀ B : P.1.parts, (B : Finset α) ≃ Fin #(B : Finset α)) = lahNumber #s k := by
  have hcard : Fintype.card (Σ P : {P : Finpartition s // #P.parts = k},
      ∀ B : P.1.parts, (B : Finset α) ≃ Fin #(B : Finset α)) =
      ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, (#B).factorial := by
    rw [Fintype.card_sigma, sum_subtype (univ.filter fun P : Finpartition s ↦ #P.parts = k)
      (p := fun P : Finpartition s ↦ #P.parts = k) (by simp)]
    refine sum_congr rfl fun P _ ↦ ?_
    rw [Fintype.card_pi, ← prod_coe_sort P.1.parts]
    refine prod_congr rfl fun B _ ↦ ?_
    rw [Fintype.card_equiv (B.1.equivFin), Fintype.card_coe]
  have h := congrArg (_root_.MvPolynomial.aeval (fun m ↦ (m.factorial : ℚ)))
    (MvPolynomial.partialBell_card_eq_sum_finpartition ℚ s k)
  rw [MvPolynomial.aeval_factorial_partialBell, map_sum] at h
  simp only [map_prod, _root_.MvPolynomial.aeval_X] at h
  rw [hcard]
  exact_mod_cast h.symm

end COMB
