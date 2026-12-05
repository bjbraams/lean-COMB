/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Polynomial.Pochhammer
import COMB.Stirling.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Lah numbers

The (unsigned) Lah number `L(n, k)` is the number of partitions of an `n`-element set into `k`
nonempty blocks, each of them linearly ordered. This file defines `COMB.lahNumber` by its
recurrence and proves the closed form and the connection between rising and falling factorials
(synopsis items 9.1 and 9.2). The counting interpretation is in `COMB.Lah.Counting`.

## Main definitions

* `COMB.lahNumber n k`: the Lah number `L(n, k)`, defined by `L(0, 0) = 1`, `L(0, k + 1) = 0`,
  `L(n + 1, 0) = 0` and `L(n + 1, k + 1) = (n + k + 1) L(n, k + 1) + L(n, k)`.

## Main results

* `COMB.lahNumber_succ_left`: `L(n + 1, k) = (n + k) L(n, k) + L(n, k - 1)` for `k ≥ 1`.
* `COMB.lahNumber_mul_factorial`, `COMB.lahNumber_eq`: `L(n, k) = (n - 1 choose k - 1) n!/k!` for
  `n, k ≥ 1`.
* `COMB.ascPochhammer_eq_sum_lahNumber_mul_descPochhammer`: `x^(n↑) = ∑ₖ L(n, k) x^(k↓)`.
* `COMB.descPochhammer_eq_sum_lahNumber_mul_ascPochhammer`:
  `x^(n↓) = ∑ₖ (-1)^(n-k) L(n, k) x^(k↑)`.
* `COMB.sum_neg_one_pow_mul_lahNumber_mul_lahNumber`: the matrices `(L(n, k))` and
  `((-1)^(n-k) L(n, k))` are mutually inverse.
* `COMB.sum_signedLah_mul_signedLah`: the matrix `((-1)ⁿ L(n, k))` is an involution.
* `COMB.lahNumber_eq_sum_stirlingFirst_mul_stirlingSecond`: `L(n, k) = ∑ⱼ [n j] {j k}`.

## References

* Ch. A. Charalambides, *Enumerative Combinatorics*, equation (8.44), p. 303, equation (8.41),
  p. 302, Remark 8.6, pp. 304–305, Theorem 8.18, equation (8.53), p. 308, and Theorem 8.19,
  equation (8.54), p. 309.
* L. Comtet, *Advanced Combinatorics*, Theorem 3.3B, [3h], p. 135, and Chapter III,
  Exercise 2, p. 156.
* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., Exercise 6.31,
  p. 312, answer p. 552.
-/

public section

open Polynomial Finset

namespace COMB

/-- The unsigned Lah number `L(n, k)`, the number of partitions of an `n`-element set into `k`
nonempty linearly ordered blocks, defined by its recurrence `L(n + 1, k + 1) =
(n + k + 1) L(n, k + 1) + L(n, k)` with `L(0, 0) = 1` and `L(0, k + 1) = L(n + 1, 0) = 0`.
(Charalambides 2002, equation (8.44), p. 303, and Theorem 8.19, equation (8.54), p. 309.) -/
def lahNumber : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (n + k + 1) * lahNumber n (k + 1) + lahNumber n k

/-- `L(0, 0) = 1`. -/
theorem lahNumber_zero : lahNumber 0 0 = 1 := by
  simp only [lahNumber]

/-- `L(0, k + 1) = 0`: the empty set cannot be split into a positive number of
lists. -/
@[simp]
theorem lahNumber_zero_succ (k : ℕ) : lahNumber 0 (k + 1) = 0 := by
  simp only [lahNumber]

/-- `L(n + 1, 0) = 0`: a nonempty set cannot be split into zero lists. -/
@[simp]
theorem lahNumber_succ_zero (n : ℕ) : lahNumber (n + 1) 0 = 0 := by
  simp only [lahNumber]

/-- The defining recurrence `L(n + 1, k + 1) = (n + k + 1) L(n, k + 1) + L(n, k)` of the
Lah numbers. -/
theorem lahNumber_succ_succ (n k : ℕ) :
    lahNumber (n + 1) (k + 1) = (n + k + 1) * lahNumber n (k + 1) + lahNumber n k := by
  rw [lahNumber]

/-- **Lah recurrence.** For `n ≥ 0` and `k ≥ 1`, `L(n + 1, k) = (n + k) L(n, k) + L(n, k - 1)`.
(Charalambides 2002, Theorem 8.19, equation (8.54), p. 309.) -/
theorem lahNumber_succ_left (n k : ℕ) (hk : k ≠ 0) :
    lahNumber (n + 1) k = (n + k) * lahNumber n k + lahNumber n (k - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  rw [lahNumber_succ_succ, Nat.add_sub_cancel, add_assoc]

/-- `L(n, k) = 0` for `n < k`: an `n`-set cannot be split into more than `n` nonempty
lists. -/
theorem lahNumber_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → lahNumber n k = 0
  | 0, _ + 1, _ => lahNumber_zero_succ _
  | n + 1, k + 1, h => by
    rw [lahNumber_succ_succ, lahNumber_eq_zero_of_lt (by omega : n < k + 1),
      lahNumber_eq_zero_of_lt (by omega : n < k), mul_zero, add_zero]

/-- `L(n, n) = 1`: the only split of an `n`-set into `n` lists uses singletons. -/
@[simp]
theorem lahNumber_self (n : ℕ) : lahNumber n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lahNumber_succ_succ, ih, lahNumber_eq_zero_of_lt n.lt_succ_self, mul_zero,
      zero_add]

/-- **Closed form of the Lah numbers**, without division: for `n, k ≥ 0`,
`L(n + 1, k + 1) (k + 1)! = (n choose k) (n + 1)!`. (Charalambides 2002, equation (8.44),
p. 303; Comtet, Theorem 3.3B, [3h], p. 135.) -/
theorem lahNumber_mul_factorial (n k : ℕ) :
    lahNumber (n + 1) (k + 1) * (k + 1).factorial = n.choose k * (n + 1).factorial := by
  induction n generalizing k with
  | zero => cases k <;> simp [lahNumber_succ_succ]
  | succ n ih =>
    rw [lahNumber_succ_succ, add_mul, mul_assoc, ih]
    rcases k with _ | j
    · simp [Nat.factorial_succ]
    · have h2 := ih j
      rw [Nat.factorial_succ (j + 1), Nat.factorial_succ (n + 1), Nat.choose_succ_succ n j]
      have h := Nat.choose_succ_right_eq n j
      rcases le_or_gt j n with hj | hj
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
        rw [Nat.add_sub_cancel_left] at h
        zify at h h2 ⊢
        linear_combination (j + 2 : ℤ) * h2 + ((j + m + 1).factorial : ℤ) * h
      · rw [Nat.choose_eq_zero_of_lt hj, Nat.choose_eq_zero_of_lt (by omega : n < j + 1)] at *
        zify at h2 ⊢
        linear_combination (j + 2 : ℤ) * h2

/-- **Closed form of the Lah numbers.** For `n, k ≥ 1`, `L(n, k) = (n - 1 choose k - 1) n!/k!`,
the division being exact. (Charalambides 2002, equation (8.44), p. 303; Comtet, Theorem 3.3B,
[3h], p. 135.) -/
theorem lahNumber_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    lahNumber n k = (n - 1).choose (k - 1) * n.factorial / k.factorial := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← lahNumber_mul_factorial,
    Nat.mul_div_cancel _ (Nat.factorial_pos _)]

section Ring

variable (R : Type*) [Ring R]

/-- **Rising factorials in falling factorials.** For `n ≥ 0`, `x^(n↑) = ∑ₖ L(n, k) x^(k↓)` over
any ring. (Charalambides 2002, equation (8.41), p. 302; Graham–Knuth–Patashnik, Exercise 6.31,
p. 312.) -/
theorem ascPochhammer_eq_sum_lahNumber_mul_descPochhammer (n : ℕ) :
    ascPochhammer R n = ∑ k ∈ range (n + 1), (lahNumber n k : R[X]) * descPochhammer R k := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- `x^(k↓) (x + n) = x^((k+1)↓) + (n + k) x^(k↓)`
    have hk (k : ℕ) : descPochhammer R k * (X + (n : R[X])) =
        descPochhammer R (k + 1) + ((n + k : ℕ) : R[X]) * descPochhammer R k := by
      rw [descPochhammer_succ_right, (Nat.cast_commute (n + k) _).eq, ← mul_add]
      congr 1
      push_cast
      abel
    calc ascPochhammer R (n + 1)
        = ∑ k ∈ range (n + 1), (lahNumber n k : R[X]) * descPochhammer R (k + 1) +
            ∑ k ∈ range (n + 1), (lahNumber n k : R[X]) * (((n + k : ℕ) : R[X]) *
              descPochhammer R k) := by
          rw [ascPochhammer_succ_right, ih, sum_mul, ← sum_add_distrib]
          simp_rw [mul_assoc, hk, mul_add]
      _ = ∑ k ∈ range (n + 1), (lahNumber n k : R[X]) * descPochhammer R (k + 1) +
            ∑ k ∈ range (n + 1), (((n + k + 1) * lahNumber n (k + 1) : ℕ) : R[X]) *
              descPochhammer R (k + 1) := by
          congr 1
          rw [sum_range_succ', sum_range_succ]
          rcases n with _ | n
          · simp
          · simp only [lahNumber_succ_zero, Nat.cast_zero, zero_mul, add_zero,
              lahNumber_eq_zero_of_lt (Nat.lt_succ_self _), mul_zero, Nat.cast_zero, zero_mul]
            refine sum_congr rfl fun k _ ↦ ?_
            rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_comm]
            ring_nf
      _ = _ := by
          rw [← sum_add_distrib, sum_range_succ' _ (n + 1)]
          simp only [lahNumber_succ_succ, lahNumber_succ_zero, Nat.cast_zero, zero_mul,
            add_zero, Nat.cast_add, add_mul]
          refine sum_congr rfl fun k _ ↦ ?_
          abel

/-- **Falling factorials in rising factorials.** For `n ≥ 0`,
`x^(n↓) = ∑ₖ (-1)^(n-k) L(n, k) x^(k↑)` over any ring. (Comtet, Chapter III, Exercise 2(2),
p. 156; Charalambides 2002, Theorem 8.18, equation (8.53), p. 308.) -/
theorem descPochhammer_eq_sum_lahNumber_mul_ascPochhammer (n : ℕ) :
    descPochhammer R n =
      ∑ k ∈ range (n + 1), ((-1) ^ (n - k) * lahNumber n k : R[X]) * ascPochhammer R k := by
  have h := congrArg (eval (-X)) (ascPochhammer_eq_sum_lahNumber_mul_descPochhammer R[X] n)
  simp only [ascPochhammer_eval_neg_X, eval_finsetSum, eval_natCast_mul,
    descPochhammer_eval_neg_X] at h
  calc descPochhammer R n = (-1) ^ n * ((-1) ^ n * descPochhammer R n) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    _ = _ := by
      rw [h, mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))
      rw [Nat.add_sub_cancel_left, ← mul_assoc (lahNumber (k + m) k : R[X]),
        ← ((Commute.neg_one_left _).pow_left k).eq, ← mul_assoc, ← mul_assoc, ← pow_add,
        show k + m + k = 2 * k + m by ring, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

end Ring

/-- Multiplying by `(-1)^(n+k)` agrees with multiplying by `(-1)^(n-k)` on Lah numbers, since
`L(n, k) = 0` for `k > n`. -/
theorem neg_one_pow_add_mul_lahNumber (n k : ℕ) :
    ((-1) ^ (n + k) * lahNumber n k : ℤ) = (-1) ^ (n - k) * lahNumber n k := by
  rcases le_or_gt k n with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, show k + m + k = 2 * k + m by ring, pow_add, pow_mul,
      neg_one_sq, one_pow, one_mul]
  · simp [lahNumber_eq_zero_of_lt h]

/-- **Lah inversion.** The matrices `(L(n, k))` and `((-1)^(n-k) L(n, k))` are mutually inverse:
for all `n, m ≥ 0`, `∑ₖ (-1)^(n-k) L(n, k) L(k, m) = δₙₘ`. (Comtet, Chapter III,
Exercise 2(3), p. 156; Riordan, Chapter 2, Problem 16, pp. 43–44.) -/
theorem sum_neg_one_pow_mul_lahNumber_mul_lahNumber (n m : ℕ) :
    ∑ k ∈ range (n + 1), ((-1) ^ (n - k) * lahNumber n k : ℤ) * lahNumber k m =
      if n = m then 1 else 0 := by
  rcases le_or_gt m n with hm | hm
  · -- expand `x^(n↓)` in rising and then in falling factorials
    have h : ∑ j ∈ range (n + 1), C (∑ k ∈ range (n + 1),
          ((-1) ^ (n - k) * lahNumber n k : ℤ) * lahNumber k j) * descPochhammer ℤ j =
        ∑ j ∈ range (n + 1), C (if n = j then (1 : ℤ) else 0) * descPochhammer ℤ j := by
      simp only [apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul, sum_ite_eq,
        mem_range, Nat.lt_succ_self, ite_true]
      conv_rhs => rw [descPochhammer_eq_sum_lahNumber_mul_ascPochhammer]
      simp_rw [map_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [ascPochhammer_eq_sum_lahNumber_mul_descPochhammer, mul_sum]
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [← sum_subset (range_subset_range.mpr (by omega : k + 1 ≤ n + 1)) fun j _ hj ↦ by
        simp only [mem_range, not_lt] at hj
        simp [lahNumber_eq_zero_of_lt (by omega : k < j)]]
      refine sum_congr rfl fun j _ ↦ ?_
      simp [mul_assoc]
    exact eq_of_sum_mul_descPochhammer_eq h hm
  · rw [ite_eq_right (by omega)]
    refine sum_eq_zero fun k hk ↦ ?_
    simp [lahNumber_eq_zero_of_lt (by simp at hk; omega : k < m)]

/-- **The signed Lah matrix is an involution.** With the signed Lah numbers `(-1)ⁿ L(n, k)`,
for all `n, m ≥ 0`, `∑ₖ (-1)ⁿ L(n, k) (-1)ᵏ L(k, m) = δₙₘ`. (Comtet, Chapter III,
Exercise 2(3), p. 156; Charalambides 2002, Theorem 8.18, equation (8.53), p. 308.) -/
theorem sum_signedLah_mul_signedLah (n m : ℕ) :
    ∑ k ∈ range (n + 1),
        ((-1) ^ n * lahNumber n k : ℤ) * ((-1) ^ k * lahNumber k m) =
      if n = m then 1 else 0 := by
  rw [← sum_neg_one_pow_mul_lahNumber_mul_lahNumber]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← neg_one_pow_add_mul_lahNumber, pow_add]
  ring

/-- **Lah numbers through Stirling numbers.** For all `n, k ≥ 0`,
`L(n, k) = ∑ⱼ [n j] {j k}`. (Charalambides 2002, Remark 8.6, pp. 304–305.) -/
theorem lahNumber_eq_sum_stirlingFirst_mul_stirlingSecond (n k : ℕ) :
    lahNumber n k = ∑ j ∈ range (n + 1), Nat.stirlingFirst n j * Nat.stirlingSecond j k := by
  rcases le_or_gt k n with hk | hk
  · have h := eq_sum_coeff_mul_stirlingSecond (c := fun k ↦ (lahNumber n k : ℤ))
      (f := ascPochhammer ℤ n) (by simp [ascPochhammer_eq_sum_lahNumber_mul_descPochhammer ℤ n]) hk
    simp only [coeff_ascPochhammer] at h
    exact_mod_cast h
  · rw [lahNumber_eq_zero_of_lt hk, eq_comm]
    refine sum_eq_zero fun j hj ↦ ?_
    simp [Nat.stirlingSecond_eq_zero_of_lt (by simp at hj; omega : j < k)]

end COMB
