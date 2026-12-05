/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Stirling numbers and factorial powers

This file relates Mathlib's unsigned Stirling numbers of the first kind `Nat.stirlingFirst n k`
(written `[n k]`) and Stirling numbers of the second kind `Nat.stirlingSecond n k` (written
`{n k}`) to the rising and falling factorial polynomials `ascPochhammer` and `descPochhammer`.
It introduces the signed Stirling numbers of the first kind `s(n, k) = (-1)^(n-k) [n k]`.

## Main definitions

* `COMB.signedStirlingFirst n k`: the signed Stirling number of the first kind `s(n, k)`,
  with its recurrence `COMB.signedStirlingFirst_succ_succ` and boundary values.
* `COMB.stirlingSecondMatrix`, `COMB.signedStirlingFirstMatrix`: the truncated triangles.

## Main results

* `COMB.coeff_ascPochhammer`, `COMB.ascPochhammer_eq_sum_stirlingFirst`:
  `x^(n↑) = ∑ₖ [n k] xᵏ`.
* `COMB.coeff_descPochhammer`, `COMB.descPochhammer_eq_sum_signedStirlingFirst`:
  `x^(n↓) = ∑ₖ s(n, k) xᵏ`.
* `COMB.X_pow_eq_sum_stirlingSecond_mul_descPochhammer`: `xⁿ = ∑ₖ {n k} x^(k↓)`.
* `COMB.X_pow_eq_sum_stirlingSecond_mul_ascPochhammer`: `xⁿ = ∑ₖ (-1)^(n-k) {n k} x^(k↑)`.
* `COMB.sum_stirlingSecond_mul_signedStirlingFirst`,
  `COMB.sum_signedStirlingFirst_mul_stirlingSecond`: the orthogonality relations, and their
  matrix form `COMB.stirlingSecondMatrix_mul_signedStirlingFirstMatrix` and
  `COMB.signedStirlingFirstMatrix_mul_stirlingSecondMatrix`.
* `COMB.factorial_mul_stirlingSecond_eq_sum`, `COMB.stirlingSecond_eq_inv_factorial_mul_sum`:
  the explicit formula `{n k} = (1/k!) ∑ⱼ (-1)^(k-j) (k choose j) jⁿ`.
* `COMB.eq_sum_coeff_mul_stirlingSecond`, `COMB.eq_of_sum_mul_descPochhammer_eq`: coefficient
  extraction and uniqueness of expansions in the falling-factorial basis.

These are synopsis items 7.2, 7.3 and the algebraic part of 7.4.

## Implementation notes

The third expansion of 7.2 is TauCeti's
`TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval` evaluated at the indeterminate, and
the explicit formula of 7.4 combines TauCeti's
`TauCeti.fwdDiff_iter_pow_apply_zero` with Mathlib's `fwdDiff_iter_eq_sum_shift`.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., equations
  (6.10)–(6.13), pp. 262–263, equation (6.31), p. 266, and Table 264, p. 264.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., equation (1.28), p. 27,
  equations (1.94a) and (1.94d), p. 74, and Proposition 1.9.1(a), p. 76.
* L. Comtet, *Advanced Combinatorics*, Theorem 5.1A, [1b]–[1d], pp. 204–205.
-/

public section

open Polynomial Finset

namespace COMB

/-- The signed Stirling number of the first kind `s(n, k) = (-1)^(n-k) [n k]`, where `[n k]`
is the unsigned Stirling number of the first kind `Nat.stirlingFirst n k`. It vanishes for
`k > n`. (Stanley, *EC1*, p. 76; Graham–Knuth–Patashnik, p. 263.) -/
def signedStirlingFirst (n k : ℕ) : ℤ :=
  (-1) ^ (n + k) * Nat.stirlingFirst n k

/-- The signed Stirling numbers of the first kind are `s(n, k) = (-1)^{n-k} c(n, k)`,
where `c(n, k)` are the unsigned ones. -/
theorem signedStirlingFirst_def (n k : ℕ) :
    signedStirlingFirst n k = (-1) ^ (n - k) * Nat.stirlingFirst n k := by
  rcases le_or_gt k n with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [signedStirlingFirst, Nat.add_sub_cancel_left, show k + m + k = 2 * k + m by ring,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  · simp [signedStirlingFirst, Nat.stirlingFirst_eq_zero_of_lt h]

/-- `s(n, k) = 0` for `n < k`. -/
theorem signedStirlingFirst_eq_zero_of_lt {n k : ℕ} (h : n < k) : signedStirlingFirst n k = 0 := by
  simp [signedStirlingFirst, Nat.stirlingFirst_eq_zero_of_lt h]

/-- `s(0, 0) = 1`. -/
theorem signedStirlingFirst_zero : signedStirlingFirst 0 0 = 1 := by
  simp [signedStirlingFirst]

/-- `s(n + 1, 0) = 0`. -/
@[simp]
theorem signedStirlingFirst_succ_zero (n : ℕ) : signedStirlingFirst (n + 1) 0 = 0 := by
  simp [signedStirlingFirst, Nat.stirlingFirst_succ_zero]

/-- `s(n, n) = 1`. -/
@[simp]
theorem signedStirlingFirst_self (n : ℕ) : signedStirlingFirst n n = 1 := by
  simp [signedStirlingFirst, ← two_mul, pow_mul, Nat.stirlingFirst_self]

/-- The recurrence `s(n + 1, k + 1) = s(n, k) - n s(n, k + 1)`. -/
theorem signedStirlingFirst_succ_succ (n k : ℕ) :
    signedStirlingFirst (n + 1) (k + 1) =
      signedStirlingFirst n k - n * signedStirlingFirst n (k + 1) := by
  simp only [signedStirlingFirst, Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul]
  ring

variable (R : Type*)

section Semiring

variable [Semiring R]

/-- The coefficient of `xᵏ` in the rising factorial `x^(n↑) = x (x + 1) ⋯ (x + n - 1)` is the
unsigned Stirling number of the first kind `[n k]`, for all `n, k ≥ 0`, over any semiring.
(Graham–Knuth–Patashnik, equation (6.11), p. 263; Stanley, *EC1*, equation (1.28), p. 27.) -/
theorem coeff_ascPochhammer (n k : ℕ) :
    (ascPochhammer R n).coeff k = Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [coeff_one]
  | succ n ih =>
    cases k with
    | zero => simp [coeff_zero_eq_eval_zero]
    | succ k =>
      rw [ascPochhammer_succ_right, mul_add, coeff_add, coeff_mul_X, ← map_natCast C,
        coeff_mul_C, ih, ih, Nat.stirlingFirst_succ_succ]
      push_cast
      rw [add_comm, Nat.cast_comm]

/-- **Rising factorials in powers.** For `n ≥ 0`, `x^(n↑) = ∑ₖ [n k] xᵏ` over any semiring.
(Graham–Knuth–Patashnik, equation (6.11), p. 263.) -/
theorem ascPochhammer_eq_sum_stirlingFirst (n : ℕ) :
    ascPochhammer R n =
      ∑ k ∈ range (n + 1), C (Nat.stirlingFirst n k : R) * X ^ k := by
  ext j
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_ascPochhammer, sum_ite_eq, mem_range]
  split_ifs with h
  · rfl
  · rw [Nat.stirlingFirst_eq_zero_of_lt (by omega), Nat.cast_zero]

end Semiring

section Ring

variable [Ring R]

/-- The coefficient of `xᵏ` in the falling factorial `x^(n↓) = x (x - 1) ⋯ (x - n + 1)` is the
signed Stirling number of the first kind `s(n, k)`, for all `n, k ≥ 0`, over any ring.
(Graham–Knuth–Patashnik, equation (6.13), p. 263; Stanley, *EC1*, p. 76.) -/
theorem coeff_descPochhammer (n k : ℕ) :
    (descPochhammer R n).coeff k = signedStirlingFirst n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [coeff_one, signedStirlingFirst_eq_zero_of_lt]
  | succ n ih =>
    cases k with
    | zero => simp [coeff_zero_eq_eval_zero]
    | succ k =>
      rw [descPochhammer_succ_right, ← map_natCast C, coeff_mul_X_sub_C, ih, ih,
        signedStirlingFirst_succ_succ]
      push_cast
      rw [(Nat.cast_commute n _).eq]

/-- **Falling factorials in powers.** For `n ≥ 0`, `x^(n↓) = ∑ₖ s(n, k) xᵏ` over any ring.
(Graham–Knuth–Patashnik, equation (6.13), p. 263; Stanley, *EC1*, p. 76.) -/
theorem descPochhammer_eq_sum_signedStirlingFirst (n : ℕ) :
    descPochhammer R n =
      ∑ k ∈ range (n + 1), C (signedStirlingFirst n k : R) * X ^ k := by
  ext j
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_descPochhammer, sum_ite_eq, mem_range]
  split_ifs with h
  · rfl
  · rw [signedStirlingFirst_eq_zero_of_lt (by omega), Int.cast_zero]

/-- **Powers in falling factorials**, as a polynomial identity: for `n ≥ 0`,
`xⁿ = ∑ₖ {n k} x^(k↓)` over any ring. (Graham–Knuth–Patashnik, equation (6.10), p. 262.) -/
theorem X_pow_eq_sum_stirlingSecond_mul_descPochhammer (n : ℕ) :
    (X ^ n : R[X]) =
      ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : R[X]) * descPochhammer R k := by
  have h := TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval (R := R[X]) n X
  simpa only [← descPochhammer_map C, eval_map, eval₂_C_X] using h

/-- The rising factorial at `-x` is the signed falling factorial: `(-x)^(n↑) = (-1)ⁿ x^(n↓)`, as
polynomials over any ring. -/
theorem ascPochhammer_eval_neg_X (n : ℕ) :
    (ascPochhammer R[X] n).eval (-X) = (-1) ^ n * descPochhammer R n := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, ← descPochhammer_map C, eval_map, eval₂_C_X]

/-- The falling factorial at `-x` is the signed rising factorial: `(-x)^(n↓) = (-1)ⁿ x^(n↑)`, as
polynomials over any ring. -/
theorem descPochhammer_eval_neg_X (n : ℕ) :
    (descPochhammer R[X] n).eval (-X) = (-1) ^ n * ascPochhammer R n := by
  have := ascPochhammer_eval_neg_eq_descPochhammer (R := R[X]) (-X) n
  rw [neg_neg, ← ascPochhammer_map C, eval_map, eval₂_C_X] at this
  rw [this, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **Powers in rising factorials.** For `n ≥ 0`, `xⁿ = ∑ₖ (-1)^(n-k) {n k} x^(k↑)` over any
ring. (Graham–Knuth–Patashnik, equation (6.12), p. 263.) -/
theorem X_pow_eq_sum_stirlingSecond_mul_ascPochhammer (n : ℕ) :
    (X ^ n : R[X]) =
      ∑ k ∈ range (n + 1),
        ((-1) ^ (n - k) * Nat.stirlingSecond n k : R[X]) * ascPochhammer R k := by
  have h := TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval (R := R[X]) n (-X)
  simp only [descPochhammer_eval_neg_X] at h
  rw [neg_pow] at h
  calc (X ^ n : R[X]) = (-1) ^ n * ((-1) ^ n * X ^ n) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    _ = _ := by
      rw [h, mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))
      rw [Nat.add_sub_cancel_left, ← mul_assoc (Nat.stirlingSecond (k + m) k : R[X]),
        ← ((Commute.neg_one_left _).pow_left k).eq, ← mul_assoc, ← mul_assoc, ← pow_add,
        show k + m + k = 2 * k + m by ring, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

end Ring

/-! ### Orthogonality -/

/-- **Stirling orthogonality.** For all `n, m ≥ 0`, `∑ₖ {n k} s(k, m) = δₙₘ`.
(Stanley, *EC1*, Proposition 1.9.1(a), p. 76; Graham–Knuth–Patashnik, equation (6.31),
p. 266.) -/
theorem sum_stirlingSecond_mul_signedStirlingFirst (n m : ℕ) :
    ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℤ) * signedStirlingFirst k m =
      if n = m then 1 else 0 := by
  have h := congrArg (fun p : ℤ[X] ↦ p.coeff m)
    (X_pow_eq_sum_stirlingSecond_mul_descPochhammer ℤ n)
  simp only [coeff_X_pow, finsetSum_coeff, ← map_natCast C, coeff_C_mul,
    coeff_descPochhammer, Int.cast_id] at h
  rw [← h]
  simp only [eq_comm]

/-- The `N × N` matrix of Stirling numbers of the second kind `({i j})`. -/
def stirlingSecondMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j ↦ Nat.stirlingSecond i j

/-- The `N × N` matrix of signed Stirling numbers of the first kind `(s(i, j))`. -/
def signedStirlingFirstMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j ↦ signedStirlingFirst i j

/-- A sum over `Fin N` of an integer sequence that vanishes beyond the index `n < N` is its sum
over `range (n + 1)`. -/
theorem sum_fin_eq_sum_range {N n : ℕ} (hn : n < N) (f : ℕ → ℤ)
    (hf : ∀ k, n < k → f k = 0) :
    ∑ k : Fin N, f k = ∑ k ∈ range (n + 1), f k := by
  rw [Fin.sum_univ_eq_sum_range f N]
  refine (sum_subset (fun k hk ↦ ?_) fun k _ hk ↦ hf k ?_).symm
  · simp only [mem_range] at hk ⊢
    omega
  · simp only [mem_range] at hk
    omega

/-- The truncated matrices `({i j})` and `(s(i, j))` satisfy `({i j}) (s(i, j)) = 1`.
(Comtet, [5c], p. 213.) -/
theorem stirlingSecondMatrix_mul_signedStirlingFirstMatrix (N : ℕ) :
    stirlingSecondMatrix N * signedStirlingFirstMatrix N = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [stirlingSecondMatrix, signedStirlingFirstMatrix, Matrix.of_apply]
  rw [sum_fin_eq_sum_range (f := fun k ↦ (Nat.stirlingSecond i k : ℤ) * signedStirlingFirst k j)
      i.2 fun k hk ↦ by simp [Nat.stirlingSecond_eq_zero_of_lt hk],
    sum_stirlingSecond_mul_signedStirlingFirst]
  simp [Fin.val_inj]

/-- The truncated matrices `(s(i, j))` and `({i j})` satisfy `(s(i, j)) ({i j}) = 1`.
(Comtet, [5c], p. 213.) -/
theorem signedStirlingFirstMatrix_mul_stirlingSecondMatrix (N : ℕ) :
    signedStirlingFirstMatrix N * stirlingSecondMatrix N = 1 :=
  mul_eq_one_comm.mp (stirlingSecondMatrix_mul_signedStirlingFirstMatrix N)

/-- **Stirling orthogonality.** For all `n, m ≥ 0`, `∑ₖ s(n, k) {k m} = δₙₘ`.
(Stanley, *EC1*, Proposition 1.9.1(a), p. 76; Graham–Knuth–Patashnik, equation (6.31),
p. 266.) -/
theorem sum_signedStirlingFirst_mul_stirlingSecond (n m : ℕ) :
    ∑ k ∈ range (n + 1), signedStirlingFirst n k * Nat.stirlingSecond k m =
      if n = m then 1 else 0 := by
  have h := congrFun (congrFun (signedStirlingFirstMatrix_mul_stirlingSecondMatrix
    (max n m + 1)) ⟨n, by omega⟩) ⟨m, by omega⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [stirlingSecondMatrix, signedStirlingFirstMatrix, Matrix.of_apply, Fin.mk.injEq] at h
  rw [← h, sum_fin_eq_sum_range (n := n)
    (f := fun k ↦ signedStirlingFirst n k * Nat.stirlingSecond k m)
    (by omega) fun k hk ↦ by simp [signedStirlingFirst_eq_zero_of_lt hk]]

/-- **Coefficients in the falling-factorial basis.** If `f = ∑_{k ≤ N} cₖ x^(k↓)` over a
commutative ring, then `cₘ = ∑_{j ≤ N} [xʲ]f · {j m}` for every `m ≤ N`. -/
theorem eq_sum_coeff_mul_stirlingSecond {R : Type*} [CommRing R] {N : ℕ} {c : ℕ → R}
    {f : R[X]} (hf : f = ∑ k ∈ range (N + 1), C (c k) * descPochhammer R k) {m : ℕ}
    (hm : m ≤ N) :
    c m = ∑ j ∈ range (N + 1), f.coeff j * Nat.stirlingSecond j m := by
  have hs (k : ℕ) (hk : k ≤ N) : ∑ j ∈ range (N + 1),
      (signedStirlingFirst k j : R) * Nat.stirlingSecond j m = if k = m then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → R) (sum_signedStirlingFirst_mul_stirlingSecond k m)
    push_cast at this
    rw [← this]
    refine (sum_subset (range_subset_range.mpr (by omega)) fun j _ hj ↦ ?_).symm
    simp only [mem_range, not_lt] at hj
    simp [signedStirlingFirst_eq_zero_of_lt (by omega : k < j)]
  simp_rw [hf, finsetSum_coeff, coeff_C_mul, coeff_descPochhammer, sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum]
  rw [sum_congr rfl fun k hk ↦ by rw [hs k (by simpa [Nat.lt_succ_iff] using hk)]]
  simp [hm]

/-- **Uniqueness of coefficients in the falling-factorial basis.** If
`∑_{k ≤ N} cₖ x^(k↓) = ∑_{k ≤ N} dₖ x^(k↓)` over a commutative ring, then `cₘ = dₘ` for all
`m ≤ N`. -/
theorem eq_of_sum_mul_descPochhammer_eq {R : Type*} [CommRing R] {N : ℕ} {c d : ℕ → R}
    (h : ∑ k ∈ range (N + 1), C (c k) * descPochhammer R k =
      ∑ k ∈ range (N + 1), C (d k) * descPochhammer R k) {m : ℕ} (hm : m ≤ N) :
    c m = d m := by
  rw [eq_sum_coeff_mul_stirlingSecond (c := c) rfl hm,
    eq_sum_coeff_mul_stirlingSecond (c := d) rfl hm, h]

/-! ### The explicit formula -/

/-- **Explicit formula for Stirling numbers of the second kind.** For all `n, k ≥ 0`, in any
ring, `k! {n k} = ∑_{j=0}^k (-1)^(k-j) (k choose j) jⁿ`, with `0⁰ = 1`.
(Stanley, *EC1*, equation (1.94a), p. 74; Comtet, Theorem 5.1A, [1b], p. 204.) -/
theorem factorial_mul_stirlingSecond_eq_sum [Ring R] (n k : ℕ) :
    (k.factorial * Nat.stirlingSecond n k : R) =
      ∑ j ∈ range (k + 1), (-1) ^ (k - j) * (k.choose j : R) * (j : R) ^ n := by
  rw [← TauCeti.fwdDiff_iter_pow_apply_zero, fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [zsmul_eq_mul]

/-- **Explicit formula for Stirling numbers of the second kind.** For all `n, k ≥ 0`, in a
division ring of characteristic zero, `{n k} = (1/k!) ∑_{j=0}^k (-1)^(k-j) (k choose j) jⁿ`, with
`0⁰ = 1`. (Stanley, *EC1*, equation (1.94a), p. 74; Comtet, Theorem 5.1A, [1b], p. 204.) -/
theorem stirlingSecond_eq_inv_factorial_mul_sum (K : Type*) [DivisionRing K] [CharZero K]
    (n k : ℕ) :
    (Nat.stirlingSecond n k : K) =
      (k.factorial : K)⁻¹ *
        ∑ j ∈ range (k + 1), (-1) ^ (k - j) * (k.choose j : K) * (j : K) ^ n := by
  rw [← factorial_mul_stirlingSecond_eq_sum, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero), one_mul]

end COMB
