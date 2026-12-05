/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Hypergeometric.ShiftInvariant

import Mathlib.Tactic.LinearCombination

/-!
# From a `k`-free recurrence to a telescoper

Let `F` be a proper hypergeometric term and let `L = ∑_{i ≤ I, j ≤ J} c_{ij}(n) N^j K^i` be a
nonzero operator with polynomial coefficients that annihilates `F`, in the sense that
`∑ c_{ij}(n) F(n + j, k + i) / F(n, k) = 0` as rational functions. Writing
`L = A(N) + (K - 1) B(N, K)` with `A(N) = L(N, 1)`, one gets the telescoped recurrence
`A(N) F = G(n, k + 1) - G(n, k)` with `G = -B F`, which is a telescoper as soon as `A ≠ 0`.

If `A = 0`, then `L = (K - 1) L'` and `h = L' F / F` satisfies `h(n, k + 1) ρ = h`, where
`ρ = F(n, k + 1) / F(n, k)`. If `h = 0`, the operator `L'` has lower degree in `K`. Otherwise the
quotient `e = h(n + 1, k) F(n + 1, k) / (h(n, k) F(n, k))` is invariant under `k ↦ k + 1`, hence a
quotient `p(n) / q(n)` of polynomials in `n`, and the operator `(q(n) N - p(n)) L'` annihilates `F`
and has lower degree in `K`. Induction on the degree in `K` produces a telescoper.

## Main results

* `COMB.ProperHypergeometricTerm.exists_telescoper_of_sum_ne_zero`: the telescoper obtained from
  an annihilating operator with `L(N, 1) ≠ 0`.
* `COMB.ProperHypergeometricTerm.exists_telescoper_of_annihilator`: every proper hypergeometric
  term with a nonzero annihilating operator has a telescoper.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, Theorem 6.2.1, p. 107, and its proof.
-/

public section

open Finset MvPolynomial

namespace COMB

namespace ProperHypergeometricTerm

variable {K : Type*} [Field K]

set_option hygiene false in
/-- The field of rational functions in `n = X 0` and `k = X 1`. -/
local notation "𝔽" => FractionRing (MvPolynomial (Fin 2) K)

/-- Summation by parts for the division of an operator by `K - 1`: with the partial sums
`c'_i = -∑_{i' ≤ i} c_{i'}`, `∑_{i < N} c'_i (ρ_{i+1} - ρ_i) = ∑_{i ≤ N} c_i ρ_i -
(∑_{i ≤ N} c_i) ρ_N`. -/
theorem sum_range_neg_partialSum_mul_sub {R : Type*} [CommRing R] (c ρ : ℕ → R) (N : ℕ) :
    ∑ i ∈ range N, -(∑ i' ∈ range (i + 1), c i') * (ρ (i + 1) - ρ i) =
      ∑ i ∈ range (N + 1), c i * ρ i - (∑ i ∈ range (N + 1), c i) * ρ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ _ (N + 1), sum_range_succ (fun i ↦ c i) (N + 1)]
    ring

/-- The shift in `k` of a shift ratio: `ρ(j, i)(n, k + 1) ρ(0, 1) = ρ(j, i + 1)`. -/
theorem shiftFrac_zero_one_shiftRatio_mul [CharZero K] (F : ProperHypergeometricTerm K)
    (j i : ℕ) :
    shiftFrac 0 1 (F.shiftRatio j i) * F.shiftRatio 0 1 = F.shiftRatio j (i + 1) := by
  rw [← shiftRatio_add, zero_add, add_comm]

/-- The shift in `n` of a shift ratio: `ρ(j, i)(n + 1, k) ρ(1, 0) = ρ(j + 1, i)`. -/
theorem shiftFrac_one_zero_shiftRatio_mul [CharZero K] (F : ProperHypergeometricTerm K)
    (j i : ℕ) :
    shiftFrac 1 0 (F.shiftRatio j i) * F.shiftRatio 1 0 = F.shiftRatio (j + 1) i := by
  rw [← shiftRatio_add, zero_add, add_comm]

/-- **Telescoper from an annihilating operator.** If `∑_{i ≤ I, j ≤ J} c_{ij}(n) F(n + j, k + i)`
vanishes and `aⱼ = ∑_i c_{ij}` is not identically zero, then `∑_j aⱼ(n) F(n + j, k)` is
`G(n, k + 1) - G(n, k)` with `G = R F`, `R = -∑_{i, j} c_{ij}(n) ∑_{i' < i} F(n + j, k + i') /
F(n, k)`. -/
theorem exists_telescoper_of_sum_ne_zero [CharZero K] (F : ProperHypergeometricTerm K)
    (I J : ℕ) (c : ℕ → ℕ → Polynomial K) (hc : ∃ j ≤ J, ∑ i ∈ range (I + 1), c i j ≠ 0)
    (hL : ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1), polyInN (c i j) * F.shiftRatio j i = 0) :
    ∃ (J : ℕ) (a : Fin (J + 1) → Polynomial K), (∃ j, a j ≠ 0) ∧
      ∃ u v : MvPolynomial (Fin 2) K, v ≠ 0 ∧
        ∑ j, algebraMap _ (FractionRing (MvPolynomial (Fin 2) K))
            (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (a j)) * F.shiftRatio j 0 =
          algebraMap _ _ (shift 0 1 u) / algebraMap _ _ (shift 0 1 v) * F.shiftRatio 0 1 -
            algebraMap _ _ u / algebraMap _ _ v := by
  refine ⟨J, fun j ↦ ∑ i ∈ range (I + 1), c i j, ?_, ?_⟩
  · obtain ⟨j, hj, h⟩ := hc
    exact ⟨⟨j, by omega⟩, h⟩
  set R : 𝔽 := -∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
    polyInN (c i j) * ∑ i' ∈ range i, F.shiftRatio j i'
  obtain ⟨u, v, hv, hR⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) K) R
  refine ⟨u, v, nonZeroDivisors.ne_zero hv, ?_⟩
  rw [← shiftFrac_div, hR]
  simp only [← polyInN_def]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ polyInN (∑ i ∈ range (I + 1), c i j) *
    F.shiftRatio j 0) (J + 1)]
  calc ∑ j ∈ range (J + 1), polyInN (∑ i ∈ range (I + 1), c i j) * F.shiftRatio j 0
      = ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1), polyInN (c i j) * F.shiftRatio j 0 := by
        rw [sum_comm]
        simp [polyInN_sum, sum_mul]
    _ = ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
          polyInN (c i j) * (F.shiftRatio j 0 - F.shiftRatio j i) := by
        simp only [mul_sub, sum_sub_distrib, hL, sub_zero]
    _ = ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1), polyInN (c i j) *
          ∑ i' ∈ range i, (F.shiftRatio j i' - F.shiftRatio j (i' + 1)) := by
        simp only [sum_range_sub']
    _ = shiftFrac 0 1 R * F.shiftRatio 0 1 - R := by
        simp only [R, map_neg, map_sum, map_mul, shiftFrac_zero_polyInN, neg_mul, sum_mul,
          mul_assoc, shiftFrac_zero_one_shiftRatio_mul, mul_sub, sum_sub_distrib]
        ring

/-- The `n`-shift quotient `e = h(n + 1, k) ρ(1, 0) / h(n, k)` of a solution `h ≠ 0` of
`h(n, k + 1) ρ(0, 1) = h(n, k)` is invariant under `k ↦ k + 1`. -/
theorem shiftFrac_zero_one_shiftFrac_one_zero_div [CharZero K] (F : ProperHypergeometricTerm K)
    {h : 𝔽} (hh : shiftFrac 0 1 h * F.shiftRatio 0 1 = h) (h0 : h ≠ 0) :
    shiftFrac 0 1 (shiftFrac 1 0 h * F.shiftRatio 1 0 / h) =
      shiftFrac 1 0 h * F.shiftRatio 1 0 / h := by
  have hA : shiftFrac 0 1 h ≠ 0 := fun hA ↦ h0 (by rw [← hh, hA, zero_mul])
  have hcomm : shiftFrac 0 1 (shiftFrac 1 0 h) = shiftFrac 1 0 (shiftFrac 0 1 h) := by
    rw [shiftFrac_shiftFrac, shiftFrac_shiftFrac]
  have hB : shiftFrac 0 1 (F.shiftRatio 1 0) * F.shiftRatio 0 1 =
      shiftFrac 1 0 (F.shiftRatio 0 1) * F.shiftRatio 1 0 := by
    rw [← shiftRatio_add, ← shiftRatio_add]
  have e1 := congrArg (shiftFrac 1 0) hh
  rw [map_mul] at e1
  rw [map_div₀, map_mul, hcomm, div_eq_div_iff hA h0, ← e1]
  linear_combination (-(shiftFrac 1 0 (shiftFrac 0 1 h) * shiftFrac 0 1 (F.shiftRatio 1 0))) * hh +
    shiftFrac 1 0 (shiftFrac 0 1 h) * shiftFrac 0 1 h * hB

/-- **Telescoper from a nonzero annihilating operator.** If a proper hypergeometric term with
nonzero polynomial factor is annihilated by a nonzero operator
`∑_{i ≤ I, j ≤ J} c_{ij}(n) N^j K^i` with polynomial coefficients, then it has a telescoper. -/
theorem exists_telescoper_of_annihilator [CharZero K] (F : ProperHypergeometricTerm K)
    (hF : F.poly ≠ 0) (I J : ℕ) (c : ℕ → ℕ → Polynomial K)
    (hc : ∃ i ≤ I, ∃ j ≤ J, c i j ≠ 0)
    (hL : ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1), polyInN (c i j) * F.shiftRatio j i = 0) :
    ∃ (J : ℕ) (a : Fin (J + 1) → Polynomial K), (∃ j, a j ≠ 0) ∧
      ∃ u v : MvPolynomial (Fin 2) K, v ≠ 0 ∧
        ∑ j, algebraMap _ (FractionRing (MvPolynomial (Fin 2) K))
            (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (a j)) * F.shiftRatio j 0 =
          algebraMap _ _ (shift 0 1 u) / algebraMap _ _ (shift 0 1 v) * F.shiftRatio 0 1 -
            algebraMap _ _ u / algebraMap _ _ v := by
  induction I using Nat.strong_induction_on generalizing J c with
  | _ I ih =>
  by_cases hA : ∃ j ≤ J, ∑ i ∈ range (I + 1), c i j ≠ 0
  · exact F.exists_telescoper_of_sum_ne_zero I J c hA hL
  push Not at hA
  obtain _ | I := I
  · exfalso
    obtain ⟨i, hi, j, hj, h⟩ := hc
    obtain rfl : i = 0 := by omega
    exact h (by simpa using hA j hj)
  -- Division by `K - 1`: `L = (K - 1) L'` with `L' = ∑ c'_{ij} N^j K^i`.
  set c' : ℕ → ℕ → Polynomial K := fun i j ↦ -∑ i' ∈ range (i + 1), c i' j with hc'
  have hcc' (i j : ℕ) : c (i + 1) j = c' i j - c' (i + 1) j := by
    simp only [c', sum_range_succ _ (i + 1)]
    ring
  have hc0 (j : ℕ) : c 0 j = -c' 0 j := by simp [c']
  have hctop (j : ℕ) (hj : j ≤ J) : c' (I + 1) j = 0 := by simp [c', hA j hj]
  have hc'ne : ∃ i ≤ I, ∃ j ≤ J, c' i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi, j, hj, h⟩ := hc
    apply h
    rcases i with _ | i
    · rw [hc0, hcon 0 (by omega) j hj, neg_zero]
    · rw [hcc', hcon i (by omega) j hj]
      rcases (show i + 1 ≤ I ∨ i + 1 = I + 1 by omega) with h1 | h1
      · rw [hcon _ h1 j hj, sub_zero]
      · rw [h1, hctop j hj, sub_zero]
  set h : 𝔽 := ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1), polyInN (c' i j) * F.shiftRatio j i
    with hdef
  have hh : shiftFrac 0 1 h * F.shiftRatio 0 1 = h := by
    have key : ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
        polyInN (c' i j) * (F.shiftRatio j (i + 1) - F.shiftRatio j i) = 0 := by
      rw [← hL, sum_comm, sum_comm (s := range (I + 1 + 1))]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ J := by simpa [Nat.lt_succ_iff] using hj
      have := sum_range_neg_partialSum_mul_sub (fun i ↦ polyInN (c i j))
        (fun i ↦ F.shiftRatio j i) (I + 1)
      simp only [c', polyInN_neg, polyInN_sum]
      rw [this, ← polyInN_sum, hA j hj', polyInN_zero, zero_mul, sub_zero]
    rw [← sub_eq_zero, ← key]
    simp only [hdef, map_sum, map_mul, shiftFrac_zero_polyInN, sum_mul, mul_assoc,
      shiftFrac_zero_one_shiftRatio_mul, mul_sub, sum_sub_distrib]
  by_cases h0 : h = 0
  · exact ih I (by omega) J c' hc'ne h0
  -- Multiplication by `q(n) N - p(n)`, where `h(n + 1, k) ρ(1, 0) / h = p(n) / q(n)`.
  have hρ : F.shiftRatio 1 0 ≠ 0 := F.shiftRatio_ne_zero hF 1 0 (Or.inr rfl)
  obtain ⟨p, q, hq, he⟩ := exists_eq_polyInN_div_of_shiftFrac_eq
    (shiftFrac_zero_one_shiftFrac_one_zero_div F hh h0)
  have hq' : polyInN q ≠ 0 := (polyInN_eq_zero_iff q).not.2 hq
  have hp : p ≠ 0 := by
    rintro rfl
    rw [polyInN_zero, zero_div, div_eq_zero_iff] at he
    rcases he with he | he
    · exact mul_ne_zero (fun h1 ↦ h0 (shiftFrac_injective 1 0 (h1.trans (map_zero _).symm)))
        hρ he
    · exact h0 he
  set c'' : ℕ → ℕ → Polynomial K := fun i j ↦
    q * (if j = 0 then 0 else (c' i (j - 1)).comp (Polynomial.X + Polynomial.C ((1 : ℕ) : K))) -
      p * (if j ≤ J then c' i j else 0)
  refine ih I (by omega) (J + 1) c'' ?_ ?_
  · by_contra hcon
    push Not at hcon
    apply absurd hc'ne
    push Not
    intro i hi j hj
    induction j with
    | zero => simpa [c'', hp] using hcon i hi 0 (by omega)
    | succ j ihj => simpa [c'', hp, ihj (by omega), hj] using hcon i hi (j + 1) (by omega)
  · have s1 (i : ℕ) : ∑ j ∈ range (J + 1 + 1), polyInN (if j = 0 then 0 else
        (c' i (j - 1)).comp (Polynomial.X + Polynomial.C ((1 : ℕ) : K))) * F.shiftRatio j i =
        shiftFrac 1 0 (∑ j ∈ range (J + 1), polyInN (c' i j) * F.shiftRatio j i) *
          F.shiftRatio 1 0 := by
      rw [sum_range_succ']
      simp [map_sum, sum_mul, mul_assoc, shiftFrac_polyInN, shiftFrac_one_zero_shiftRatio_mul]
    have s2 (i : ℕ) : ∑ j ∈ range (J + 1 + 1), polyInN (if j ≤ J then c' i j else 0) *
        F.shiftRatio j i = ∑ j ∈ range (J + 1), polyInN (c' i j) * F.shiftRatio j i := by
      rw [sum_range_succ, ite_eq_right (by omega), polyInN_zero, zero_mul, add_zero]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_left (by simpa [Nat.lt_succ_iff] using hj)]
    have he' : shiftFrac 1 0 h * F.shiftRatio 1 0 = polyInN p / polyInN q * h := by
      rw [← he, div_mul_cancel₀ _ h0]
    calc ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1 + 1), polyInN (c'' i j) * F.shiftRatio j i
        = polyInN q * ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1 + 1), polyInN (if j = 0 then 0
            else (c' i (j - 1)).comp (Polynomial.X + Polynomial.C ((1 : ℕ) : K))) *
              F.shiftRatio j i -
          polyInN p * ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1 + 1),
            polyInN (if j ≤ J then c' i j else 0) * F.shiftRatio j i := by
          simp only [c'', polyInN_sub, polyInN_mul, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
      _ = polyInN q * (shiftFrac 1 0 h * F.shiftRatio 1 0) - polyInN p * h := by
          simp only [s1, s2, hdef, map_sum, sum_mul]
      _ = 0 := by
          rw [he', ← mul_assoc, mul_div_cancel₀ _ hq', sub_self]

end ProperHypergeometricTerm

end COMB
