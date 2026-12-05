/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Partitions.JacobiTripleProduct

/-!
# The Jacobi triple product with series parameters

Let `x, a, b` be power series over a commutative ring `R` with `X ∣ x` and `a b = x`. The Jacobi
triple product identity in the form
`∏_{n ≥ 0} (1 - xⁿ⁺¹) (1 + a xⁿ) (1 + b xⁿ) = ∑_{k ≥ 0} aᵏ x^{k(k-1)/2} + ∑_{k ≥ 1} bᵏ x^{k(k-1)/2}`
holds in `R⟦X⟧`. We prove it in finite form: modulo `X^{m+1}`, the product over `n < N` agrees
with the sums truncated at `N`, for every `N ≥ 3m + 1`.

The proof follows `COMB.PowerSeries.coeff_prod_jacobiTriple_eventually_eq`: expand both products
by the finite `q`-binomial theorem, regroup the double sum according to the difference `k` of the
summation indices (here `aʲ bˡ = a^{j-l} xˡ` for `j ≥ l`), and evaluate each inner sum modulo
`X^{m+1}` with the `q`-Vandermonde identity. With `x = q⁵`, `a = -q²`, `b = -q³` (or `a = -q⁴`,
`b = -q`) this is the product side of the Rogers–Ramanujan identities.

## Main results

* `COMB.PowerSeries.sum_Icc_neg_eq`: splitting a sum over `[-N, N]` into nonnegative and negative
  indices.
* `COMB.PowerSeries.dvd_qPochhammer_mul_prod_sub_sum`: the finite Jacobi triple product
  congruence.

## References

* I. P. Goulden and D. M. Jackson, *Combinatorial Enumeration*, 2.5.24, pp. 91–92.
* NIST Digital Library of Mathematical Functions, 17.8.1, p. 427.
-/

public section

open Finset _root_.PowerSeries
open _root_.Polynomial (aeval aeval_X)

namespace COMB

/-- The identity `2 C(n, 2) + n = n²`. -/
theorem two_mul_choose_two_add (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    nlinarith

namespace PowerSeries

/-- Splitting a sum over the integers in `[-N, N]` into the terms with nonnegative index and
those with negative index. -/
theorem sum_Icc_neg_eq {M : Type*} [AddCommMonoid M] (g : ℤ → M) (N : ℕ) :
    ∑ k ∈ Icc (-(N : ℤ)) N, g k =
      ∑ k ∈ range (N + 1), g k + ∑ k ∈ range N, g (-((k + 1 : ℕ) : ℤ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hI : Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Icc (-(N : ℤ)) N)) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [hI, sum_insert (by simp only [mem_Icc, mem_insert]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, sum_range_succ _ (N + 1),
      sum_range_succ (fun k : ℕ ↦ g (-((k + 1 : ℕ) : ℤ))) N]
    abel

variable {R : Type*} [CommRing R]

/-- **Finite Jacobi triple product with series parameters.** Let `x, a, b ∈ R⟦X⟧` with `X ∣ x`
and `a b = x`. For `N ≥ 3m + 1`, modulo `X^{m+1}`,
`(x; x)_N ∏_{n<N} (1 + a xⁿ)(1 + b xⁿ) ≡ ∑_{k ≤ N} aᵏ x^{k(k-1)/2} + ∑_{1 ≤ k ≤ N} bᵏ x^{k(k-1)/2}`.
-/
theorem dvd_qPochhammer_mul_prod_sub_sum {x a b : R⟦X⟧} (hx : X ∣ x) (hab : a * b = x)
    {m N : ℕ} (hN : 3 * m + 1 ≤ N) :
    X ^ (m + 1) ∣ qPochhammer x x N * ∏ n ∈ range N, ((1 + a * x ^ n) * (1 + b * x ^ n)) -
      (∑ k ∈ range (N + 1), a ^ k * x ^ k.choose 2 +
        ∑ k ∈ range N, b ^ (k + 1) * x ^ (k + 1).choose 2) := by
  rw [← mk_eq_mk_iff_dvd]
  set π := Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ (m + 1)})
  set G : ℕ → ℕ → R⟦X⟧ := fun n j ↦ aeval x (Polynomial.gaussianBinomial ℤ n j) with hG
  have hx0 : constantCoeff x = 0 := by
    obtain ⟨y, rfl⟩ := hx
    simp
  have hU (j : ℕ) : IsUnit (qPochhammer x x j) := isUnit_qPochhammer hx0 x j
  have hdvd {e : ℕ} (he : m + 1 ≤ e) : (X : R⟦X⟧) ^ (m + 1) ∣ x ^ e :=
    (pow_dvd_pow X he).trans (pow_dvd_pow_of_dvd hx e)
  have hz {e : ℕ} (he : m + 1 ≤ e) : π (x ^ e) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hdvd he
  have hπ {f : R⟦X⟧} (hf : (X : R⟦X⟧) ^ (m + 1) ∣ f - 1) : π f = 1 := by
    rw [← map_one π]
    exact mk_eq_mk_iff_dvd.mpr hf
  -- `[N j] ≡ [N N-j]`, both being `≡ 1 / (x; x)ⱼ`
  have hsym {j : ℕ} (hj : j + m ≤ N) : π (G N j) = π (G N (N - j)) := by
    have h1 := hπ (dvd_qPochhammer_mul_aeval_gaussianBinomial_sub_one (R := ℤ) x (n := N) (k := j)
      (by omega) (hU _) (hdvd (by omega)))
    have h2 := hπ (dvd_qPochhammer_sub_mul_aeval_gaussianBinomial_sub_one (R := ℤ) x (n := N)
      (k := N - j) (Nat.sub_le N j) (hU _) (hdvd (by omega)))
    rw [Nat.sub_sub_self (by omega)] at h2
    rw [map_mul] at h1 h2
    exact ((hU j).map π).mul_left_cancel (h1.trans h2.symm)
  -- the coefficient function and the symmetric kernel
  set c : ℤ → R⟦X⟧ := fun k ↦ if 0 ≤ k then a ^ k.natAbs else b ^ k.natAbs with hc
  set F : ℕ → ℕ → R⟦X⟧ := fun j l ↦ x ^ (min j l + j.choose 2 + l.choose 2) * G N j * G N l
    with hF
  have hFsymm (j l : ℕ) : F j l = F l j := by
    simp only [hF, min_comm j l]
    ring
  have hpow (j l : ℕ) : a ^ j * b ^ l = c ((j : ℤ) - l) * x ^ min j l := by
    rcases le_or_gt l j with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hc]
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
        show ((l + d : ℕ) : ℤ) - l = d by push_cast; ring, Int.natAbs_natCast,
        min_eq_right (by omega), ← hab, mul_pow]
      ring
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [hc]
      dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        show ((j : ℤ) - (j + d + 1 : ℕ)).natAbs = d + 1 by omega,
        min_eq_left (by omega), ← hab, mul_pow]
      ring
  have hexp : ∏ n ∈ range N, ((1 + a * x ^ n) * (1 + b * x ^ n)) =
      ∑ p ∈ range (N + 1) ×ˢ range (N + 1), c ((p.1 : ℤ) - p.2) * F p.1 p.2 := by
    rw [prod_mul_distrib, prod_one_add_mul_pow (R := ℤ), prod_one_add_mul_pow (R := ℤ),
      sum_mul_sum, ← sum_product']
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [hF, ← Nat.choose_two_right, pow_add]
    rw [show a ^ p.1 * x ^ p.1.choose 2 * G N p.1 * (b ^ p.2 * x ^ p.2.choose 2 * G N p.2) =
      a ^ p.1 * b ^ p.2 * (x ^ p.1.choose 2 * x ^ p.2.choose 2 * G N p.1 * G N p.2) by ring,
      hpow]
    ring
  -- each inner sum
  have hK (K : ℕ) (hKN : K ≤ N) :
      π (qPochhammer x x N) * π (∑ l ∈ range (N + 1 - K), F (l + K) l) = π (x ^ K.choose 2) := by
    have hFK (l : ℕ) :
        F (l + K) l = x ^ K.choose 2 * (x ^ (l * (K + l)) * G N (l + K) * G N l) := by
      have e : min (l + K) l + (l + K).choose 2 + l.choose 2 = K.choose 2 + l * (K + l) := by
        have h1 := two_mul_choose_two_add (l + K)
        have h2 := two_mul_choose_two_add l
        have h3 := two_mul_choose_two_add K
        rw [min_eq_right (by omega)]
        nlinarith
      simp only [hF]
      rw [e, pow_add]
      ring
    rw [sum_congr rfl fun l _ ↦ hFK l, ← mul_sum, map_mul]
    by_cases hKm : K.choose 2 ≤ m
    · have hKm' : K ≤ m + 1 := by
        by_contra! h
        have := Nat.choose_le_choose 2 (show m + 2 ≤ K by omega)
        rw [Nat.choose_succ_succ', Nat.choose_one_right] at this
        omega
      have hV : G (N + N) (N - K) = ∑ l ∈ range (N - K + 1),
          x ^ ((N - K - l) * (N - l)) * G N l * G N (N - K - l) := by
        simpa only [hG, map_sum, map_mul, map_pow, aeval_X] using
          congrArg (aeval x) (Polynomial.gaussianBinomial_add ℤ N N (N - K))
      rw [← sum_range_reflect] at hV
      have hC : π (qPochhammer x x N) * π (G (N + N) (N - K)) = 1 := by
        have h1 := hπ (dvd_qPochhammer_mul_aeval_gaussianBinomial_sub_one (R := ℤ) x
          (n := N + N) (k := N - K) (by omega) (hU _) (hdvd (by omega)))
        have h2 := mk_eq_mk_iff_dvd.mpr (dvd_qPochhammer_sub_qPochhammer x
          (show N - K ≤ N by omega) (hdvd (by omega)))
        rw [map_mul] at h1
        rw [h2, h1]
      have hS : π (∑ l ∈ range (N + 1 - K), x ^ (l * (K + l)) * G N (l + K) * G N l) =
          π (G (N + N) (N - K)) := by
        rw [hV, show N + 1 - K = N - K + 1 by omega, map_sum, map_sum]
        refine sum_congr rfl fun l hl ↦ ?_
        rw [mem_range] at hl
        rw [show N - K + 1 - 1 - l = N - K - l by omega, show N - K - (N - K - l) = l by omega,
          show N - (N - K - l) = K + l by omega, show N - K - l = N - (l + K) by omega]
        by_cases hl' : l ≤ m
        · simp only [map_mul]
          rw [hsym (j := l + K) (by omega)]
        · rw [map_mul, map_mul, map_mul, map_mul, hz (by nlinarith)]
          ring
      rw [hS, mul_left_comm, hC, mul_one]
    · rw [hz (by omega), zero_mul, mul_zero]
  -- assemble
  have key : π (qPochhammer x x N * ∏ n ∈ range N, ((1 + a * x ^ n) * (1 + b * x ^ n))) =
      π (∑ k ∈ Icc (-(N : ℤ)) N, c k * x ^ k.natAbs.choose 2) := by
    rw [hexp, sum_product_range_eq_sum_Icc N c F hFsymm, mul_sum, map_sum, map_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_Icc] at hk
    rw [mul_left_comm, map_mul, map_mul, map_mul, hK _ (by omega)]
  rw [key, sum_Icc_neg_eq]
  congr 2

end PowerSeries

end COMB
