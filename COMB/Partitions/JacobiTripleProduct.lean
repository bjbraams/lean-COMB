/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import COMB.Partitions.QVandermonde

/-!
# The Jacobi triple product identity

We work in the ring `R[z, z⁻¹]⟦q⟧` of formal power series in `q` whose coefficients are Laurent
polynomials in `z` over a commutative ring `R`. The theta series `∑_{n ∈ ℤ} zⁿ q^{n²}` is the
power series `COMB.PowerSeries.jacobiThetaSeries R` whose coefficient of `qᵐ` is the sum of `zⁿ`
over the integers `n` with `n² = m`. The Jacobi triple product identity states
`∏_{n ≥ 1} (1 - q^{2n}) (1 + z q^{2n-1}) (1 + z⁻¹ q^{2n-1}) = ∑_{n ∈ ℤ} zⁿ q^{n²}`, the product
converging coefficientwise. Since `R[z, z⁻¹]` carries no topology, convergence is stated
directly: every coefficient of the partial products is eventually that of the theta series.

The proof is through the finite form. By the finite `q`-binomial theorem in base `q²`,
`∏_{n<N} (1 + z q^{2n+1}) = ∑_{j ≤ N} zʲ q^{j²} [N j]_{q²}`. Multiply the expansions for `z` and
`z⁻¹` and collect the powers `zᵏ`. Work modulo `q^{m+1}` with `N ≥ 3m + 1`: there the Gaussian
binomial coefficients `[N l]_{q²}` and `[N N-l]_{q²}` with `l ≤ m` agree with `1 / (q²; q²)ₗ`, and
the `q`-Vandermonde identity `[2N N-k]_{q²} = ∑_l q^{2l(l+k)} [N N-k-l]_{q²} [N l]_{q²}` together
with `(q²; q²)_N [2N N-k]_{q²} ≡ 1` reduces the coefficient of `zᵏ` to `q^{k²}`.

## Main results

* `COMB.PowerSeries.prod_one_add_C_mul_X_pow_two_mul_add_one`: the finite Euler identity
  `∏_{n<N} (1 + c q^{2n+1}) = ∑_{j ≤ N} cʲ q^{j²} [N j]_{q²}`.
* `COMB.PowerSeries.coeff_jacobiThetaSeries_sq`: the coefficient of `q^{n²}` is `zⁿ + z⁻ⁿ` for
  `n ≠ 0`.
* `COMB.PowerSeries.coeff_prod_jacobiTriple_eventually_eq`: the Jacobi triple product identity.

## References

* I. P. Goulden and D. M. Jackson, *Combinatorial Enumeration*, 2.5.24, pp. 91–92.
* Ch. A. Charalambides, *Enumerative Combinatorics*, Theorem 10.11, equation (10.38), p. 394.
* I. Pak, *Partition bijections, a survey*, §6.1.1, p. 38.
-/

public section

open Finset Filter _root_.PowerSeries
open LaurentPolynomial (T)

namespace COMB

namespace PowerSeries

variable (R : Type*) [CommRing R]

/-- The formal theta series `∑_{n ∈ ℤ} zⁿ q^{n²}` in `R[z, z⁻¹]⟦q⟧`: its coefficient of `qᵐ` is
the sum of `zⁿ` over the integers `n` with `n² = m`. -/
noncomputable def jacobiThetaSeries : (LaurentPolynomial R)⟦X⟧ :=
  mk fun m ↦ ∑ n ∈ Icc (-(m : ℤ)) m with n.natAbs ^ 2 = m, T n

/-- The coefficient of `qᵐ` in the theta series is the sum of `zⁿ` over the integers `n`
with `n² = m`. -/
theorem coeff_jacobiThetaSeries (m : ℕ) :
    coeff m (jacobiThetaSeries R) = ∑ n ∈ Icc (-(m : ℤ)) m with n.natAbs ^ 2 = m, T n := by
  simp [jacobiThetaSeries]

/-- The coefficient of `q^{n²}` in the theta series is `zⁿ + z⁻ⁿ` for every integer `n ≠ 0`. -/
theorem coeff_jacobiThetaSeries_sq {n : ℤ} (hn : n ≠ 0) :
    coeff (n.natAbs ^ 2) (jacobiThetaSeries R) = T n + T (-n) := by
  have hs : {m ∈ Icc (-((n.natAbs ^ 2 : ℕ) : ℤ)) (n.natAbs ^ 2 : ℕ) | m.natAbs ^ 2 = n.natAbs ^ 2}
      = {n, -n} := by
    ext m
    simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
    rw [Nat.pow_left_injective two_ne_zero |>.eq_iff, Int.natAbs_eq_natAbs_iff]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    have h1 : (m.natAbs : ℤ) = n.natAbs := by
      rcases h with rfl | rfl <;> simp
    have h2 : (n.natAbs : ℤ) ≤ ((n.natAbs ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_self_pow two_ne_zero _
    constructor <;> cases m.natAbs_eq <;> omega
  rw [coeff_jacobiThetaSeries, hs, sum_pair]
  omega

/-- The coefficient of `qᵐ` in the theta series vanishes when `m` is not a square. -/
theorem coeff_jacobiThetaSeries_of_not_isSquare {m : ℕ} (hm : ¬ IsSquare m) :
    coeff m (jacobiThetaSeries R) = 0 := by
  rw [coeff_jacobiThetaSeries, sum_eq_zero]
  intro n hn
  exact absurd ⟨n.natAbs, by rw [← (mem_filter.mp hn).2, sq]⟩ hm

/-- Regrouping a double sum over `0 ≤ j, l ≤ N` according to the difference `k = j - l`, for a
symmetric `F`. -/
theorem sum_product_range_eq_sum_Icc {M : Type*} [CommSemiring M] (N : ℕ) (c : ℤ → M)
    (F : ℕ → ℕ → M) (hF : ∀ j l, F j l = F l j) :
    ∑ p ∈ range (N + 1) ×ˢ range (N + 1), c ((p.1 : ℤ) - p.2) * F p.1 p.2 =
      ∑ k ∈ Icc (-(N : ℤ)) N, c k * ∑ l ∈ range (N + 1 - k.natAbs), F (l + k.natAbs) l := by
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2) (t := Icc (-(N : ℤ)) N)
    fun p hp ↦ by simp only [mem_product, mem_range] at hp; simp only [mem_Icc]; omega]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_Icc] at hk
  rw [mul_sum]
  refine sum_nbij' (fun p ↦ min p.1 p.2)
    (fun l ↦ if 0 ≤ k then (l + k.natAbs, l) else (l, l + k.natAbs)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp ⊢
    omega
  · intro l hl
    rw [mem_range] at hl
    simp only [mem_filter, mem_product, mem_range]
    split_ifs <;> omega
  · intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp
    split_ifs <;> ext <;> dsimp only <;> omega
  · intro l hl
    split_ifs <;> simp
  · intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp
    rw [← hp.2]
    congr 1
    rcases le_total p.2 p.1 with h | h
    · rw [min_eq_right h]
      congr 1
      omega
    · rw [min_eq_left h, hF]
      congr 1
      omega

/-- **Finite Euler identity in base `q²`.** In `R[z, z⁻¹]⟦q⟧`,
`∏_{n<N} (1 + c q^{2n+1}) = ∑_{j ≤ N} cʲ q^{j²} [N j]_{q²}`. -/
theorem prod_one_add_C_mul_X_pow_two_mul_add_one (c : LaurentPolynomial R) (N : ℕ) :
    ∏ n ∈ range N, (1 + C c * X ^ (2 * n + 1) : (LaurentPolynomial R)⟦X⟧) =
      ∑ j ∈ range (N + 1), C (c ^ j) * X ^ (j ^ 2) *
        _root_.Polynomial.aeval ((X : (LaurentPolynomial R)⟦X⟧) ^ 2)
          (Polynomial.gaussianBinomial (LaurentPolynomial R) N j) := by
  have h := prod_one_add_mul_pow (R := LaurentPolynomial R)
    (C c * X : (LaurentPolynomial R)⟦X⟧) (X ^ 2) N
  convert h using 2 with n _ j _
  · ring
  · have e : j ^ 2 = j + 2 * (j * (j - 1) / 2) := by
      rw [Nat.mul_div_cancel_left' (Nat.even_mul_pred_self j).two_dvd]
      cases j with
      | zero => rfl
      | succ j =>
        rw [Nat.add_sub_cancel]
        ring
    rw [mul_pow, ← pow_mul, map_pow, e, pow_add]
    ring

/-- **Jacobi triple product identity.** In `R[z, z⁻¹]⟦q⟧`, the partial products of
`∏_{n ≥ 1} (1 - q^{2n}) (1 + z q^{2n-1}) (1 + z⁻¹ q^{2n-1})` converge coefficientwise to the
theta series `∑_{n ∈ ℤ} zⁿ q^{n²}`: for every `m` the coefficient of `qᵐ` of the product over
`n ≤ N` equals that of the theta series for all large `N`. -/
theorem coeff_prod_jacobiTriple_eventually_eq (m : ℕ) :
    ∀ᶠ N in atTop, coeff m (∏ n ∈ range N,
        ((1 - X ^ (2 * n + 2)) * (1 + C (T 1) * X ^ (2 * n + 1)) *
          (1 + C (T (-1)) * X ^ (2 * n + 1)) : (LaurentPolynomial R)⟦X⟧)) =
      coeff m (jacobiThetaSeries R) := by
  refine eventually_atTop.mpr ⟨3 * m + 1, fun N hN ↦ ?_⟩
  set S := LaurentPolynomial R
  set x : S⟦X⟧ := X ^ 2 with hx
  set G : ℕ → ℕ → S⟦X⟧ := fun a b ↦
    _root_.Polynomial.aeval x (Polynomial.gaussianBinomial S a b) with hG
  have hfac : ∏ n ∈ range N, ((1 - X ^ (2 * n + 2)) * (1 + C (T 1) * X ^ (2 * n + 1)) *
      (1 + C (T (-1)) * X ^ (2 * n + 1)) : S⟦X⟧) = qPochhammer x x N *
        (∏ n ∈ range N, (1 + C (T 1) * X ^ (2 * n + 1))) *
          ∏ n ∈ range N, (1 + C (T (-1)) * X ^ (2 * n + 1)) := by
    rw [prod_mul_distrib, prod_mul_distrib, qPochhammer_def]
    congr 2
    refine prod_congr rfl fun n _ ↦ ?_
    rw [hx]
    ring
  rw [hfac, prod_one_add_C_mul_X_pow_two_mul_add_one, prod_one_add_C_mul_X_pow_two_mul_add_one,
    mul_assoc, sum_mul_sum, ← sum_product']
  set π := Ideal.Quotient.mk (Ideal.span {(X : S⟦X⟧) ^ (m + 1)})
  set inv : ℕ → S⟦X⟧ := fun j ↦ Ring.inverse (qPochhammer x x j)
  have hx0 : constantCoeff x = 0 := by simp [hx]
  have hU (j : ℕ) : IsUnit (qPochhammer x x j) := isUnit_qPochhammer hx0 x j
  have hinv (j : ℕ) : π (inv j) * π (qPochhammer x x j) = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel _ (hU j), map_one]
  have hdvd {e : ℕ} (he : m + 1 ≤ 2 * e) : (X : S⟦X⟧) ^ (m + 1) ∣ x ^ e := by
    rw [hx, ← pow_mul]
    exact pow_dvd_pow _ he
  have hπ {f : S⟦X⟧} (hf : (X : S⟦X⟧) ^ (m + 1) ∣ f - 1) : π f = 1 := by
    rw [← map_one π]
    exact mk_eq_mk_iff_dvd.mpr hf
  have hz {e : ℕ} (he : m + 1 ≤ e) : π (X ^ e) = 0 := mk_X_pow_eq_zero he
  have hG1 {j : ℕ} (hj : j ≤ N) (h : m + 1 ≤ 2 * (N - j + 1)) : π (G N j) = π (inv j) := by
    have h1 := hπ (dvd_qPochhammer_mul_aeval_gaussianBinomial_sub_one (R := S) x hj (hU _)
      (hdvd h))
    rw [map_mul] at h1
    exact (left_inv_eq_right_inv (hinv j) h1).symm
  have hG2 {i : ℕ} (hi : i ≤ N) (h : m + 1 ≤ 2 * (N - i + 1)) :
      π (G N (N - i)) = π (inv i) := by
    have h1 := hπ (dvd_qPochhammer_sub_mul_aeval_gaussianBinomial_sub_one (R := S) x
      (Nat.sub_le N i) (hU _) (hdvd h))
    rw [map_mul, Nat.sub_sub_self hi] at h1
    exact (left_inv_eq_right_inv (hinv i) h1).symm
  set F : ℕ → ℕ → S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧) ^ (m + 1)} :=
    fun j l ↦ π (X ^ (j ^ 2 + l ^ 2)) * π (inv j) * π (inv l) with hF
  have hFz {j l : ℕ} (h : m < j ∨ m < l) : F j l = 0 := by
    rw [hF]
    dsimp only
    rw [hz (by rcases h with h | h <;> nlinarith), zero_mul, zero_mul]
  have hFsymm (j l : ℕ) : F j l = F l j := by
    simp only [hF]
    rw [add_comm (j ^ 2)]
    ring
  -- the terms of the double sum
  have hterm (p : ℕ × ℕ) (hp : p ∈ range (N + 1) ×ˢ range (N + 1)) :
      π (C (T 1 ^ p.1) * X ^ (p.1 ^ 2) * G N p.1 * (C (T (-1) ^ p.2) * X ^ (p.2 ^ 2) *
        G N p.2)) = π (C (T ((p.1 : ℤ) - p.2))) * F p.1 p.2 := by
    rw [mem_product, mem_range, mem_range] at hp
    have hT : (C (T 1 ^ p.1) * C (T (-1) ^ p.2) : S⟦X⟧) = C (T ((p.1 : ℤ) - p.2)) := by
      rw [← map_mul, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
      congr 2
      ring
    by_cases h : p.1 ≤ m ∧ p.2 ≤ m
    · rw [hF]
      dsimp only
      rw [← hT, pow_add (X : S⟦X⟧) (p.1 ^ 2)]
      simp only [map_mul]
      rw [hG1 (by omega) (by omega), hG1 (by omega) (by omega)]
      ring
    · rw [hFz (by omega), mul_zero,
        show C (T 1 ^ p.1) * X ^ (p.1 ^ 2) * G N p.1 * (C (T (-1) ^ p.2) * X ^ (p.2 ^ 2) *
          G N p.2) = X ^ (p.1 ^ 2 + p.2 ^ 2) * (C (T 1 ^ p.1) * G N p.1 *
            (C (T (-1) ^ p.2) * G N p.2)) by ring,
        map_mul, hz (by rcases not_and_or.mp h with h | h <;> nlinarith), zero_mul]
  -- the Vandermonde identity for each difference `k`
  have hk (k : ℕ) (hkN : k ≤ N) :
      π (qPochhammer x x N) * ∑ l ∈ range (N + 1 - k), F (l + k) l = π (X ^ (k ^ 2)) := by
    by_cases hkm : k ≤ m
    · have hV : G (N + N) (N - k) = ∑ l ∈ range (N - k + 1),
          x ^ ((N - k - l) * (N - l)) * G N l * G N (N - k - l) := by
        simpa only [hG, map_sum, map_mul, map_pow, _root_.Polynomial.aeval_X] using
          congrArg (_root_.Polynomial.aeval x) (Polynomial.gaussianBinomial_add S N N (N - k))
      rw [← sum_range_reflect] at hV
      have hC : π (qPochhammer x x N) * π (G (N + N) (N - k)) = 1 := by
        have h1 := hπ (dvd_qPochhammer_mul_aeval_gaussianBinomial_sub_one (R := S) x
          (n := N + N) (k := N - k) (by omega) (hU _) (hdvd (by omega)))
        have h2 := mk_eq_mk_iff_dvd.mpr (dvd_qPochhammer_sub_qPochhammer x
          (show N - k ≤ N by omega) (hdvd (by omega)))
        rw [map_mul] at h1
        rw [h2, h1]
      calc π (qPochhammer x x N) * ∑ l ∈ range (N + 1 - k), F (l + k) l
          = π (qPochhammer x x N) * π (X ^ (k ^ 2) * G (N + N) (N - k)) := by
            rw [hV, show N + 1 - k = N - k + 1 by omega]
            congr 1
            rw [mul_sum, map_sum]
            refine sum_congr rfl fun l hl ↦ ?_
            rw [mem_range] at hl
            rw [show N - k + 1 - 1 - l = N - k - l by omega,
              show N - k - (N - k - l) = l by omega, show N - (N - k - l) = k + l by omega,
              show N - k - l = N - (k + l) by omega]
            by_cases hl' : l ≤ m
            · have hXX : π (X ^ (k ^ 2)) * π (x ^ (l * (k + l))) =
                  π (X ^ ((l + k) ^ 2 + l ^ 2)) := by
                rw [← map_mul, hx, ← pow_mul, ← pow_add]
                congr 2
                ring
              rw [hF]
              dsimp only
              simp only [map_mul]
              rw [hG2 (i := k + l) (by omega) (by omega), hG1 (j := l) (by omega) (by omega), ← hXX,
                add_comm l k]
              ring
            · rw [hFz (by omega),
                show X ^ (k ^ 2) * (x ^ (l * (k + l)) * G N (N - (k + l)) * G N l) =
                  X ^ (k ^ 2 + 2 * (l * (k + l))) * (G N (N - (k + l)) * G N l) by
                    rw [hx, ← pow_mul]; ring,
                map_mul, hz (by nlinarith), zero_mul]
        _ = π (X ^ (k ^ 2)) := by
            rw [map_mul, mul_left_comm, hC, mul_one]
    · rw [hz (by nlinarith), sum_eq_zero fun l _ ↦ hFz (by omega), mul_zero]
  -- assemble
  have key : π (qPochhammer x x N * ∑ p ∈ range (N + 1) ×ˢ range (N + 1),
      C (T 1 ^ p.1) * X ^ (p.1 ^ 2) * G N p.1 * (C (T (-1) ^ p.2) * X ^ (p.2 ^ 2) * G N p.2)) =
        π (∑ k ∈ Icc (-(N : ℤ)) N, C (T k) * X ^ (k.natAbs ^ 2)) := by
    rw [map_mul, map_sum, sum_congr rfl hterm,
      sum_product_range_eq_sum_Icc N (fun k ↦ π (C (T k))) F hFsymm, mul_sum, map_sum]
    refine sum_congr rfl fun k hk' ↦ ?_
    rw [mem_Icc] at hk'
    rw [mul_left_comm, hk _ (by omega), map_mul]
  refine (coeff_eq_of_mk_eq key (Nat.lt_succ_self m)).trans ?_
  rw [coeff_jacobiThetaSeries, map_sum]
  simp only [coeff_C_mul_X_pow]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext n
  simp only [mem_filter, mem_Icc]
  have := Nat.le_self_pow two_ne_zero n.natAbs
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2.symm⟩ <;> omega

end PowerSeries

end COMB
