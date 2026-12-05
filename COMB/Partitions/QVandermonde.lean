/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Partitions.GaussianBinomial
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The `q`-Vandermonde identity and the limit of Gaussian binomial coefficients

This file proves the `q`-Vandermonde identity
`[a+b c]_q = ∑_{l ≤ c} q^{(c-l)(a-l)} [a l]_q [b c-l]_q`
and the congruence that expresses the limit `[n k]_q → 1 / (q; q)ₖ` as `n → ∞`: when `(q; q)ₙ₋ₖ`
is invertible, `(q; q)ₖ [n k]_q ≡ 1` modulo `q^{n-k+1}`. The Gaussian binomial coefficients are
evaluated at an element `x` of an arbitrary commutative ring through `Polynomial.aeval`.

## Main results

* `COMB.Polynomial.gaussianBinomial_add`: the `q`-Vandermonde identity.
* `COMB.Polynomial.gaussianBinomial_succ_succ'`: the dual `q`-Pascal rule
  `[n+1 k+1]_q = q^{n-k} [n k]_q + [n k+1]_q`.
* `COMB.sum_pow_mul_aeval_gaussianBinomial_mul_qPochhammer`: the finite Cauchy identity
  `∑_{i ≤ M} x^{i(i+c)} [M i]_x (x^{c+i+1}; x)_{M-i} = 1`, the key identity of Bailey's lemma.
* `COMB.prod_one_add_mul_pow`: the finite `q`-binomial theorem
  `∏_{i<n} (1 + a qⁱ) = ∑_{k ≤ n} aᵏ q^{k(k-1)/2} [n k]_q` in any algebra.
* `COMB.dvd_qPochhammer_mul_aeval_gaussianBinomial_sub_one`: `(x; x)ₖ [n k]_x ≡ 1` modulo any
  divisor of `x^{n-k+1}`, when `(x; x)ₙ₋ₖ` is a unit.
* `COMB.dvd_qPochhammer_sub_mul_aeval_gaussianBinomial_sub_one`: `(x; x)ₙ₋ₖ [n k]_x ≡ 1`
  modulo any divisor of `x^{k+1}`, when `(x; x)ₖ` is a unit.

## References

* M. Aigner, *A Course in Enumeration*, §1.6, p. 38.
* NIST Digital Library of Mathematical Functions, 17.2.27, p. 421.
-/

public section

open Finset

namespace COMB

namespace Polynomial

open _root_.Polynomial

variable (R : Type*) [CommSemiring R]

/-- **`q`-Vandermonde identity.** In `R[q]`,
`[a+b c]_q = ∑_{l=0}^{c} q^{(c-l)(a-l)} [a l]_q [b c-l]_q`. -/
theorem gaussianBinomial_add (a b c : ℕ) :
    gaussianBinomial R (a + b) c = ∑ l ∈ range (c + 1),
      X ^ ((c - l) * (a - l)) * gaussianBinomial R a l * gaussianBinomial R b (c - l) := by
  induction a generalizing c with
  | zero =>
    rw [sum_range_succ', sum_eq_zero fun l _ ↦ by simp]
    simp
  | succ a ih =>
    cases c with
    | zero => simp
    | succ c =>
      rw [Nat.add_right_comm, gaussianBinomial_succ_succ, ih, ih]
      conv_rhs => rw [sum_range_succ']
      conv_lhs => rw [sum_range_succ' _ (c + 1), mul_add, mul_sum]
      simp only [Nat.add_sub_add_right, gaussianBinomial_succ_succ, gaussianBinomial_zero_right,
        Nat.sub_zero, mul_one, mul_add, add_mul, sum_add_distrib, add_assoc]
      refine congrArg (_ + ·) (congrArg₂ (· + ·) (sum_congr rfl fun l hl ↦ ?_) (by ring))
      by_cases h : l + 1 ≤ a
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hl))
        rw [show l + 1 + d - (l + 1) = d by omega, show l + e - l = e by omega,
          show l + 1 + d - l = d + 1 by omega]
        ring
      · rw [gaussianBinomial_eq_zero_of_lt R (by omega)]
        simp

end Polynomial

namespace Polynomial

open _root_.Polynomial

variable {R : Type*} [CommRing R]

/-- The ratio of consecutive Gaussian binomial coefficients:
`(1 - q^{k+1}) [n k+1]_q = (1 - q^{n-k}) [n k]_q`. -/
theorem one_sub_X_pow_mul_gaussianBinomial_succ (n k : ℕ) :
    (1 - X ^ (k + 1)) * gaussianBinomial R n (k + 1) =
      (1 - X ^ (n - k)) * gaussianBinomial R n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      rw [gaussianBinomial_succ_succ, gaussianBinomial_zero_right, gaussianBinomial_zero_right,
        Nat.sub_zero]
      rw [gaussianBinomial_zero_right, Nat.sub_zero] at h
      linear_combination X * h
    | succ k =>
      rw [gaussianBinomial_succ_succ, gaussianBinomial_succ_succ]
      by_cases hk : k + 1 ≤ n
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        have h1 := ih (k + 1)
        have h0 := ih k
        rw [show k + 1 + d - (k + 1) = d by omega] at h1
        rw [show k + 1 + d - k = d + 1 by omega] at h0
        rw [show k + 1 + d + 1 - (k + 1) = d + 1 by omega]
        linear_combination X ^ (k + 2) * h1 + h0
      · rw [gaussianBinomial_eq_zero_of_lt R (show n < k + 1 by omega),
          gaussianBinomial_eq_zero_of_lt R (show n < k + 1 + 1 by omega),
          show n + 1 - (k + 1) = 0 by omega]
        simp

/-- The dual `q`-Pascal rule `[n+1 k+1]_q = q^{n-k} [n k]_q + [n k+1]_q`. -/
theorem gaussianBinomial_succ_succ' (n k : ℕ) :
    gaussianBinomial R (n + 1) (k + 1) =
      X ^ (n - k) * gaussianBinomial R n k + gaussianBinomial R n (k + 1) := by
  rw [gaussianBinomial_succ_succ]
  linear_combination (-1 : R[X]) * one_sub_X_pow_mul_gaussianBinomial_succ (R := R) n k

end Polynomial

section Limit

open _root_.Polynomial COMB.Polynomial

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The quotient formula evaluated at `x`: for `k ≤ n`, `(x; x)ₖ (x; x)ₙ₋ₖ [n k]_x = (x; x)ₙ`. -/
theorem qPochhammer_mul_qPochhammer_mul_aeval_gaussianBinomial (x : A) {n k : ℕ} (h : k ≤ n) :
    qPochhammer x x k * qPochhammer x x (n - k) * aeval x (gaussianBinomial R n k) =
      qPochhammer x x n := by
  have e := congrArg (aeval x) (Polynomial.qPochhammer_mul_qPochhammer_mul_gaussianBinomial
    (R := R) h)
  have hq (j : ℕ) : aeval x (qPochhammer (X : R[X]) X j) = qPochhammer x x j := by
    simpa using map_qPochhammer (aeval (R := R) x).toRingHom X X j
  simpa only [map_mul, hq] using e

/-- **The limit `[n k]_x → 1 / (x; x)ₖ`.** For `k ≤ n`, if `(x; x)ₙ₋ₖ` is a unit and `d` divides
`x^{n-k+1}`, then `d` divides `(x; x)ₖ [n k]_x - 1`. -/
theorem dvd_qPochhammer_mul_aeval_gaussianBinomial_sub_one (x : A) {n k : ℕ} (h : k ≤ n)
    (hu : IsUnit (qPochhammer x x (n - k))) {d : A} (hd : d ∣ x ^ (n - k + 1)) :
    d ∣ qPochhammer x x k * aeval x (gaussianBinomial R n k) - 1 := by
  have e := qPochhammer_mul_qPochhammer_mul_aeval_gaussianBinomial (R := R) x h
  rw [← Nat.sub_add_cancel h, qPochhammer_add, Nat.sub_add_cancel h] at e
  have e' : qPochhammer x x k * aeval x (gaussianBinomial R n k) =
      qPochhammer (x * x ^ (n - k)) x k :=
    hu.mul_left_cancel (by linear_combination e)
  rw [e']
  exact dvd_qPochhammer_sub_one (by rwa [← pow_succ']) x k

/-- **The limit `[n k]_x → 1 / (x; x)ₙ₋ₖ`.** For `k ≤ n`, if `(x; x)ₖ` is a unit and `d` divides
`x^{k+1}`, then `d` divides `(x; x)ₙ₋ₖ [n k]_x - 1`. -/
theorem dvd_qPochhammer_sub_mul_aeval_gaussianBinomial_sub_one (x : A) {n k : ℕ} (h : k ≤ n)
    (hu : IsUnit (qPochhammer x x k)) {d : A} (hd : d ∣ x ^ (k + 1)) :
    d ∣ qPochhammer x x (n - k) * aeval x (gaussianBinomial R n k) - 1 := by
  have e := qPochhammer_mul_qPochhammer_mul_aeval_gaussianBinomial (R := R) x h
  rw [← Nat.add_sub_cancel' h, qPochhammer_add, Nat.add_sub_cancel' h] at e
  have e' : qPochhammer x x (n - k) * aeval x (gaussianBinomial R n k) =
      qPochhammer (x * x ^ k) x (n - k) :=
    hu.mul_left_cancel (by linear_combination e)
  rw [e']
  exact dvd_qPochhammer_sub_one (by rwa [← pow_succ']) x _

/-- For `j ≤ n`, if `d` divides `x^{j+1}` then `d` divides `(x; x)ₙ - (x; x)ⱼ`. -/
theorem dvd_qPochhammer_sub_qPochhammer (x : A) {n j : ℕ} (h : j ≤ n) {d : A}
    (hd : d ∣ x ^ (j + 1)) : d ∣ qPochhammer x x n - qPochhammer x x j := by
  rw [← Nat.add_sub_cancel' h, qPochhammer_add,
    show ∀ a b : A, a * b - a = a * (b - 1) from fun a b ↦ by ring]
  exact dvd_mul_of_dvd_right (dvd_qPochhammer_sub_one (by rwa [← pow_succ']) x _) _

/-- The coefficient of `tᵏ` in `∏_{i<n} (1 + a qⁱ t)` is `aᵏ q^{k(k-1)/2} [n k]_q`, for `a` and
`q` in an `R`-algebra `A`. -/
theorem coeff_prod_one_add_C_mul_pow_mul_X (a q : A) (n k : ℕ) :
    (∏ i ∈ range n, (1 + C (a * q ^ i) * X : A[X])).coeff k =
      a ^ k * q ^ (k * (k - 1) / 2) * aeval q (gaussianBinomial R n k) := by
  induction n generalizing a k with
  | zero => cases k <;> simp [coeff_one]
  | succ n ih =>
    have hprod : ∏ i ∈ range (n + 1), (1 + C (a * q ^ i) * X : A[X]) =
        (1 + C a * X) * ∏ i ∈ range n, (1 + C (a * q * q ^ i) * X) := by
      rw [prod_range_succ', mul_comm]
      simp [pow_succ, mul_assoc, mul_comm q]
    rw [hprod]
    cases k with
    | zero =>
      rw [add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero,
        add_zero, ih]
      simp
    | succ k =>
      rw [add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, ih, ih,
        gaussianBinomial_succ_succ, Nat.triangle_succ]
      simp only [map_add, map_mul, map_pow, aeval_X]
      ring

/-- **Finite `q`-binomial theorem.** For `a` and `q` in an `R`-algebra `A`,
`∏_{i<n} (1 + a qⁱ) = ∑_{k=0}^{n} aᵏ q^{k(k-1)/2} [n k]_q`. -/
theorem prod_one_add_mul_pow (a q : A) (n : ℕ) :
    ∏ i ∈ range n, (1 + a * q ^ i) =
      ∑ k ∈ range (n + 1), a ^ k * q ^ (k * (k - 1) / 2) * aeval q (gaussianBinomial R n k) := by
  have hdeg : (∏ i ∈ range n, (1 + C (a * q ^ i) * X : A[X])).natDegree < n + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ?_)
    refine (sum_le_sum fun i _ ↦ (natDegree_add_le_of_degree_le (by simp)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le) :
        natDegree (1 + C (a * q ^ i) * X : A[X]) ≤ 1)).trans ?_
    simp
  have h := eval_eq_sum_range' hdeg 1
  simp only [eval_prod, eval_add, eval_one, eval_mul, eval_C, eval_X, mul_one, one_pow] at h
  rw [h]
  exact sum_congr rfl fun k _ ↦ coeff_prod_one_add_C_mul_pow_mul_X a q n k

/-- **A finite Cauchy identity.** For `x` in an `R`-algebra `A` and all `M, c`,
`∑_{i ≤ M} x^{i(i+c)} [M i]_x (x^{c+i+1}; x)_{M-i} = 1`. Dividing by `(x; x)_{M+c}`, this is
`∑_{i ≤ M} x^{i(i+c)} / ((x; x)ᵢ (x; x)_{M-i} (x; x)_{c+i}) = 1 / ((x; x)_M (x; x)_{M+c})`, the key
identity of Bailey's lemma. -/
theorem sum_pow_mul_aeval_gaussianBinomial_mul_qPochhammer (x : A) (M c : ℕ) :
    ∑ i ∈ range (M + 1), x ^ (i * (i + c)) * aeval x (gaussianBinomial R M i) *
      qPochhammer (x ^ (c + i + 1)) x (M - i) = 1 := by
  induction M generalizing c with
  | zero => simp
  | succ M ih =>
    have hP (k : ℕ) : aeval x (gaussianBinomial R (M + 1) (k + 1)) =
        x ^ (M - k) * aeval x (gaussianBinomial R M k) +
          aeval x (gaussianBinomial R M (k + 1)) := by
      simpa only [map_add, map_mul, map_pow, aeval_X] using
        congrArg (aeval x) (Polynomial.gaussianBinomial_succ_succ' (R := R) M k)
    have hu (j : ℕ) (hj : j ≤ M) : x ^ (j * (j + c)) * aeval x (gaussianBinomial R M j) *
        qPochhammer (x ^ (c + j + 1)) x (M + 1 - j) = (1 - x ^ (M + c + 1)) *
          (x ^ (j * (j + c)) * aeval x (gaussianBinomial R M j) *
            qPochhammer (x ^ (c + j + 1)) x (M - j)) := by
      rw [show M + 1 - j = M - j + 1 by omega, qPochhammer_succ, ← pow_add,
        show c + j + 1 + (M - j) = M + c + 1 by omega]
      ring
    have hv (i : ℕ) (hi : i ≤ M) : x ^ ((i + 1) * (i + 1 + c)) *
        (x ^ (M - i) * aeval x (gaussianBinomial R M i)) *
          qPochhammer (x ^ (c + (i + 1) + 1)) x (M + 1 - (i + 1)) = x ^ (M + c + 1) *
            (x ^ (i * (i + (c + 1))) * aeval x (gaussianBinomial R M i) *
              qPochhammer (x ^ (c + 1 + i + 1)) x (M - i)) := by
      rw [show M + 1 - (i + 1) = M - i by omega, show c + (i + 1) + 1 = c + 1 + i + 1 by omega,
        ← mul_assoc, ← pow_add, show (i + 1) * (i + 1 + c) + (M - i) =
          M + c + 1 + i * (i + (c + 1)) by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
            rw [Nat.add_sub_cancel_left]
            ring, pow_add]
      ring
    have hw : ∑ j ∈ range (M + 2), x ^ (j * (j + c)) * aeval x (gaussianBinomial R M j) *
        qPochhammer (x ^ (c + j + 1)) x (M + 1 - j) = 1 - x ^ (M + c + 1) := by
      rw [sum_range_succ, gaussianBinomial_eq_zero_of_lt R (Nat.lt_succ_self M), map_zero,
        mul_zero, zero_mul, add_zero, sum_congr rfl fun j hj ↦ hu j (by simpa [Nat.lt_succ_iff]
          using hj), ← mul_sum, ih, mul_one]
    rw [sum_range_succ', sum_congr rfl fun i _ ↦ by rw [hP, mul_add, add_mul]]
    rw [sum_add_distrib, sum_congr rfl fun i hi ↦ hv i (by simpa [Nat.lt_succ_iff] using hi),
      ← mul_sum, ih, add_assoc]
    rw [sum_range_succ' _ (M + 1)] at hw
    simp only [gaussianBinomial_zero_right, map_one, Nat.sub_zero, zero_add, zero_mul,
      pow_zero, one_mul] at hw ⊢
    rw [hw]
    ring

end Limit

namespace PowerSeries

open _root_.PowerSeries

variable {R : Type*} [CommRing R]

/-- Power series that agree modulo `X^M` have the same coefficients below `M`. -/
theorem coeff_eq_of_mk_eq {M : ℕ} {f g : R⟦X⟧}
    (h : Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ M}) f = Ideal.Quotient.mk _ g) {i : ℕ}
    (hi : i < M) : coeff i f = coeff i g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  simpa [sub_eq_zero] using h i hi

/-- `X^e` vanishes modulo `X^M` when `M ≤ e`. -/
theorem mk_X_pow_eq_zero {M e : ℕ} (h : M ≤ e) :
    Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ M}) (X ^ e) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow _ h

/-- Congruence modulo `X^M` as divisibility. -/
theorem mk_eq_mk_iff_dvd {M : ℕ} {f g : R⟦X⟧} :
    Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ M}) f = Ideal.Quotient.mk _ g ↔
      X ^ M ∣ f - g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

end PowerSeries

end COMB
