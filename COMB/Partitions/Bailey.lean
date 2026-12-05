/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Partitions.QVandermonde

/-!
# Bailey's lemma

Let `x` be an element of a commutative ring such that every `(x; x)ⱼ` is a unit, and fix
`c ∈ ℕ`. Two sequences `α, β` form a *Bailey pair* relative to `a = xᶜ` when
`βₙ = ∑_{r ≤ n} αᵣ / ((x; x)ₙ₋ᵣ (x; x)ₙ₊ᵣ₊꜀)` for all `n` (we normalise the classical
denominator `(a x; x)ₙ₊ᵣ` to `(x; x)ₙ₊ᵣ₊꜀`). Bailey's lemma, in the limiting case of both
parameters tending to infinity, states that then `α'ᵣ = x^{r² + c r} αᵣ` and
`β'ₙ = ∑_{k ≤ n} x^{k² + c k} βₖ / (x; x)ₙ₋ₖ` again form a Bailey pair; the proof is the finite
Cauchy identity `COMB.sum_pow_mul_aeval_gaussianBinomial_mul_qPochhammer`.

For `c ≤ 1` the *unit Bailey pair* has `βₙ = δₙ₀` and
`αᵣ = (-1)ʳ x^{r(r-1)/2} + (-1)^{r+c} x^{(r+c)(r+c+1)/2}` (the second term omitted when
`r + c = 0`). It comes from the vanishing of the alternating sum
`∑ₖ (-1)ᵏ x^{(n-k)(n-k-1)/2} [N k]_x` for `1 ≤ n ≤ N`, a specialisation of the finite
`q`-binomial theorem. Applying Bailey's lemma twice to the unit pair gives the finite identity
`∑_{k ≤ n} x^{k² + c k} / ((x; x)ₖ (x; x)ₙ₋ₖ)
= ∑_{r ≤ n} x^{2r² + 2cr} αᵣ / ((x; x)ₙ₋ᵣ (x; x)ₙ₊ᵣ₊꜀)`,
from which the Rogers–Ramanujan identities follow on letting `n → ∞`.

## Main results

* `COMB.Polynomial.alternatingGaussianSum_eq_zero`: `∑ₖ (-1)ᵏ q^{τ(n, k)} [N k]_q = 0` for
  `1 ≤ n ≤ N`, where `τ(n, k) = (n-k)(n-k-1)/2` as an integer.
* `COMB.sum_unitBaileyAlpha_mul`: the unit Bailey pair.
* `COMB.sum_pow_mul_baileyBeta`: Bailey's lemma.
* `COMB.sum_pow_mul_inverse_qPochhammer_mul`: the twice iterated unit Bailey pair.

## References

* NIST Digital Library of Mathematical Functions, 17.2.49–17.2.50, p. 422 (the Rogers–Ramanujan
  identities that the iterated unit Bailey pair yields).
* M. Aigner, *A Course in Enumeration*, "The Rogers–Ramanujan Identities", p. 506.
-/

public section

open Finset

namespace COMB

/-- The exponent `τ(n, k) = (n-k)(n-k-1)/2`, computed for integers `n - k` (it equals
`(k-n)(k-n+1)/2` when `k > n`), written with natural numbers as
`C(n-k, 2) + C(k+1-n, 2)`. -/
def baileyExponent (n k : ℕ) : ℕ :=
  (n - k).choose 2 + (k + 1 - n).choose 2

/-- `τ(n+1, k+1) = τ(n, k)`. -/
theorem baileyExponent_succ_succ (n k : ℕ) :
    baileyExponent (n + 1) (k + 1) = baileyExponent n k := by
  simp only [baileyExponent]
  rw [show n + 1 - (k + 1) = n - k by omega, show k + 1 + 1 - (n + 1) = k + 1 - n by omega]

/-- `C(a+1, 2) = a + C(a, 2)`. -/
private theorem choose_two_succ (a : ℕ) : (a + 1).choose 2 = a + a.choose 2 := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]

/-- `τ(n+1, k) + k = τ(n, k) + n`, the integer identity `τ(j) + k = τ(j - 1) + n` for
`j = n + 1 - k`. -/
theorem baileyExponent_succ_add (n k : ℕ) :
    baileyExponent (n + 1) k + k = baileyExponent n k + n := by
  simp only [baileyExponent]
  rcases le_or_gt k n with h | h
  · rw [show n + 1 - k = n - k + 1 by omega, choose_two_succ, show k + 1 - (n + 1) = 0 by omega,
      Nat.choose_eq_zero_of_lt (show k + 1 - n < 2 by omega)]
    simp only [Nat.choose_zero_succ]
    omega
  · rw [show n + 1 - k = 0 by omega, show n - k = 0 by omega,
      show k + 1 - n = k - n + 1 by omega, choose_two_succ, show k + 1 - (n + 1) = k - n by omega]
    simp only [Nat.choose_zero_succ]
    omega

namespace Polynomial

open _root_.Polynomial

/-- The alternating sum `∑_{k ≤ N} (-1)ᵏ q^{τ(n, k)} [N k]_q` in `ℤ[q]`. -/
noncomputable def alternatingGaussianSum (N n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (N + 1), (-1) ^ k * X ^ baileyExponent n k * gaussianBinomial ℤ N k

/-- The recursion `A(N+1, m+1) = (q^m - 1) A(N, m)` of the alternating Gaussian sums, from the
`q`-Pascal rule. -/
theorem alternatingGaussianSum_succ_succ (N m : ℕ) :
    alternatingGaussianSum (N + 1) (m + 1) = (X ^ m - 1) * alternatingGaussianSum N m := by
  have hterm (j : ℕ) : (-1 : ℤ[X]) ^ (j + 1) * X ^ baileyExponent (m + 1) (j + 1) *
      gaussianBinomial ℤ (N + 1) (j + 1) =
        X ^ m * ((-1) ^ (j + 1) * X ^ baileyExponent m (j + 1) * gaussianBinomial ℤ N (j + 1)) -
          (-1) ^ j * X ^ baileyExponent m j * gaussianBinomial ℤ N j := by
    have h := baileyExponent_succ_add m (j + 1)
    rw [baileyExponent_succ_succ] at h
    have hX : (X : ℤ[X]) ^ baileyExponent m j * X ^ (j + 1) =
        X ^ m * X ^ baileyExponent m (j + 1) := by
      rw [← pow_add, ← pow_add, h, add_comm]
    rw [gaussianBinomial_succ_succ, baileyExponent_succ_succ]
    linear_combination (-1) ^ (j + 1) * gaussianBinomial ℤ N (j + 1) * hX
  have h0 : ∑ k ∈ range (N + 2), (-1 : ℤ[X]) ^ k * X ^ baileyExponent m k *
      gaussianBinomial ℤ N k = ∑ k ∈ range (N + 1), (-1 : ℤ[X]) ^ k * X ^ baileyExponent m k *
        gaussianBinomial ℤ N k := by
    rw [sum_range_succ, gaussianBinomial_eq_zero_of_lt ℤ (Nat.lt_succ_self N), mul_zero, add_zero]
  rw [sum_range_succ'] at h0
  have hτ : baileyExponent (m + 1) 0 = baileyExponent m 0 + m := by
    simpa using baileyExponent_succ_add m 0
  simp only [alternatingGaussianSum]
  rw [sum_range_succ', sum_congr rfl fun j _ ↦ hterm j, sum_sub_distrib, ← mul_sum, hτ]
  simp only [pow_zero, one_mul, gaussianBinomial_zero_right, mul_one] at h0 ⊢
  linear_combination X ^ m * h0

/-- **An alternating Gaussian sum.** For `1 ≤ n ≤ N`,
`∑_{k ≤ N} (-1)ᵏ q^{τ(n, k)} [N k]_q = 0`, where `τ(n, k) = (n-k)(n-k-1)/2`. -/
theorem alternatingGaussianSum_eq_zero {N n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ N) :
    alternatingGaussianSum N n = 0 := by
  induction n generalizing N with
  | zero => omega
  | succ m ih =>
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [alternatingGaussianSum_succ_succ]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [ih hm (by omega), mul_zero]

end Polynomial

section Bailey

open _root_.Polynomial

variable {A : Type*} [CommRing A] {x : A}

/-- Evaluated at a point `x` where `(x; x)ₖ` and `(x; x)ₙ₋ₖ` are units, the Gaussian binomial
coefficient is `[n k]_x = (x; x)ₙ / ((x; x)ₖ (x; x)ₙ₋ₖ)`. -/
theorem aeval_gaussianBinomial_eq_mul_inverse {n k : ℕ} (h : k ≤ n)
    (h1 : IsUnit (qPochhammer x x k)) (h2 : IsUnit (qPochhammer x x (n - k))) :
    aeval x (Polynomial.gaussianBinomial ℤ n k) = qPochhammer x x n *
      Ring.inverse (qPochhammer x x k) * Ring.inverse (qPochhammer x x (n - k)) := by
  have e := qPochhammer_mul_qPochhammer_mul_aeval_gaussianBinomial (R := ℤ) x h
  linear_combination Ring.inverse (qPochhammer x x k) * Ring.inverse (qPochhammer x x (n - k)) *
    e - aeval x (Polynomial.gaussianBinomial ℤ n k) * Ring.inverse_mul_cancel _ h1 -
      aeval x (Polynomial.gaussianBinomial ℤ n k) * Ring.inverse (qPochhammer x x k) *
        qPochhammer x x k * Ring.inverse_mul_cancel _ h2

/-- **The finite Cauchy identity with inverses.** If every `(x; x)ⱼ` is a unit then
`∑_{i ≤ M} x^{i(i+c)} / ((x; x)ᵢ (x; x)_{M-i} (x; x)_{c+i}) = 1 / ((x; x)_M (x; x)_{M+c})`. -/
theorem sum_pow_mul_inverse_qPochhammer (hu : ∀ j, IsUnit (qPochhammer x x j)) (M c : ℕ) :
    ∑ i ∈ range (M + 1), x ^ (i * (i + c)) * Ring.inverse (qPochhammer x x i) *
      Ring.inverse (qPochhammer x x (M - i)) * Ring.inverse (qPochhammer x x (c + i)) =
        Ring.inverse (qPochhammer x x M) * Ring.inverse (qPochhammer x x (M + c)) := by
  have hK := sum_pow_mul_aeval_gaussianBinomial_mul_qPochhammer (R := ℤ) x M c
  have hinv (j : ℕ) : Ring.inverse (qPochhammer x x j) * qPochhammer x x j = 1 :=
    Ring.inverse_mul_cancel _ (hu j)
  have hterm (i : ℕ) (hi : i ∈ range (M + 1)) :
      x ^ (i * (i + c)) * aeval x (Polynomial.gaussianBinomial ℤ M i) *
        qPochhammer (x ^ (c + i + 1)) x (M - i) *
          (Ring.inverse (qPochhammer x x M) * Ring.inverse (qPochhammer x x (M + c))) =
          x ^ (i * (i + c)) * Ring.inverse (qPochhammer x x i) *
            Ring.inverse (qPochhammer x x (M - i)) * Ring.inverse (qPochhammer x x (c + i)) := by
    rw [mem_range] at hi
    have e := qPochhammer_add x x (c + i) (M - i)
    rw [show c + i + (M - i) = M + c by omega, ← pow_succ'] at e
    have hQ : qPochhammer (x ^ (c + i + 1)) x (M - i) =
        qPochhammer x x (M + c) * Ring.inverse (qPochhammer x x (c + i)) := by
      linear_combination (-Ring.inverse (qPochhammer x x (c + i))) * e -
        qPochhammer (x ^ (c + i + 1)) x (M - i) * hinv (c + i)
    rw [aeval_gaussianBinomial_eq_mul_inverse (by omega) (hu _) (hu _), hQ]
    linear_combination x ^ (i * (i + c)) * Ring.inverse (qPochhammer x x i) *
      Ring.inverse (qPochhammer x x (M - i)) * Ring.inverse (qPochhammer x x (c + i)) *
        (Ring.inverse (qPochhammer x x (M + c)) * qPochhammer x x (M + c)) * hinv M +
      x ^ (i * (i + c)) * Ring.inverse (qPochhammer x x i) *
        Ring.inverse (qPochhammer x x (M - i)) * Ring.inverse (qPochhammer x x (c + i)) *
          hinv (M + c)
  rw [← sum_congr rfl hterm, ← sum_mul, hK, one_mul]

/-- `(-1)^{n-r} = (-1)ⁿ (-1)ʳ` for `r ≤ n`. -/
private theorem neg_one_pow_sub {r n : ℕ} (h : r ≤ n) :
    (-1 : A) ^ (n - r) = (-1) ^ n * (-1) ^ r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

variable (x) in
/-- The unit Bailey pair relative to `a = xᶜ` (for `c ≤ 1`):
`αᵣ = (-1)ʳ x^{r(r-1)/2} + (-1)^{r+c} x^{(r+c)(r+c+1)/2}`, the second term omitted when
`r + c = 0`. -/
def unitBaileyAlpha (c r : ℕ) : A :=
  (-1) ^ r * x ^ r.choose 2 + if r + c = 0 then 0 else (-1) ^ (r + c) * x ^ (r + c + 1).choose 2

/-- The defining formula of `unitBaileyAlpha`. -/
theorem unitBaileyAlpha_def (c r : ℕ) : unitBaileyAlpha x c r =
    (-1) ^ r * x ^ r.choose 2 + if r + c = 0 then 0 else
      (-1) ^ (r + c) * x ^ (r + c + 1).choose 2 := by
  rfl

/-- **The unit Bailey pair.** If every `(x; x)ⱼ` is a unit and `c ≤ 1` then
`∑_{r ≤ n} αᵣ / ((x; x)ₙ₋ᵣ (x; x)ₙ₊ᵣ₊꜀) = δₙ₀` for the sequence `αᵣ = unitBaileyAlpha x c r`. -/
theorem sum_unitBaileyAlpha_mul (hu : ∀ j, IsUnit (qPochhammer x x j)) {c : ℕ} (hc : c ≤ 1)
    (n : ℕ) :
    ∑ r ∈ range (n + 1), unitBaileyAlpha x c r * Ring.inverse (qPochhammer x x (n - r)) *
      Ring.inverse (qPochhammer x x (n + r + c)) = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · simp [unitBaileyAlpha]
    · have h := Ring.mul_inverse_cancel _ (hu 1)
      simp only [qPochhammer_one] at h
      simpa [unitBaileyAlpha, ← sub_eq_add_neg] using h
  simp only [hn.ne', ↓reduceIte]
  set N := 2 * n + c with hN
  -- the vanishing alternating sum, divided by `(x; x)_N`
  have hZ : ∑ k ∈ range (N + 1), (-1) ^ k * x ^ baileyExponent n k *
      (Ring.inverse (qPochhammer x x k) * Ring.inverse (qPochhammer x x (N - k))) = 0 := by
    have h := congrArg (aeval x) (Polynomial.alternatingGaussianSum_eq_zero (N := N) hn
      (by omega))
    simp only [Polynomial.alternatingGaussianSum, map_sum, map_mul, map_pow, map_neg, map_one,
      aeval_X, map_zero] at h
    rw [sum_congr rfl fun k hk ↦ by rw [aeval_gaussianBinomial_eq_mul_inverse
      (by simpa [Nat.lt_succ_iff] using hk) (hu _) (hu _)]] at h
    have h' : qPochhammer x x N * ∑ k ∈ range (N + 1), (-1) ^ k * x ^ baileyExponent n k *
        (Ring.inverse (qPochhammer x x k) * Ring.inverse (qPochhammer x x (N - k))) = 0 := by
      rw [← h, mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    have h'' := congrArg (Ring.inverse (qPochhammer x x N) * ·) h'
    simp only [mul_zero, ← mul_assoc, Ring.inverse_mul_cancel _ (hu N), one_mul] at h''
    rw [← h'']
    exact sum_congr rfl fun k _ ↦ by ring
  -- the terms with `k ≤ n`
  have hA : ∑ k ∈ range (n + 1), (-1) ^ k * x ^ baileyExponent n k *
      (Ring.inverse (qPochhammer x x k) * Ring.inverse (qPochhammer x x (N - k))) =
        (-1) ^ n * ∑ r ∈ range (n + 1), (-1) ^ r * x ^ r.choose 2 *
          Ring.inverse (qPochhammer x x (n - r)) * Ring.inverse (qPochhammer x x (n + r + c)) := by
    rw [← sum_range_reflect, mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [mem_range] at hr
    rw [show n + 1 - 1 - r = n - r by omega, neg_one_pow_sub (by omega : r ≤ n),
      show N - (n - r) = n + r + c by omega, baileyExponent, show n - (n - r) = r by omega,
      Nat.choose_eq_zero_of_lt (show n - r + 1 - n < 2 by omega), add_zero]
    ring
  -- the terms with `k > n`
  have hB : ∑ y ∈ range (n + c), (-1) ^ (n + 1 + y) * x ^ baileyExponent n (n + 1 + y) *
      (Ring.inverse (qPochhammer x x (n + 1 + y)) *
        Ring.inverse (qPochhammer x x (N - (n + 1 + y)))) =
        (-1) ^ n * ∑ r ∈ range (n + 1), (if r + c = 0 then 0 else
          (-1) ^ (r + c) * x ^ (r + c + 1).choose 2) *
          Ring.inverse (qPochhammer x x (n - r)) * Ring.inverse (qPochhammer x x (n + r + c)) := by
    have he (y : ℕ) : baileyExponent n (n + 1 + y) = (y + 2).choose 2 := by
      rw [baileyExponent, show n - (n + 1 + y) = 0 by omega,
        show n + 1 + y + 1 - n = y + 2 by omega]
      simp
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · rw [sum_range_succ', mul_add, mul_sum]
      simp only [add_zero, ↓reduceIte, zero_mul, mul_zero, add_eq_zero, one_ne_zero, and_false]
      refine sum_congr rfl fun y hy ↦ ?_
      rw [mem_range] at hy
      rw [he, show N - (n + 1 + y) = n - (y + 1) by omega, show n + (y + 1) = n + 1 + y by omega]
      ring
    · rw [mul_sum]
      refine sum_congr rfl fun y hy ↦ ?_
      rw [mem_range] at hy
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), he,
        show N - (n + 1 + y) = n - y by omega,
        show n + y + 1 = n + 1 + y by omega]
      ring
  rw [show N + 1 = n + 1 + (n + c) by omega, sum_range_add, hA, hB, ← mul_add,
    ← sum_add_distrib] at hZ
  have h2 := congrArg ((-1) ^ n * ·) hZ
  simp only [mul_zero, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul] at h2
  rw [← h2]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [unitBaileyAlpha]
  ring

/-- **Bailey's lemma.** Let every `(x; x)ⱼ` be a unit and let `(α, β)` be a Bailey pair relative
to `xᶜ`: `βₙ = ∑_{r ≤ n} αᵣ / ((x; x)ₙ₋ᵣ (x; x)ₙ₊ᵣ₊꜀)` for all `n`. Then
`∑_{k ≤ n} x^{k² + c k} βₖ / (x; x)ₙ₋ₖ = ∑_{r ≤ n} x^{r² + c r} αᵣ / ((x; x)ₙ₋ᵣ (x; x)ₙ₊ᵣ₊꜀)`,
that is, `(x^{r² + c r} αᵣ, ∑_{k ≤ n} x^{k² + c k} βₖ / (x; x)ₙ₋ₖ)` is again a Bailey pair. -/
theorem sum_pow_mul_baileyBeta (hu : ∀ j, IsUnit (qPochhammer x x j)) (c : ℕ) {α β : ℕ → A}
    (h : ∀ n, β n = ∑ r ∈ range (n + 1), α r * Ring.inverse (qPochhammer x x (n - r)) *
      Ring.inverse (qPochhammer x x (n + r + c))) (n : ℕ) :
    ∑ k ∈ range (n + 1), x ^ (k ^ 2 + c * k) * β k * Ring.inverse (qPochhammer x x (n - k)) =
      ∑ r ∈ range (n + 1), x ^ (r ^ 2 + c * r) * α r * Ring.inverse (qPochhammer x x (n - r)) *
        Ring.inverse (qPochhammer x x (n + r + c)) := by
  simp_rw [h, mul_sum, sum_mul]
  rw [sum_comm' (t' := range (n + 1)) (s' := fun r ↦ Ico r (n + 1))
    (fun k r ↦ by simp only [mem_range, mem_Ico]; omega)]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [mem_range] at hr
  have hB := sum_pow_mul_inverse_qPochhammer hu (n - r) (2 * r + c)
  rw [show n - r + (2 * r + c) = n + r + c by omega] at hB
  rw [sum_Ico_eq_sum_range, show n + 1 - r = n - r + 1 by omega,
    mul_assoc (x ^ (r ^ 2 + c * r) * α r), ← hB, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Nat.add_sub_cancel_left, show r + i + r + c = 2 * r + c + i by omega,
    show n - (r + i) = n - r - i by omega,
    show (r + i) ^ 2 + c * (r + i) = r ^ 2 + c * r + i * (i + (2 * r + c)) by ring, pow_add]
  ring

/-- **The twice iterated unit Bailey pair.** If every `(x; x)ⱼ` is a unit and `c ≤ 1` then
`∑_{k ≤ n} x^{k² + c k} / ((x; x)ₖ (x; x)ₙ₋ₖ)
= ∑_{r ≤ n} x^{2(r² + c r)} αᵣ / ((x; x)ₙ₋ᵣ (x; x)ₙ₊ᵣ₊꜀)`
with `αᵣ = unitBaileyAlpha x c r`. -/
theorem sum_pow_mul_inverse_qPochhammer_mul (hu : ∀ j, IsUnit (qPochhammer x x j)) {c : ℕ}
    (hc : c ≤ 1) (n : ℕ) :
    ∑ k ∈ range (n + 1), x ^ (k ^ 2 + c * k) * Ring.inverse (qPochhammer x x k) *
      Ring.inverse (qPochhammer x x (n - k)) =
      ∑ r ∈ range (n + 1), x ^ (r ^ 2 + c * r) * (x ^ (r ^ 2 + c * r) * unitBaileyAlpha x c r) *
        Ring.inverse (qPochhammer x x (n - r)) * Ring.inverse (qPochhammer x x (n + r + c)) := by
  have h1 := sum_pow_mul_baileyBeta hu c (β := fun n ↦ if n = 0 then 1 else 0)
    (fun n ↦ (sum_unitBaileyAlpha_mul hu hc n).symm)
  refine sum_pow_mul_baileyBeta hu c (fun m ↦ ?_) n
  rw [← h1 m]
  simp

end Bailey

end COMB
