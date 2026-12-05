/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Euler.Bernoulli
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Leibniz

/-!
# Values of the Dirichlet beta function at odd integers

For every `n ≥ 0`,
`∑_{k ≥ 0} (-1)^k / (2k + 1)^{2n+1} = (-1)ⁿ E_{2n} π^{2n+1} / (4^{n+1} (2n)!)`,
where `E_{2n}` is the Euler number. For `n ≥ 1` the series converges absolutely; for `n = 0` it
is Leibniz's series `π / 4`, which converges only conditionally (synopsis item 14.7).

For `n ≥ 1` the proof evaluates Mathlib's sine series of the Bernoulli polynomials
`hasSum_one_div_nat_pow_mul_sin` at `x = 1/4`, and expresses `B_{2n+1}(1/4)` through `E_{2n}` by
the relation `COMB.Polynomial.euler_eq_bernoulli` at `x = 1/2`. The case `n = 0` is Mathlib's
`Real.tendsto_sum_pi_div_four`. TauCeti's `TauCeti.bernoulliFun_ratCast` identifies the real
Bernoulli functions at rational points with the rational polynomials.

## Main results

* `COMB.hasSum_dirichletBeta_two_mul_add_one`: the absolutely convergent case `n ≥ 1`.
* `COMB.tendsto_sum_range_dirichletBeta_two_mul_add_one`: convergence of the partial sums, for
  every `n`.

## References

* L. Comtet, *Advanced Combinatorics*, Chapter 1, Exercise 37, p. 89.
* NIST Digital Library of Mathematical Functions (DLMF), 24.8.4, p. 592, and 24.4.28, p. 590.
-/

public section

open Nat Finset Real Filter Topology

namespace COMB

/-- **Bernoulli polynomials at `1/4`**: `B_{2n+1}(1/4) = -(2n + 1) E_{2n} / 2^{4n+2}`. See
DLMF 24.4.28, p. 590. -/
theorem bernoulli_two_mul_add_one_eval_inv_four (n : ℕ) :
    (Polynomial.bernoulli (2 * n + 1)).eval 4⁻¹ =
      -(2 * n + 1) * eulerNumber (2 * n) / 2 ^ (4 * n + 2) := by
  have h := congrArg (Polynomial.eval (2⁻¹ : ℚ)) (Polynomial.euler_eq_bernoulli (2 * n))
  have h1 := Polynomial.bernoulli_eval_one_sub (2 * n + 1) 4⁻¹
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at h
  rw [show (2⁻¹ * (2⁻¹ + 1) : ℚ) = 1 - 4⁻¹ by norm_num, show (2⁻¹ * 2⁻¹ : ℚ) = 4⁻¹ by norm_num,
    h1, (Odd.neg_one_pow ⟨n, rfl⟩)] at h
  rw [eulerNumber_eq_two_pow_mul_eval, h]
  push_cast
  field_simp
  ring

/-- **Dirichlet beta at odd integers, absolutely convergent case**: for `n ≥ 1`,
`∑_{k ≥ 0} (-1)^k / (2k + 1)^{2n+1} = (-1)ⁿ E_{2n} π^{2n+1} / (4^{n+1} (2n)!)`. See Comtet,
Chapter 1, Exercise 37, p. 89. -/
theorem hasSum_dirichletBeta_two_mul_add_one {n : ℕ} (hn : n ≠ 0) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k / (2 * k + 1) ^ (2 * n + 1))
      ((-1) ^ n * eulerNumber (2 * n) * π ^ (2 * n + 1) / (4 ^ (n + 1) * (2 * n)!)) := by
  have hs := hasSum_one_div_nat_pow_mul_sin hn (x := 4⁻¹) ⟨by norm_num, by norm_num⟩
  have hB : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n + 1))).eval 4⁻¹ =
      ((-(2 * n + 1) * eulerNumber (2 * n) / 2 ^ (4 * n + 2) : ℚ) : ℝ) := by
    rw [← bernoulli_two_mul_add_one_eval_inv_four, show (4⁻¹ : ℝ) = ((4⁻¹ : ℚ) : ℝ) by norm_num,
      Polynomial.eval_map, ← map_ratCast (algebraMap ℚ ℝ), Polynomial.eval₂_at_apply,
      eq_ratCast, Rat.cast_id]
  rw [hB, ← (Function.Injective.hasSum_iff (g := fun k : ℕ => 2 * k + 1)
    (fun a b hab => by simpa using hab) ?_)] at hs
  · convert hs using 1
    · ext k
      simp only [Function.comp_apply]
      rw [show 2 * π * ((2 * k + 1 : ℕ) : ℝ) * 4⁻¹ = k * π + π / 2 by push_cast; ring,
        sin_add_pi_div_two, cos_nat_mul_pi]
      push_cast
      ring
    · rw [factorial_succ]
      push_cast
      field_simp
      rw [show (4 : ℝ) ^ (n + 1) = 2 ^ (2 * n + 2) by
        rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]; norm_num]
      ring
  · rintro m hm
    obtain ⟨j, rfl⟩ : Even m := by
      rw [Nat.even_iff]
      by_contra h
      exact hm ⟨m / 2, by dsimp only; omega⟩
    rw [show 2 * π * ((j + j : ℕ) : ℝ) * 4⁻¹ = j * π by push_cast; ring, sin_nat_mul_pi,
      mul_zero]

/-- **Dirichlet beta at odd integers**: for every `n ≥ 0` the partial sums of
`∑_{k ≥ 0} (-1)^k / (2k + 1)^{2n+1}` converge to `(-1)ⁿ E_{2n} π^{2n+1} / (4^{n+1} (2n)!)`. For
`n = 0` this is Leibniz's series for `π / 4`, which converges only conditionally. See Comtet,
Chapter 1, Exercise 37, p. 89. -/
theorem tendsto_sum_range_dirichletBeta_two_mul_add_one (n : ℕ) :
    Tendsto (fun N => ∑ k ∈ range N, (-1 : ℝ) ^ k / (2 * k + 1) ^ (2 * n + 1)) atTop
      (𝓝 ((-1) ^ n * eulerNumber (2 * n) * π ^ (2 * n + 1) / (4 ^ (n + 1) * (2 * n)!))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · convert tendsto_sum_pi_div_four using 2
    · simp
    · simp only [pow_zero, mul_zero, eulerNumber_zero, Int.cast_one, zero_add, pow_one,
        factorial_zero, cast_one, mul_one, one_mul]
  · exact (hasSum_dirichletBeta_two_mul_add_one hn).tendsto_sum_nat

end COMB
