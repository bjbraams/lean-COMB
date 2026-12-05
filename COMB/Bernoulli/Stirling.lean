/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Bernoulli numbers through Stirling numbers of the second kind

For every `n ≥ 0`, `Bₙ = ∑_{k=0}^n (-1)^k k! / (k + 1) · S(n, k)`, where `S(n, k)` is the
Stirling number of the second kind (`Nat.stirlingSecond`) and `B₁ = -1/2` (synopsis item 13.6).

The proof uses the linear functional `L` on `ℚ[X]` with `L(Xⁿ) = Bₙ`. Mathlib's recurrence
`sum_bernoulli` says `L(p(X + 1)) = L(p) + p'(0)`. Applied to the falling factorial
`(X)_{k+1}`, whose forward difference is `(k + 1) (X)_k` and whose derivative at `0` is
`(-1)^k k!`, it gives `L((X)_k) = (-1)^k k! / (k + 1)`. The expansion
`Xⁿ = ∑_k S(n, k) (X)_k` (Mathlib's `Nat.pow_eq_sum_stirlingSecond_mul_descFactorial`) finishes
the proof.

## Main results

* `COMB.bernoulli_eq_sum_stirlingSecond`: `Bₙ = ∑_k (-1)^k k! / (k + 1) · S(n, k)`.

## References

* NIST Digital Library of Mathematical Functions (DLMF), 24.15.6, p. 596.
* L. Comtet, *Advanced Combinatorics*, Chapter 5, Exercise 4, p. 220.
-/

public section

open Nat Finset Polynomial

namespace COMB

/-- The linear functional `L` on `ℚ[X]` with `L(Xⁿ) = Bₙ`. -/
private noncomputable def bernoulliEval : ℚ[X] →ₗ[ℚ] ℚ :=
  lsum fun n => bernoulli n • LinearMap.id

private theorem bernoulliEval_monomial (n : ℕ) (a : ℚ) :
    bernoulliEval (monomial n a) = bernoulli n * a := by
  simp [bernoulliEval]

private theorem bernoulliEval_C_mul (a : ℚ) (p : ℚ[X]) :
    bernoulliEval (C a * p) = a * bernoulliEval p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- `L(p(X + 1)) = L(p) + p'(0)`, from the recurrence of the Bernoulli numbers. -/
private theorem bernoulliEval_comp_X_add_one (p : ℚ[X]) :
    bernoulliEval (p.comp (X + 1)) = bernoulliEval p + (derivative p).eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, map_add, hp, hq, map_add, map_add, eval_add]
    ring
  | monomial n a =>
    rw [monomial_comp, bernoulliEval_C_mul, add_pow, map_sum, bernoulliEval_monomial,
      derivative_monomial, eval_monomial, sum_range_succ]
    have hm (x : ℕ) : bernoulliEval (X ^ x * 1 ^ (n - x) * (n.choose x : ℚ[X])) =
        n.choose x * bernoulli x := by
      rw [one_pow, mul_one, ← C_eq_natCast, mul_comm, C_mul_X_pow_eq_monomial,
        bernoulliEval_monomial, mul_comm]
    simp only [hm]
    rw [sum_bernoulli, choose_self, cast_one, one_mul]
    rcases n with _ | _ | n <;> simp <;> ring

/-- `L((X)_k) = (-1)^k k! / (k + 1)` for the falling factorial `(X)_k`. -/
private theorem bernoulliEval_descPochhammer (k : ℕ) :
    bernoulliEval (descPochhammer ℚ k) = (-1) ^ k * k ! / (k + 1) := by
  have hΔ : (descPochhammer ℚ (k + 1)).comp (X + 1) =
      descPochhammer ℚ (k + 1) + C ((k + 1 : ℕ) : ℚ) * descPochhammer ℚ k := by
    have h := congrArg (·.comp (X + 1)) (descPochhammer_succ_comp_X_sub_one (R := ℚ) k)
    simp only [comp_assoc, sub_comp, X_comp, one_comp, add_sub_cancel_right, comp_X, smul_eq_mul,
      mul_comp, add_comp, natCast_comp] at h
    push_cast
    rw [C_add, C_1, C_eq_natCast]
    linear_combination -h
  have hd : (derivative (descPochhammer ℚ (k + 1))).eval 0 = (-1) ^ k * k ! := by
    have h := ascPochhammer_eval_neg_eq_descPochhammer ℚ (-1 : ℚ) k
    rw [neg_neg, ascPochhammer_eval_one] at h
    rw [descPochhammer_succ_left, derivative_mul, derivative_X, one_mul, eval_add, eval_mul,
      eval_X, zero_mul, add_zero, eval_comp, eval_sub, eval_X, eval_one, zero_sub, h, ← mul_assoc,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have h := bernoulliEval_comp_X_add_one (descPochhammer ℚ (k + 1))
  rw [hΔ, map_add, bernoulliEval_C_mul, hd] at h
  field_simp
  push_cast at h
  linear_combination h

/-- **Bernoulli numbers through Stirling numbers of the second kind**: for every `n ≥ 0`,
`Bₙ = ∑_{k=0}^n (-1)^k k! / (k + 1) · S(n, k)`, with the convention `B₁ = -1/2`. See
DLMF 24.15.6, p. 596, and Comtet, Chapter 5, Exercise 4, p. 220. -/
theorem bernoulli_eq_sum_stirlingSecond (n : ℕ) :
    bernoulli n =
      ∑ k ∈ range (n + 1), (-1) ^ k * (k ! : ℚ) / (k + 1) * stirlingSecond n k := by
  have hX : (X ^ n : ℚ[X]) =
      ∑ k ∈ range (n + 1), C (stirlingSecond n k : ℚ) * descPochhammer ℚ k := by
    refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
    rintro _ ⟨m, rfl⟩
    simp only [Set.mem_ofPred_eq, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
      descPochhammer_eval_eq_descFactorial]
    exact_mod_cast pow_eq_sum_stirlingSecond_mul_descFactorial m n
  have hB : bernoulli n = bernoulliEval (X ^ n) := by
    rw [← monomial_one_right_eq_X_pow, bernoulliEval_monomial, mul_one]
  rw [hB, hX, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [bernoulliEval_C_mul, bernoulliEval_descPochhammer]
  ring

end COMB
