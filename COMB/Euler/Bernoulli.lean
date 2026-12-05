/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Euler.Basic
import TauCeti.NumberTheory.BernoulliPolynomials

/-!
# Euler polynomials and Bernoulli polynomials

The Euler polynomials are differences of Bernoulli polynomials at half-integer shifts:
`Eₙ(x) = 2^{n+1}/(n+1) · (B_{n+1}((x+1)/2) - B_{n+1}(x/2))`. At `x = 0` this gives
`Eₙ(0) = -2 (2^{n+1} - 1) B_{n+1} / (n + 1)`. (Synopsis item 14.4, stated here with `n + 1` in
place of `n ≥ 1`.)

The proof uses that a rational polynomial `p` with `p(X + 1) + p(X) = 2 Xⁿ` is the Euler
polynomial `Eₙ`, since `q(X + 1) + q(X) = 0` forces `q = 0`; the difference of Bernoulli
polynomials satisfies this equation by the Bernoulli difference equation
`Polynomial.bernoulli_comp_one_add_X`. The value at `0` uses the midpoint value of the Bernoulli
polynomials, `TauCeti.bernoulli_eval_inv_two`.

## Main results

* `COMB.Polynomial.eq_euler_of_comp_X_add_one_add`: uniqueness of the solution of the Euler
  difference equation.
* `COMB.Polynomial.euler_eq_bernoulli`: `Eₙ(X) = 2^{n+1}/(n+1) (B_{n+1}((X+1)/2) - B_{n+1}(X/2))`.
* `COMB.Polynomial.euler_eval_zero`: `Eₙ(0) = -2 (2^{n+1} - 1) B_{n+1} / (n + 1)`.

## References

* NIST Digital Library of Mathematical Functions (DLMF), 24.4.23 and 24.4.26, p. 590.
* S. Roman, *The Umbral Calculus*, §4.2, p. 105.
-/

public section

open Nat Finset _root_.Polynomial

namespace COMB

namespace Polynomial

/-- A rational polynomial `q` with `q(X + 1) + q(X) = 0` is zero. -/
theorem eq_zero_of_comp_X_add_one_add_eq_zero {q : ℚ[X]} (hq : q.comp (X + 1) + q = 0) :
    q = 0 := by
  have hev (x : ℚ) : q.eval (x + 1) = -q.eval x := by
    have := congrArg (eval x) hq
    simp only [eval_add, eval_comp, eval_X, eval_one, eval_zero] at this
    linear_combination this
  have h2 (m : ℕ) : q.eval (2 * (m : ℚ)) = q.eval 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show (2 * ((m + 1 : ℕ) : ℚ)) = 2 * m + 1 + 1 by push_cast; ring, hev, hev, neg_neg, ih]
  have hc : q = C (q.eval 0) := by
    refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := fun m : ℕ => (2 * m : ℚ)) (fun a b hab => by simpa using hab) fun m => ?_)
    simp [h2]
  rw [hc, C_comp, ← C_add, C_eq_zero, ← two_mul, _root_.mul_eq_zero] at hq
  rw [hc, hq.resolve_left two_ne_zero, C_0]

/-- **Uniqueness for the Euler difference equation**: a rational polynomial `p` with
`p(X + 1) + p(X) = 2 Xⁿ` is the Euler polynomial `Eₙ`. -/
theorem eq_euler_of_comp_X_add_one_add {p : ℚ[X]} {n : ℕ}
    (hp : p.comp (X + 1) + p = 2 * X ^ n) : p = euler n := by
  rw [← sub_eq_zero]
  refine eq_zero_of_comp_X_add_one_add_eq_zero ?_
  rw [sub_comp, sub_add_sub_comm, hp, euler_comp_X_add_one_add, sub_self]

/-- **Euler polynomials through Bernoulli polynomials**: for every `n`,
`Eₙ(X) = 2^{n+1}/(n+1) · (B_{n+1}((X + 1)/2) - B_{n+1}(X/2))`. See DLMF 24.4.23, p. 590. -/
theorem euler_eq_bernoulli (n : ℕ) :
    euler n = C (2 ^ (n + 1) / (n + 1) : ℚ) *
      ((Polynomial.bernoulli (n + 1)).comp (C 2⁻¹ * (X + 1)) -
        (Polynomial.bernoulli (n + 1)).comp (C 2⁻¹ * X)) := by
  refine (eq_euler_of_comp_X_add_one_add ?_).symm
  have hB (Y : ℚ[X]) : (Polynomial.bernoulli (n + 1)).comp (1 + Y) =
      (Polynomial.bernoulli (n + 1)).comp Y + (n + 1 : ℕ) • Y ^ n := by
    have := congrArg (·.comp Y) (bernoulli_comp_one_add_X (n + 1))
    simpa only [comp_assoc, add_comp, one_comp, X_comp, smul_comp, pow_comp,
      add_tsub_cancel_right] using this
  have hY : (C (2⁻¹ : ℚ) * (X + 1 + 1) : ℚ[X]) = 1 + C 2⁻¹ * X := by
    rw [show (X + 1 + 1 : ℚ[X]) = X + C 2 by rw [C_ofNat]; ring, mul_add, ← C_mul]
    norm_num
    ring
  simp only [mul_comp, sub_comp, C_comp, comp_assoc, add_comp, X_comp, one_comp, hY, hB]
  rw [nsmul_eq_mul, mul_pow, ← C_pow]
  have hc : C (2 ^ (n + 1) / (n + 1) : ℚ) * (((n + 1 : ℕ) : ℚ[X]) * C (2⁻¹ ^ n)) = 2 := by
    rw [← C_eq_natCast, ← C_mul, ← C_mul, ← C_ofNat, C_inj]
    push_cast
    field_simp
    rw [pow_succ, mul_right_comm, ← mul_pow, mul_one_div_cancel two_ne_zero, one_pow, one_mul]
  linear_combination X ^ n * hc

/-- **Values of the Euler polynomials at `0`**: `Eₙ(0) = -2 (2^{n+1} - 1) B_{n+1} / (n + 1)`,
with `B₁ = -1/2`. See DLMF 24.4.26, p. 590. -/
theorem euler_eval_zero (n : ℕ) :
    (euler n).eval 0 = -2 * (2 ^ (n + 1) - 1) / (n + 1) * _root_.bernoulli (n + 1) := by
  rw [euler_eq_bernoulli]
  simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one, mul_zero,
    zero_add, mul_one, TauCeti.bernoulli_eval_inv_two, bernoulli_eval_zero]
  field_simp
  ring

end Polynomial

end COMB
