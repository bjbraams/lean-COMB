/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Algebra.Module.Rat

/-!
# Higher-order Bernoulli polynomials

Let `K` be a commutative `ℚ`-algebra and `a ∈ K`. The power `(t / (e^t - 1))^a` of the series
`t / (e^t - 1)`, which has constant term `1`, is defined by the binomial series:
`(1 + u)^a = ∑ (a choose j) u^j` at `u = t / (e^t - 1) - 1`. The higher-order (Nörlund)
Bernoulli polynomials `Bₙ^{(a)}(x)` are defined by
`(t / (e^t - 1))^a e^{xt} = ∑ Bₙ^{(a)}(x) tⁿ / n!`. Then
`Bₙ^{(a+b)}(x + y) = ∑_k (n choose k) B_k^{(a)}(x) B_{n-k}^{(b)}(y)` and
`Bₙ^{(n+1)}(x) = (x - 1)(x - 2) ⋯ (x - n)` (synopsis item 13.7).

The binomial series `PowerSeries.binomialSeries` needs a binomial ring of exponents; a
`ℚ`-algebra is one through the `ℚ≥0`-module structure `TauCeti.moduleNNRat`, used here as a local
instance.

## Main definitions

* `COMB.bernoulliPowerSeriesPow K a`: the series `(t / (e^t - 1))^a`.
* `COMB.Polynomial.higherOrderBernoulli a n`: the polynomial `Bₙ^{(a)}(X) ∈ K[X]`.

## Main results

* `COMB.bernoulliPowerSeriesPow_add`: `F^{a+b} = F^a F^b`.
* `COMB.bernoulliPowerSeriesPow_natCast`: at a natural number `m`, `F^m` is the ordinary power.
* `COMB.Polynomial.higherOrderBernoulli_generating_function`: the generating function.
* `COMB.Polynomial.higherOrderBernoulli_one`: `Bₙ^{(1)}(X) = Bₙ(X)`.
* `COMB.Polynomial.eval_add_higherOrderBernoulli_add`: the addition formula.
* `COMB.Polynomial.higherOrderBernoulli_natCast_succ_self`:
  `Bₙ^{(n+1)}(X) = (X - 1)(X - 2) ⋯ (X - n)`.
* `COMB.PowerSeries.derivative_rescale_exp`: `(e^{cX})' = c e^{cX}`.
* `COMB.X_mul_derivative_bernoulliPowerSeries`: `X F' = F - F² e^X` for `F = X / (e^X - 1)`.
* `COMB.map_bernoulliPowerSeries`, `COMB.Polynomial.map_higherOrderBernoulli_natCast`:
  compatibility with `ℚ → K`.

The value `Bₙ^{(n+1)}` is computed over `ℚ` from the differential equation of `F`, which gives
`j! [X^j] F^x = (x - 1)(x - 2) ⋯ (x - j)` at natural numbers `x`.

## References

* S. Roman, *The Umbral Calculus*, §4.2, “The Bernoulli Polynomials”, pp. 93–96.
* NIST Digital Library of Mathematical Functions (DLMF), 24.16.1 and 24.16.9, p. 596.
* L. Comtet, *Advanced Combinatorics*, Chapter 5, Exercise 18, pp. 227–228.
-/

public section

open Nat Finset

attribute [local instance] TauCeti.moduleNNRat

namespace COMB

section PowerSeries

open _root_.PowerSeries

variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- The power `(t / (e^t - 1))^a` for `a` in a `ℚ`-algebra `K`, defined as the binomial series
`∑ (a choose j) u^j` at `u = t / (e^t - 1) - 1`, which has zero constant term. -/
noncomputable def bernoulliPowerSeriesPow (a : K) : K⟦X⟧ :=
  (binomialSeries K a).subst (bernoulliPowerSeries K - 1)

/-- The power `(t / (e^t - 1))^a` is the binomial series in `t / (e^t - 1) - 1`. -/
theorem bernoulliPowerSeriesPow_def (a : K) :
    bernoulliPowerSeriesPow K a = (binomialSeries K a).subst (bernoulliPowerSeries K - 1) := by
  rw [bernoulliPowerSeriesPow]

/-- The series `t / (e^t - 1) - 1` has zero constant coefficient, so it can be substituted. -/
theorem hasSubst_bernoulliPowerSeries_sub_one : HasSubst (bernoulliPowerSeries K - 1) :=
  HasSubst.of_constantCoeff_zero' (by simp [bernoulliPowerSeries])

/-- Powers of `t / (e^t - 1)` add exponents: `F^{a+b} = F^a F^b`. -/
theorem bernoulliPowerSeriesPow_add (a b : K) :
    bernoulliPowerSeriesPow K (a + b) =
      bernoulliPowerSeriesPow K a * bernoulliPowerSeriesPow K b := by
  simp only [bernoulliPowerSeriesPow_def, binomialSeries_add,
    subst_mul (hasSubst_bernoulliPowerSeries_sub_one K)]

/-- At a natural number `m`, the power `(t / (e^t - 1))^m` is the ordinary `m`-th power. -/
theorem bernoulliPowerSeriesPow_natCast (m : ℕ) :
    bernoulliPowerSeriesPow K (m : K) = bernoulliPowerSeries K ^ m := by
  have ha := hasSubst_bernoulliPowerSeries_sub_one K
  rw [bernoulliPowerSeriesPow_def, binomialSeries_nat, ← coe_substAlgHom ha, map_pow, map_add,
    map_one, coe_substAlgHom, subst_X ha, add_sub_cancel]

/-- The derivative of `e^{ct}` is `c e^{ct}`, for `c` in a `ℚ`-algebra. -/
theorem PowerSeries.derivative_rescale_exp (c : K) :
    d⁄dX (rescale c (exp K)) = C c * rescale c (exp K) := by
  ext n
  have h : algebraMap ℚ K (1 / (n + 1)! : ℚ) * (n + 1) = algebraMap ℚ K (1 / n ! : ℚ) := by
    rw [show (n + 1 : K) = algebraMap ℚ K (n + 1) by simp, ← map_mul]
    congr 1
    rw [factorial_succ]
    push_cast
    field_simp
  rw [coeff_derivative, coeff_rescale, coeff_exp, coeff_C_mul, coeff_rescale, coeff_exp,
    mul_assoc, h, pow_succ]
  ring

/-- The series `t / (e^t - 1)` over a `ℚ`-algebra is the image of the rational series. -/
theorem map_bernoulliPowerSeries :
    map (algebraMap ℚ K) (bernoulliPowerSeries ℚ) = bernoulliPowerSeries K := by
  ext n
  simp [bernoulliPowerSeries]

/-- The logarithmic derivative of `F = t / (e^t - 1)`: `t F' = F - F² e^t`. -/
theorem X_mul_derivative_bernoulliPowerSeries :
    X * d⁄dX (bernoulliPowerSeries K) =
      bernoulliPowerSeries K - bernoulliPowerSeries K ^ 2 * exp K := by
  set F := bernoulliPowerSeries K
  have hF : F * (exp K - 1) = X := bernoulliPowerSeries_mul_exp_sub_one K
  have hD : d⁄dX F * (exp K - 1) + F * exp K = 1 := by
    have := congrArg (fun f : K⟦X⟧ => d⁄dX f) hF
    rwa [Derivation.leibniz, map_sub, derivative_exp, Derivation.map_one_eq_zero, sub_zero,
      derivative_X, smul_eq_mul, smul_eq_mul, add_comm, mul_comm (exp K - 1)] at this
  have h0 : X * (X * d⁄dX F - (F - F ^ 2 * exp K)) = X * 0 := by
    linear_combination (X * F) * hD - (X * d⁄dX F) * hF
  exact sub_eq_zero.1 (X_mul_cancel h0)

end PowerSeries

section ClosedForm

open _root_.PowerSeries


/-- With `R(j, x) = [t^j] (t / (e^t - 1))^{j+1} e^{xt}`, `(j + 1) R(j + 1, c + 1) = c R(j, c)`. -/
private theorem succ_mul_coeff_succ (c : ℚ) (j : ℕ) :
    (j + 1) * coeff (j + 1) (bernoulliPowerSeries ℚ ^ (j + 2) * rescale (c + 1) (exp ℚ)) =
      c * coeff j (bernoulliPowerSeries ℚ ^ (j + 1) * rescale c (exp ℚ)) := by
  set F := bernoulliPowerSeries ℚ
  set r := rescale c (exp ℚ)
  have hexp : exp ℚ * r = rescale (c + 1) (exp ℚ) := by
    rw [mul_comm, ← exp_mul_exp_eq_exp_add, rescale_one, RingHom.id_apply]
  have hdP : d⁄dX (F ^ (j + 1) * r) =
      C ((j + 1 : ℕ) : ℚ) * F ^ j * d⁄dX F * r + F ^ (j + 1) * (C c * r) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, PowerSeries.derivative_rescale_exp, smul_eq_mul,
      smul_eq_mul, nsmul_eq_mul, smul_eq_mul, map_natCast, add_tsub_cancel_right]
    ring
  have hP : X * d⁄dX (F ^ (j + 1) * r) = C c * X * (F ^ (j + 1) * r) +
      C ((j + 1 : ℕ) : ℚ) * (F ^ (j + 1) * r) -
        C ((j + 1 : ℕ) : ℚ) * (F ^ (j + 2) * rescale (c + 1) (exp ℚ)) := by
    rw [hdP]
    linear_combination (C ((j + 1 : ℕ) : ℚ) * F ^ j * r) *
      X_mul_derivative_bernoulliPowerSeries ℚ - (C ((j + 1 : ℕ) : ℚ) * F ^ (j + 2)) * hexp
  have h := congrArg (coeff (j + 1)) hP
  simp only [coeff_succ_X_mul, coeff_derivative, map_sub, map_add, mul_assoc, coeff_C_mul] at h
  push_cast at h
  linarith

/-- `j! [t^j] (t / (e^t - 1))^{j+1} e^{xt} = (x - 1)(x - 2) ⋯ (x - j)`. -/
private theorem factorial_mul_coeff_bernoulliPowerSeries_pow (j : ℕ) (x : ℚ) :
    (j ! : ℚ) * coeff j (bernoulliPowerSeries ℚ ^ (j + 1) * rescale x (exp ℚ)) =
      ∏ i ∈ range j, (x - ((i + 1 : ℕ) : ℚ)) := by
  induction j generalizing x with
  | zero =>
    have h : constantCoeff (rescale x (exp ℚ)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
      simp
    simp [bernoulliPowerSeries, h]
  | succ j ih =>
    have h := succ_mul_coeff_succ (x - 1) j
    rw [sub_add_cancel] at h
    rw [factorial_succ, cast_mul, mul_comm ((j + 1 : ℕ) : ℚ), mul_assoc, cast_add_one, h,
      prod_range_succ', mul_left_comm, ih]
    push_cast
    ring_nf

end ClosedForm

namespace Polynomial

open _root_.Polynomial
open _root_.PowerSeries hiding C X coeff

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The **higher-order Bernoulli polynomial** `Bₙ^{(a)}(X) ∈ K[X]`, for `a` in a `ℚ`-algebra `K`:
`Bₙ^{(a)}(X) = ∑_k (n choose k) β_k X^{n-k}` with `β_k = k! [t^k] (t / (e^t - 1))^a`, so that
`(t / (e^t - 1))^a e^{xt} = ∑ Bₙ^{(a)}(x) tⁿ / n!`
(`COMB.Polynomial.higherOrderBernoulli_generating_function`). See Roman, §4.2, p. 93. -/
noncomputable def higherOrderBernoulli (a : K) (n : ℕ) : K[X] :=
  ∑ k ∈ range (n + 1),
    C (((n.choose k * k ! : ℕ) : K) * PowerSeries.coeff k (bernoulliPowerSeriesPow K a)) *
      X ^ (n - k)

/-- The defining formula of the higher-order Bernoulli polynomials:
`Bₙ^{(a)}(x) = ∑_{k=0}^n (n choose k) Bₖ^{(a)} x^{n-k}`, where `Bₖ^{(a)} / k!` is the
coefficient of `tᵏ` in `(t / (eᵗ - 1))^a`. -/
theorem higherOrderBernoulli_def (a : K) (n : ℕ) :
    higherOrderBernoulli a n = ∑ k ∈ range (n + 1),
      C (((n.choose k * k ! : ℕ) : K) * PowerSeries.coeff k (bernoulliPowerSeriesPow K a)) *
        X ^ (n - k) := by
  rw [higherOrderBernoulli]

/-- At a natural number order, the higher-order Bernoulli polynomials over a `ℚ`-algebra are the
images of the rational ones. -/
theorem map_higherOrderBernoulli_natCast (m n : ℕ) :
    (higherOrderBernoulli ((m : ℕ) : ℚ) n).map (algebraMap ℚ K) =
      higherOrderBernoulli ((m : ℕ) : K) n := by
  simp only [higherOrderBernoulli_def, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_natCast, bernoulliPowerSeriesPow_natCast,
    ← map_bernoulliPowerSeries K, ← map_pow, PowerSeries.coeff_map, map_mul, map_natCast]

/-- **Generating function of the higher-order Bernoulli polynomials**: for `a` and `x` in a
`ℚ`-algebra `K`, `∑ Bₙ^{(a)}(x) tⁿ / n! = (t / (e^t - 1))^a e^{xt}`. See Roman, §4.2, p. 93,
and DLMF 24.16.1, p. 596. -/
theorem higherOrderBernoulli_generating_function (a x : K) :
    (mk fun n => algebraMap ℚ K (1 / n !) * (higherOrderBernoulli a n).eval x) =
      bernoulliPowerSeriesPow K a * rescale x (exp K) := by
  ext n
  rw [coeff_mk, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    higherOrderBernoulli_def, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hc : (n.choose k : ℚ) * k ! * (n - k)! = n ! := by
    exact_mod_cast choose_mul_factorial_mul_factorial (mem_range_succ_iff.1 hk)
  have hq : (1 / n ! : ℚ) * ((n.choose k * k ! : ℕ) : ℚ) = 1 / (n - k)! := by
    have hC : (n.choose k : ℚ) ≠ 0 := by
      exact_mod_cast (choose_pos (mem_range_succ_iff.1 hk)).ne'
    rw [← hc]
    push_cast
    field_simp
  simp only [eval_mul, eval_C, eval_pow, eval_X, coeff_rescale, coeff_exp]
  rw [← mul_assoc, ← mul_assoc, ← map_natCast (algebraMap ℚ K), ← map_mul, hq]
  ring

/-- The higher-order Bernoulli polynomials of order `1` are the Bernoulli polynomials. -/
theorem higherOrderBernoulli_one (n : ℕ) :
    higherOrderBernoulli (1 : K) n = (_root_.Polynomial.bernoulli n).map (algebraMap ℚ K) := by
  have h1 := bernoulliPowerSeriesPow_natCast K 1
  rw [Nat.cast_one, pow_one] at h1
  rw [higherOrderBernoulli_def, h1, _root_.Polynomial.bernoulli, Polynomial.map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial, bernoulliPowerSeries, coeff_mk,
    ← map_natCast (algebraMap ℚ K), ← map_mul]
  congr 3
  push_cast
  field_simp

/-- **Addition formula for higher-order Bernoulli polynomials**: for `a`, `b`, `x`, `y` in a
`ℚ`-algebra `K`, `Bₙ^{(a+b)}(x + y) = ∑_k (n choose k) B_k^{(a)}(x) B_{n-k}^{(b)}(y)`. See Roman,
§4.2, p. 94. -/
theorem eval_add_higherOrderBernoulli_add (a b x y : K) (n : ℕ) :
    (higherOrderBernoulli (a + b) n).eval (x + y) =
      ∑ k ∈ range (n + 1),
        (n.choose k : K) * (higherOrderBernoulli a k).eval x *
          (higherOrderBernoulli b (n - k)).eval y := by
  have h := congrArg (PowerSeries.coeff n) (show
      (mk fun n => algebraMap ℚ K (1 / n !) * (higherOrderBernoulli (a + b) n).eval (x + y)) =
        (mk fun n => algebraMap ℚ K (1 / n !) * (higherOrderBernoulli a n).eval x) *
          (mk fun n => algebraMap ℚ K (1 / n !) * (higherOrderBernoulli b n).eval y) by
    rw [higherOrderBernoulli_generating_function, higherOrderBernoulli_generating_function,
      higherOrderBernoulli_generating_function, bernoulliPowerSeriesPow_add,
      ← exp_mul_exp_eq_exp_add]
    ring)
  rw [coeff_mk, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [coeff_mk] at h
  have hinv : algebraMap ℚ K (n ! : ℚ) * algebraMap ℚ K (1 / n ! : ℚ) = 1 := by
    rw [← map_mul, mul_one_div_cancel (by exact_mod_cast (factorial_pos n).ne'), map_one]
  rw [← one_mul ((higherOrderBernoulli (a + b) n).eval (x + y)), ← hinv, mul_assoc, h, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hc : (n.choose k : ℚ) * k ! * (n - k)! = n ! := by
    exact_mod_cast choose_mul_factorial_mul_factorial (mem_range_succ_iff.1 hk)
  have hq : (n ! : ℚ) * ((1 / k !) * (1 / (n - k)!)) = n.choose k := by
    rw [← hc]
    field_simp
  rw [← map_natCast (algebraMap ℚ K), ← hq, map_mul, map_mul]
  ring

/-- **Higher-order Bernoulli polynomials of order `n + 1`**:
`Bₙ^{(n+1)}(X) = (X - 1)(X - 2) ⋯ (X - n)`. See Roman, §4.2, p. 96. -/
theorem higherOrderBernoulli_natCast_succ_self (n : ℕ) :
    higherOrderBernoulli ((n + 1 : ℕ) : K) n = ∏ i ∈ range n, (X - C ((i + 1 : ℕ) : K)) := by
  have hQ : higherOrderBernoulli ((n + 1 : ℕ) : ℚ) n =
      ∏ i ∈ range n, (X - C ((i + 1 : ℕ) : ℚ)) := by
    refine Polynomial.funext fun x => ?_
    have h := congrArg (PowerSeries.coeff n)
      (higherOrderBernoulli_generating_function ((n + 1 : ℕ) : ℚ) x)
    rw [coeff_mk, bernoulliPowerSeriesPow_natCast, Algebra.algebraMap_self, RingHom.id_apply]
      at h
    rw [eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    rw [← factorial_mul_coeff_bernoulliPowerSeries_pow, ← h]
    field_simp
  rw [← map_higherOrderBernoulli_natCast, hQ, Polynomial.map_prod]
  simp

end Polynomial

end COMB
