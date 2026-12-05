/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.BernoulliPolynomials

/-!
# Euler numbers and Euler polynomials

The Euler numbers `Eₙ` are the integers with exponential generating function
`sech t = ∑ Eₙ tⁿ / n!`, and the Euler polynomials `Eₙ(x)` are the rational polynomials with
exponential generating function `2 e^{xt} / (e^t + 1) = ∑ Eₙ(x) tⁿ / n!`. They are related by
`Eₙ = 2ⁿ Eₙ(1/2)`.

We define `COMB.eulerNumber n : ℤ` by the recurrence `∑_{k ≤ n, n - k even} (n choose k) E_k = 0`
for `n ≥ 1`, `E₀ = 1`, which is the coefficient form of `cosh t · sech t = 1`; integrality is
thus built into the definition. The Euler polynomials `COMB.Polynomial.euler n : ℚ[X]` are
defined by their expansion about `1/2`,
`Eₙ(x) = ∑_k (n choose k) (E_k / 2^k) (x - 1/2)^{n-k}`.

Generating functions are stated, as in Mathlib's `bernoulliPowerSeries_mul_exp_sub_one` and
`Polynomial.bernoulli_generating_function`, in product form over an arbitrary commutative
`ℚ`-algebra.

## Main definitions

* `COMB.eulerNumber n`: the Euler number `Eₙ`, an integer.
* `COMB.eulerNumberPowerSeries A`: the series `∑ Eₙ Xⁿ / n!` over a `ℚ`-algebra `A`.
* `COMB.Polynomial.euler n`: the Euler polynomial `Eₙ(X) ∈ ℚ[X]`.

## Main results

* `COMB.eulerNumberPowerSeries_mul_exp_add_exp_neg`: `(∑ Eₙ Xⁿ / n!) (e^X + e^{-X}) = 2`,
  that is, `∑ Eₙ Xⁿ / n! = sech X`.
* `COMB.Polynomial.euler_generating_function`:
  `(∑ Eₙ(t) Xⁿ / n!) (e^X + 1) = 2 e^{tX}` for `t` in any `ℚ`-algebra.
* `COMB.eulerNumber_eq_two_pow_mul_eval`: `Eₙ = 2ⁿ Eₙ(1/2)`.
* `COMB.eulerNumber_zero`, `COMB.eulerNumber_two`, `COMB.eulerNumber_four`,
  `COMB.eulerNumber_of_odd`: `E₀ = 1`, `E₂ = -1`, `E₄ = 5`, `E_{2n+1} = 0`.
* `COMB.Polynomial.derivative_euler`: `Eₙ' = n Eₙ₋₁`.
* `COMB.Polynomial.euler_comp_X_add_one_add`: `Eₙ(X + 1) + Eₙ(X) = 2 Xⁿ`.
* `COMB.Polynomial.euler_comp_one_sub_X`: `Eₙ(1 - X) = (-1)ⁿ Eₙ(X)`.
* `COMB.Polynomial.euler_def`: `Eₙ(X) = ∑_k (n choose k) (E_k / 2^k) (X - 1/2)^{n-k}`.

These are synopsis items 14.1 and 14.2.

## References

* NIST Digital Library of Mathematical Functions (DLMF), 24.2.6–24.2.10, p. 588, Table 24.2.1,
  p. 589, 24.4.2 and 24.4.4, p. 589, and 24.4.35, p. 590.
* L. Comtet, *Advanced Combinatorics*, §1.14, [14b]–[14g], pp. 48–49.
* S. Roman, *The Umbral Calculus*, §4.2, “The Euler Polynomials”, pp. 100–103.
-/

public section

open Nat Finset

namespace COMB

/-! ### Euler numbers -/

/-- The **Euler numbers** `Eₙ`, the integers defined by `E₀ = 1` and, for `n ≥ 1`,
`Eₙ = -∑_{k < n, n - k even} (n choose k) E_k`. Equivalently `∑ Eₙ tⁿ / n! = sech t`
(`COMB.eulerNumberPowerSeries_mul_exp_add_exp_neg`). See DLMF 24.2.6, p. 588. -/
def eulerNumber (n : ℕ) : ℤ :=
  if n = 0 then 1 else
    -∑ k : Fin n, if Even (n - k) then (n.choose k : ℤ) * eulerNumber k else 0

/-- The defining recurrence of the Euler numbers. -/
theorem eulerNumber_def (n : ℕ) :
    eulerNumber n = if n = 0 then 1 else
      -∑ k ∈ range n, if Even (n - k) then (n.choose k : ℤ) * eulerNumber k else 0 := by
  rw [eulerNumber, ← Fin.sum_univ_eq_sum_range
    (fun k => if Even (n - k) then (n.choose k : ℤ) * eulerNumber k else 0)]

/-- The Euler numbers satisfy `∑_{k ≤ n, n - k even} (n choose k) E_k = [n = 0]`, the
coefficient form of `cosh t · sech t = 1`. -/
theorem sum_range_succ_choose_mul_eulerNumber (n : ℕ) :
    ∑ k ∈ range (n + 1), (if Even (n - k) then (n.choose k : ℤ) * eulerNumber k else 0) =
      if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [zero_add, range_one, sum_singleton, eulerNumber_def]
    simp
  · conv_lhs => rw [sum_range_succ, eulerNumber_def n]
    simp [hn]

/-- A sum over `range (2n + 1)` splits into the sums over even and odd indices. -/
theorem sum_range_two_mul_add_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ range (2 * n + 1), f k =
      ∑ k ∈ range (n + 1), f (2 * k) + ∑ k ∈ range n, f (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun k => f (2 * k)) (n + 1), sum_range_succ (fun k => f (2 * k + 1)),
      show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    abel

/-- **Recurrence of the Euler numbers**: for `n ≥ 1`, `∑_{k ≤ n} (2n choose 2k) E_{2k} = 0`.
See Comtet, §1.14, [14d], p. 48. -/
theorem sum_range_succ_choose_two_mul_mul_eulerNumber {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℤ) * eulerNumber (2 * k) = 0 := by
  have h := sum_range_succ_choose_mul_eulerNumber (2 * n)
  rw [ite_eq_right (by omega), sum_range_two_mul_add_one] at h
  rw [← h, sum_eq_zero (s := range n) fun k hk => ite_eq_right ?_, add_zero]
  · refine sum_congr rfl fun k hk => (ite_eq_left ?_).symm
    rw [Nat.even_iff]
    omega
  · have := mem_range.1 hk
    rw [Nat.even_iff]
    omega

/-- `E₀ = 1`. -/
@[simp]
theorem eulerNumber_zero : eulerNumber 0 = 1 := by
  simp [eulerNumber_def]

/-- The Euler numbers of odd index vanish. See DLMF 24.2.6, p. 588. -/
theorem eulerNumber_of_odd {n : ℕ} (hn : Odd n) : eulerNumber n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [eulerNumber_def, ite_eq_right (by rintro rfl; simp at hn), neg_eq_zero]
  refine sum_eq_zero fun k hk => ?_
  have hk := mem_range.1 hk
  split_ifs with h
  · rw [ih k hk ?_, mul_zero]
    rw [Nat.odd_iff] at hn ⊢
    rw [Nat.even_iff] at h
    omega
  · rfl

/-- `E₁ = 0`. -/
@[simp]
theorem eulerNumber_one : eulerNumber 1 = 0 :=
  eulerNumber_of_odd odd_one

/-- `E₂ = -1`. -/
@[simp]
theorem eulerNumber_two : eulerNumber 2 = -1 := by
  rw [eulerNumber_def]
  simp [sum_range_succ]

/-- `E₄ = 5`. -/
@[simp]
theorem eulerNumber_four : eulerNumber 4 = 5 := by
  rw [eulerNumber_def]
  simp [sum_range_succ, show Even 4 by decide,
    show (4 : ℕ).choose 2 = 6 by decide]

section PowerSeries

open _root_.PowerSeries

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- The exponential generating series `∑ Eₙ Xⁿ / n!` of the Euler numbers over a
`ℚ`-algebra `A`. -/
noncomputable def eulerNumberPowerSeries : A⟦X⟧ :=
  mk fun n => algebraMap ℚ A (eulerNumber n / n !)

/-- The coefficient of `xⁿ` in the exponential generating function of the Euler numbers is
`Eₙ / n!`. -/
theorem coeff_eulerNumberPowerSeries (n : ℕ) :
    coeff n (eulerNumberPowerSeries A) = algebraMap ℚ A (eulerNumber n / n !) :=
  coeff_mk _ _

/-- The `ℚ`-case of `COMB.eulerNumberPowerSeries_mul_exp_add_exp_neg`. -/
theorem eulerNumberPowerSeries_rat_mul_exp_add_exp_neg :
    eulerNumberPowerSeries ℚ * (exp ℚ + rescale (-1) (exp ℚ)) = 2 := by
  ext n
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have key : ∀ k ∈ range (n + 1),
      coeff k (eulerNumberPowerSeries ℚ) * coeff (n - k) (exp ℚ + rescale (-1) (exp ℚ)) =
        2 / n ! * ((if Even (n - k) then (n.choose k : ℤ) * eulerNumber k else 0 : ℤ) : ℚ) := by
    intro k hk
    have hc : (n.choose k : ℚ) * k ! * (n - k)! = n ! := by
      exact_mod_cast choose_mul_factorial_mul_factorial (mem_range_succ_iff.1 hk)
    simp only [coeff_eulerNumberPowerSeries, map_add, coeff_rescale, coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply]
    rcases Nat.even_or_odd (n - k) with h | h
    · rw [h.neg_one_pow, ite_eq_left h]
      push_cast
      field_simp
      linear_combination (-2 * eulerNumber k : ℚ) * hc
    · rw [h.neg_one_pow, ite_eq_right (Nat.not_even_iff_odd.2 h)]
      ring
  refine (sum_congr rfl key).trans ?_
  rw [← mul_sum, ← Int.cast_sum, sum_range_succ_choose_mul_eulerNumber,
    ← map_ofNat (C (R := ℚ)) 2, coeff_C]
  split_ifs <;> simp_all

/-- **Generating function of the Euler numbers**: `(∑ Eₙ Xⁿ / n!) (e^X + e^{-X}) = 2`, that is,
`∑ Eₙ Xⁿ / n! = sech X`, over any `ℚ`-algebra. See DLMF 24.2.6, p. 588. -/
theorem eulerNumberPowerSeries_mul_exp_add_exp_neg :
    eulerNumberPowerSeries A * (exp A + rescale (-1) (exp A)) = 2 := by
  have hA : eulerNumberPowerSeries A = map (algebraMap ℚ A) (eulerNumberPowerSeries ℚ) := by
    ext n
    simp [coeff_eulerNumberPowerSeries]
  have hneg : rescale (-1 : A) (exp A) = map (algebraMap ℚ A) (rescale (-1) (exp ℚ)) := by
    rw [← map_exp (algebraMap ℚ A), ← rescale_map, map_neg, map_one]
  rw [hA, hneg, ← map_exp (algebraMap ℚ A), ← map_add, ← map_mul,
    eulerNumberPowerSeries_rat_mul_exp_add_exp_neg, map_ofNat]

end PowerSeries

/-! ### Euler polynomials -/

namespace Polynomial

open _root_.Polynomial

/-- The **Euler polynomials** `Eₙ(X) = ∑_k (n choose k) (E_k / 2^k) (X - 1/2)^{n-k}` over `ℚ`.
Equivalently `∑ Eₙ(x) tⁿ / n! = 2 e^{xt} / (e^t + 1)`
(`COMB.Polynomial.euler_generating_function`). See DLMF 24.2.8 and 24.2.10, p. 588. -/
noncomputable def euler (n : ℕ) : ℚ[X] :=
  ∑ k ∈ range (n + 1), C ((n.choose k : ℚ) * eulerNumber k / 2 ^ k) * (X - C 2⁻¹) ^ (n - k)

/-- **Expansion of the Euler polynomials about `1/2`**:
`Eₙ(X) = ∑_k (n choose k) (E_k / 2^k) (X - 1/2)^{n-k}`. See DLMF 24.2.10, p. 588. -/
theorem euler_def (n : ℕ) :
    euler n =
      ∑ k ∈ range (n + 1),
        C ((n.choose k : ℚ) * eulerNumber k / 2 ^ k) * (X - C 2⁻¹) ^ (n - k) := by
  rw [euler]

/-- `E₀(x) = 1`. -/
@[simp]
theorem euler_zero : euler 0 = 1 := by
  simp [euler_def]

/-- `E₁(x) = x - 1/2`. -/
theorem euler_one : euler 1 = X - C 2⁻¹ := by
  simp [euler_def, sum_range_succ]

/-- **Euler numbers as values of Euler polynomials**: `Eₙ = 2ⁿ Eₙ(1/2)`. See DLMF 24.2.9,
p. 588. -/
theorem _root_.COMB.eulerNumber_eq_two_pow_mul_eval (n : ℕ) :
    (eulerNumber n : ℚ) = 2 ^ n * (euler n).eval 2⁻¹ := by
  rw [euler_def, eval_finsetSum, sum_range_succ,
    sum_eq_zero fun k hk => by
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self]
      rw [zero_pow (by have := mem_range.1 hk; omega), mul_zero]]
  simp only [Nat.sub_self, pow_zero, mul_one, eval_C, choose_self, cast_one, one_mul, zero_add]
  field_simp

/-- **Appell property of the Euler polynomials**: `Eₙ' = n Eₙ₋₁`; for `n = 0` both sides
vanish. See DLMF 24.4.35, p. 590. -/
theorem derivative_euler (n : ℕ) : derivative (euler n) = n * euler (n - 1) := by
  rcases n with _ | n
  · simp
  simp only [euler_def, derivative_sum, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_sub_C_pow, add_tsub_cancel_right, mul_sum]
  rw [sum_range_succ, Nat.sub_self, Nat.cast_zero, C_0, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  rw [show n + 1 - k - 1 = n - k by omega, ← mul_assoc, ← C_mul, ← C_eq_natCast, ← mul_assoc,
    ← C_mul]
  congr 2
  have h := choose_mul_succ_eq n k
  rw [show n + 1 - k = n - k + 1 by omega] at h ⊢
  push_cast
  have h' : ((n.choose k : ℕ) : ℚ) * (n + 1) = ((n + 1).choose k : ℕ) * (n - k + 1 : ℕ) := by
    exact_mod_cast h
  push_cast at h'
  linear_combination (-eulerNumber k / 2 ^ k : ℚ) * h'

/-- **Reflection of the Euler polynomials**: `Eₙ(1 - X) = (-1)ⁿ Eₙ(X)`. See DLMF 24.4.4,
p. 589. -/
theorem euler_comp_one_sub_X (n : ℕ) : (euler n).comp (1 - X) = (-1) ^ n * euler n := by
  have h : (1 - X - C 2⁻¹ : ℚ[X]) = -(X - C 2⁻¹) := by
    rw [show (1 : ℚ[X]) = C 2⁻¹ + C 2⁻¹ by rw [← C_add]; norm_num]
    ring
  simp only [euler_def, comp_eq_aeval, map_sum, map_mul, map_pow, map_sub, aeval_C, aeval_X,
    algebraMap_eq, h, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rcases Nat.even_or_odd k with hk' | hk'
  · rw [neg_pow, ← pow_sub_mul_pow (-1 : ℚ[X]) (mem_range_succ_iff.1 hk), hk'.neg_one_pow]
    ring
  · simp [eulerNumber_of_odd hk']

section GeneratingFunction

open _root_.PowerSeries hiding C X coeff

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The exponential generating series of the Euler polynomials at `t` factors as
`∑ Eₙ(t) Xⁿ / n! = sech (X / 2) · e^{(t - 1/2) X}`. -/
theorem mk_aeval_euler_eq_rescale_mul_rescale_exp (t : A) :
    (mk fun n => aeval t ((1 / n ! : ℚ) • euler n)) =
      rescale (algebraMap ℚ A 2⁻¹) (eulerNumberPowerSeries A) *
        rescale (t - algebraMap ℚ A 2⁻¹) (exp A) := by
  ext n
  rw [coeff_mk, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, euler_def,
    Finset.smul_sum, map_sum]
  refine sum_congr rfl fun k hk => ?_
  have hc : (n.choose k : ℚ) * k ! * (n - k)! = n ! := by
    exact_mod_cast choose_mul_factorial_mul_factorial (mem_range_succ_iff.1 hk)
  have hq : (1 / n ! : ℚ) * (n.choose k * eulerNumber k / 2 ^ k) =
      2⁻¹ ^ k * (eulerNumber k / k !) * (1 / (n - k)!) := by
    have hC : (n.choose k : ℚ) ≠ 0 := by
      exact_mod_cast (choose_pos (mem_range_succ_iff.1 hk)).ne'
    rw [← hc, inv_pow]
    field_simp
  simp only [Algebra.smul_def, Polynomial.algebraMap_eq, aeval_mul, aeval_C, map_pow, map_sub,
    aeval_X, coeff_rescale, coeff_eulerNumberPowerSeries, coeff_exp]
  rw [← mul_assoc, ← map_mul, hq, map_mul, map_mul, map_pow]
  ring

/-- **Generating function of the Euler polynomials**: for `t` in any `ℚ`-algebra,
`(∑ Eₙ(t) Xⁿ / n!) (e^X + 1) = 2 e^{tX}`, that is, `∑ Eₙ(t) Xⁿ / n! = 2 e^{tX} / (e^X + 1)`.
See DLMF 24.2.8, p. 588. -/
theorem euler_generating_function (t : A) :
    (mk fun n => aeval t ((1 / n ! : ℚ) • euler n)) * (exp A + 1) =
      2 * rescale t (exp A) := by
  set h := algebraMap ℚ A 2⁻¹
  have rescale_one_exp : rescale (1 : A) (exp A) = exp A := by simp
  have h2 : h + h = 1 := by
    rw [← map_add, ← map_one (algebraMap ℚ A)]
    norm_num
  have e1 : rescale (t - h) (exp A) * exp A = rescale t (exp A) * rescale h (exp A) := by
    rw [exp_mul_exp_eq_exp_add, show t + h = t - h + 1 by linear_combination h2,
      ← exp_mul_exp_eq_exp_add, rescale_one_exp]
  have e2 : rescale (t - h) (exp A) = rescale t (exp A) * rescale (-h) (exp A) := by
    rw [exp_mul_exp_eq_exp_add, sub_eq_add_neg]
  have e3 : rescale h (eulerNumberPowerSeries A) * (rescale h (exp A) + rescale (-h) (exp A)) =
      2 := by
    have := congrArg (rescale h) (eulerNumberPowerSeries_mul_exp_add_exp_neg A)
    rwa [map_mul, map_add, rescale_rescale, neg_one_mul, map_ofNat] at this
  rw [mk_aeval_euler_eq_rescale_mul_rescale_exp]
  linear_combination rescale h (eulerNumberPowerSeries A) * e1 +
    rescale h (eulerNumberPowerSeries A) * e2 + rescale t (exp A) * e3

/-- **Difference equation of the Euler polynomials**, evaluated in a `ℚ`-algebra:
`Eₙ(t + 1) + Eₙ(t) = 2 tⁿ`. -/
theorem aeval_add_one_euler_add (t : A) (n : ℕ) :
    aeval (t + 1) (euler n) + aeval t (euler n) = 2 * t ^ n := by
  have rescale_one_exp : rescale (1 : A) (exp A) = exp A := by simp
  have hs : (mk fun n => aeval (t + 1) ((1 / n ! : ℚ) • euler n)) =
      (mk fun n => aeval t ((1 / n ! : ℚ) • euler n)) * exp A := by
    rw [mk_aeval_euler_eq_rescale_mul_rescale_exp, mk_aeval_euler_eq_rescale_mul_rescale_exp,
      mul_assoc, add_sub_right_comm, ← exp_mul_exp_eq_exp_add, rescale_one_exp]
  have key := congrArg (PowerSeries.coeff n)
    (show (mk fun n => aeval (t + 1) ((1 / n ! : ℚ) • euler n)) +
        (mk fun n => aeval t ((1 / n ! : ℚ) • euler n)) = PowerSeries.C 2 * rescale t (exp A) by
      rw [hs, map_ofNat, ← euler_generating_function t]
      ring)
  simp only [map_add, coeff_mk, map_smul, PowerSeries.coeff_C_mul, coeff_rescale,
    coeff_exp] at key
  simp only [Algebra.smul_def] at key
  have hinv : algebraMap ℚ A (n ! : ℚ) * algebraMap ℚ A (1 / n ! : ℚ) = 1 := by
    rw [← map_mul, mul_one_div_cancel (by exact_mod_cast (factorial_pos n).ne'), map_one]
  linear_combination algebraMap ℚ A (n ! : ℚ) * key -
    (aeval (t + 1) (euler n) + aeval t (euler n) - 2 * t ^ n) * hinv

end GeneratingFunction

/-- **Difference equation of the Euler polynomials**: `Eₙ(X + 1) + Eₙ(X) = 2 Xⁿ`. See
DLMF 24.4.2, p. 589. -/
theorem euler_comp_X_add_one_add (n : ℕ) :
    (euler n).comp (X + 1) + euler n = 2 * X ^ n := by
  simpa only [comp_eq_aeval, aeval_X_left_apply] using aeval_add_one_euler_add (X : ℚ[X]) n

end Polynomial

end COMB
