/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Powers and roots of power series

Let `A` be a commutative `ℚ`-algebra. For a power series `f` with constant coefficient `1` and
`a ∈ A`, the power `f ^ a` is defined as `exp (a log f)`; this is `COMB.PowerSeries.powOf f a`.
This file proves the rules of exponents for these powers, identifies `(1 + X) ^ a` with the
binomial series `∑ₙ (a choose n) Xⁿ`, and proves that every series with constant coefficient `1`
has a unique `m`-th root with constant coefficient `1` (synopsis item 1.7).

The proofs rest on the formal logarithm and exponential of Mathlib (`PowerSeries.logOf`,
`PowerSeries.exp`) and on TauCeti's results that they are inverse bijections between `1 + X A⟦X⟧`
and `X A⟦X⟧` with `log (f g) = log f + log g` (`PowerSeries.subst_exp_logOf`,
`PowerSeries.logOf_subst_exp`, `PowerSeries.logOf_inj`, `PowerSeries.logOf_mul`, in
`TauCeti.RingTheory.PowerSeries.Log`). The binomial series is Mathlib's
`PowerSeries.binomialSeries`.

## Main definitions

* `COMB.PowerSeries.powOf f a`: the power `f ^ a = exp (a log f)`.

## Main results

* `COMB.PowerSeries.powOf_add`: `f ^ (a + b) = f ^ a f ^ b`.
* `COMB.PowerSeries.powOf_powOf`: `(f ^ a) ^ b = f ^ (a b)`.
* `COMB.PowerSeries.powOf_natCast`: `f ^ (n : A)` is the ordinary power `f ^ n`.
* `COMB.PowerSeries.coeff_powOf_one_add_X`: `[Xⁿ] (1 + X) ^ a = a (a - 1) ⋯ (a - n + 1) / n!`.
* `COMB.PowerSeries.powOf_one_add_X_eq_binomialSeries`: over a binomial ring,
  `(1 + X) ^ a` is the binomial series.
* `COMB.PowerSeries.existsUnique_pow_eq`: every series with constant coefficient `1` has a
  unique `m`-th root with constant coefficient `1`, for `m ≥ 1`.

## References

* B. Sambale, *An invitation to formal power series*, Jahresber. Dtsch. Math.-Ver. 125 (2023),
  Definition 3.14, p. 16, and Theorem 4.1, p. 17.
* I. P. Goulden and D. M. Jackson, *Combinatorial Enumeration*, 1.1.6, pp. 5–6, and 1.1.9, p. 9.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Example 1.1.10, p. 8.
-/

public section

open PowerSeries
open scoped PowerSeries Nat

namespace COMB

namespace PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The power `f ^ a = exp (a log f)` of a power series `f` with constant coefficient `1` by an
exponent `a` in a `ℚ`-algebra `A`. If the constant coefficient of `f` is not `1` the value is a
junk value. -/
@[expose] noncomputable def powOf (f : A⟦X⟧) (a : A) : A⟦X⟧ :=
  (exp A).subst (a • logOf f)

/-- The defining formula `f^a = exp(a log f)` of `powOf`. -/
theorem powOf_def (f : A⟦X⟧) (a : A) : powOf f a = (exp A).subst (a • logOf f) := rfl

/-- The exponent `a • log f` has constant coefficient zero when `f(0) = 1`. -/
theorem constantCoeff_smul_logOf {f : A⟦X⟧} (hf : constantCoeff f = 1) (a : A) :
    constantCoeff (a • logOf f) = 0 := by
  rw [constantCoeff_smul, constantCoeff_logOf hf, smul_zero]

/-- A power `f ^ a` of a series with constant coefficient `1` has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_powOf {f : A⟦X⟧} (hf : constantCoeff f = 1) (a : A) :
    constantCoeff (powOf f a) = 1 :=
  constantCoeff_subst_exp (constantCoeff_smul_logOf hf a)

/-- The logarithm of `f ^ a` is `a log f`, for `f(0) = 1`. -/
@[simp]
theorem logOf_powOf {f : A⟦X⟧} (hf : constantCoeff f = 1) (a : A) :
    logOf (powOf f a) = a • logOf f :=
  logOf_subst_exp (constantCoeff_smul_logOf hf a)

/-- Two series with constant coefficient `1` are equal if their logarithms are. -/
theorem eq_powOf_iff {f g : A⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (a : A) : g = powOf f a ↔ logOf g = a • logOf f := by
  rw [← logOf_inj hg (constantCoeff_powOf hf a), logOf_powOf hf]

/-- The logarithm of an ordinary power: `log (f ^ n) = n log f` for `f(0) = 1`. -/
theorem logOf_pow {f : A⟦X⟧} (hf : constantCoeff f = 1) (n : ℕ) :
    logOf (f ^ n) = n • logOf f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, logOf_mul (by simp [hf]) hf, ih, succ_nsmul]

/-- `f ^ 0 = 1`. -/
@[simp]
theorem powOf_zero (f : A⟦X⟧) : powOf f 0 = 1 := by
  rw [powOf_def, zero_smul, subst_zero_eq_C_constantCoeff, constantCoeff_exp, map_one, map_one]

/-- **Exponents add.** For `f(0) = 1`, `f ^ (a + b) = f ^ a f ^ b`. -/
theorem powOf_add {f : A⟦X⟧} (hf : constantCoeff f = 1) (a b : A) :
    powOf f (a + b) = powOf f a * powOf f b := by
  have ha := constantCoeff_powOf hf a
  have hb := constantCoeff_powOf hf b
  refine ((eq_powOf_iff hf (by simp [ha, hb]) _).2 ?_).symm
  rw [logOf_mul ha hb, logOf_powOf hf, logOf_powOf hf, add_smul]

/-- **Exponents multiply.** For `f(0) = 1`, `(f ^ a) ^ b = f ^ (a b)`. -/
theorem powOf_powOf {f : A⟦X⟧} (hf : constantCoeff f = 1) (a b : A) :
    powOf (powOf f a) b = powOf f (a * b) := by
  rw [eq_powOf_iff hf (constantCoeff_powOf (constantCoeff_powOf hf a) b),
    logOf_powOf (constantCoeff_powOf hf a), logOf_powOf hf, smul_smul, mul_comm]

/-- For a natural number exponent, `f ^ (n : A)` is the ordinary power `f ^ n`, for `f(0) = 1`. -/
theorem powOf_natCast {f : A⟦X⟧} (hf : constantCoeff f = 1) (n : ℕ) :
    powOf f n = f ^ n := by
  refine ((eq_powOf_iff hf (by simp [hf]) _).2 ?_).symm
  rw [logOf_pow hf, Nat.cast_smul_eq_nsmul]

/-- `f ^ 1 = f` for `f(0) = 1`. -/
@[simp]
theorem powOf_one {f : A⟦X⟧} (hf : constantCoeff f = 1) : powOf f 1 = f := by
  simpa using powOf_natCast hf 1

/-- **Roots.** For every integer `m ≥ 1`, a power series `f` with constant coefficient `1` has a
unique `m`-th root `g` with constant coefficient `1`, namely `g = f ^ (1 / m)`. -/
theorem existsUnique_pow_eq {f : A⟦X⟧} (hf : constantCoeff f = 1) {m : ℕ} (hm : m ≠ 0) :
    ∃! g : A⟦X⟧, constantCoeff g = 1 ∧ g ^ m = f := by
  have hm' : ((m : ℚ)⁻¹ • (m : A)) = 1 := by
    rw [Algebra.smul_def, ← map_natCast (algebraMap ℚ A) m, ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast hm), map_one]
  refine ⟨powOf f (algebraMap ℚ A (m : ℚ)⁻¹), ⟨constantCoeff_powOf hf _, ?_⟩, ?_⟩
  · rw [← powOf_natCast (constantCoeff_powOf hf _), powOf_powOf hf, ← Algebra.smul_def, hm',
      powOf_one hf]
  · rintro g ⟨hg, rfl⟩
    rw [eq_powOf_iff (by simp [hg]) hg, logOf_pow hg, ← Nat.cast_smul_eq_nsmul A, smul_smul,
      ← Algebra.smul_def, hm', one_smul]

/-- The power `y = (1 + X) ^ a` satisfies the differential equation `(1 + X) y' = a y`. -/
theorem derivative_powOf_one_add_X_mul (a : A) :
    d⁄dX (powOf (1 + X) a) * (1 + X) = a • powOf (1 + X) a := by
  have hg : HasSubst (a • log A) :=
    HasSubst.of_constantCoeff_zero' (by rw [constantCoeff_smul, constantCoeff_log, smul_zero])
  rw [powOf_def, logOf_one_add_X, derivative_subst hg, derivative_exp, Derivation.map_smul,
    mul_assoc, smul_mul_assoc, derivative_log_mul_one_add_X, mul_smul_comm, mul_one]

omit [Algebra ℚ A] in
/-- A series `y` with `(1 + X) y' = a y` satisfies `(n + 1) [Xⁿ⁺¹] y = (a - n) [Xⁿ] y`. -/
theorem coeff_succ_mul_of_derivative_mul_one_add_X {a : A} {y : A⟦X⟧}
    (hy : d⁄dX y * (1 + X) = a • y) (n : ℕ) :
    coeff (n + 1) y * (n + 1) = (a - n) * coeff n y := by
  have h := congrArg (coeff n) hy
  rw [mul_add, mul_one, map_add, coeff_smul, smul_eq_mul, coeff_derivative] at h
  cases n with
  | zero => simpa [coeff_zero_mul_X] using h
  | succ n =>
    rw [coeff_succ_mul_X, coeff_derivative] at h
    push_cast at h ⊢
    linear_combination h

/-- The coefficients of `(1 + X) ^ a` are `a (a - 1) ⋯ (a - n + 1) / n!`. -/
theorem coeff_powOf_one_add_X (a : A) (n : ℕ) :
    coeff n (powOf (1 + X) a) = (n ! : ℚ)⁻¹ • (descPochhammer A n).eval a := by
  induction n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    have h := coeff_succ_mul_of_derivative_mul_one_add_X
      (derivative_powOf_one_add_X_mul a) n
    have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    calc coeff (n + 1) (powOf (1 + X) a)
        = ((n + 1 : ℕ) : ℚ)⁻¹ • (coeff (n + 1) (powOf (1 + X) a) * (n + 1)) := by
          rw [← Nat.cast_add_one (R := A), ← map_natCast (algebraMap ℚ A), mul_comm,
            ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hn, one_smul]
      _ = ((n + 1 : ℕ)! : ℚ)⁻¹ • (descPochhammer A (n + 1)).eval a := by
          rw [h, ih, descPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, mul_inv,
            mul_smul, mul_smul_comm, mul_comm (a - n)]

/-- **Newton's binomial series.** Over a `ℚ`-algebra that is a binomial ring,
`(1 + X) ^ a = exp (a log (1 + X))` is the binomial series `∑ₙ (a choose n) Xⁿ`. -/
theorem powOf_one_add_X_eq_binomialSeries [BinomialRing A] (a : A) :
    powOf (1 + X) a = binomialSeries A a := by
  ext n
  have h : (descPochhammer A n).eval a = (n ! : ℚ) • Ring.choose a n := by
    rw [← descPochhammer_map (Int.castRingHom A), Polynomial.eval_map, ← algebraMap_int_eq,
      ← Polynomial.aeval_def,
      Polynomial.aeval_eq_smeval,
      Ring.descPochhammer_eq_factorial_smul_choose, Nat.cast_smul_eq_nsmul]
  rw [coeff_powOf_one_add_X, binomialSeries_coeff, h, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul, smul_eq_mul, mul_one]

end PowerSeries

end COMB
