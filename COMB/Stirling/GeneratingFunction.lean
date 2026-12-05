/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Substitution
import COMB.Stirling.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Generating functions of Stirling numbers

Over a `ℚ`-algebra `A`, this file proves the exponential generating functions of the Stirling
numbers of both kinds, the ordinary generating function of the Stirling numbers of the second
kind, and the bivariate generating functions (synopsis item 7.5):

* `COMB.PowerSeries.mk_stirlingSecond_eq`: `∑ₙ {n k} xⁿ/n! = (eˣ - 1)ᵏ/k!`;
* `COMB.PowerSeries.mk_stirlingFirst_eq`: `∑ₙ [n k] xⁿ/n! = (log (1/(1 - x)))ᵏ/k!`;
* `COMB.PowerSeries.mk_stirlingSecond_mul_prod`: `(∑ₙ {n k} xⁿ) (1 - x)(1 - 2x) ⋯ (1 - kx) = xᵏ`,
  over any commutative ring;
* `COMB.PowerSeries.mk_sum_stirlingFirst_eq`: `∑ₙ (∑ₖ [n k] yᵏ) xⁿ/n! = exp (y log (1/(1 - x)))`,
  which is `(1 - x)^(-y)`;
* `COMB.PowerSeries.mk_sum_stirlingSecond_eq`: `∑ₙ (∑ₖ {n k} yᵏ) xⁿ/n! = exp (y (eˣ - 1))`.

The bivariate generating functions are stated for an arbitrary element `y` of `A`; taking for
`A` a polynomial ring `B[Y]` over a `ℚ`-algebra `B` and `y = Y` gives the forms in two
variables. The series `log (1/(1 - x)) = ∑_{m ≥ 1} xᵐ/m` is written as
`-rescale (-1) (log A)`, where Mathlib's `PowerSeries.log A` is `log (1 + x)`.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., Table 352, p. 352,
  equations (7.47), (7.49), (7.50), (7.54) and (7.55).
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., equations (1.94b) and (1.94c),
  p. 74.
* L. Comtet, *Advanced Combinatorics*, Theorem 5.2A, [2a]–[2b], p. 206, and Theorem 5.2C, [2d],
  p. 207.
* Ch. A. Charalambides, *Enumerative Combinatorics*, Corollary 8.1, equation (8.18), p. 283.
-/

public section

open Finset PowerSeries

namespace COMB

namespace PowerSeries

section CommRing

variable {R : Type*} [CommRing R]

/-- The ordinary generating function of the Stirling numbers of the second kind with fixed `k`
is `∑ₙ {n k} xⁿ = xᵏ / ((1 - x)(1 - 2x) ⋯ (1 - kx))`, stated without division over any
commutative ring. (Stanley, *EC1*, equation (1.94c), p. 74; Comtet, Theorem 5.2C, [2d], p. 207;
Graham–Knuth–Patashnik, equation (7.47), p. 352.) -/
theorem mk_stirlingSecond_mul_prod (k : ℕ) :
    mk (fun n ↦ (Nat.stirlingSecond n k : R)) * ∏ j ∈ Icc 1 k, (1 - C (j : R) * X) = X ^ k := by
  induction k with
  | zero =>
    ext n
    cases n <;> simp [Nat.stirlingSecond_succ_zero]
  | succ k ih =>
    have h : mk (fun n ↦ (Nat.stirlingSecond n (k + 1) : R)) * (1 - C ((k + 1 : ℕ) : R) * X) =
        X * mk (fun n ↦ (Nat.stirlingSecond n k : R)) := by
      ext n
      cases n with
      | zero => simp
      | succ n =>
        rw [mul_sub, mul_one, ← mul_assoc, mul_comm _ (C _), mul_assoc, map_sub, coeff_C_mul,
          coeff_succ_mul_X, coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_mk,
          Nat.stirlingSecond_succ_succ]
        push_cast
        ring
    rw [prod_Icc_succ_top (by omega), ← mul_assoc, mul_comm _ (1 - _), ← mul_assoc,
      mul_comm (1 - _), h, mul_assoc, ih, pow_succ']

end CommRing

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The exponential generating function of the Stirling numbers of the second kind with fixed
`k ≥ 0` over a `ℚ`-algebra: `∑ₙ {n k} xⁿ/n! = (eˣ - 1)ᵏ/k!`. (Stanley, *EC1*, equation (1.94b),
p. 74; Comtet, Theorem 5.2A, [2a], p. 206; Graham–Knuth–Patashnik, equation (7.49), p. 352.) -/
theorem mk_stirlingSecond_eq (k : ℕ) :
    mk (fun n ↦ (n.factorial : ℚ)⁻¹ • (Nat.stirlingSecond n k : A)) =
      (k.factorial : ℚ)⁻¹ • (exp A - 1) ^ k := by
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [eq_inv_smul_iff₀ hk]
  ext n
  rw [sub_eq_add_neg, add_pow, map_sum, coeff_smul, coeff_mk, smul_smul, mul_comm,
    ← smul_smul, Nat.cast_smul_eq_nsmul ℚ, nsmul_eq_mul, factorial_mul_stirlingSecond_eq_sum,
    smul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [exp_pow_eq_rescale_exp, ← map_natCast (C (R := A)),
    show ((-1 : A⟦X⟧) ^ (k - j)) = C ((-1 : A) ^ (k - j)) by simp, coeff_mul_C,
    coeff_mul_C, coeff_rescale, coeff_exp, Algebra.smul_def, one_div]
  ring

/-- The derivative of the exponential generating function of a sequence `(aₙ)` over a
`ℚ`-algebra is the exponential generating function of the shifted sequence `(aₙ₊₁)`. -/
theorem derivative_mk_inv_factorial_smul (a : ℕ → A) :
    d⁄dX (mk fun n ↦ (n.factorial : ℚ)⁻¹ • a n) =
      mk fun n ↦ (n.factorial : ℚ)⁻¹ • a (n + 1) := by
  ext n
  rw [coeff_derivative, coeff_mk, coeff_mk, smul_mul_assoc, mul_comm, ← Nat.cast_add_one,
    ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

/-- **Product of exponential generating functions.** Over a `ℚ`-algebra, the product of the
exponential generating functions of `(aₙ)` and `(bₙ)` is the exponential generating function of
the binomial convolution `∑ᵢ (n choose i) aᵢ bₙ₋ᵢ`. -/
theorem mk_inv_factorial_smul_mul_mk_inv_factorial_smul (a b : ℕ → A) :
    mk (fun n ↦ (n.factorial : ℚ)⁻¹ • a n) * mk (fun n ↦ (n.factorial : ℚ)⁻¹ • b n) =
      mk fun n ↦ (n.factorial : ℚ)⁻¹ •
        ∑ i ∈ range (n + 1), (n.choose i : A) * (a i * b (n - i)) := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk, smul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [coeff_mk, coeff_mk, smul_mul_smul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_smul]
  congr 1
  have h := Nat.choose_mul_factorial_mul_factorial hin
  have h1 : (i.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((n - i).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (n.choose i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hin).ne'
  rw [← h]
  push_cast
  field_simp

/-- The coefficients of `log (1/(1 - x)) = ∑_{m ≥ 1} xᵐ/m`, written as `-rescale (-1) (log A)`
with Mathlib's `log A = log (1 + x)`. -/
theorem coeff_neg_rescale_neg_one_log (n : ℕ) :
    coeff n (-rescale (-1 : A) (log A)) = algebraMap ℚ A (n : ℚ)⁻¹ := by
  rcases n with _ | n
  · rw [map_neg, coeff_rescale, coeff_log]
    simp
  · have h : (-1 : A) ^ (n + 1) = algebraMap ℚ A ((-1) ^ (n + 1)) := by simp
    rw [map_neg, coeff_rescale, coeff_log, ite_eq_right n.succ_ne_zero, h, ← map_mul, ← map_neg]
    congr 1
    rw [pow_succ _ (n + 1), mul_div_assoc', ← mul_assoc, ← pow_two, ← pow_mul,
      Even.neg_one_pow ⟨n + 1, by ring⟩, one_mul, neg_div, neg_neg, one_div]

/-- The derivative of `log (1/(1 - x))` is `1/(1 - x) = ∑ₙ xⁿ`. -/
theorem derivative_neg_rescale_neg_one_log :
    d⁄dX (-rescale (-1 : A) (log A)) = mk 1 := by
  ext n
  rw [coeff_derivative, coeff_neg_rescale_neg_one_log, coeff_mk, Pi.one_apply,
    ← map_natCast (algebraMap ℚ A), ← map_one (algebraMap ℚ A), ← map_add, ← map_mul,
    Nat.cast_add_one, inv_mul_cancel₀ (by positivity), map_one]

/-- The exponential generating function of the unsigned Stirling numbers of the first kind with
fixed `k ≥ 0` over a `ℚ`-algebra: `∑ₙ [n k] xⁿ/n! = (log (1/(1 - x)))ᵏ/k!`, where
`log (1/(1 - x)) = -log (1 - x)` is `-rescale (-1) (log A)`. (Charalambides 2002, Corollary 8.1,
equation (8.18), p. 283; Graham–Knuth–Patashnik, equation (7.50), p. 352.) -/
theorem mk_stirlingFirst_eq (k : ℕ) :
    mk (fun n ↦ (n.factorial : ℚ)⁻¹ • (Nat.stirlingFirst n k : A)) =
      (k.factorial : ℚ)⁻¹ • (-rescale (-1 : A) (log A)) ^ k := by
  have : HasUniqueDiv A := .of_module_rat A
  set L := -rescale (-1 : A) (log A) with hL
  induction k with
  | zero =>
    ext n
    cases n <;> simp [Nat.stirlingFirst_succ_zero]
  | succ k ih =>
    -- both sides `F` satisfy `F' = (1 - x)⁻¹ Fₖ`, where `Fₖ` is the series for `k`
    have hrec : mk (fun n ↦ (n.factorial : ℚ)⁻¹ • (Nat.stirlingFirst (n + 1) (k + 1) : A)) =
        mk 1 * mk (fun n ↦ (n.factorial : ℚ)⁻¹ • (Nat.stirlingFirst n k : A)) := by
      rw [← one_mul (PowerSeries.mk _), ← mk_one_mul_one_sub_eq_one, mul_assoc]
      congr 1
      ext n
      rcases n with _ | m
      · simp [Nat.stirlingFirst_succ_succ]
      · have hm : algebraMap ℚ A ((m + 1).factorial : ℚ)⁻¹ * (m + 1 : A) =
            algebraMap ℚ A (m.factorial : ℚ)⁻¹ := by
          rw [← map_natCast (algebraMap ℚ A), ← map_one (algebraMap ℚ A), ← map_add, ← map_mul]
          congr 1
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
          field_simp
        rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_mk,
          Nat.stirlingFirst_succ_succ (m + 1), Algebra.smul_def, Algebra.smul_def,
          Algebra.smul_def, ← hm]
        push_cast
        ring
    have h0 : constantCoeff L = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, hL, coeff_neg_rescale_neg_one_log]
      simp
    have hq : algebraMap ℚ A ((k + 1).factorial : ℚ)⁻¹ * (k + 1 : A) =
        algebraMap ℚ A (k.factorial : ℚ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ A), ← map_one (algebraMap ℚ A), ← map_add, ← map_mul]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      field_simp
    refine derivative.ext ?_ ?_
    · conv_rhs => rw [← algebraMap_smul A]
      rw [derivative_mk_inv_factorial_smul, hrec, ih, ← algebraMap_smul A, Derivation.map_smul,
        derivative_pow, hL, derivative_neg_rescale_neg_one_log, ← hL,
        Nat.add_sub_cancel, smul_eq_C_mul, smul_eq_C_mul, ← hq, map_mul,
        show ((k + 1 : ℕ) : A⟦X⟧) = C ((k : A) + 1) by simp]
      ring
    · simp [h0, Nat.stirlingFirst_zero_succ]

/-- **Exponential formula for a triangle.** Let `a n k` be numbers in a `ℚ`-algebra with
`a n k = 0` for `k > n`, and suppose that for every `k ≥ 0` the exponential generating function
of the column `(a n k)ₙ` is `Lᵏ/k!` for a series `L` without constant term. Then for every `y`,
the exponential generating function of the row polynomials `∑ₖ a n k yᵏ` is `exp (y L)`. -/
theorem mk_sum_mul_pow_eq_subst_exp {a : ℕ → ℕ → A} {L : A⟦X⟧} (hL : constantCoeff L = 0)
    (ha : ∀ n k, n < k → a n k = 0)
    (h : ∀ k, mk (fun n ↦ (n.factorial : ℚ)⁻¹ • a n k) = (k.factorial : ℚ)⁻¹ • L ^ k) (y : A) :
    mk (fun n ↦ (n.factorial : ℚ)⁻¹ • ∑ k ∈ range (n + 1), a n k * y ^ k) =
      (exp A).subst (y • L) := by
  have hb : HasSubst (y • L) := HasSubst.of_constantCoeff_zero' (by simp [hL])
  ext n
  rw [coeff_mk, coeff_subst' hb, finsum_eq_sum_of_support_subset (s := range (n + 1)), smul_sum]
  · refine sum_congr rfl fun d _ ↦ ?_
    have hd := congrArg (coeff n) (h d)
    rw [coeff_mk, coeff_smul, eq_inv_smul_iff₀ (by positivity)] at hd
    rw [smul_pow, coeff_smul, ← hd, coeff_exp]
    simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
    have hdf : algebraMap ℚ A (1 / d.factorial) * algebraMap ℚ A d.factorial = 1 := by
      rw [← map_mul, one_div_mul_cancel (by positivity), map_one]
    linear_combination (-(algebraMap ℚ A (n.factorial : ℚ)⁻¹ * a n d * y ^ d)) * hdf
  · intro d hd
    rw [Function.mem_support] at hd
    rw [coe_range, Set.mem_Iio, Nat.lt_succ_iff]
    by_contra hnd
    refine hd ?_
    have hz := congrArg (coeff n) (h d)
    rw [coeff_mk, ha n d (by omega), smul_zero, coeff_smul, eq_comm,
      smul_eq_zero_iff_right
      (inv_ne_zero (Nat.cast_ne_zero.mpr d.factorial_ne_zero))] at hz
    rw [smul_pow, coeff_smul, hz, smul_zero, smul_zero]

/-- The bivariate exponential generating function of the unsigned Stirling numbers of the first
kind: for every `y` in a `ℚ`-algebra, `∑ₙ (∑ₖ [n k] yᵏ) xⁿ/n! = exp (y log (1/(1 - x)))`, the
series `(1 - x)^(-y)`. (Graham–Knuth–Patashnik, equation (7.55), p. 352.) -/
theorem mk_sum_stirlingFirst_eq (y : A) :
    mk (fun n ↦ (n.factorial : ℚ)⁻¹ •
        ∑ k ∈ range (n + 1), (Nat.stirlingFirst n k : A) * y ^ k) =
      (exp A).subst (y • -rescale (-1 : A) (log A)) := by
  refine mk_sum_mul_pow_eq_subst_exp ?_ (fun n k h ↦ ?_) mk_stirlingFirst_eq y
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_neg_rescale_neg_one_log]
    simp
  · simp [Nat.stirlingFirst_eq_zero_of_lt h]

/-- The bivariate exponential generating function of the Stirling numbers of the second kind:
for every `y` in a `ℚ`-algebra, `∑ₙ (∑ₖ {n k} yᵏ) xⁿ/n! = exp (y (eˣ - 1))`.
(Graham–Knuth–Patashnik, equation (7.54), p. 352; Comtet, [2b], p. 206.) -/
theorem mk_sum_stirlingSecond_eq (y : A) :
    mk (fun n ↦ (n.factorial : ℚ)⁻¹ •
        ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : A) * y ^ k) =
      (exp A).subst (y • (exp A - 1)) := by
  refine mk_sum_mul_pow_eq_subst_exp (by simp) (fun n k h ↦ ?_) mk_stirlingSecond_eq y
  simp [Nat.stirlingSecond_eq_zero_of_lt h]

end PowerSeries

/-- **Binomial recurrence for Stirling numbers of the second kind.** For `n, m ≥ 0`,
`{n + 1, m + 1} = ∑ₖ (n choose k) {k m}`. (Graham–Knuth–Patashnik, equation (6.15), p. 265;
Comtet, Theorem 5.3B, [3c], p. 209.) -/
theorem stirlingSecond_succ_succ_eq_sum_choose (n m : ℕ) :
    Nat.stirlingSecond (n + 1) (m + 1) =
      ∑ k ∈ range (n + 1), n.choose k * Nat.stirlingSecond k m := by
  -- differentiate `(eˣ - 1)^(m+1)/(m+1)!` to get `(eˣ - 1)^m/m! · eˣ`
  have he : exp ℚ = mk fun n ↦ (n.factorial : ℚ)⁻¹ • (1 : ℚ) := by
    ext n
    simp
  have h : mk (fun n ↦ (n.factorial : ℚ)⁻¹ • (Nat.stirlingSecond (n + 1) (m + 1) : ℚ)) =
      mk (fun n ↦ (n.factorial : ℚ)⁻¹ • (Nat.stirlingSecond n m : ℚ)) *
        mk (fun n ↦ (n.factorial : ℚ)⁻¹ • (1 : ℚ)) := by
    rw [← PowerSeries.derivative_mk_inv_factorial_smul
      (fun n ↦ (Nat.stirlingSecond n (m + 1) : ℚ)), PowerSeries.mk_stirlingSecond_eq,
      PowerSeries.mk_stirlingSecond_eq, ← he, Derivation.map_smul, derivative_pow, map_sub,
      derivative_exp, derivative_one, sub_zero, Nat.add_sub_cancel, smul_eq_C_mul, smul_eq_C_mul]
    have hq : ((m + 1).factorial : ℚ)⁻¹ * ((m + 1 : ℕ) : ℚ) = (m.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp
    rw [← mul_assoc, ← mul_assoc, ← map_natCast (C (R := ℚ)), ← map_mul, hq]
  have h2 := congrArg (coeff n)
    (h.trans (PowerSeries.mk_inv_factorial_smul_mul_mk_inv_factorial_smul _ _))
  simp only [coeff_mk, smul_eq_mul, mul_one] at h2
  have h3 := mul_left_cancel₀ (inv_ne_zero (by positivity)) h2
  exact_mod_cast h3

end COMB
