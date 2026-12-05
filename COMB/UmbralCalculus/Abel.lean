/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.UmbralCalculus.Expansion

/-!
# Abel polynomials and Abel's identity

The **Abel polynomials** `Aₙ(x; z) = x (x - z n)ⁿ⁻¹`, with `A₀ = 1`, are the basic sequence of the
delta operator `D Eᶻ` (synopsis item 11.9). Hence they are of binomial type:
`(x + y)(x + y - z n)ⁿ⁻¹ = ∑ₖ C(n, k) x (x - z k)ᵏ⁻¹ y (y - z (n - k))ⁿ⁻ᵏ⁻¹`, with the convention
`A₀ = 1` for the terms `k = 0` and `k = n`. **Abel's identity**
`(x + y)ⁿ = ∑ₖ C(n, k) x (x - k z)ᵏ⁻¹ (y + k z)ⁿ⁻ᵏ` is the Sheffer identity for the Sheffer
sequence `(x - n z)ⁿ` of `D Eᶻ`, with `y` replaced by `y + n z`.

The basic sequence is identified through the first transfer formula `pₙ = x P⁻ⁿ xⁿ⁻¹` with
`P = Eᶻ`.

## Main definitions

* `COMB.abelPolynomial z n`: the Abel polynomial `Aₙ(x; z)`.

## Main results

* `COMB.isBasicSequence_abelPolynomial`: `(Aₙ(x; z))` is the basic sequence of `D Eᶻ`.
* `COMB.isBinomialType_abelPolynomial`, `COMB.eval_add_abelPolynomial`: the binomial identity.
* `COMB.isShefferSequence_X_sub_C_pow`: `(x - n z)ⁿ` is a Sheffer sequence for `D Eᶻ`.
* `COMB.add_pow_eq_sum_abelPolynomial`: Abel's identity.

## References

* L. Comtet, *Advanced Combinatorics*, Reidel, 1974, Theorem B, [1b], p. 128, and Theorem C,
  p. 130.
* G.-C. Rota, D. Kahaner, A. Odlyzko, *On the foundations of combinatorial theory. VIII.
  Finite operator calculus*, J. Math. Anal. Appl. 42 (1973), pp. 744–745.
* S. Roman, *The Umbral Calculus*, Academic Press, 1984, Example 3, pp. 29–30, and §4.1.5,
  pp. 72–73.
-/

public section

open Polynomial Finset Nat

namespace COMB

section CommRing

variable {R : Type*} [CommRing R]

/-- The **Abel polynomials** `A₀ = 1` and `Aₙ(x; z) = x (x - z n)ⁿ⁻¹` for `n ≥ 1`.
Comtet, Theorem B, p. 128; Roman, Example 3, pp. 29–30. -/
noncomputable def abelPolynomial (z : R) : ℕ → R[X]
  | 0 => 1
  | n + 1 => X * (X - C (z * (n + 1))) ^ n

/-- `A₀(x; z) = 1`. Comtet, Theorem B, [1c], p. 128. -/
@[simp]
theorem abelPolynomial_zero (z : R) : abelPolynomial z 0 = 1 :=
  (rfl)

/-- `Aₙ₊₁(x; z) = x (x - z (n + 1))ⁿ`. Comtet, Theorem B, p. 128. -/
theorem abelPolynomial_succ (z : R) (n : ℕ) :
    abelPolynomial z (n + 1) = X * (X - C (z * (n + 1))) ^ n :=
  (rfl)

/-- `Eᵃ` is invertible, with inverse `E⁻ᵃ`. -/
theorem isUnit_taylor (a : R) : IsUnit (taylor a : Module.End R R[X]) := by
  refine ⟨⟨taylor a, taylor (-a), ?_, ?_⟩, rfl⟩ <;>
    refine LinearMap.ext fun p ↦ ?_ <;>
    simp [taylor_taylor]

/-- `(Eᵃ)ⁿ = E^{n a}`. -/
theorem taylor_pow_eq (a : R) (n : ℕ) :
    (taylor a : Module.End R R[X]) ^ n = taylor ((n : R) * a) := by
  induction n with
  | zero => exact LinearMap.ext fun p ↦ by simp
  | succ n ih =>
    refine LinearMap.ext fun p ↦ ?_
    have h : (n : R) * a + a = ((n + 1 : ℕ) : R) * a := by push_cast; ring
    rw [pow_succ, mul_apply_eq_comp, ih, taylor_taylor, h]

end CommRing

variable {K : Type*} [Field K] [CharZero K]

/-- `D Eᶻ` is a delta operator. -/
theorem isDeltaOperator_derivative_mul_taylor (z : K) :
    IsDeltaOperator (derivative * (taylor z : Module.End K K[X])) :=
  isDeltaOperator_derivative_mul (taylor_mem_shiftInvariant z) (isUnit_taylor z)

/-- The **Abel polynomials** are the basic sequence of `D Eᶻ`. Rota–Kahaner–Odlyzko, p. 744;
Roman, Example 3, pp. 29–30. -/
theorem isBasicSequence_abelPolynomial (z : K) :
    IsBasicSequence (derivative * (taylor z : Module.End K K[X])) (abelPolynomial z) := by
  obtain ⟨p, hp, -⟩ := (isDeltaOperator_derivative_mul_taylor z).existsUnique_isBasicSequence
  have hinv : (↑(isUnit_taylor z).unit⁻¹ : Module.End K K[X]) = taylor (-z) := by
    refine Units.inv_eq_of_mul_eq_one_right (LinearMap.ext fun q ↦ ?_)
    simp [taylor_taylor]
  have h : p = abelPolynomial z := by
    funext n
    rcases n with _ | n
    · rw [hp.zero, abelPolynomial_zero]
    rw [hp.eq_X_mul_inv_pow (taylor_mem_shiftInvariant z) (isUnit_taylor z) (n := n + 1) (by omega),
      hinv,
      taylor_pow_eq, Nat.add_sub_cancel, taylor_X_pow, abelPolynomial_succ, sub_eq_add_neg,
      ← C_neg]
    push_cast
    ring_nf
  rwa [h] at hp

/-- The **Abel polynomials** are of binomial type. Roman, §4.1.5, pp. 72–73. -/
theorem isBinomialType_abelPolynomial (z : K) : IsBinomialType (abelPolynomial z) :=
  (isBasicSequence_abelPolynomial z).isBinomialType (isDeltaOperator_derivative_mul_taylor z)

/-- **Binomial identity for the Abel polynomials**:
`Aₙ(x + y; z) = ∑ₖ C(n, k) Aₖ(x; z) Aₙ₋ₖ(y; z)`; for `1 ≤ k ≤ n - 1` the summand is
`C(n, k) x (x - z k)ᵏ⁻¹ y (y - z (n - k))ⁿ⁻ᵏ⁻¹`. Comtet, Theorem C, p. 130; Kung–Rota–Yan,
p. 197. -/
theorem eval_add_abelPolynomial (z : K) (n : ℕ) (x y : K) :
    (abelPolynomial z n).eval (x + y) = ∑ k ∈ range (n + 1),
      (n.choose k : K) * (abelPolynomial z k).eval x * (abelPolynomial z (n - k)).eval y :=
  (isBinomialType_abelPolynomial z).eval_add n x y

/-- `(x - n z)ⁿ` is a Sheffer sequence for `D Eᶻ`. Roman, (4.1.9), p. 73. -/
theorem isShefferSequence_X_sub_C_pow (z : K) :
    IsShefferSequence (derivative * (taylor z : Module.End K K[X]))
      (fun n ↦ (X - C ((n : K) * z)) ^ n) := by
  refine isShefferSequence_of_apply_succ (isDeltaOperator_derivative_mul_taylor z)
    (fun n ↦ ?_) fun n ↦ ?_
  · rw [degree_pow, degree_X_sub_C, nsmul_one]
  · have h : X + C z - C (((n + 1 : ℕ) : K) * z) = X - C ((n : K) * z) := by
      rw [Nat.cast_succ, add_mul, one_mul, C_add]
      ring
    rw [mul_apply_eq_comp, taylor_pow, map_sub, taylor_X, taylor_C, h, derivative_X_sub_C_pow,
      Nat.add_sub_cancel, smul_eq_C_mul]

/-- **Abel's identity**: `(x + y)ⁿ = ∑ₖ C(n, k) Aₖ(x; z) (y + k z)ⁿ⁻ᵏ`, where
`Aₖ(x; z) = x (x - k z)ᵏ⁻¹` for `k ≥ 1` and `A₀ = 1`. Comtet, Theorem B, [1b], p. 128;
Rota–Kahaner–Odlyzko, p. 745. -/
theorem add_pow_eq_sum_abelPolynomial (z x y : K) (n : ℕ) :
    (x + y) ^ n = ∑ k ∈ range (n + 1),
      (n.choose k : K) * (abelPolynomial z k).eval x * (y + k * z) ^ (n - k) := by
  have h := (isShefferSequence_X_sub_C_pow z).eval_add (isDeltaOperator_derivative_mul_taylor z)
    (isBasicSequence_abelPolynomial z) n (y + n * z) x
  simp only [eval_pow, eval_sub, eval_X, eval_C] at h
  rw [(by ring : y + n * z + x - n * z = x + y)] at h
  rw [h, ← sum_range_reflect]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Nat.add_sub_cancel, Nat.choose_symm hkn, Nat.sub_sub_self hkn, Nat.cast_sub hkn]
  ring

end COMB
