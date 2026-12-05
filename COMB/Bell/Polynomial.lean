/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
import COMB.Stirling.GeneratingFunction
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Partial and complete Bell polynomials

The partial Bell polynomial `B_{n,k}(x₁, x₂, …)` is the polynomial in the variables
`x₁, x₂, …` given by
`B_{n,k} = ∑ n! / (j₁! j₂! ⋯ (1!)^{j₁} (2!)^{j₂} ⋯) x₁^{j₁} x₂^{j₂} ⋯`,
the sum over `j₁, j₂, … ≥ 0` with `∑ jᵢ = k` and `∑ i jᵢ = n`. Equivalently it is the sum, over
the partitions of an `n`-element set into `k` blocks, of the products `∏_B x_{|B|}`. The
complete Bell polynomial is `Yₙ = ∑ₖ B_{n,k}`.

Here the variables are those of `MvPolynomial ℕ R`, the variable `X m` standing for `xₘ`; the
variable `X 0` does not occur. The polynomials are defined by the recurrence
`B_{n+1,k+1} = ∑_{i=0}^n (n choose i) x_{i+1} B_{n-i,k}`, which is the recurrence obtained by
removing the block of the last element.

## Main definitions

* `COMB.MvPolynomial.partialBell R n k`: the partial Bell polynomial `B_{n,k}`.
* `COMB.MvPolynomial.completeBell R n`: the complete Bell polynomial `Yₙ`.

## Main results

* `COMB.MvPolynomial.partialBell_eq_sum_partition`: the multinomial formula, with Mathlib's
  closed count `Multiset.bell` of set partitions with prescribed block sizes.
* `COMB.MvPolynomial.partialBell_eq_sum_finpartition`: the sum over set partitions.
* `COMB.MvPolynomial.mk_partialBell`: `∑_{n ≥ k} B_{n,k} tⁿ/n! = (∑_{m ≥ 1} xₘ tᵐ/m!)ᵏ/k!`.
* `COMB.MvPolynomial.isHomogeneous_partialBell`: `B_{n,k}` is homogeneous of degree `k`.
* `COMB.MvPolynomial.aeval_partialBell_mul_pow`:
  `B_{n,k}(a b x₁, a b² x₂, …) = aᵏ bⁿ B_{n,k}(x₁, x₂, …)`.
* `COMB.MvPolynomial.mk_completeBell`: `∑ₙ Yₙ tⁿ/n! = exp (∑_{m ≥ 1} xₘ tᵐ/m!)`.
* `COMB.MvPolynomial.completeBell_succ`: `Y_{n+1} = ∑ₖ (n choose k) x_{k+1} Y_{n-k}`.

These are synopsis items 8.3 and the first part of 8.6.

## References

* L. Comtet, *Advanced Combinatorics*, §3.3, [3a′], p. 133, Theorem 3.3A, [3d]–[3e], p. 134,
  [3b]–[3c], p. 134, and the scaling identity on p. 135.
* J. Pitman, *Combinatorial Stochastic Processes*, equation (1.7), p. 16, and equation (1.9),
  p. 17.
* Ch. A. Charalambides, *Enumerative Combinatorics*, Definition 11.2, equation (11.2), and
  (11.4), p. 412, Theorem 11.1(b), equation (11.7), p. 413, and Theorem 11.2(a),
  equation (11.10), p. 415.
-/

public section

open Finset

namespace COMB

namespace MvPolynomial

open _root_.MvPolynomial

variable (R : Type*) [CommSemiring R]

/-- The partial Bell polynomial `B_{n,k}(x₁, x₂, …)` in the variables `X m = xₘ` of
`MvPolynomial ℕ R`, defined by `B_{0,0} = 1`, `B_{0,k+1} = B_{n+1,0} = 0` and
`B_{n+1,k+1} = ∑_{i=0}^n (n choose i) x_{i+1} B_{n-i,k}`. (Comtet, §3.3, [3a′], p. 133;
Charalambides 2002, Definition 11.2, equation (11.2), p. 412.) -/
noncomputable def partialBell : ℕ → ℕ → MvPolynomial ℕ R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => ∑ i : Fin (n + 1),
      (n.choose i : MvPolynomial ℕ R) * X ((i : ℕ) + 1) * partialBell (n - i) k
termination_by n => n
decreasing_by omega

@[simp]
theorem partialBell_zero_zero : partialBell R 0 0 = 1 := by
  rw [partialBell]

@[simp]
theorem partialBell_zero_succ (k : ℕ) : partialBell R 0 (k + 1) = 0 := by
  rw [partialBell]

@[simp]
theorem partialBell_succ_zero (n : ℕ) : partialBell R (n + 1) 0 = 0 := by
  rw [partialBell]

/-- The recurrence `B_{n+1,k+1} = ∑_{i=0}^n (n choose i) x_{i+1} B_{n-i,k}`, obtained by
removing the block that contains the last element. -/
theorem partialBell_succ_succ (n k : ℕ) :
    partialBell R (n + 1) (k + 1) = ∑ i ∈ range (n + 1),
      (n.choose i : MvPolynomial ℕ R) * X (i + 1) * partialBell R (n - i) k := by
  rw [partialBell, Fin.sum_univ_eq_sum_range
    (fun i ↦ (n.choose i : MvPolynomial ℕ R) * X (i + 1) * partialBell R (n - i) k)]

theorem partialBell_eq_zero_of_lt {n k : ℕ} (h : n < k) : partialBell R n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases n with _ | n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
      simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
      rw [partialBell_succ_succ]
      exact sum_eq_zero fun i _ ↦ by rw [ih (n - i) (by omega) (by omega), mul_zero]

/-- `B_{n,k}` is homogeneous of degree `k`. (Comtet, Theorem 3.3A, p. 134.) -/
theorem isHomogeneous_partialBell (n k : ℕ) : (partialBell R n k).IsHomogeneous k := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases n with _ | n <;> rcases k with _ | k
    · simpa using isHomogeneous_one ℕ R
    · simpa using isHomogeneous_zero ℕ R (k + 1)
    · simpa using isHomogeneous_zero ℕ R 0
    · rw [partialBell_succ_succ, add_comm k 1]
      refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
      have hc : IsHomogeneous (n.choose i : MvPolynomial ℕ R) 0 := by
        rw [← map_natCast (C (σ := ℕ))]
        exact isHomogeneous_C _ _
      simpa using (hc.mul (isHomogeneous_X R (i + 1))).mul (ih (n - i) (by omega) k)

/-- **Scaling of partial Bell polynomials.** For elements `a, b` and a sequence `x` in a
commutative `R`-algebra, `B_{n,k}(a b x₁, a b² x₂, a b³ x₃, …) = aᵏ bⁿ B_{n,k}(x₁, x₂, …)`.
(Comtet, p. 135; Charalambides 2002, (11.4), p. 412, with `a` and `b` exchanged.) -/
theorem aeval_partialBell_mul_pow {S : Type*} [CommSemiring S] [Algebra R S] (a b : S)
    (x : ℕ → S) (n k : ℕ) :
    aeval (fun i ↦ a * b ^ i * x i) (partialBell R n k) =
      a ^ k * b ^ n * aeval x (partialBell R n k) := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases n with _ | n <;> rcases k with _ | k
    · simp
    · simp
    · simp
    · simp only [partialBell_succ_succ, map_sum, map_mul, map_natCast, aeval_X, mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [ih (n - i) (by omega)]
      have hb : b ^ (n + 1) = b ^ (i + 1) * b ^ (n - i) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hb]
      ring

/-- The value of `B_{n,k}(x₁, x₂, …)` does not depend on `x₀`: the variable `X 0` does not
occur in `B_{n,k}`. -/
theorem aeval_partialBell_congr {S : Type*} [CommSemiring S] [Algebra R S] {x y : ℕ → S}
    (h : ∀ m, m ≠ 0 → x m = y m) (n k : ℕ) :
    aeval x (partialBell R n k) = aeval y (partialBell R n k) := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases n with _ | n <;> rcases k with _ | k
    · simp
    · simp
    · simp
    · simp only [partialBell_succ_succ, map_sum, map_mul, map_natCast, aeval_X]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [h (i + 1) (Nat.succ_ne_zero i), ih (n - i) (by omega)]

/-- **Multinomial formula for partial Bell polynomials.** `B_{n,k}` is the sum, over the
partitions `λ` of the integer `n` into `k` parts, of the number of set partitions of `[n]` with
block sizes `λ` (Mathlib's `Multiset.bell λ`, equal to `n! / (∏ᵢ jᵢ! ∏ᵢ (i!)^{jᵢ})` where `jᵢ`
is the multiplicity of `i` in `λ`; see `Multiset.bell_mul_eq`) times the monomial `∏_{i ∈ λ} xᵢ`.
(Comtet, §3.3, [3a′], p. 133; Charalambides 2002, Definition 11.2, equation (11.2), p. 412.) -/
theorem partialBell_eq_sum_partition (n k : ℕ) :
    partialBell R n k = ∑ p : n.Partition with p.parts.card = k,
      (Multiset.bell p.parts : MvPolynomial ℕ R) * (p.parts.map X).prod := by
  sorry

/-- **Partial Bell polynomials as sums over set partitions.** `B_{n,k}` is the sum, over the
partitions `P` of `{0, …, n - 1}` into `k` blocks, of `∏_{B ∈ P} x_{|B|}`. (Pitman,
equation (1.7), p. 16.) -/
theorem partialBell_eq_sum_finpartition (n k : ℕ) :
    partialBell R n k = ∑ P : Finpartition (univ : Finset (Fin n)) with #P.parts = k,
      ∏ B ∈ P.parts, X #B := by
  sorry

/-- The complete Bell polynomial `Yₙ = ∑ₖ B_{n,k}`. (Comtet, [3b], p. 134.) -/
noncomputable def completeBell (n : ℕ) : MvPolynomial ℕ R :=
  ∑ k ∈ range (n + 1), partialBell R n k

theorem completeBell_def (n : ℕ) : completeBell R n = ∑ k ∈ range (n + 1), partialBell R n k := by
  rw [completeBell]

@[simp]
theorem completeBell_zero : completeBell R 0 = 1 := by
  simp [completeBell_def]

/-- **Recurrence of the complete Bell polynomials.** For `n ≥ 0`,
`Y_{n+1} = ∑_{k=0}^n (n choose k) x_{k+1} Y_{n-k}`. (Charalambides 2002, Theorem 11.2(a),
equation (11.10), p. 415.) -/
theorem completeBell_succ (n : ℕ) :
    completeBell R (n + 1) = ∑ k ∈ range (n + 1),
      (n.choose k : MvPolynomial ℕ R) * X (k + 1) * completeBell R (n - k) := by
  rw [completeBell_def, sum_range_succ', partialBell_succ_zero, add_zero]
  simp_rw [partialBell_succ_succ, completeBell_def, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  refine (sum_subset (range_subset_range.mpr (by omega)) fun j _ hj ↦ ?_).symm
  simp only [mem_range, not_lt] at hj
  rw [partialBell_eq_zero_of_lt R (by omega), mul_zero]

section QAlgebra

open _root_.PowerSeries

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- The series `∑_{m ≥ 1} xₘ tᵐ/m!` over `MvPolynomial ℕ A`, whose powers generate the partial
Bell polynomials. -/
noncomputable def bellSeries : PowerSeries (MvPolynomial ℕ A) :=
  mk fun m ↦ (m.factorial : ℚ)⁻¹ • if m = 0 then 0 else MvPolynomial.X m

theorem coeff_bellSeries (m : ℕ) :
    coeff m (bellSeries A) = (m.factorial : ℚ)⁻¹ • if m = 0 then 0 else MvPolynomial.X m := by
  rw [bellSeries, coeff_mk]

@[simp]
theorem constantCoeff_bellSeries : constantCoeff (bellSeries A) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, coeff_bellSeries]

/-- **Exponential generating function of the partial Bell polynomials.** Over a `ℚ`-algebra,
for `k ≥ 0`, `∑_{n ≥ k} B_{n,k} tⁿ/n! = (∑_{m ≥ 1} xₘ tᵐ/m!)ᵏ/k!`. (Comtet, Theorem 3.3A,
[3d], p. 134; Pitman, equation (1.9), p. 17; Charalambides 2002, Theorem 11.1(b),
equation (11.7), p. 413.) -/
theorem mk_partialBell (k : ℕ) :
    mk (fun n ↦ (n.factorial : ℚ)⁻¹ • partialBell A n k) =
      (k.factorial : ℚ)⁻¹ • bellSeries A ^ k := by
  have : HasUniqueDiv (MvPolynomial ℕ A) := .of_module_rat _
  have hd : d⁄dX (bellSeries A) =
      mk fun n ↦ (n.factorial : ℚ)⁻¹ • (MvPolynomial.X (n + 1) : MvPolynomial ℕ A) := by
    rw [bellSeries, COMB.PowerSeries.derivative_mk_inv_factorial_smul]
    simp
  induction k with
  | zero =>
    ext n
    cases n <;> simp
  | succ k ih =>
    have hq : algebraMap ℚ (MvPolynomial ℕ A) ((k + 1).factorial : ℚ)⁻¹ *
        (k + 1 : MvPolynomial ℕ A) = algebraMap ℚ (MvPolynomial ℕ A) (k.factorial : ℚ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ (MvPolynomial ℕ A)),
        ← map_one (algebraMap ℚ (MvPolynomial ℕ A)), ← map_add, ← map_mul]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      field_simp
    refine derivative.ext ?_ ?_
    · have hprod := COMB.PowerSeries.mk_inv_factorial_smul_mul_mk_inv_factorial_smul
        (fun i ↦ (MvPolynomial.X (i + 1) : MvPolynomial ℕ A)) (fun j ↦ partialBell A j k)
      conv_rhs => rw [← algebraMap_smul (MvPolynomial ℕ A)]
      rw [COMB.PowerSeries.derivative_mk_inv_factorial_smul]
      simp_rw [partialBell_succ_succ, mul_assoc]
      rw [← hprod, ← hd, ih, Derivation.map_smul, derivative_pow, Nat.add_sub_cancel,
        PowerSeries.smul_eq_C_mul, ← algebraMap_smul (MvPolynomial ℕ A),
        PowerSeries.smul_eq_C_mul, ← hq, map_mul,
        show ((k + 1 : ℕ) : (MvPolynomial ℕ A)⟦X⟧) = PowerSeries.C ((k : MvPolynomial ℕ A) + 1) by
          simp]
      ring
    · simp [partialBell_zero_succ]

/-- **Exponential generating function of the complete Bell polynomials.** Over a `ℚ`-algebra,
`∑_{n ≥ 0} Yₙ tⁿ/n! = exp (∑_{m ≥ 1} xₘ tᵐ/m!)`. (Comtet, [3c], p. 134.) -/
theorem mk_completeBell :
    mk (fun n ↦ (n.factorial : ℚ)⁻¹ • completeBell A n) =
      (exp (MvPolynomial ℕ A)).subst (bellSeries A) := by
  have h := COMB.PowerSeries.mk_sum_mul_pow_eq_subst_exp (constantCoeff_bellSeries A)
    (fun n k h ↦ partialBell_eq_zero_of_lt A h) (mk_partialBell A) 1
  simpa [one_smul, completeBell_def] using h

end QAlgebra

end MvPolynomial

end COMB
