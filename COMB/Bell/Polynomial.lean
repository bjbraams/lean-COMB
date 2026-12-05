/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
import COMB.Bell.Finpartition
import COMB.Stirling.GeneratingFunction
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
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
* `COMB.MvPolynomial.partialBell_eq_sum_finpartition`: the sum over set partitions, and
  `COMB.MvPolynomial.partialBell_card_eq_sum_finpartition` for the partitions of any finset.
* `COMB.MvPolynomial.aeval_one_partialBell`: `B_{n,k}(1, 1, 1, …) = {n k}`.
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

/-- `B_{0,0} = 1`: the empty set has exactly one partition, into zero blocks. -/
@[simp]
theorem partialBell_zero_zero : partialBell R 0 0 = 1 := by
  rw [partialBell]

/-- `B_{0,k+1} = 0`: the empty set has no partition into a positive number of blocks. -/
@[simp]
theorem partialBell_zero_succ (k : ℕ) : partialBell R 0 (k + 1) = 0 := by
  rw [partialBell]

/-- `B_{n+1,0} = 0`: a nonempty set has no partition into zero blocks. -/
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

/-- `B_{n,k} = 0` for `n < k`: an `n`-set has no partition into more than `n` blocks. -/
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
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
  rcases n with _ | n
  · rw [sum_filter, Fintype.sum_eq_single (Nat.Partition.indiscrete 0) fun p hp ↦ absurd
      (Nat.Partition.ext (by simp only [Nat.Partition.partition_zero_parts])) hp]
    rcases k with _ | k <;> simp
  rcases k with _ | k
  · rw [partialBell_succ_zero, eq_comm]
    refine sum_eq_zero fun p hp ↦ absurd (mem_filter.mp hp).2 fun h ↦ ?_
    have := p.parts_sum
    rw [Multiset.card_eq_zero.mp h, Multiset.sum_zero] at this
    omega
  -- the terms of the sum after removing a part `a` of `p`
  set g : Multiset ℕ → MvPolynomial ℕ R := fun m ↦
    if Multiset.card m = k then (Multiset.bell m : MvPolynomial ℕ R) * (m.map X).prod else 0
    with hg
  have hrem : ∀ i ∈ range (n + 1), partialBell R (n - i) k =
      ∑ p : (n + 1).Partition, if i + 1 ∈ p.parts then g (p.parts.erase (i + 1)) else 0 := by
    intro i hi
    have hin : i + 1 ≤ n + 1 := by simpa using hi
    have h := Fintype.sum_equiv (Nat.Partition.partitionWithPartEquiv (Nat.le_add_left 1 i) hin)
      (fun p ↦ g (p.1.parts.erase (i + 1))) (fun q ↦ g q.parts) (fun p ↦ by simp)
    rw [Nat.add_sub_add_right] at h
    rw [← sum_filter, sum_subtype (univ.filter fun p : (n + 1).Partition ↦ i + 1 ∈ p.parts)
      (p := fun p : (n + 1).Partition ↦ i + 1 ∈ p.parts) (by simp), h, ih (n - i) (by omega),
      sum_filter]
  rw [partialBell_succ_succ, sum_congr rfl fun i hi ↦ by rw [hrem i hi, mul_sum], sum_comm,
    sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  have h0 : (0 : ℕ) ∉ p.parts := fun h ↦ (p.parts_pos h).false
  have hfilt : (range (n + 2)).filter (· ∈ p.parts) = p.parts.toFinset := by
    ext a
    simp only [mem_filter, mem_range, Multiset.mem_toFinset, and_iff_right_iff_imp]
    exact fun ha ↦ Nat.lt_succ_of_le (Nat.Partition.le_of_mem_parts ha)
  set F : ℕ → MvPolynomial ℕ R := fun a ↦ (n.choose (a - 1) : MvPolynomial ℕ R) * X a *
    g (p.parts.erase a) with hF
  have hsum : ∑ a ∈ p.parts.toFinset, F a =
      ∑ i ∈ range (n + 1), if i + 1 ∈ p.parts then F (i + 1) else 0 := by
    rw [← hfilt, sum_filter, sum_range_succ', ite_eq_right h0, add_zero]
  have hterm : ∀ i ∈ range (n + 1), (if i + 1 ∈ p.parts then
      (n.choose i : MvPolynomial ℕ R) * X (i + 1) * g (p.parts.erase (i + 1)) else 0) =
      if i + 1 ∈ p.parts then F (i + 1) else 0 := fun i _ ↦ by simp [hF]
  simp only [mul_ite, mul_zero] at hterm ⊢
  rw [sum_congr rfl hterm, ← hsum]
  split_ifs with hk
  · rw [Nat.bell_eq_sum_erase, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun a ha ↦ ?_
    have ha' := Multiset.mem_toFinset.mp ha
    rw [hF, hg]
    dsimp only
    rw [ite_eq_left (by rw [Multiset.card_erase_of_mem ha', hk]; rfl), Nat.cast_mul,
      ← Multiset.prod_map_erase ha']
    ring
  · refine sum_eq_zero fun a ha ↦ ?_
    have ha' := Multiset.mem_toFinset.mp ha
    rw [hF, hg]
    dsimp only
    have hpos := Multiset.card_pos_iff_exists_mem.mpr ⟨a, ha'⟩
    rw [ite_eq_right (by rw [Multiset.card_erase_of_mem ha', Nat.pred_eq_sub_one]; omega),
      mul_zero]

/-- **Partial Bell polynomials as sums over set partitions of a finset.** For a finset `s` with
`n` elements and `k ≥ 0`, `B_{n,k}` is the sum, over the partitions `P` of `s` into `k` blocks, of
`∏_{B ∈ P} x_{|B|}`. (Pitman, equation (1.7), p. 16.) -/
theorem partialBell_card_eq_sum_finpartition {α : Type*} [DecidableEq α] (s : Finset α)
    (k : ℕ) :
    partialBell R #s k = ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, X #B := by
  induction s using Finset.strongInduction generalizing k with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · rw [sum_filter, Fintype.sum_eq_single ⊥ fun P _ ↦ absurd (Finpartition.ext
      ((COMB.Finpartition.parts_eq_empty_of_empty P).trans
        (COMB.Finpartition.parts_eq_empty_of_empty ⊥).symm)) ‹_›,
      COMB.Finpartition.parts_eq_empty_of_empty, card_empty, prod_empty, card_empty]
    rcases k with _ | k <;> simp
  obtain ⟨a, s, ha, rfl⟩ : ∃ b t, b ∉ t ∧ s = insert b t :=
    ⟨b, s.erase b, notMem_erase b s, (insert_erase hb).symm⟩
  rw [card_insert_of_notMem ha]
  rcases k with _ | k
  · rw [partialBell_succ_zero, eq_comm]
    refine sum_eq_zero fun P hP ↦ absurd (card_eq_zero.mp (mem_filter.mp hP).2) fun h ↦ ?_
    exact insert_ne_empty a s (Finpartition.parts_eq_empty_iff.mp h)
  rw [sum_filter]
  refine Eq.trans ?_ (COMB.Finpartition.sum_insert_eq_sum_powerset ha
    (fun T ↦ if #T = k + 1 then ∏ B ∈ T, (X #B : MvPolynomial ℕ R) else 0)).symm
  have hu : ∀ u ∈ s.powerset, ∑ P : Finpartition u,
      (if #(insert (insert a (s \ u)) P.parts) = k + 1 then
        ∏ B ∈ insert (insert a (s \ u)) P.parts, (X #B : MvPolynomial ℕ R) else 0) =
      X (#s - #u + 1) * partialBell R #u k := by
    intro u hu
    have hus : u ⊆ s := mem_powerset.mp hu
    rw [ih u (Finset.ssubset_of_subset_of_ssubset hus (ssubset_insert ha)), sum_filter, mul_sum]
    refine sum_congr rfl fun P _ ↦ ?_
    have hP := COMB.Finpartition.insert_sdiff_notMem_parts ha hus P
    rw [card_insert_of_notMem hP, prod_insert hP, card_insert_of_notMem
      (fun h ↦ ha (mem_sdiff.mp h).1), card_sdiff_of_subset hus]
    simp only [Nat.add_right_cancel_iff, mul_ite, mul_zero]
  rw [sum_congr rfl hu, sum_powerset_apply_card
    (fun m ↦ (X (#s - m + 1) : MvPolynomial ℕ R) * partialBell R m k),
    partialBell_succ_succ, ← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ #s := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [Nat.add_sub_cancel, nsmul_eq_mul, Nat.choose_symm_of_eq_add (Nat.add_sub_cancel' hin).symm,
    Nat.sub_sub_self hin, mul_assoc]

/-- **Partial Bell polynomials as sums over set partitions.** `B_{n,k}` is the sum, over the
partitions `P` of `{0, …, n - 1}` into `k` blocks, of `∏_{B ∈ P} x_{|B|}`. (Pitman,
equation (1.7), p. 16.) -/
theorem partialBell_eq_sum_finpartition (n k : ℕ) :
    partialBell R n k = ∑ P : Finpartition (univ : Finset (Fin n)) with #P.parts = k,
      ∏ B ∈ P.parts, X #B := by
  rw [← partialBell_card_eq_sum_finpartition, card_univ, Fintype.card_fin]

/-- Evaluating the partial Bell polynomial `B_{n,k}` at `x₁ = x₂ = ⋯ = 1` gives the Stirling
number `{n k}`. (Comtet, Theorem 3.3B, [3g], p. 135.) -/
theorem aeval_one_partialBell (S : Type*) [CommSemiring S] [Algebra R S] (n k : ℕ) :
    aeval (fun _ ↦ (1 : S)) (partialBell R n k) =
      (n.stirlingSecond k : S) := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases n with _ | n <;> rcases k with _ | k
    · simp
    · simp
    · simp
    · rw [partialBell_succ_succ, map_sum, COMB.stirlingSecond_succ_succ_eq_sum_choose,
        Nat.cast_sum, ← sum_range_reflect]
      refine sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [map_mul, map_mul, map_natCast, aeval_X, Nat.add_sub_cancel, Nat.sub_sub_self hin,
        ih i (by omega), mul_one, Nat.choose_symm hin, Nat.cast_mul]

/-- The complete Bell polynomial `Yₙ = ∑ₖ B_{n,k}`. (Comtet, [3b], p. 134.) -/
noncomputable def completeBell (n : ℕ) : MvPolynomial ℕ R :=
  ∑ k ∈ range (n + 1), partialBell R n k

/-- The defining formula `Yₙ = ∑_{k=0}^n B_{n,k}` of the complete Bell polynomials. -/
theorem completeBell_def (n : ℕ) : completeBell R n = ∑ k ∈ range (n + 1), partialBell R n k := by
  rw [completeBell]

/-- `Y₀ = 1`. -/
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

/-- The coefficient of `tᵐ` in `∑_{m ≥ 1} xₘ tᵐ/m!` is `xₘ/m!` for `m ≥ 1` and zero for
`m = 0`. -/
theorem coeff_bellSeries (m : ℕ) :
    coeff m (bellSeries A) = (m.factorial : ℚ)⁻¹ • if m = 0 then 0 else MvPolynomial.X m := by
  rw [bellSeries, coeff_mk]

/-- The series `∑_{m ≥ 1} xₘ tᵐ/m!` has constant term zero. -/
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
