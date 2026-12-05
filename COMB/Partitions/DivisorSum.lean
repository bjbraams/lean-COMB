/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The divisor-sum recurrence for the partition function

Writing `p(n)` for the number of partitions of `n` and `σ(k)` for the sum of the divisors of
`k`, the partition function satisfies `n p(n) = ∑_{k=1}^{n} σ(k) p(n - k)`. Analytically this is
the logarithmic derivative of `∑ p(n) qⁿ = ∏_{k ≥ 1} (1 - qᵏ)⁻¹`; the proof here is the
combinatorial one: both sides count the pairs of a partition of `n` and a marked cell of its
Young diagram, grouped by the size `d` of the part containing the cell and by the number `j`
of copies of `d` removed.

## Main results

* `COMB.Nat.Partition.replicateEquiv`: removing `j` copies of a part `d` identifies the
  partitions of `n` with at least `j` parts equal to `d` with the partitions of `n - j d`.
* `COMB.Nat.Partition.sum_count_parts`: the total number of parts equal to `d` over all
  partitions of `n` is `∑_{j ≥ 1, j d ≤ n} p(n - j d)`.
* `COMB.Nat.Partition.mul_card_eq_sum_sigma_mul_card`: `n p(n) = ∑_{k=1}^{n} σ(k) p(n - k)`.

## References

* NIST Digital Library of Mathematical Functions, 27.14.7, p. 646.
* M. Aigner, *A Course in Enumeration*, Exercise 3.77, p. 134.
-/

public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace COMB

namespace Nat.Partition

/-- For `d > 0` and `j d ≤ n`, removing `j` copies of the part `d` is a bijection from the
partitions of `n` in which `d` occurs at least `j` times onto the partitions of `n - j d`. -/
def replicateEquiv {n d j : ℕ} (hd : 0 < d) (h : j * d ≤ n) :
    {p : n.Partition // j ≤ p.parts.count d} ≃ (n - j * d).Partition where
  toFun p := ⟨p.1.parts - Multiset.replicate j d,
    fun hi ↦ p.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi), by
      have hs := congrArg Multiset.sum
        (Multiset.add_sub_cancel (Multiset.le_count_iff_replicate_le.mp p.2))
      rw [Multiset.sum_add, p.1.parts_sum, Multiset.sum_replicate, smul_eq_mul] at hs
      omega⟩
  invFun q := ⟨⟨q.parts + Multiset.replicate j d, by
      intro i hi
      rcases Multiset.mem_add.mp hi with hi | hi
      · exact q.parts_pos hi
      · rw [Multiset.eq_of_mem_replicate hi]
        exact hd, by
      rw [Multiset.sum_add, q.parts_sum, Multiset.sum_replicate, smul_eq_mul]
      omega⟩, by simp⟩
  left_inv p := Subtype.ext <| _root_.Nat.Partition.ext <|
    Multiset.add_sub_cancel (Multiset.le_count_iff_replicate_le.mp p.2)
  right_inv q := _root_.Nat.Partition.ext Multiset.add_sub_cancel_right

/-- In a partition of `n`, a part `d > 0` occurs at most `n / d` times: `count d * d ≤ n`. -/
theorem count_parts_mul_le {n : ℕ} (p : n.Partition) (d : ℕ) : p.parts.count d * d ≤ n := by
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp
    (Multiset.le_count_iff_replicate_le.mp (le_refl (p.parts.count d)))
  have hs := congrArg Multiset.sum ht
  rw [p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
  omega

/-- For `d > 0`, the number of partitions of `n` in which `d` occurs at least `j` times is
`p(n - j d)` if `j d ≤ n` and `0` otherwise. -/
theorem card_le_count_parts {n d : ℕ} (hd : 0 < d) (j : ℕ) :
    #{p : n.Partition | j ≤ p.parts.count d} =
      if j * d ≤ n then Fintype.card (n - j * d).Partition else 0 := by
  split_ifs with h
  · rw [← Fintype.card_congr (replicateEquiv hd h), Fintype.card_subtype]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro p _ hj
    exact h ((Nat.mul_le_mul_right d hj).trans (count_parts_mul_le p d))

/-- For `d > 0`, the total number of parts equal to `d` over all partitions of `n` is
`∑_{j ≥ 1, j d ≤ n} p(n - j d)`. -/
theorem sum_count_parts {n d : ℕ} (hd : 0 < d) :
    ∑ p : n.Partition, p.parts.count d =
      ∑ j ∈ Icc 1 n, if j * d ≤ n then Fintype.card (n - j * d).Partition else 0 := by
  have hc (p : n.Partition) : p.parts.count d = #{j ∈ Icc 1 n | j ≤ p.parts.count d} := by
    have hle : p.parts.count d ≤ n :=
      (Nat.le_mul_of_pos_right _ hd).trans (count_parts_mul_le p d)
    rw [show {j ∈ Icc 1 n | j ≤ p.parts.count d} = Icc 1 (p.parts.count d) by
      ext j; simp only [mem_filter, mem_Icc]; omega, Nat.card_Icc, Nat.add_sub_cancel]
  rw [sum_congr rfl fun p _ ↦ hc p, sum_congr rfl fun j _ ↦ (card_le_count_parts hd j).symm]
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- **Divisor-sum recurrence.** For every `n`, `n p(n) = ∑_{k=1}^{n} σ(k) p(n - k)`, where
`p(m)` is the number of partitions of `m` and `σ(k)` the sum of the divisors of `k`. (Both sides
vanish for `n = 0`.) -/
theorem mul_card_eq_sum_sigma_mul_card (n : ℕ) :
    n * Fintype.card n.Partition =
      ∑ k ∈ Icc 1 n, σ 1 k * Fintype.card (n - k).Partition := by
  -- the left side, grouped by the size `d` of a part
  have hL : n * Fintype.card n.Partition =
      ∑ d ∈ Icc 1 n, d * ∑ p : n.Partition, p.parts.count d := by
    have hp (p : n.Partition) : n = ∑ d ∈ Icc 1 n, d * p.parts.count d := by
      conv_lhs => rw [← p.parts_sum, sum_multiset_count]
      refine sum_subset (fun d hd ↦ ?_) (fun d _ hd ↦ ?_) |>.trans
        (sum_congr rfl fun d _ ↦ by rw [smul_eq_mul, mul_comm])
      · rw [Multiset.mem_toFinset] at hd
        exact mem_Icc.mpr ⟨p.parts_pos hd, _root_.Nat.Partition.le_of_mem_parts hd⟩
      · rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hd
        simp [hd]
    rw [mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ ↦ hp p
  -- the right side, grouped by the divisor `d`
  have hR : ∑ k ∈ Icc 1 n, σ 1 k * Fintype.card (n - k).Partition =
      ∑ d ∈ Icc 1 n, d * ∑ k ∈ Icc 1 n with d ∣ k, Fintype.card (n - k).Partition := by
    simp_rw [sigma_one_apply, sum_mul, mul_sum]
    refine sum_comm' fun k d ↦ ?_
    simp only [mem_Icc, mem_filter, _root_.Nat.mem_divisors]
    constructor
    · rintro ⟨hk, hdk, -⟩
      exact ⟨⟨hk, hdk⟩, Nat.pos_of_dvd_of_pos hdk (by omega),
        (Nat.le_of_dvd (by omega) hdk).trans hk.2⟩
    · rintro ⟨⟨hk, hdk⟩, -⟩
      exact ⟨hk, hdk, by omega⟩
  rw [hL, hR]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd : 0 < d := (mem_Icc.mp hd).1
  rw [sum_count_parts hd, ← sum_filter]
  congr 1
  refine sum_nbij' (· * d) (· / d) (fun j hj ↦ ?_) (fun k hk ↦ ?_) (fun j _ ↦ ?_) (fun k hk ↦ ?_)
    (fun j _ ↦ rfl)
  · simp only [mem_filter, mem_Icc] at hj ⊢
    exact ⟨⟨by nlinarith, hj.2⟩, dvd_mul_left d j⟩
  · simp only [mem_filter, mem_Icc] at hk ⊢
    obtain ⟨⟨hk1, hkn⟩, m, rfl⟩ := hk
    rw [Nat.mul_div_cancel_left _ hd]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by rw [mul_comm]; exact hkn⟩
  · exact Nat.mul_div_cancel _ hd
  · simp only [mem_filter, mem_Icc] at hk
    exact Nat.div_mul_cancel hk.2

end Nat.Partition

end COMB
