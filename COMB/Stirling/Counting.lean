/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Bell.Polynomial
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Order.Partition.Finpartition
import COMB.Bell.Basic
import COMB.Bell.FaaDiBruno
import COMB.Stirling.GeneratingFunction
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Combinatorial meaning of the Stirling and Bell numbers

This file proves that Mathlib's recursively defined Stirling and Bell numbers count
permutations by cycles, set partitions by blocks, and surjections (synopsis items 7.1, 7.4
and 8.1):

* `COMB.card_perm_eq_stirlingFirst`: the number of permutations of an `n`-element type with `k`
  cycles, fixed points included, is `[n k]`;
* `COMB.card_finpartition_eq_stirlingSecond`: the number of partitions of an `n`-element finset
  into `k` blocks is `{n k}`;
* `COMB.card_surjective_eq`: the number of surjections from `Fin n` onto `Fin k` is `k! {n k}`;
* `COMB.card_finpartition_eq_bell`: the number of partitions of an `n`-element finset is `ϖₙ`.

Along the way it proves `COMB.MvPolynomial.aeval_factorial_sub_one_partialBell`,
`B_{n,k}(0!, 1!, 2!, …) = [n k]`, and `COMB.card_perm_partition_eq`, the number of permutations
with prescribed cycle lengths. Set partitions are counted through the partial Bell polynomials
(`COMB.MvPolynomial.partialBell_card_eq_sum_finpartition`) and permutations through Mathlib's
`Equiv.Perm.card_of_cycleType`.

The number of cycles of `σ`, fixed points included, is the number of parts of the integer
partition `σ.partition` of `Fintype.card α` (Mathlib's cycle type with the fixed points added as
parts `1`).

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Lemma 1.3.6, p. 26,
  equation (1.93), p. 74, and the Twelvefold Way, entry 3, p. 75.
* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., equations (6.3) and
  (6.8), pp. 259 and 261.
* L. Comtet, *Advanced Combinatorics*, Theorem 5.4A, [4a], p. 210, and Theorem 3.3B, [3g] and
  [3i], p. 135.
-/

public section

open Finset

namespace COMB

/-- **Partial Bell polynomials at the shifted factorials.** For `n, k ≥ 0`,
`B_{n,k}(0!, 1!, 2!, …) = [n k]`. (Comtet, Theorem 3.3B, [3i], p. 135.) -/
theorem MvPolynomial.aeval_factorial_sub_one_partialBell (n k : ℕ) :
    _root_.MvPolynomial.aeval (fun m ↦ ((m - 1).factorial : ℚ)) (MvPolynomial.partialBell ℚ n k) =
      n.stirlingFirst k := by
  refine PowerSeries.aeval_partialBell_eq_of_mk_eq (A := ℚ)
    (a := fun n ↦ (n.stirlingFirst k : ℚ)) ?_ n
  rw [PowerSeries.mk_stirlingFirst_eq]
  congr 2
  ext m
  rw [PowerSeries.coeff_egfFromOne, PowerSeries.coeff_neg_rescale_neg_one_log,
    Algebra.algebraMap_self, RingHom.id_apply]
  rcases m with _ | m
  · simp
  · rw [ite_eq_right m.succ_ne_zero, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
      smul_eq_mul, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

/-- A partition of `n` is its multiset of parts `≥ 2` together with `c` parts equal to `1`,
where `c` is the multiplicity of `1`. -/
theorem parts_eq_filter_add_replicate {n : ℕ} (p : n.Partition) :
    p.parts = p.parts.filter (2 ≤ ·) + Multiset.replicate (p.parts.count 1) 1 := by
  conv_lhs => rw [← Multiset.filter_add_not (2 ≤ ·) p.parts]
  rw [← Multiset.filter_eq']
  congr 1
  refine Multiset.filter_congr fun x hx ↦ ?_
  have := p.parts_pos hx
  omega

/-- The parts `≥ 2` of a partition of `n` and the multiplicity `c` of the part `1` satisfy
`∑ (parts ≥ 2) + c = n`. -/
theorem sum_filter_add_count_one {n : ℕ} (p : n.Partition) :
    (p.parts.filter (2 ≤ ·)).sum + p.parts.count 1 = n := by
  conv_rhs => rw [← p.parts_sum, parts_eq_filter_add_replicate p]
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]

/-- Two partitions of `n` with the same parts `≥ 2` are equal. -/
theorem partition_eq_of_filter_eq {n : ℕ} {p q : n.Partition}
    (h : p.parts.filter (2 ≤ ·) = q.parts.filter (2 ≤ ·)) : p = q := by
  have hc : p.parts.count 1 = q.parts.count 1 := by
    have hp := sum_filter_add_count_one p
    have hq := sum_filter_add_count_one q
    rw [h] at hp
    omega
  exact Nat.Partition.ext (by rw [parts_eq_filter_add_replicate p,
    parts_eq_filter_add_replicate q, h, hc])

/-- A permutation has the integer partition `p` (cycle lengths with fixed points) if and only if
its cycle type is the multiset of parts `≥ 2` of `p`. -/
theorem perm_partition_eq_iff {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (p : (Fintype.card α).Partition) :
    σ.partition = p ↔ σ.cycleType = p.parts.filter (2 ≤ ·) :=
  ⟨fun h ↦ h ▸ Equiv.Perm.filter_parts_partition_eq_cycleType.symm, fun h ↦
    partition_eq_of_filter_eq (by rw [Equiv.Perm.filter_parts_partition_eq_cycleType, h])⟩

/-- **Permutations with given cycle lengths.** For a partition `p` of `n = |α|`, the number of
permutations of `α` whose cycle lengths (fixed points included) are the parts of `p` is the number
`Multiset.bell p` of set partitions with block sizes `p` times `∏_{a ∈ p} (a - 1)!`, the number of
ways to make each block a cycle. This is Mathlib's `Equiv.Perm.card_of_cycleType` rewritten with
`Multiset.bell`. -/
theorem card_perm_partition_eq {α : Type*} [Fintype α] [DecidableEq α]
    (p : (Fintype.card α).Partition) :
    #{σ : Equiv.Perm α | σ.partition = p} =
      p.parts.bell * (p.parts.map fun a ↦ (a - 1).factorial).prod := by
  set m := p.parts.filter (2 ≤ ·) with hm
  set c := p.parts.count 1 with hc
  have hp : p.parts = m + Multiset.replicate c 1 := parts_eq_filter_add_replicate p
  have hsum : m.sum + c = Fintype.card α := sum_filter_add_count_one p
  have hm2 : ∀ a ∈ m, 2 ≤ a := fun a ha ↦ (Multiset.mem_filter.mp ha).2
  have hcount := Equiv.Perm.card_of_cycleType_mul_eq α m
  rw [ite_eq_left ⟨by omega, hm2⟩, show Fintype.card α - m.sum = c by omega] at hcount
  have hbell := Multiset.bell_mul_eq p.parts
  rw [p.parts_sum] at hbell
  have hprod : p.parts.prod = m.prod := by
    rw [hp, Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one]
  have h1 : (p.parts.map fun j ↦ j.factorial).prod =
      m.prod * (p.parts.map fun a ↦ (a - 1).factorial).prod := by
    rw [Multiset.map_congr rfl fun a ha ↦ (Nat.mul_factorial_pred (p.parts_pos ha).ne').symm,
      Multiset.prod_map_mul, Multiset.map_id', hprod]
  have h2 : ∏ j ∈ p.parts.toFinset.erase 0, (p.parts.count j).factorial =
      c.factorial * ∏ j ∈ m.toFinset, (m.count j).factorial := by
    have h1m : 1 ∉ m.toFinset := fun h ↦ by
      have := hm2 1 (Multiset.mem_toFinset.mp h)
      omega
    rw [prod_subset (s₂ := insert 1 m.toFinset) ?_ ?_, prod_insert h1m]
    · congr 1
      refine prod_congr rfl fun j hj ↦ ?_
      have hj2 := hm2 j (Multiset.mem_toFinset.mp hj)
      rw [hp, Multiset.count_add, Multiset.count_replicate, ite_eq_right (by omega), add_zero]
    · intro j hj
      obtain ⟨hj0, hj⟩ := mem_erase.mp hj
      rw [Multiset.mem_toFinset] at hj
      by_cases hj1 : j = 1
      · exact hj1 ▸ mem_insert_self _ _
      · refine mem_insert_of_mem (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hj, ?_⟩))
        omega
    · intro j hj hjp
      have hj1 : j ≠ 0 := by
        rcases mem_insert.mp hj with rfl | hj
        · exact one_ne_zero
        · have := hm2 j (Multiset.mem_toFinset.mp hj)
          omega
      have : j ∉ p.parts := fun h ↦ hjp (mem_erase.mpr ⟨hj1, Multiset.mem_toFinset.mpr h⟩)
      rw [Multiset.count_eq_zero.mpr this, Nat.factorial_zero]
  have hD : 0 < c.factorial * m.prod * ∏ n ∈ m.toFinset, (m.count n).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos c)
      (Multiset.prod_pos fun a ha ↦ by have := hm2 a ha; omega))
      (prod_pos fun n _ ↦ Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_right hD ?_
  have hfilt : (univ.filter fun σ : Equiv.Perm α ↦ σ.partition = p) =
      univ.filter fun g : Equiv.Perm α ↦ g.cycleType = m :=
    filter_congr fun σ _ ↦ perm_partition_eq_iff σ p
  rw [hfilt, hcount, ← hbell, h1, h2]
  ring

/-- **Stirling numbers of the first kind count permutations by cycles.** For a finite type `α`
with `n` elements and `k ≥ 0`, the number of permutations of `α` with exactly `k` cycles (fixed
points counted as cycles of length one) is `[n k]`. (Stanley, *EC1*, Lemma 1.3.6, p. 26;
Graham–Knuth–Patashnik, equation (6.8), p. 261.) -/
theorem card_perm_eq_stirlingFirst (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    #{σ : Equiv.Perm α | σ.partition.parts.card = k} = Nat.stirlingFirst (Fintype.card α) k := by
  rw [card_eq_sum_card_fiberwise (f := Equiv.Perm.partition)
    (t := univ.filter fun p : (Fintype.card α).Partition ↦ Multiset.card p.parts = k)
    fun σ hσ ↦ by simpa using hσ]
  have hfib : ∀ p ∈ univ.filter fun p : (Fintype.card α).Partition ↦ Multiset.card p.parts = k,
      #((univ.filter fun σ : Equiv.Perm α ↦ σ.partition.parts.card = k).filter
        fun σ ↦ σ.partition = p) =
        p.parts.bell * (p.parts.map fun a ↦ (a - 1).factorial).prod := by
    intro p hp
    rw [← card_perm_partition_eq, filter_filter]
    congr 1
    refine filter_congr fun σ _ ↦ ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
    rw [h]
    exact (mem_filter.mp hp).2
  rw [sum_congr rfl hfib]
  apply Nat.cast_injective (R := ℚ)
  rw [← MvPolynomial.aeval_factorial_sub_one_partialBell, MvPolynomial.partialBell_eq_sum_partition,
    map_sum, Nat.cast_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [map_mul, map_natCast, map_multiset_prod, Multiset.map_map, Nat.cast_mul,
    Nat.cast_multiset_prod, Multiset.map_map]
  congr 2
  ext a
  simp

/-- **Stirling numbers of the second kind count set partitions.** For a finset `s` with `n`
elements and `k ≥ 0`, the number of partitions of `s` into exactly `k` nonempty blocks is
`{n k}`. (Stanley, *EC1*, equation (1.93), p. 74; Graham–Knuth–Patashnik, equation (6.3),
p. 259.) -/
theorem card_finpartition_eq_stirlingSecond {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ) :
    #{P : Finpartition s | #P.parts = k} = Nat.stirlingSecond #s k := by
  have h := congrArg (_root_.MvPolynomial.aeval (fun _ ↦ (1 : ℕ)))
    (MvPolynomial.partialBell_card_eq_sum_finpartition ℕ s k)
  rw [MvPolynomial.aeval_one_partialBell, map_sum] at h
  simp only [map_prod, _root_.MvPolynomial.aeval_X, prod_const_one, sum_const, smul_eq_mul,
    mul_one, Nat.cast_id] at h
  exact h.symm

/-- The map `Fin.cons c g` is surjective if and only if every value other than `c` is a value
of `g`. -/
theorem surjective_cons_iff {n k : ℕ} {c : Fin k} {g : Fin n → Fin k} :
    Function.Surjective (Fin.cons c g : Fin (n + 1) → Fin k) ↔ ∀ y, y ≠ c → ∃ i, g i = y := by
  constructor
  · intro h y hy
    obtain ⟨j, hj⟩ := h y
    induction j using Fin.cases with
    | zero => exact absurd hj.symm (by simpa using hy)
    | succ i => exact ⟨i, by simpa using hj⟩
  · intro h y
    by_cases hy : y = c
    · exact ⟨0, by simp [hy]⟩
    · obtain ⟨i, hi⟩ := h y hy
      exact ⟨i.succ, by simp [hi]⟩

/-- **Recurrence for surjections.** Sorting the surjections `Fin (n + 1) → Fin (k + 1)` by the
value `c` of `0` and by whether the restriction to the other points still covers `c` gives
`(k + 1)` times the number of surjections `Fin n → Fin (k + 1)` plus `(k + 1)` times the number
of surjections `Fin n → Fin k`. -/
theorem card_surjective_succ_succ (n k : ℕ) :
    #{f : Fin (n + 1) → Fin (k + 1) | Function.Surjective f} =
      (k + 1) * (#{f : Fin n → Fin (k + 1) | Function.Surjective f} +
        #{f : Fin n → Fin k | Function.Surjective f}) := by
  have hc : ∀ c : Fin (k + 1),
      #{g : Fin n → Fin (k + 1) | Function.Surjective (Fin.cons c g : Fin (n + 1) → Fin (k + 1))}
        = #{f : Fin n → Fin (k + 1) | Function.Surjective f} +
          #{f : Fin n → Fin k | Function.Surjective f} := by
    intro c
    rw [← card_filter_add_card_filter_not (p := fun g ↦ Function.Surjective g)]
    congr 1
    · congr 1
      ext g
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun h ↦ ⟨surjective_cons_iff.mpr fun y _ ↦ h y, h⟩⟩
    · symm
      refine card_nbij (fun h ↦ c.succAbove ∘ h) ?_ ?_ ?_
      · intro h hh
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_filter] at hh ⊢
        refine ⟨surjective_cons_iff.mpr fun y hy ↦ ?_, fun hs ↦ ?_⟩
        · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hy
          obtain ⟨i, rfl⟩ := hh z
          exact ⟨i, rfl⟩
        · obtain ⟨i, hi⟩ := hs c
          exact Fin.succAbove_ne c _ hi
      · intro h₁ _ h₂ _ he
        funext i
        exact Fin.succAbove_right_injective (congrFun he i)
      · intro g hg
        rw [mem_coe, mem_filter, mem_filter] at hg
        obtain ⟨⟨-, hs⟩, hns⟩ := hg
        have hne : ∀ i, g i ≠ c := by
          intro i hi
          refine hns fun y ↦ ?_
          by_cases hy : y = c
          · exact ⟨i, hi.trans hy.symm⟩
          · exact surjective_cons_iff.mp hs y hy
        choose h hh using fun i ↦ Fin.exists_succAbove_eq (hne i)
        refine ⟨h, ?_, funext fun i ↦ hh i⟩
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, fun z ↦ ?_⟩
        obtain ⟨i, hi⟩ := surjective_cons_iff.mp hs (c.succAbove z) (Fin.succAbove_ne c z)
        exact ⟨i, Fin.succAbove_right_injective ((hh i).trans hi)⟩
  rw [card_eq_sum_card_fiberwise (f := fun f ↦ f 0) (t := univ) fun _ _ ↦ mem_univ _]
  have hfib : ∀ c ∈ (univ : Finset (Fin (k + 1))),
      #{f ∈ ({f : Fin (n + 1) → Fin (k + 1) | Function.Surjective f} : Finset _) | f 0 = c} =
        #{g : Fin n → Fin (k + 1) |
          Function.Surjective (Fin.cons c g : Fin (n + 1) → Fin (k + 1))} := by
    intro c _
    refine card_nbij' Fin.tail (fun g ↦ (Fin.cons c g : Fin (n + 1) → Fin (k + 1))) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      rw [← hf.2, Fin.cons_self_tail]
      exact hf.1
    · intro g hg
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
      exact ⟨hg, Fin.cons_zero _ _⟩
    · intro f hf
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf
      rw [← hf.2]
      exact Fin.cons_self_tail f
    · intro g _
      exact Fin.tail_cons _ _
  rw [sum_congr rfl hfib, sum_congr rfl fun c _ ↦ hc c, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- **Counting surjections.** For `n, k ≥ 0`, the number of surjections from `Fin n` onto
`Fin k` is `k! {n k}`. (Stanley, *EC1*, Twelvefold Way, entry 3, p. 75.) -/
theorem card_surjective_eq (n k : ℕ) :
    #{f : Fin n → Fin k | Function.Surjective f} = k.factorial * Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · decide
    · rw [Nat.stirlingSecond_zero_succ, mul_zero, card_eq_zero, filter_eq_empty_iff]
      exact fun f _ h ↦ (h 0).elim fun i _ ↦ i.elim0
  | succ n ih =>
    rcases k with _ | k
    · simp
    · rw [card_surjective_succ_succ, ih, ih, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      ring

/-- **Bell numbers count set partitions.** For a finset `s` with `n` elements, the number of
partitions of `s` is the Bell number `ϖₙ`. (Comtet, Theorem 5.4A, [4a], p. 210; Stanley, *EC1*,
p. 74.) -/
theorem card_finpartition_eq_bell {α : Type*} [DecidableEq α] (s : Finset α) :
    Fintype.card (Finpartition s) = (#s).bell := by
  rw [bell_eq_sum_stirlingSecond, ← card_univ]
  simp_rw [← card_finpartition_eq_stirlingSecond]
  rw [← card_biUnion fun i _ j _ hij ↦ disjoint_filter.mpr fun P _ hi hj ↦ hij (hi.symm.trans hj)]
  congr 1
  ext P
  simp only [mem_univ, mem_biUnion, mem_range, mem_filter, true_and, exists_eq_right',
    true_iff]
  exact Nat.lt_succ_of_le P.card_parts_le_card

end COMB
