/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Partitions.QVandermonde
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Partitions with parts differing by at least two

A partition has *gap two* when any two of its parts differ by at least `2`; such a partition has
distinct parts and is determined by its set of parts, a set of positive integers containing no
two consecutive integers. We show that the generating function of the gap-two partitions all of
whose parts are at least `c + 1` (for `c ≤ 1`) is `∑ₖ q^{k² + c k} / (q; q)ₖ`.

The proof goes through finite sets. The subsets of `[c+1, N]` without two consecutive elements
satisfy the Fibonacci-type recursion `G_{N+2} = G_{N+1} + q^{N+2} G_N` for their weight
generating polynomials `G_N = ∑_S q^{∑ S}` (split according to whether `N + 2 ∈ S`). The Schur
polynomials `∑ₖ q^{k² + c k} [N+1-c-k k]_q` satisfy the same recursion by the `q`-Pascal rule,
so the two agree. Letting `N → ∞`, `[N+1-c-k k]_q → 1 / (q; q)ₖ`.

## Main definitions

* `COMB.Nat.Partition.gapTwo n`: the partitions of `n` whose parts differ pairwise by at
  least `2`.
* `COMB.Finset.gapTwoSets L N`: the subsets of `[L, N]` with no two consecutive elements.
* `COMB.schurPolynomial x c N`: the Schur polynomial `∑_{k ≤ N} x^{k² + c k} [N+1-c-k k]_x`.

## Main results

* `COMB.sum_gapTwoSets_eq_schurPolynomial`: `∑_{S ⊆ [c+1, N]} x^{∑ S} = ∑ₖ x^{k² + c k}
  [N+1-c-k k]_x`, the sum over the subsets without two consecutive elements, for `c ≤ 1`.
* `COMB.Nat.Partition.card_gapTwo_eq_coeff`: the number of gap-two partitions of `n` with all
  parts at least `c + 1` is the coefficient of `qⁿ` in `∑ₖ q^{k² + c k} / (q; q)ₖ`.

## References

* M. Aigner, *A Course in Enumeration*, "The Rogers–Ramanujan Identities", p. 506.
* NIST Digital Library of Mathematical Functions, 26.10.13–26.10.14, p. 628.
-/

public section

open Finset _root_.PowerSeries
open _root_.Polynomial (aeval aeval_X)

namespace COMB

namespace Nat.Partition

/-- The partitions of `n` whose parts differ pairwise by at least `2`: any two parts, taken
from different positions of the multiset of parts, differ by at least `2`. Such partitions have
distinct parts. -/
def gapTwo (n : ℕ) : Finset n.Partition :=
  {p | ∀ a ∈ p.parts, ∀ b ∈ p.parts.erase a, a + 2 ≤ b ∨ b + 2 ≤ a}

/-- Membership in `gapTwo n`. -/
theorem mem_gapTwo {n : ℕ} {p : n.Partition} :
    p ∈ gapTwo n ↔ ∀ a ∈ p.parts, ∀ b ∈ p.parts.erase a, a + 2 ≤ b ∨ b + 2 ≤ a := by
  simp [gapTwo]

/-- A gap-two partition has distinct parts. -/
theorem nodup_parts_of_mem_gapTwo {n : ℕ} {p : n.Partition} (hp : p ∈ gapTwo n) :
    p.parts.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  by_contra! h
  have ha : a ∈ p.parts.erase a := by
    rw [← Multiset.count_pos, Multiset.count_erase_self]
    omega
  have := mem_gapTwo.mp hp a (Multiset.mem_of_mem_erase ha) a ha
  omega

end Nat.Partition

namespace Finset

/-- The subsets of `[L, N]` containing no two consecutive integers. -/
def gapTwoSets (L N : ℕ) : Finset (Finset ℕ) :=
  (Icc L N).powerset.filter fun S ↦ ∀ a ∈ S, a + 1 ∉ S

/-- Membership in `gapTwoSets L N`. -/
theorem mem_gapTwoSets {L N : ℕ} {S : Finset ℕ} :
    S ∈ gapTwoSets L N ↔ (∀ a ∈ S, L ≤ a ∧ a ≤ N) ∧ ∀ a ∈ S, a + 1 ∉ S := by
  simp only [gapTwoSets, mem_filter, mem_powerset, subset_iff, mem_Icc]

/-- Splitting the subsets of `[L, N+2]` without two consecutive elements according to whether
they contain `N + 2`. -/
theorem sum_gapTwoSets_succ_succ {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) {L N : ℕ}
    (hL : L ≤ N + 2) :
    ∑ S ∈ gapTwoSets L (N + 2), f S =
      ∑ S ∈ gapTwoSets L (N + 1), f S + ∑ T ∈ gapTwoSets L N, f (insert (N + 2) T) := by
  rw [← sum_filter_not_add_sum_filter _ (fun S ↦ N + 2 ∈ S)]
  congr 1
  · refine sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [mem_filter, mem_gapTwoSets]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun a ha ↦ ⟨(h1 a ha).1, ?_⟩, h2⟩
      have := (h1 a ha).2
      have : a ≠ N + 2 := fun e ↦ h3 (e ▸ ha)
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun a ha ↦ ⟨(h1 a ha).1, by have := (h1 a ha).2; omega⟩, h2⟩,
        fun h ↦ by have := (h1 _ h).2; omega⟩
  · refine sum_nbij' (fun S ↦ S.erase (N + 2)) (fun T ↦ insert (N + 2) T) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_gapTwoSets] at hS
      obtain ⟨⟨h1, h2⟩, h3⟩ := hS
      simp only [mem_gapTwoSets, mem_erase]
      refine ⟨fun a ⟨ha, ha'⟩ ↦ ⟨(h1 a ha').1, ?_⟩, fun a ⟨_, ha'⟩ ⟨_, hb⟩ ↦ h2 a ha' hb⟩
      have := (h1 a ha').2
      have : a + 1 ≠ N + 2 := fun e ↦ h2 a ha' (e ▸ h3)
      omega
    · intro T hT
      simp only [mem_gapTwoSets] at hT
      obtain ⟨h1, h2⟩ := hT
      simp only [mem_filter, mem_gapTwoSets, mem_insert]
      refine ⟨⟨fun a ha ↦ ?_, fun a ha hb ↦ ?_⟩, by simp⟩
      · rcases ha with rfl | ha
        · exact ⟨hL, le_rfl⟩
        · exact ⟨(h1 a ha).1, by have := (h1 a ha).2; omega⟩
      · rcases ha with rfl | ha
        · rcases hb with hb | hb
          · omega
          · have := (h1 _ hb).2
            omega
        · rcases hb with hb | hb
          · have := (h1 a ha).2
            omega
          · exact h2 a ha hb
    · intro S hS
      simp only [mem_filter] at hS
      exact insert_erase hS.2
    · intro T hT
      simp only [mem_gapTwoSets] at hT
      exact erase_insert fun h ↦ by have := (hT.1 _ h).2; omega
    · intro S hS
      simp only [mem_filter] at hS
      rw [insert_erase hS.2]

end Finset

section Schur

variable {A : Type*} [CommRing A]

variable (A) in
/-- The Schur polynomial `∑_{k ≤ N} x^{k² + c k} [N+1-c-k k]_x`, evaluated at `x`. -/
noncomputable def schurPolynomial (x : A) (c N : ℕ) : A :=
  ∑ k ∈ range (N + 1),
    x ^ (k ^ 2 + c * k) * aeval x (Polynomial.gaussianBinomial ℤ (N + 1 - c - k) k)

/-- The Schur polynomials satisfy `S_{N+2} = S_{N+1} + x^{N+2} S_N` for `c ≤ 1`. -/
theorem schurPolynomial_succ_succ (x : A) {c : ℕ} (hc : c ≤ 1) (N : ℕ) :
    schurPolynomial A x c (N + 2) =
      schurPolynomial A x c (N + 1) + x ^ (N + 2) * schurPolynomial A x c N := by
  simp only [schurPolynomial]
  set B : ℕ → ℕ → A := fun n k ↦ aeval x (Polynomial.gaussianBinomial ℤ n k) with hB
  have hP (n k : ℕ) : B (n + 1) (k + 1) = x ^ (n - k) * B n k + B n (k + 1) := by
    simpa only [hB, map_add, map_mul, map_pow, aeval_X] using
      congrArg (aeval x) (Polynomial.gaussianBinomial_succ_succ' (R := ℤ) n k)
  have hZ {n k : ℕ} (h : n < k) : B n k = 0 := by
    simp only [hB, Polynomial.gaussianBinomial_eq_zero_of_lt ℤ h, map_zero]
  have hterm (j : ℕ) : x ^ ((j + 1) ^ 2 + c * (j + 1)) * B (N + 2 + 1 - c - (j + 1)) (j + 1) =
      x ^ ((j + 1) ^ 2 + c * (j + 1)) * B (N + 1 + 1 - c - (j + 1)) (j + 1) +
        x ^ (N + 2) * (x ^ (j ^ 2 + c * j) * B (N + 1 - c - j) j) := by
    rw [show N + 2 + 1 - c - (j + 1) = N + 2 - c - j by omega,
      show N + 1 + 1 - c - (j + 1) = N + 1 - c - j by omega]
    by_cases hj : j ≤ N + 1 - c
    · rw [show N + 2 - c - j = N + 1 - c - j + 1 by omega, hP]
      by_cases hj' : j ≤ N + 1 - c - j
      · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hj'
        rw [he, Nat.add_sub_cancel_left, show N + 2 = c + 2 * j + e + 1 by omega]
        ring
      · rw [hZ (by omega : N + 1 - c - j < j)]
        ring
    · rw [show N + 2 - c - j = 0 by omega, show N + 1 - c - j = 0 by omega,
        hZ (show 0 < j + 1 by omega), hZ (show 0 < j by omega)]
      ring
  rw [sum_range_succ' _ (N + 2), sum_range_succ _ (N + 1), sum_range_succ' _ (N + 1), mul_sum,
    sum_congr rfl fun j _ ↦ hterm j, sum_add_distrib,
    show aeval x (Polynomial.gaussianBinomial ℤ (N + 2 + 1 - c - (N + 1 + 1))
      (N + 1 + 1)) = 0 from hZ (by omega)]
  simp only [hB, Polynomial.gaussianBinomial_zero_right, map_one, mul_one, mul_zero, add_zero]
  ring

/-- `dvd_qPochhammer_mul_aeval_gaussianBinomial_sub_one` for Gaussian binomial coefficients over
`ℤ`, with the canonical `ℤ`-algebra structure. -/
private theorem dvd_qPochhammer_mul_aeval_gaussianBinomial_int_sub_one (x : A) {n k : ℕ}
    (h : k ≤ n) (hu : IsUnit (qPochhammer x x (n - k))) {d : A}
    (hd : d ∣ x ^ (n - k + 1)) :
    d ∣ qPochhammer x x k * aeval x (Polynomial.gaussianBinomial ℤ n k) - 1 :=
  dvd_qPochhammer_mul_aeval_gaussianBinomial_sub_one x h hu hd

/-- **Schur's polynomial identity.** For `c ≤ 1`, the weight generating polynomial of the subsets
of `[c+1, N]` without two consecutive elements is the Schur polynomial:
`∑_S x^{∑ S} = ∑_{k ≤ N} x^{k² + c k} [N+1-c-k k]_x`. -/
theorem sum_gapTwoSets_eq_schurPolynomial (x : A) {c : ℕ} (hc : c ≤ 1) (N : ℕ) :
    ∑ S ∈ Finset.gapTwoSets (c + 1) N, x ^ (∑ a ∈ S, a) = schurPolynomial A x c N := by
  suffices h : ∀ N, (∑ S ∈ Finset.gapTwoSets (c + 1) N, x ^ (∑ a ∈ S, a) =
      schurPolynomial A x c N) ∧ (∑ S ∈ Finset.gapTwoSets (c + 1) (N + 1), x ^ (∑ a ∈ S, a) =
        schurPolynomial A x c (N + 1)) from (h N).1
  intro N
  induction N with
  | zero =>
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · have h1 : Finset.gapTwoSets 1 1 = {∅, {1}} := by decide
      have h0 : Finset.gapTwoSets 1 0 = {∅} := by decide
      simp [h0, h1, schurPolynomial, sum_range_succ]
    · have h1 : Finset.gapTwoSets 2 1 = {∅} := by decide
      have h0 : Finset.gapTwoSets 2 0 = {∅} := by decide
      simp [h0, h1, schurPolynomial, sum_range_succ]
  | succ N ih =>
    refine ⟨ih.2, ?_⟩
    rw [Finset.sum_gapTwoSets_succ_succ _ (by omega), schurPolynomial_succ_succ x hc, ← ih.1,
      ← ih.2]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun T hT ↦ ?_
    rw [sum_insert fun h ↦ by have := ((Finset.mem_gapTwoSets.mp hT).1 _ h).2; omega, pow_add]

end Schur

namespace Nat.Partition

/-- For `L ≥ 1` and `n ≤ N`, the gap-two partitions of `n` with all parts at least `L` correspond,
through their sets of parts, to the subsets of `[L, N]` without two consecutive elements and
with sum `n`. -/
theorem card_gapTwo_filter_eq_card_gapTwoSets {L n N : ℕ} (hL : 1 ≤ L) (hN : n ≤ N) :
    #{p ∈ gapTwo n | ∀ i ∈ p.parts, L ≤ i} =
      #{S ∈ Finset.gapTwoSets L N | ∑ a ∈ S, a = n} := by
  refine card_bij (fun p _ ↦ p.parts.toFinset) (fun p hp ↦ ?_) (fun p hp q hq h ↦ ?_)
    (fun S hS ↦ ?_)
  · simp only [mem_filter] at hp ⊢
    obtain ⟨hg, hL'⟩ := hp
    refine ⟨Finset.mem_gapTwoSets.mpr ⟨fun a ha ↦ ?_, fun a ha hb ↦ ?_⟩, ?_⟩
    · rw [Multiset.mem_toFinset] at ha
      exact ⟨hL' a ha, (_root_.Nat.Partition.le_of_mem_parts ha).trans hN⟩
    · rw [Multiset.mem_toFinset] at ha hb
      have := mem_gapTwo.mp hg a ha (a + 1) ((Multiset.mem_erase_of_ne (by omega)).mpr hb)
      omega
    · rw [sum_eq_multiset_sum, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr (nodup_parts_of_mem_gapTwo hg), Multiset.map_id', p.parts_sum]
  · simp only [mem_filter] at hp hq
    have h' := congrArg Finset.val h
    simp only [Multiset.toFinset_val] at h'
    rw [Multiset.dedup_eq_self.mpr (nodup_parts_of_mem_gapTwo hp.1),
      Multiset.dedup_eq_self.mpr (nodup_parts_of_mem_gapTwo hq.1)] at h'
    exact _root_.Nat.Partition.ext h'
  · simp only [mem_filter, Finset.mem_gapTwoSets] at hS
    obtain ⟨⟨h1, h2⟩, h3⟩ := hS
    refine ⟨⟨S.val, fun {i} hi ↦ by have := (h1 i hi).1; omega,
      by rw [← h3, sum_eq_multiset_sum, Multiset.map_id']⟩, ?_, val_toFinset S⟩
    refine mem_filter.mpr ⟨mem_gapTwo.mpr fun a ha b hb ↦ ?_, fun i hi ↦ (h1 i hi).1⟩
    obtain ⟨hba, hb⟩ := (Multiset.Nodup.mem_erase_iff S.nodup).mp hb
    have hab : b ≠ a + 1 := fun e ↦ h2 a ha (e ▸ hb)
    have hba' : a ≠ b + 1 := fun e ↦ h2 b hb (e ▸ ha)
    omega

variable (R : Type*) [CommRing R]

/-- **Generating function of the gap-two partitions.** For `c ≤ 1`, the number of partitions of
`n` into parts that differ pairwise by at least `2` and are all at least `c + 1` is the
coefficient of `qⁿ` in `∑ₖ q^{k² + c k} / (q; q)ₖ`; the sum may be truncated at `k = n`. -/
theorem card_gapTwo_eq_coeff {c : ℕ} (hc : c ≤ 1) (n : ℕ) :
    (#{p ∈ gapTwo n | ∀ i ∈ p.parts, c + 1 ≤ i} : R) =
      coeff n (∑ k ∈ range (n + 1),
        X ^ (k ^ 2 + c * k) * Ring.inverse (qPochhammer (X : R⟦X⟧) X k)) := by
  rw [card_gapTwo_filter_eq_card_gapTwoSets (N := 3 * n + 1) (by omega) (by omega)]
  have h1 : coeff n (∑ S ∈ Finset.gapTwoSets (c + 1) (3 * n + 1), (X : R⟦X⟧) ^ (∑ a ∈ S, a)) =
      #{S ∈ Finset.gapTwoSets (c + 1) (3 * n + 1) | ∑ a ∈ S, a = n} := by
    simp only [map_sum, coeff_X_pow, sum_boole, eq_comm]
  rw [← h1, sum_gapTwoSets_eq_schurPolynomial _ hc]
  refine COMB.PowerSeries.coeff_eq_of_mk_eq ?_ (Nat.lt_succ_self n)
  set π := Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ (n + 1)})
  have hU (j : ℕ) : IsUnit (qPochhammer (X : R⟦X⟧) X j) :=
    COMB.PowerSeries.isUnit_qPochhammer (constantCoeff_X (R := R)) X j
  rw [schurPolynomial, show 3 * n + 1 + 1 = n + 1 + (2 * n + 1) by omega, sum_range_add, map_add,
    map_sum, map_sum]
  refine (add_eq_left.mpr (sum_eq_zero fun i _ ↦ ?_)).trans ?_
  · rw [map_mul, COMB.PowerSeries.mk_X_pow_eq_zero (by nlinarith), zero_mul]
  rw [map_sum, show n + 1 + (2 * n + 1) = 3 * n + 1 + 1 by omega]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  have h := COMB.PowerSeries.mk_eq_mk_iff_dvd.mpr
    (dvd_qPochhammer_mul_aeval_gaussianBinomial_int_sub_one (X : R⟦X⟧)
      (n := 3 * n + 1 + 1 - c - k) (k := k) (by omega) (hU _)
    (pow_dvd_pow (X : R⟦X⟧) (show n + 1 ≤ 3 * n + 1 + 1 - c - k - k + 1 by omega)))
  rw [map_mul, map_one] at h
  have hinv : π (Ring.inverse (qPochhammer X X k)) * π (qPochhammer X X k) = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel _ (hU k), map_one]
  rw [map_mul, map_mul, ← left_inv_eq_right_inv hinv h]

end Nat.Partition

end COMB
