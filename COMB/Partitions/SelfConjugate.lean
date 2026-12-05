/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.RingTheory.PowerSeries.PiTopology

import Mathlib.Combinatorics.Enumerative.Partition.GenFun

/-!
# Self-conjugate partitions

A partition is self-conjugate when its Young diagram is symmetric about the diagonal. The
number of self-conjugate partitions of `n` equals the number of partitions of `n` into distinct
odd parts (fold each diagonal hook into a single odd part), and their generating function is
`∏_{i ≥ 1} (1 + q^{2i-1})`.

## Main definitions

* `COMB.Nat.Partition.selfConjugates n`: the self-conjugate partitions of `n`.

## Main results

* `COMB.Nat.Partition.card_selfConjugates_eq_card_oddDistincts`: self-conjugate partitions are
  equinumerous with partitions into distinct odd parts.
* `COMB.Nat.Partition.hasProd_oddDistincts`: the partitions into distinct odd parts have
  generating function `∏_{i ≥ 0} (1 + q^{2i+1})`.
* `COMB.Nat.Partition.hasProd_selfConjugates`: their generating function is
  `∏_{i ≥ 0} (1 + q^{2i+1})`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Proposition 1.8.4, p. 63.
* Ch. A. Charalambides, *Enumerative Combinatorics*, Theorem 10.8, p. 387.
-/

public section

open Finset _root_.PowerSeries
open scoped PowerSeries.WithPiTopology

namespace COMB

namespace Nat.Partition

/-- The self-conjugate partitions of `n`: those equal to their conjugate. -/
def selfConjugates (n : ℕ) : Finset n.Partition :=
  {p | p.conjugate = p}

theorem mem_selfConjugates {n : ℕ} {p : n.Partition} :
    p ∈ selfConjugates n ↔ p.conjugate = p := by
  simp [selfConjugates]

/-- **Self-conjugate partitions.** The number of self-conjugate partitions of `n` equals the
number of partitions of `n` into distinct odd parts. -/
theorem card_selfConjugates_eq_card_oddDistincts (n : ℕ) :
    #(selfConjugates n) = #(_root_.Nat.Partition.oddDistincts n) := by
  sorry

/-- The generating function of the partitions into distinct odd parts: over a commutative
semiring with a Hausdorff topology,
`∑ₙ #{partitions of n into distinct odd parts} qⁿ = ∏_{i ≥ 0} (1 + q^{2i+1})` in `R⟦q⟧`. -/
theorem hasProd_oddDistincts (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R] :
    HasProd (fun i : ℕ ↦ (1 + X ^ (2 * i + 1) : R⟦X⟧))
      (mk fun n ↦ (#(_root_.Nat.Partition.oddDistincts n) : R)) := by
  let f : ℕ → ℕ → R := fun i c ↦ if ¬ Even i ∧ c = 1 then 1 else 0
  have h := _root_.Nat.Partition.hasProd_genFun f
  have hF (i : ℕ) : (1 + ∑' j : ℕ, f (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1)) : R⟦X⟧) =
      if ¬ Even (i + 1) then 1 + X ^ (i + 1) else 1 := by
    rw [tsum_eq_single 0 fun j hj ↦ by simp [f, hj]]
    split_ifs with hi
    · simp [f, Nat.not_odd_iff_even.mpr hi]
    · simp [f, Nat.not_even_iff_odd.mp hi]
  simp_rw [hF] at h
  have hg : Function.Injective fun i : ℕ ↦ 2 * i := fun a b hab ↦ by simpa using hab
  rw [← hg.hasProd_iff fun x hx ↦ ?_] at h
  · convert h using 1
    · ext1 i
      simp
    · refine _root_.PowerSeries.ext fun n ↦ ?_
      rw [coeff_mk, _root_.Nat.Partition.coeff_genFun]
      simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply, f,
        prod_boole, sum_boole]
      congr 2
      ext p
      simp only [_root_.Nat.Partition.oddDistincts, _root_.Nat.Partition.odds,
        _root_.Nat.Partition.distincts, _root_.Nat.Partition.restricted, mem_inter, mem_filter,
        mem_univ, true_and, Multiset.mem_toFinset, Multiset.nodup_iff_count_le_one]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        exact ⟨h1 i hi, le_antisymm (h2 i) (Multiset.one_le_count_iff_mem.mpr hi)⟩
      · intro hp
        exact ⟨fun i hi ↦ (hp i hi).1, fun i ↦ by
          by_cases hi : i ∈ p.parts
          · exact (hp i hi).2.le
          · rw [Multiset.count_eq_zero.mpr hi]
            exact zero_le_one⟩
  · have : ¬ Even (x + 1) → x ∈ Set.range fun i : ℕ ↦ 2 * i := fun hx' ↦ by
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hx'
      exact ⟨k, by beta_reduce; omega⟩
    simp only [ite_eq_right_iff]
    exact fun h' ↦ absurd (this h') hx

/-- The generating function of the self-conjugate partitions: over a commutative semiring with
a Hausdorff topology, `∑ₙ #{self-conjugate partitions of n} qⁿ = ∏_{i ≥ 0} (1 + q^{2i+1})` in
`R⟦q⟧`. -/
theorem hasProd_selfConjugates (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R] :
    HasProd (fun i : ℕ ↦ (1 + X ^ (2 * i + 1) : R⟦X⟧))
      (mk fun n ↦ (#(selfConjugates n) : R)) := by
  simpa only [card_selfConjugates_eq_card_oddDistincts] using hasProd_oddDistincts R

end Nat.Partition

end COMB
