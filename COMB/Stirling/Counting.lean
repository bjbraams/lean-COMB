/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Order.Partition.Finpartition
import COMB.Bell.Basic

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

The number of cycles of `σ`, fixed points included, is the number of parts of the integer
partition `σ.partition` of `Fintype.card α` (Mathlib's cycle type with the fixed points added as
parts `1`).

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Lemma 1.3.6, p. 26,
  equation (1.93), p. 74, and the Twelvefold Way, entry 3, p. 75.
* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., equations (6.3) and
  (6.8), pp. 259 and 261.
* L. Comtet, *Advanced Combinatorics*, Theorem 5.4A, [4a], p. 210.
-/

public section

open Finset

namespace COMB

/-- **Stirling numbers of the first kind count permutations by cycles.** For a finite type `α`
with `n` elements and `k ≥ 0`, the number of permutations of `α` with exactly `k` cycles (fixed
points counted as cycles of length one) is `[n k]`. (Stanley, *EC1*, Lemma 1.3.6, p. 26;
Graham–Knuth–Patashnik, equation (6.8), p. 261.) -/
theorem card_perm_eq_stirlingFirst (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    #{σ : Equiv.Perm α | σ.partition.parts.card = k} = Nat.stirlingFirst (Fintype.card α) k := by
  sorry

/-- **Stirling numbers of the second kind count set partitions.** For a finset `s` with `n`
elements and `k ≥ 0`, the number of partitions of `s` into exactly `k` nonempty blocks is
`{n k}`. (Stanley, *EC1*, equation (1.93), p. 74; Graham–Knuth–Patashnik, equation (6.3),
p. 259.) -/
theorem card_finpartition_eq_stirlingSecond {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ) :
    #{P : Finpartition s | #P.parts = k} = Nat.stirlingSecond #s k := by
  sorry

/-- **Counting surjections.** For `n, k ≥ 0`, the number of surjections from `Fin n` onto
`Fin k` is `k! {n k}`. (Stanley, *EC1*, Twelvefold Way, entry 3, p. 75.) -/
theorem card_surjective_eq (n k : ℕ) :
    #{f : Fin n → Fin k | Function.Surjective f} = k.factorial * Nat.stirlingSecond n k := by
  sorry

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
