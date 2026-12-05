/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.List.Rotate
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.GetD

/-!
# The cycle lemma

Let `a₁, …, aₘ` be integers with sum `k ≥ 1`. A cyclic shift `(aⱼ, …, aₘ, a₁, …, aⱼ₋₁)` is *good*
if all of its partial sums are positive. The cycle lemma (Raney) states:

* if the sum is `1`, exactly one of the `m` cyclic shifts is good;
* if every `aᵢ ≤ 1` and the sum is `k ≥ 1`, exactly `k` of the cyclic shifts are good.

Cyclic shifts are counted by their starting position `j ∈ {0, …, m - 1}` (Mathlib's
`List.rotate`).

The proof extends the partial sums `S` periodically, `S (n + m) = S n + k`, and considers the
running minimum `R t = min {S (t + i) | i < m}` over a window of length `m`. Then
`R t = min (S t) (R (t + 1))`, the shift at `j` is good exactly when `R j < R (j + 1)`, and
`∑_{j < m} (R (j + 1) - R j) = R m - R 0 = k` telescopes. If the steps of `S` are at most `1`,
each increment is `0` or `1`, which gives `k` good shifts; if `k = 1`, there is exactly one
positive increment.

## Main results

* `COMB.List.card_filter_partialSumsPos_rotate_eq_one`: the cycle lemma for sum `1`.
* `COMB.List.card_filter_partialSumsPos_rotate_eq`: the generalized cycle lemma.

## References

* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed., §7.5, p. 360,
  with the generalized lemma on p. 363.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Lemma 5.3.7, p. 33.
* I. M. Gessel, *Lagrange inversion*, J. Combin. Theory Ser. A 144 (2016), Lemma 4.5.2, p. 244.
-/

public section

open Finset

namespace COMB

section Periodic

/-- The minimum of `S` over the window `t, t + 1, …, t + m - 1`. -/
noncomputable def windowMin (S : ℕ → ℤ) {m : ℕ} (hm : 0 < m) (t : ℕ) : ℤ :=
  ((range m).image fun i ↦ S (t + i)).min' ((nonempty_range_iff.mpr hm.ne').image _)

variable {S : ℕ → ℤ} {m : ℕ} (hm : 0 < m)

/-- The window minimum is at most every value in the window. -/
theorem windowMin_le (t : ℕ) {i : ℕ} (hi : i < m) : windowMin S hm t ≤ S (t + i) :=
  min'_le _ _ (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)

/-- The window minimum is attained in the window. -/
theorem exists_windowMin_eq (t : ℕ) : ∃ i < m, windowMin S hm t = S (t + i) := by
  obtain ⟨i, hi, h⟩ := mem_image.mp (min'_mem ((range m).image fun i ↦ S (t + i))
    ((nonempty_range_iff.mpr hm.ne').image _))
  exact ⟨i, mem_range.mp hi, h.symm⟩

variable {c : ℤ} (hS : ∀ n, S (n + m) = S n + c)
include hm hS

/-- If `S (n + m) = S n + c` with `c ≥ 0`, the window minimum satisfies
`R t = min (S t) (R (t + 1))`. -/
theorem windowMin_eq_min (hc : 0 ≤ c) (t : ℕ) :
    windowMin S hm t = min (S t) (windowMin S hm (t + 1)) := by
  have h0 : windowMin S hm t ≤ S t := by simpa using windowMin_le hm t hm
  refine le_antisymm (le_min h0 ?_) ?_
  · obtain ⟨i, hi, h⟩ := exists_windowMin_eq hm (t + 1)
    rw [h]
    rcases Nat.lt_or_ge (i + 1) m with h' | h'
    · simpa [add_assoc, add_comm 1 i] using windowMin_le hm t h'
    · obtain rfl : i + 1 = m := by omega
      rw [add_assoc, add_comm 1 i, hS]
      linarith
  · obtain ⟨i, hi, h⟩ := exists_windowMin_eq hm t
    rw [h]
    rcases i with _ | i
    · exact min_le_left _ _
    · refine (min_le_right _ _).trans ?_
      simpa [add_assoc, add_comm 1 i] using windowMin_le hm (t + 1) (i := i) (by omega)

/-- If `S (n + m) = S n + c`, the window minimum also increases by `c` over a period. -/
theorem windowMin_add_period (t : ℕ) : windowMin S hm (t + m) = windowMin S hm t + c := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi, h⟩ := exists_windowMin_eq hm t
    rw [h, ← hS, add_right_comm]
    exact windowMin_le (S := S) hm (t + m) hi
  · obtain ⟨i, hi, h⟩ := exists_windowMin_eq hm (t + m)
    rw [h, add_right_comm, hS]
    linarith [windowMin_le (S := S) hm t hi]

omit hS in
/-- The values of `S` after `j` within one period all exceed `S j` exactly when `S j` is below
the window minimum starting at `j + 1`. -/
theorem forall_lt_iff_lt_windowMin (j : ℕ) :
    (∀ i < m, S j < S (j + i + 1)) ↔ S j < windowMin S hm (j + 1) := by
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := exists_windowMin_eq hm (j + 1)
    rw [he, add_right_comm]
    exact h i hi
  · intro h i hi
    have := windowMin_le (S := S) hm (j + 1) hi
    rw [add_right_comm] at this
    exact h.trans_le this

omit hS in
/-- The window minimum increases at `j` only where `S j` is below the next window minimum. -/
theorem windowMin_succ_sub (hS : ∀ n, S (n + m) = S n + c) (hc : 0 ≤ c) (j : ℕ) :
    windowMin S hm (j + 1) - windowMin S hm j =
      if S j < windowMin S hm (j + 1) then windowMin S hm (j + 1) - S j else 0 := by
  rw [windowMin_eq_min hm hS hc j]
  split_ifs with h
  · rw [min_eq_left h.le]
  · rw [min_eq_right (not_lt.mp h), sub_self]

/-- The increments of the window minimum over one period add up to `c`. -/
theorem sum_windowMin_succ_sub :
    ∑ j ∈ range m, (windowMin S hm (j + 1) - windowMin S hm j) = c := by
  have h := windowMin_add_period hm hS 0
  rw [zero_add] at h
  rw [sum_range_sub (windowMin S hm), h, add_sub_cancel_left]

/-- **Cycle lemma for periodic sequences, general form.** Let `S : ℕ → ℤ` satisfy
`S (n + m) = S n + c` with `m ≥ 1` and `c ≥ 1`. Then the number of `j < m` with
`S j < S (j + i + 1)` for all `i < m` is at least `1` and at most `c`. -/
theorem one_le_card_filter_and_le (hc : 0 < c) :
    1 ≤ ((range m).filter fun j ↦ ∀ i < m, S j < S (j + i + 1)).card ∧
      (((range m).filter fun j ↦ ∀ i < m, S j < S (j + i + 1)).card : ℤ) ≤ c := by
  have hd := sum_windowMin_succ_sub hm hS
  simp_rw [windowMin_succ_sub hm hS hc.le] at hd
  constructor
  · rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, filter_eq_empty_iff]
    intro h
    refine absurd hd (ne_of_lt (lt_of_eq_of_lt (sum_eq_zero fun j hj ↦ ?_) hc))
    simp [(not_congr (forall_lt_iff_lt_windowMin hm j)).mp (h hj)]
  · rw [← hd, card_filter, Nat.cast_sum]
    refine sum_le_sum fun j _ ↦ ?_
    split_ifs with h1 h2 h2
    · simp only [Nat.cast_one]
      linarith [(forall_lt_iff_lt_windowMin hm j).mp h1]
    · exact absurd ((forall_lt_iff_lt_windowMin hm j).mp h1) h2
    · exact absurd ((forall_lt_iff_lt_windowMin hm j).mpr h2) h1
    · simp

/-- **Cycle lemma for periodic sequences with steps at most one.** Let `S : ℕ → ℤ` satisfy
`S (n + m) = S n + c` with `m ≥ 1`, `c ≥ 1`, and `S (n + 1) ≤ S n + 1`. Then exactly `c` of the
indices `j < m` satisfy `S j < S (j + i + 1)` for all `i < m`. -/
theorem card_filter_eq_of_step_le (hc : 0 < c) (hstep : ∀ n, S (n + 1) ≤ S n + 1) :
    (((range m).filter fun j ↦ ∀ i < m, S j < S (j + i + 1)).card : ℤ) = c := by
  have hd := sum_windowMin_succ_sub hm hS
  simp_rw [windowMin_succ_sub hm hS hc.le] at hd
  rw [← hd, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs with h1 h2 h2
  · have h3 := (forall_lt_iff_lt_windowMin hm j).mp h1
    have h4 : windowMin S hm (j + 1) ≤ S (j + 1) := by simpa using windowMin_le hm (j + 1) hm
    have := hstep j
    simp only [Nat.cast_one]
    linarith
  · exact absurd ((forall_lt_iff_lt_windowMin hm j).mp h1) h2
  · exact absurd ((forall_lt_iff_lt_windowMin hm j).mpr h2) h1
  · simp

end Periodic

namespace List

/-- A list of integers has *positive partial sums* if the sum of each of its nonempty initial
segments is positive. -/
def PartialSumsPos (l : List ℤ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ l.length → 0 < (l.take i).sum

/-- Unfolding lemma for `PartialSumsPos`. -/
theorem partialSumsPos_iff (l : List ℤ) :
    PartialSumsPos l ↔ ∀ i, 1 ≤ i → i ≤ l.length → 0 < (l.take i).sum :=
  Iff.rfl

/-- Positivity of all partial sums is decidable. -/
instance (l : List ℤ) : Decidable (PartialSumsPos l) :=
  decidable_of_iff _ (partialSumsPos_iff l).symm

/-- The partial sums of the periodic extension of a list: the sum of the first `n` terms of
`l ++ l ++ l ++ ⋯`. -/
def cyclicPartialSum (l : List ℤ) (n : ℕ) : ℤ :=
  ∑ t ∈ range n, l.getD (t % l.length) 0

/-- The partial sums of a cyclic shift of `l` are differences of cyclic partial sums of `l`. -/
theorem sum_take_rotate (l : List ℤ) (j : ℕ) {i : ℕ} (hi : i ≤ l.length) :
    ((l.rotate j).take i).sum = cyclicPartialSum l (j + i) - cyclicPartialSum l j := by
  rw [cyclicPartialSum, cyclicPartialSum, sum_range_add, add_sub_cancel_left]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.sum_take_succ _ _ (by simpa using hi), ih (by omega), sum_range_succ,
      List.getElem_rotate, List.getD_eq_getElem (hn := Nat.mod_lt _ (by omega)), add_comm i j]

/-- The cyclic partial sums increase by the sum of `l` over each period. -/
theorem cyclicPartialSum_add_length (l : List ℤ) (n : ℕ) :
    cyclicPartialSum l (n + l.length) = cyclicPartialSum l n + l.sum := by
  have h := sum_take_rotate l 0 le_rfl
  have h0 : cyclicPartialSum l 0 = 0 := by simp [cyclicPartialSum]
  rw [List.rotate_zero, List.take_length, zero_add, h0, sub_zero, cyclicPartialSum] at h
  rw [add_comm n, cyclicPartialSum, sum_range_add, ← h, add_comm, cyclicPartialSum]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Nat.add_mod_left]

/-- A cyclic shift of `l` has positive partial sums exactly when the cyclic partial sums after
its starting point exceed the starting value for one period. -/
theorem partialSumsPos_rotate_iff (l : List ℤ) (j : ℕ) :
    PartialSumsPos (l.rotate j) ↔
      ∀ i < l.length, cyclicPartialSum l j < cyclicPartialSum l (j + i + 1) := by
  rw [partialSumsPos_iff, List.length_rotate]
  constructor
  · intro h i hi
    have := h (i + 1) (by omega) hi
    rw [sum_take_rotate l j hi, sub_pos] at this
    simpa only [Nat.succ_eq_add_one, add_assoc] using this
  · intro h i hi1 hi2
    rw [sum_take_rotate l j hi2, sub_pos]
    have := h (i - 1) (by omega)
    rwa [show j + (i - 1) + 1 = j + i by omega] at this

/-- The cyclic shifts with positive partial sums, in terms of the cyclic partial sums. -/
theorem filter_partialSumsPos_rotate (l : List ℤ) :
    (range l.length).filter (fun j ↦ PartialSumsPos (l.rotate j)) =
      (range l.length).filter fun j ↦
        ∀ i < l.length, cyclicPartialSum l j < cyclicPartialSum l (j + i + 1) :=
  filter_congr fun j _ ↦ partialSumsPos_rotate_iff l j

/-- **Cycle lemma** (Graham–Knuth–Patashnik, §7.5, p. 360). If a list of integers has sum `1`,
exactly one of its cyclic shifts has all partial sums positive. -/
theorem card_filter_partialSumsPos_rotate_eq_one (l : List ℤ) (h : l.sum = 1) :
    ((range l.length).filter fun j ↦ PartialSumsPos (l.rotate j)).card = 1 := by
  have hm : 0 < l.length := List.length_pos_iff.mpr (by rintro rfl; simp at h)
  have hS : ∀ n, cyclicPartialSum l (n + l.length) = cyclicPartialSum l n + 1 := fun n ↦ by
    rw [cyclicPartialSum_add_length, h]
  obtain ⟨h1, h2⟩ := one_le_card_filter_and_le hm hS one_pos
  rw [filter_partialSumsPos_rotate]
  omega

/-- **Generalized cycle lemma** (Graham–Knuth–Patashnik, p. 363; Stanley EC2, Lemma 5.3.7,
p. 33). If every entry of a list of integers is at most `1` and the sum is `k ≥ 1`, exactly `k`
of its cyclic shifts have all partial sums positive. -/
theorem card_filter_partialSumsPos_rotate_eq (l : List ℤ) (hl : ∀ a ∈ l, a ≤ 1) {k : ℕ}
    (hk : 1 ≤ k) (h : l.sum = k) :
    ((range l.length).filter fun j ↦ PartialSumsPos (l.rotate j)).card = k := by
  have hm : 0 < l.length := List.length_pos_iff.mpr (by rintro rfl; simp at h; omega)
  have hS : ∀ n, cyclicPartialSum l (n + l.length) = cyclicPartialSum l n + k := fun n ↦ by
    rw [cyclicPartialSum_add_length, h]
  have hstep : ∀ n, cyclicPartialSum l (n + 1) ≤ cyclicPartialSum l n + 1 := fun n ↦ by
    rw [cyclicPartialSum, sum_range_succ, ← cyclicPartialSum,
      List.getD_eq_getElem (hn := Nat.mod_lt _ hm)]
    linarith [hl _ (List.getElem_mem (Nat.mod_lt n hm))]
  have := card_filter_eq_of_step_le hm hS (by exact_mod_cast hk) hstep
  rw [filter_partialSumsPos_rotate]
  exact_mod_cast this

end List

end COMB
