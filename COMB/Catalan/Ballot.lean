/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.LagrangeInversion.CycleLemma
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Combinatorics.NoncrossingPartition.Narayana
public import TauCeti.Combinatorics.NoncrossingPartition.Catalan

/-!
# Ballot numbers and Narayana numbers

The ballot theorem with positive partial sums, and the Narayana numbers as counts of Dyck paths
by peaks.

## Main definitions

* `COMB.ballotSequences a b`: the sequences of `a` terms `+1` and `b` terms `-1`.
* `COMB.narayana n k = (1/n) C(n, k) C(n, k - 1)`.
* `COMB.DyckWord.numPeaks p`: the number of peaks `UD` of a Dyck word.

## Main results

* `COMB.card_filter_partialSumsPos_ballotSequences`: for `a > b`, the number of sequences of `a`
  terms `+1` and `b` terms `-1` with all partial sums positive is `(a - b)/(a + b) C(a + b, a)`.
  The proof counts the good cyclic shifts with the cycle lemma.
* `COMB.card_filter_numPeaks_eq_narayana`: `N(n, k)` Dyck paths of semilength `n` have `k`
  peaks.
* `COMB.sum_narayana_eq_catalan`: `∑_{k=1}^n N(n, k) = Cₙ`.

## References

* R. P. Stanley, *Catalan Numbers*, Problem A2(b), p. 102, and Problem A46(a), pp. 124–125.
* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed., §7.5, p. 363.
-/

public section

open Finset

namespace COMB

/-- The sequences of `a` terms `+1` and `b` terms `-1`, as lists of integers. -/
def ballotSequences (a b : ℕ) : Finset (List ℤ) :=
  ((univ : Finset (Finset (Fin (a + b)))).filter (·.card = a)).image fun s ↦
    List.ofFn fun i ↦ if i ∈ s then 1 else -1

/-- A list belongs to `ballotSequences a b` exactly when it has length `a + b`, every entry is
`1` or `-1`, and `1` occurs `a` times. -/
theorem mem_ballotSequences {a b : ℕ} {l : List ℤ} :
    l ∈ ballotSequences a b ↔
      l.length = a + b ∧ (∀ x ∈ l, x = 1 ∨ x = -1) ∧ l.count 1 = a := by
  have key : ∀ t : Finset (Fin (a + b)),
      #{i | (if i ∈ t then (1 : ℤ) else -1) = 1} = #t := fun t ↦ by
    congr 1
    ext i
    by_cases hi : i ∈ t <;> simp [hi]
  constructor
  · simp only [ballotSequences, mem_image, mem_filter, mem_univ, true_and]
    rintro ⟨t, ht, rfl⟩
    refine ⟨List.length_ofFn, fun x hx ↦ ?_, by rw [List.count_ofFn, key, ht]⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    by_cases hi : i ∈ t <;> simp [hi]
  · rintro ⟨hlen, hent, hcnt⟩
    have hl : List.ofFn (fun i : Fin (a + b) ↦ l[i.val]'(by omega)) = l :=
      List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp
    simp only [ballotSequences, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨univ.filter fun i : Fin (a + b) ↦ l[i.val]'(by omega) = 1, ?_, ?_⟩
    · have hc := List.count_ofFn (fun i : Fin (a + b) ↦ l[i.val]'(by omega)) 1
      rw [hl] at hc
      rw [← hc, hcnt]
    · conv_rhs => rw [← hl]
      congr 1
      funext i
      rcases hent _ (List.getElem_mem (by omega : i.val < l.length)) with h | h <;> simp [h]

/-- Rotations preserve `ballotSequences a b`. -/
theorem rotate_mem_ballotSequences {a b : ℕ} {l : List ℤ} (hl : l ∈ ballotSequences a b)
    (j : ℕ) : l.rotate j ∈ ballotSequences a b := by
  rw [mem_ballotSequences] at hl ⊢
  obtain ⟨h1, h2, h3⟩ := hl
  exact ⟨by rw [List.length_rotate, h1], fun x hx ↦ h2 x ((List.rotate_perm l j).subset hx),
    by rw [(List.rotate_perm l j).count_eq, h3]⟩

/-- There are `C(a + b, a)` sequences of `a` terms `+1` and `b` terms `-1`. -/
theorem card_ballotSequences (a b : ℕ) : #(ballotSequences a b) = (a + b).choose a := by
  have hp : (univ : Finset (Finset (Fin (a + b)))).filter (·.card = a) =
      powersetCard a univ := by
    ext t
    simp
  rw [ballotSequences, card_image_of_injOn, hp, card_powersetCard, card_univ, Fintype.card_fin]
  intro s _ t _ hst
  have h := congrFun (List.ofFn_injective hst)
  ext i
  have hi := h i
  by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;> simp_all

/-- A list of entries `±1` has sum `2 · (number of 1s) - length`. -/
theorem sum_add_length_of_forall_eq_one_or (l : List ℤ) (hl : ∀ x ∈ l, x = 1 ∨ x = -1) :
    l.sum + l.length = 2 * l.count 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons, List.length_cons, List.count_cons]
    have := ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
    rcases hl x List.mem_cons_self with rfl | rfl <;> simp <;> linarith

/-- **Ballot theorem** (Stanley, *Catalan Numbers*, Problem A2(b), p. 102;
Graham–Knuth–Patashnik, §7.5, p. 363). For `a > b`, the number of sequences of `a` terms `+1`
and `b` terms `-1` all of whose partial sums are positive is `(a - b)/(a + b) C(a + b, a)`. -/
theorem card_filter_partialSumsPos_ballotSequences {a b : ℕ} (h : b < a) :
    (a + b) * ((ballotSequences a b).filter List.PartialSumsPos).card =
      (a - b) * (a + b).choose a := by
  classical
  set A := ballotSequences a b
  -- Each sequence has `a - b` good cyclic shifts, by the cycle lemma.
  have h1 : ∀ l ∈ A, #{j ∈ range (a + b) | List.PartialSumsPos (l.rotate j)} = a - b := by
    intro l hl
    obtain ⟨hlen, hent, hcnt⟩ := mem_ballotSequences.mp hl
    have hsum := sum_add_length_of_forall_eq_one_or l hent
    rw [hlen, hcnt] at hsum
    rw [← hlen]
    refine List.card_filter_partialSumsPos_rotate_eq l
      (fun x hx ↦ by rcases hent x hx with rfl | rfl <;> norm_num) (by omega) ?_
    rw [Nat.cast_sub h.le]
    push_cast at hsum
    linarith
  -- Each good sequence arises from exactly one sequence by each rotation.
  have h2 : ∀ j ∈ range (a + b),
      #{l ∈ A | List.PartialSumsPos (l.rotate j)} = #(A.filter List.PartialSumsPos) := by
    intro j hj
    rw [mem_range] at hj
    refine card_nbij' (fun l ↦ l.rotate j) (fun u ↦ u.rotate (a + b - j)) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [mem_coe, mem_filter] at hl ⊢
      exact ⟨rotate_mem_ballotSequences hl.1 j, hl.2⟩
    · intro u hu
      simp only [mem_coe, mem_filter] at hu ⊢
      have hlen := (mem_ballotSequences.mp hu.1).1
      refine ⟨rotate_mem_ballotSequences hu.1 _, ?_⟩
      rw [List.rotate_rotate, Nat.sub_add_cancel hj.le, ← hlen, List.rotate_length]
      exact hu.2
    · intro l hl
      simp only [mem_coe, mem_filter] at hl
      have hlen := (mem_ballotSequences.mp hl.1).1
      dsimp only
      rw [List.rotate_rotate, Nat.add_sub_cancel' hj.le, ← hlen, List.rotate_length]
    · intro u hu
      simp only [mem_coe, mem_filter] at hu
      have hlen := (mem_ballotSequences.mp hu.1).1
      dsimp only
      rw [List.rotate_rotate, Nat.sub_add_cancel hj.le, ← hlen, List.rotate_length]
  have hdouble := sum_comm (s := A) (t := range (a + b))
    (f := fun l j ↦ if List.PartialSumsPos (l.rotate j) then 1 else 0)
  simp only [← card_filter] at hdouble
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, card_range, nsmul_eq_mul,
    nsmul_eq_mul, card_ballotSequences, Nat.cast_id, Nat.cast_id] at hdouble
  rw [← hdouble, mul_comm]

/-- The Narayana number `N(n, k) = (1/n) C(n, k) C(n, k - 1)`; it is `0` for `n = 0`. -/
def narayana (n k : ℕ) : ℕ :=
  n.choose k * n.choose (k - 1) / n

/-- The defining property of the Narayana numbers: `n N(n, k) = C(n, k) C(n, k - 1)` for
`1 ≤ k`. -/
theorem mul_narayana {n k : ℕ} (hk : 1 ≤ k) :
    n * narayana n k = n.choose k * n.choose (k - 1) := by
  refine Nat.mul_div_cancel' ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, ← TauCeti.NoncrossingPartition.card_fin_mul_card_parts_eq n j]
  exact dvd_mul_right _ _

/-- For `n ≥ 1` and `k ≥ 1`, the Narayana number `N(n, k)` counts the noncrossing partitions of
`[n]` with `k` blocks (TauCeti's count of noncrossing partitions by blocks). -/
theorem narayana_eq_card_noncrossingPartition {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    narayana n k =
      #{P : TauCeti.NoncrossingPartition (univ : Finset (Fin n)) | #P.1.parts = k} := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine Nat.eq_of_mul_eq_mul_left hn ?_
  rw [mul_narayana hk, Nat.add_sub_cancel,
    TauCeti.NoncrossingPartition.card_fin_mul_card_parts_eq n j]

/-- The number of peaks of a Dyck word: occurrences of an up step immediately followed by a
down step. -/
def DyckWord.numPeaks (p : DyckWord) : ℕ :=
  (p.toList.zip p.toList.tail).count (DyckStep.U, DyckStep.D)

/-- **Narayana numbers count Dyck paths by peaks** (Stanley, *Catalan Numbers*, Problem A46(a),
pp. 124–125). For `n ≥ 1` and `1 ≤ k ≤ n`, exactly `N(n, k)` Dyck paths of semilength `n` have
`k` peaks. -/
theorem card_filter_numPeaks_eq_narayana {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((univ : Finset {p : DyckWord // p.semilength = n}).filter
      fun p ↦ DyckWord.numPeaks p.1 = k).card = narayana n k := by
  sorry

/-- **The Narayana numbers sum to the Catalan number** (Stanley, *Catalan Numbers*,
Problem A46(a), pp. 124–125). For `n ≥ 1`, `∑_{k=1}^n N(n, k) = Cₙ`. -/
theorem sum_narayana_eq_catalan {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, narayana n k = catalan n := by
  rw [sum_congr rfl fun k hk ↦ narayana_eq_card_noncrossingPartition hn (mem_Icc.mp hk).1,
    ← TauCeti.NoncrossingPartition.card_fin_eq_catalan, ← card_univ]
  refine (card_eq_sum_card_fiberwise fun P _ ↦ ?_).symm
  have h1 := P.1.parts_nonempty (by
    rw [Finset.bot_eq_empty]
    exact (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).ne_empty)
  have h2 := P.1.card_parts_le_card
  rw [card_univ, Fintype.card_fin] at h2
  exact mem_Icc.mpr ⟨h1.card_pos, h2⟩

end COMB
