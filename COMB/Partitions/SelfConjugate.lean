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

The bijection goes through Frobenius coordinates: a symmetric Young diagram is determined by the
arm lengths `t` of its diagonal hooks, a finite set `T` of naturals, and the hook with arm `t`
has `2t + 1` cells. The diagram with arms `T` has the cell `(i, j)` exactly when
`min i j < #{t ∈ T | |i - j| ≤ t}`; removing its first row and column leaves the diagram with
arms `T` minus its largest element.

## Main definitions

* `COMB.Nat.Partition.selfConjugates n`: the self-conjugate partitions of `n`.
* `COMB.YoungDiagram.ofArms T`: the symmetric Young diagram with Frobenius coordinates `(T | T)`.
* `COMB.YoungDiagram.dropHook μ`: the Young diagram `μ` without its first row and column.
* `COMB.Nat.Partition.armSets n`: the finite sets `T` with `∑_{t ∈ T} (2t + 1) = n`.

## Main results

* `COMB.YoungDiagram.card_ofArms`: `ofArms T` has `∑_{t ∈ T} (2t + 1)` cells.
* `COMB.YoungDiagram.exists_ofArms_eq`: every symmetric Young diagram is some `ofArms T`.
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

namespace YoungDiagram

/-- The number `#{t ∈ T | e ≤ t}` of elements of a finite set `T` of naturals that are at
least `e`. -/
def armCount (T : Finset ℕ) (e : ℕ) : ℕ :=
  #{t ∈ T | e ≤ t}

/-- The defining formula of `armCount`: the number of elements of `T` that are at least
`e`. -/
theorem armCount_def (T : Finset ℕ) (e : ℕ) : armCount T e = #{t ∈ T | e ≤ t} := by
  rfl

/-- Lowering the threshold from `y` to `x` increases the count of elements of `T` above the
threshold by at most `y - x`. -/
theorem armCount_le_add (T : Finset ℕ) (x y : ℕ) : armCount T x ≤ armCount T y + (y - x) := by
  rw [armCount_def, armCount_def, ← Nat.card_Ico]
  calc #{t ∈ T | x ≤ t} ≤ #({t ∈ T | y ≤ t} ∪ Ico x y) := card_le_card fun t ht ↦ by
        simp only [mem_filter, mem_union, mem_Ico] at ht ⊢
        by_cases hy : y ≤ t
        · exact Or.inl ⟨ht.1, hy⟩
        · exact Or.inr ⟨ht.2, by omega⟩
    _ ≤ _ := card_union_le _ _

/-- If every element of `T` is below `e`, then no element of `T` is at least `e`. -/
theorem armCount_eq_zero {T : Finset ℕ} {e : ℕ} (h : ∀ t ∈ T, t < e) : armCount T e = 0 := by
  rw [armCount_def, card_eq_zero, filter_eq_empty_iff]
  exact fun t ht ↦ Nat.not_le.mpr (h t ht)

/-- Inserting a new element `t` into `T` raises the count of elements at least `e` by one
when `e ≤ t`, and leaves it unchanged otherwise. -/
theorem armCount_insert {T : Finset ℕ} {t : ℕ} (ht : t ∉ T) (e : ℕ) :
    armCount (insert t T) e = armCount T e + if e ≤ t then 1 else 0 := by
  rw [armCount_def, armCount_def, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [ht])]
  · rfl

/-- `armCount T e = armCount T (e + 1) + [e ∈ T]`. -/
theorem armCount_eq_armCount_succ_add (T : Finset ℕ) (e : ℕ) :
    armCount T e = armCount T (e + 1) + if e ∈ T then 1 else 0 := by
  rw [armCount_def, armCount_def]
  split_ifs with h
  · rw [← card_insert_of_notMem (s := {t ∈ T | e + 1 ≤ t}) (a := e) (by simp)]
    congr 1
    ext t
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨ht, het⟩
      rcases het.lt_or_eq with het | rfl
      · exact Or.inr ⟨ht, het⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨ht, het⟩)
      · exact ⟨h, le_rfl⟩
      · exact ⟨ht, by omega⟩
  · rw [add_zero]
    congr 1
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨ht, het⟩
      exact ⟨ht, Nat.succ_le_of_lt (lt_of_le_of_ne het fun h' ↦ h (h' ▸ ht))⟩
    · rintro ⟨ht, het⟩
      exact ⟨ht, by omega⟩

/-- The symmetric Young diagram with Frobenius coordinates `(T | T)`: its diagonal hooks have
arm and leg lengths the elements of `T`. A cell `(i, j)` belongs to it when
`min i j < #{t ∈ T | |i - j| ≤ t}`. -/
def ofArms (T : Finset ℕ) : _root_.YoungDiagram where
  cells := {c ∈ range (#T + T.sup id + 1) ×ˢ range (#T + T.sup id + 1) |
    min c.1 c.2 < armCount T (max c.1 c.2 - min c.1 c.2)}
  isLowerSet := by
    intro a b hba ha
    rw [mem_coe, mem_filter, mem_product, mem_range, mem_range] at ha ⊢
    obtain ⟨hb1, hb2⟩ := Prod.mk_le_mk.mp hba
    have := armCount_le_add T (max a.1 a.2 - min a.1 a.2) (max b.1 b.2 - min b.1 b.2)
    omega

/-- A cell `(i, j)` lies in the symmetric diagram with Frobenius coordinates `(T | T)`
exactly when `min i j` is less than the number of elements of `T` that are at least
`|i - j|`. -/
theorem mem_ofArms {T : Finset ℕ} {c : ℕ × ℕ} :
    c ∈ ofArms T ↔ min c.1 c.2 < armCount T (max c.1 c.2 - min c.1 c.2) := by
  rw [← _root_.YoungDiagram.mem_cells]
  simp only [ofArms, mem_filter, mem_product, mem_range]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  have h1 : armCount T (max c.1 c.2 - min c.1 c.2) ≤ #T := card_filter_le _ _
  obtain ⟨t, ht, hdt⟩ : ∃ t ∈ T, max c.1 c.2 - min c.1 c.2 ≤ t := by
    by_contra hne
    simp only [not_exists, not_and, not_le] at hne
    rw [armCount_eq_zero hne] at h
    omega
  have := le_sup (f := id) ht
  simp only [id] at this
  omega

/-- The diagram `ofArms T` is symmetric. -/
theorem transpose_ofArms (T : Finset ℕ) : (ofArms T).transpose = ofArms T :=
  SetLike.ext fun c ↦ by
    rw [_root_.YoungDiagram.mem_transpose, mem_ofArms, mem_ofArms, Prod.fst_swap,
      Prod.snd_swap, min_comm, max_comm]

/-- The cell `(i, i + e)` lies in the diagram with Frobenius coordinates `(T | T)` exactly
when `i` is less than the number of elements of `T` that are at least `e`. -/
theorem mem_ofArms_add {T : Finset ℕ} {i e : ℕ} : (i, i + e) ∈ ofArms T ↔ i < armCount T e := by
  rw [mem_ofArms]
  rw [show min i (i + e) = i by omega, show max i (i + e) - i = e by omega]

/-- The map `T ↦ ofArms T` is injective. -/
theorem ofArms_injective : Function.Injective ofArms := by
  intro T T' h
  have hc (e : ℕ) : armCount T e = armCount T' e :=
    eq_of_forall_lt_iff fun i ↦ by rw [← mem_ofArms_add, ← mem_ofArms_add, h]
  ext t
  have h1 := armCount_eq_armCount_succ_add T t
  have h2 := armCount_eq_armCount_succ_add T' t
  rw [hc, hc] at h1
  split_ifs at h1 h2 <;> simp_all

/-- Removing the first row and the first column of a Young diagram. -/
def dropHook (μ : _root_.YoungDiagram) : _root_.YoungDiagram where
  cells := {c ∈ μ.cells | 1 ≤ c.1 ∧ 1 ≤ c.2}.image fun c ↦ (c.1 - 1, c.2 - 1)
  isLowerSet := by
    intro a b hba ha
    rw [mem_coe, mem_image] at ha ⊢
    obtain ⟨c, hc, rfl⟩ := ha
    rw [mem_filter] at hc
    obtain ⟨h1, h2⟩ := Prod.mk_le_mk.mp hba
    refine ⟨(b.1 + 1, b.2 + 1), mem_filter.mpr ⟨μ.isLowerSet ?_ (mem_coe.mpr hc.1), by simp⟩,
      by simp⟩
    exact Prod.mk_le_mk.mpr ⟨by omega, by omega⟩

/-- A cell `(i, j)` lies in the diagram with its first row and column removed exactly when
`(i + 1, j + 1)` lies in the original diagram. -/
theorem mem_dropHook {μ : _root_.YoungDiagram} {i j : ℕ} :
    (i, j) ∈ dropHook μ ↔ (i + 1, j + 1) ∈ μ := by
  rw [← _root_.YoungDiagram.mem_cells]
  simp only [dropHook, mem_image, mem_filter, _root_.YoungDiagram.mem_cells, Prod.ext_iff]
  constructor
  · rintro ⟨c, ⟨hc, h1, h2⟩, he1, he2⟩
    rwa [show i + 1 = c.1 by omega, show j + 1 = c.2 by omega]
  · exact fun h ↦ ⟨(i + 1, j + 1), ⟨h, by simp, by simp⟩, by simp, by simp⟩

/-- The cells of `μ` split into those of its first row and column and those of `dropHook μ`. -/
theorem card_eq_card_row_union_col_add (μ : _root_.YoungDiagram) :
    μ.card = #(μ.row 0 ∪ μ.col 0) + (dropHook μ).card := by
  rw [_root_.YoungDiagram.card, _root_.YoungDiagram.card,
    ← card_filter_add_card_filter_not (p := fun c : ℕ × ℕ ↦ c.1 = 0 ∨ c.2 = 0)]
  congr 1
  · congr 1
    ext c
    simp only [mem_filter, mem_union, _root_.YoungDiagram.mem_row_iff,
      _root_.YoungDiagram.mem_col_iff, _root_.YoungDiagram.mem_cells]
    tauto
  · simp only [dropHook]
    rw [card_image_of_injOn]
    · congr 1
      exact filter_congr fun c _ ↦ by omega
    · intro c hc d hd h
      simp only [coe_filter, Set.mem_ofPred_eq, Prod.ext_iff] at hc hd h ⊢
      omega

/-- The first hook of a nonempty Young diagram, the union of its first row and first
column, has one cell fewer than the sum of the first row length and the first column length. -/
theorem card_row_union_col_add_one {μ : _root_.YoungDiagram} (h : (0, 0) ∈ μ) :
    #(μ.row 0 ∪ μ.col 0) + 1 = μ.rowLen 0 + μ.colLen 0 := by
  rw [_root_.YoungDiagram.rowLen_eq_card, _root_.YoungDiagram.colLen_eq_card,
    ← card_union_add_card_inter]
  congr 1
  refine (card_eq_one.mpr ⟨(0, 0), ?_⟩).symm
  ext c
  simp only [mem_inter, _root_.YoungDiagram.mem_row_iff, _root_.YoungDiagram.mem_col_iff,
    mem_singleton, Prod.ext_iff]
  constructor
  · rintro ⟨⟨_, h1⟩, _, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hc : c = (0, 0) := Prod.ext h1 h2
    exact ⟨⟨hc ▸ h, h1⟩, hc ▸ h, h2⟩

section Insert

variable {T : Finset ℕ} {t : ℕ}

/-- If `t` exceeds every element of `T`, the first row of the diagram with Frobenius
coordinates `(insert t T | insert t T)` consists of the cells `(0, j)` with `j ≤ t`. -/
theorem mem_ofArms_insert_zero_left (hT : ∀ s ∈ T, s < t) (j : ℕ) :
    (0, j) ∈ ofArms (insert t T) ↔ j ≤ t := by
  rw [mem_ofArms, show min (0, j).1 (0, j).2 = 0 from Nat.zero_min _,
    show max (0, j).1 (0, j).2 - 0 = j from by simp,
    armCount_insert fun h ↦ (hT t h).false]
  split_ifs with h
  · simp [h]
  · rw [armCount_eq_zero fun s hs ↦ by have := hT s hs; omega]
    simp [h]

/-- If `t` exceeds every element of `T`, removing the first row and column of the diagram
with Frobenius coordinates `(insert t T | insert t T)` leaves the diagram for `(T | T)`. -/
theorem dropHook_ofArms_insert (hT : ∀ s ∈ T, s < t) :
    dropHook (ofArms (insert t T)) = ofArms T := by
  refine SetLike.ext fun ⟨i, j⟩ ↦ ?_
  rw [mem_dropHook, mem_ofArms, mem_ofArms, armCount_insert fun h ↦ (hT t h).false]
  dsimp only
  rw [show max (i + 1) (j + 1) - min (i + 1) (j + 1) = max i j - min i j by omega]
  split_ifs with h
  · omega
  · rw [armCount_eq_zero fun s hs ↦ by have := hT s hs; omega]
    omega

/-- If `t` exceeds every element of `T`, the first row of the diagram with Frobenius
coordinates `(insert t T | insert t T)` has length `t + 1`. -/
theorem rowLen_ofArms_insert (hT : ∀ s ∈ T, s < t) : (ofArms (insert t T)).rowLen 0 = t + 1 :=
  eq_of_forall_lt_iff fun j ↦ by
    rw [← _root_.YoungDiagram.mem_iff_lt_rowLen, mem_ofArms_insert_zero_left hT,
      Nat.lt_succ_iff]

end Insert

/-- The number of cells of `ofArms T` is `∑_{t ∈ T} (2t + 1)`. -/
theorem card_ofArms (T : Finset ℕ) : (ofArms T).card = ∑ t ∈ T, (2 * t + 1) := by
  induction T using Finset.induction_on_max with
  | empty =>
    rw [sum_empty, _root_.YoungDiagram.card, card_eq_zero, eq_empty_iff_forall_notMem]
    intro c hc
    rw [_root_.YoungDiagram.mem_cells, mem_ofArms] at hc
    simp [armCount] at hc
  | insert t T hT ih =>
    have hT' : ∀ s ∈ T, s < t := hT
    have h0 : (0, 0) ∈ ofArms (insert t T) := (mem_ofArms_insert_zero_left hT' 0).mpr (by omega)
    have hcol : (ofArms (insert t T)).colLen 0 = t + 1 := by
      rw [← _root_.YoungDiagram.rowLen_transpose, transpose_ofArms, rowLen_ofArms_insert hT']
    have := card_row_union_col_add_one h0
    rw [rowLen_ofArms_insert hT', hcol] at this
    rw [card_eq_card_row_union_col_add, dropHook_ofArms_insert hT', ih,
      sum_insert fun h ↦ (hT' t h).false]
    omega

/-- Every symmetric Young diagram is `ofArms T` for some finite set `T`. -/
theorem exists_ofArms_eq (μ : _root_.YoungDiagram) (hμ : μ.transpose = μ) :
    ∃ T, ofArms T = μ := by
  induction h : μ.card using Nat.strong_induction_on generalizing μ with
  | _ n ih =>
  by_cases h0 : (0, 0) ∈ μ
  · have hsymm (i j : ℕ) : (i, j) ∈ μ ↔ (j, i) ∈ μ := by
      conv_lhs => rw [← hμ]
      rw [_root_.YoungDiagram.mem_transpose, Prod.swap_prod_mk]
    have hμ' : (dropHook μ).transpose = dropHook μ := SetLike.ext fun ⟨i, j⟩ ↦ by
      rw [_root_.YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_dropHook, mem_dropHook,
        hsymm]
    have hlt : (dropHook μ).card < n := by
      have h1 := card_eq_card_row_union_col_add μ
      have h2 : (0, 0) ∈ μ.row 0 ∪ μ.col 0 :=
        mem_union_left _ (_root_.YoungDiagram.mem_row_iff.mpr ⟨h0, rfl⟩)
      have h3 := card_pos.mpr ⟨_, h2⟩
      omega
    obtain ⟨T, hT⟩ := ih _ hlt (dropHook μ) hμ' rfl
    set t := μ.rowLen 0 - 1 with ht
    have hr : 0 < μ.rowLen 0 := _root_.YoungDiagram.mem_iff_lt_rowLen.mp h0
    have hTt : ∀ s ∈ T, s < t := by
      intro s hs
      have h1 : (0, 0 + s) ∈ ofArms T := mem_ofArms_add.mpr
        (Finset.card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, le_rfl⟩⟩)
      rw [hT, zero_add, mem_dropHook] at h1
      have h2 := _root_.YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le 1) le_rfl h1)
      omega
    refine ⟨insert t T, SetLike.ext fun ⟨i, j⟩ ↦ ?_⟩
    have hrow (j : ℕ) : (0, j) ∈ ofArms (insert t T) ↔ (0, j) ∈ μ := by
      rw [mem_ofArms_insert_zero_left hTt, _root_.YoungDiagram.mem_iff_lt_rowLen]
      omega
    rcases Nat.eq_zero_or_eq_succ_pred i with rfl | hi
    · exact hrow j
    rcases Nat.eq_zero_or_eq_succ_pred j with rfl | hj
    · rw [← transpose_ofArms, _root_.YoungDiagram.mem_transpose, Prod.swap_prod_mk, hrow,
        ← hsymm]
    rw [hi, hj, ← mem_dropHook, dropHook_ofArms_insert hTt, hT, mem_dropHook]
  · refine ⟨∅, SetLike.ext fun c ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩⟩
    · rw [mem_ofArms] at hc
      simp [armCount] at hc
    · exact absurd (μ.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) hc) h0

end YoungDiagram

namespace Nat.Partition

/-- The finite sets `T` of naturals with `∑_{t ∈ T} (2t + 1) = n`. -/
def armSets (n : ℕ) : Finset (Finset ℕ) :=
  {T ∈ (range (n + 1)).powerset | ∑ t ∈ T, (2 * t + 1) = n}

/-- A finite set `T` of naturals belongs to `armSets n` exactly when
`∑_{t ∈ T} (2t + 1) = n`. -/
theorem mem_armSets {n : ℕ} {T : Finset ℕ} : T ∈ armSets n ↔ ∑ t ∈ T, (2 * t + 1) = n := by
  rw [armSets, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h t ht
  have := single_le_sum (f := fun t ↦ 2 * t + 1) (fun _ _ ↦ Nat.zero_le _) ht
  rw [mem_range]
  omega


/-- The self-conjugate partitions of `n`: those equal to their conjugate. -/
def selfConjugates (n : ℕ) : Finset n.Partition :=
  {p | p.conjugate = p}

/-- A partition belongs to `selfConjugates n` exactly when it equals its conjugate. -/
theorem mem_selfConjugates {n : ℕ} {p : n.Partition} :
    p ∈ selfConjugates n ↔ p.conjugate = p := by
  simp [selfConjugates]

/-- The self-conjugate partitions of `n` correspond to the finite sets `T` of naturals with
`∑_{t ∈ T} (2t + 1) = n`, through the symmetric Young diagram with Frobenius coordinates
`(T | T)`. -/
theorem card_armSets_eq_card_selfConjugates (n : ℕ) : #(armSets n) = #(selfConjugates n) := by
  have hcard {T : Finset ℕ} (hT : T ∈ armSets n) : (YoungDiagram.ofArms T).card = n := by
    rw [YoungDiagram.card_ofArms, mem_armSets.mp hT]
  refine card_bij (fun T hT ↦ (YoungDiagram.ofArms T).toPartition (hcard hT)) ?_ ?_ ?_
  · intro T hT
    rw [mem_selfConjugates]
    simp only [_root_.Nat.Partition.conjugate, _root_.YoungDiagram.ofPartition_toPartition,
      YoungDiagram.transpose_ofArms]
  · intro T₁ h₁ T₂ h₂ h
    have h' := congrArg _root_.YoungDiagram.ofPartition h
    simp only [_root_.YoungDiagram.ofPartition_toPartition] at h'
    exact YoungDiagram.ofArms_injective h'
  · intro p hp
    rw [mem_selfConjugates] at hp
    have hμ :
        (_root_.YoungDiagram.ofPartition p).transpose = _root_.YoungDiagram.ofPartition p := by
      conv_rhs => rw [← hp]
      simp only [_root_.Nat.Partition.conjugate, _root_.YoungDiagram.ofPartition_toPartition]
    obtain ⟨T, hT⟩ := YoungDiagram.exists_ofArms_eq _ hμ
    have hTn : T ∈ armSets n := by
      rw [mem_armSets, ← YoungDiagram.card_ofArms, hT, _root_.YoungDiagram.card_ofPartition]
    refine ⟨T, hTn, _root_.Nat.Partition.ext ?_⟩
    simp only [_root_.YoungDiagram.toPartition, hT,
      _root_.YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

/-- The partitions of `n` into distinct odd parts correspond to the finite sets `T` of naturals
with `∑_{t ∈ T} (2t + 1) = n`, through `T ↦ {2t + 1 | t ∈ T}`. -/
theorem card_armSets_eq_card_oddDistincts (n : ℕ) :
    #(armSets n) = #(_root_.Nat.Partition.oddDistincts n) := by
  have hinj : Function.Injective fun t : ℕ ↦ 2 * t + 1 := fun a b h ↦ by simp at h; omega
  refine card_bij (fun T hT ↦ ⟨T.val.map (2 * · + 1), by
    intro i hi
    obtain ⟨t, -, rfl⟩ := Multiset.mem_map.mp hi
    omega, by
    rw [← mem_armSets.mp hT, sum_eq_multiset_sum]⟩) ?_ ?_ ?_
  · intro T hT
    simp only [_root_.Nat.Partition.oddDistincts, _root_.Nat.Partition.odds,
      _root_.Nat.Partition.distincts, _root_.Nat.Partition.restricted, mem_inter, mem_filter,
      mem_univ, true_and]
    refine ⟨fun i hi ↦ ?_, T.nodup.map hinj⟩
    obtain ⟨t, -, rfl⟩ := Multiset.mem_map.mp hi
    simp
  · intro T₁ h₁ T₂ h₂ h
    exact Finset.val_injective (Multiset.map_injective hinj
      (congrArg _root_.Nat.Partition.parts h))
  · intro p hp
    simp only [_root_.Nat.Partition.oddDistincts, _root_.Nat.Partition.odds,
      _root_.Nat.Partition.distincts, _root_.Nat.Partition.restricted, mem_inter, mem_filter,
      mem_univ, true_and] at hp
    have hodd (x : ℕ) (hx : x ∈ p.parts) : x % 2 = 1 :=
      Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hp.1 x hx))
    let T : Finset ℕ := ⟨p.parts.map (· / 2), hp.2.map_on fun x hx y hy h ↦ by
      have := hodd x hx; have := hodd y hy; omega⟩
    have hmap : T.val.map (2 * · + 1) = p.parts := by
      simp only [T, Multiset.map_map, Function.comp_def]
      conv_rhs => rw [← Multiset.map_id p.parts]
      exact Multiset.map_congr rfl fun x hx ↦ by have := hodd x hx; rw [id]; omega
    have hTn : T ∈ armSets n := by
      rw [mem_armSets, sum_eq_multiset_sum, hmap, p.parts_sum]
    exact ⟨T, hTn, _root_.Nat.Partition.ext hmap⟩

/-- **Self-conjugate partitions.** The number of self-conjugate partitions of `n` equals the
number of partitions of `n` into distinct odd parts. -/
theorem card_selfConjugates_eq_card_oddDistincts (n : ℕ) :
    #(selfConjugates n) = #(_root_.Nat.Partition.oddDistincts n) := by
  rw [← card_armSets_eq_card_selfConjugates, card_armSets_eq_card_oddDistincts]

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
