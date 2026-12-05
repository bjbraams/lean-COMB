/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Set partitions by the block of a new element

A partition `Q` of `insert a s`, for `a ∉ s`, is determined by the block of `Q` containing `a`,
which has the form `insert a (s \ u)` for a subset `u ⊆ s`, together with a partition of the
remaining elements `u`. This file records the resulting decomposition of sums over the
partitions of `insert a s`. It is the combinatorial content of the recurrence
`B_{n+1,k+1} = ∑ᵢ (n choose i) x_{i+1} B_{n-i,k}` of the partial Bell polynomials and of the
recurrence `ϖ_{n+1} = ∑ᵢ (n choose i) ϖᵢ` of the Bell numbers.

## Main results

* `COMB.Finpartition.sum_insert_eq_sum_powerset`: for `a ∉ s` and any function `f` of the set
  of blocks,
  `∑_Q f Q.parts = ∑_{u ⊆ s} ∑_{P ∈ Π(u)} f (insert (insert a (s \ u)) P.parts)`.
-/

public section

open Finset

namespace COMB

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s u : Finset α} {a : α}

/-- The partition of `insert a s` obtained from a partition `P` of a subset `u ⊆ s` by adding the
block `insert a (s \ u)`. -/
def extendInsert (ha : a ∉ s) (hu : u ⊆ s) (P : Finpartition u) : Finpartition (insert a s) :=
  P.extend (b := insert a (s \ u)) (insert_ne_empty _ _)
    (disjoint_insert_right.mpr ⟨fun h ↦ ha (hu h), disjoint_sdiff⟩)
    (by
      ext x
      simp only [mem_union, mem_insert, mem_sdiff]
      constructor
      · rintro (h | rfl | ⟨h, -⟩)
        · exact Or.inr (hu h)
        · exact Or.inl rfl
        · exact Or.inr h
      · rintro (rfl | h)
        · exact Or.inr (Or.inl rfl)
        · by_cases hxu : x ∈ u
          · exact Or.inl hxu
          · exact Or.inr (Or.inr ⟨h, hxu⟩))

/-- The blocks of `extendInsert ha hu P` are the blocks of `P` and `insert a (s \ u)`. -/
theorem parts_extendInsert (ha : a ∉ s) (hu : u ⊆ s) (P : Finpartition u) :
    (extendInsert ha hu P).parts = insert (insert a (s \ u)) P.parts := by
  rw [extendInsert, _root_.Finpartition.extend_parts]

/-- The new block `insert a (s \ u)` is not a block of the partition `P` of `u`. -/
theorem insert_sdiff_notMem_parts (ha : a ∉ s) (hu : u ⊆ s) (P : Finpartition u) :
    insert a (s \ u) ∉ P.parts :=
  fun h ↦ ha (hu (P.le h (mem_insert_self a _)))

/-- A partition of the empty set has no blocks. -/
theorem parts_eq_empty_of_empty (P : _root_.Finpartition (∅ : Finset α)) : P.parts = ∅ :=
  _root_.Finpartition.parts_eq_empty_iff.mpr rfl

/-- **Decomposition by the block of a new element.** For `a ∉ s` and every function `f` on sets
of blocks, the sum of `f Q.parts` over the partitions `Q` of `insert a s` is the sum, over the
subsets `u ⊆ s` and the partitions `P` of `u`, of `f` at the blocks of `P` together with the block
`insert a (s \ u)` containing `a`. -/
theorem sum_insert_eq_sum_powerset {M : Type*} [AddCommMonoid M] (ha : a ∉ s)
    (f : Finset (Finset α) → M) :
    ∑ Q : _root_.Finpartition (insert a s), f Q.parts =
      ∑ u ∈ s.powerset, ∑ P : _root_.Finpartition u, f (insert (insert a (s \ u)) P.parts) := by
  rw [← sum_sigma s.powerset (fun _ ↦ univ)
    (fun x : (Σ u : Finset α, _root_.Finpartition u) ↦ f (insert (insert a (s \ x.1)) x.2.parts))]
  symm
  refine sum_bij (fun x hx ↦ extendInsert ha (mem_powerset.mp (mem_sigma.mp hx).1) x.2)
    (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
  · rintro ⟨u₁, P₁⟩ h₁ ⟨u₂, P₂⟩ h₂ h
    have hu₁ : u₁ ⊆ s := mem_powerset.mp (mem_sigma.mp h₁).1
    have hu₂ : u₂ ⊆ s := mem_powerset.mp (mem_sigma.mp h₂).1
    have hp := congrArg _root_.Finpartition.parts h
    simp only [parts_extendInsert] at hp
    have hb : insert a (s \ u₁) = insert a (s \ u₂) := by
      have hmem : insert a (s \ u₁) ∈ insert (insert a (s \ u₂)) P₂.parts :=
        hp ▸ mem_insert_self _ _
      rcases mem_insert.mp hmem with h' | h'
      · exact h'
      · exact absurd (P₂.le h' (mem_insert_self a _)) fun h'' ↦ ha (hu₂ h'')
    have hsd : s \ u₁ = s \ u₂ := by
      have := congrArg (Finset.erase · a) hb
      simp only [erase_insert (fun h ↦ ha (mem_sdiff.mp h).1)] at this
      exact this
    have hu : u₁ = u₂ := by
      rw [← Finset.sdiff_sdiff_eq_self hu₁, ← Finset.sdiff_sdiff_eq_self hu₂, hsd]
    subst hu
    have hP : P₁.parts = P₂.parts := by
      have := congrArg (Finset.erase · (insert a (s \ u₁))) hp
      simp only [erase_insert (insert_sdiff_notMem_parts ha hu₁ _)] at this
      exact this
    rw [_root_.Finpartition.ext hP]
  · intro Q _
    set B := Q.part a with hB
    have haB : a ∈ B := Q.mem_part_self.mpr (mem_insert_self a s)
    have hBQ : B ∈ Q.parts := Q.part_mem.mpr (mem_insert_self a s)
    have hBs : B ⊆ insert a s := Q.le hBQ
    refine ⟨⟨insert a s \ B, Q.avoid B⟩, mem_sigma.mpr ⟨mem_powerset.mpr ?_, mem_univ _⟩, ?_⟩
    · intro x hx
      obtain ⟨hx, hxB⟩ := mem_sdiff.mp hx
      rcases mem_insert.mp hx with rfl | hx
      · exact absurd haB hxB
      · exact hx
    · refine _root_.Finpartition.ext ?_
      rw [parts_extendInsert]
      have h1 : insert a (s \ (insert a s \ B)) = B := by
        ext x
        simp only [mem_insert, mem_sdiff, not_and, not_not]
        constructor
        · rintro (rfl | ⟨hx, hxB⟩)
          · exact haB
          · exact hxB (Or.inr hx)
        · intro hx
          by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ⟨(mem_insert.mp (hBs hx)).resolve_left hxa, fun _ ↦ hx⟩
      have h2 : (Q.avoid B).parts = Q.parts.erase B := by
        ext c
        rw [_root_.Finpartition.mem_avoid, mem_erase]
        constructor
        · rintro ⟨d, hd, hdB, rfl⟩
          have hdB' : d ≠ B := fun h ↦ hdB (h ▸ le_rfl)
          have hdisj : Disjoint d B := Q.disjoint hd hBQ hdB'
          rw [hdisj.sdiff_eq_left]
          exact ⟨hdB', hd⟩
        · rintro ⟨hcB, hc⟩
          have hdisj : Disjoint c B := Q.disjoint hc hBQ hcB
          refine ⟨c, hc, fun hle ↦ ?_, hdisj.sdiff_eq_left⟩
          exact Q.ne_bot hc (hdisj.eq_bot_of_le hle)
      rw [h1, h2, insert_erase hBQ]
  · intro x hx
    rw [parts_extendInsert]

end Finpartition

end COMB
