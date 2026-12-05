/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Perm
public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.Combinatorics.Young.Rect
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Catalan families

Three further families counted by the Catalan number `Cₙ`, beside Dyck paths, binary trees and
ballot sequences (Mathlib), noncrossing partitions (TauCeti) and plane trees
(`COMB.PlaneTree.card_ofNumVertices_succ`):

* triangulations of a convex `(n + 2)`-gon;
* permutations of `[n]` avoiding the pattern `231`;
* standard Young tableaux of shape `(n, n)`.

## Main definitions

* `COMB.Polygon.IsDiagonal`, `COMB.Polygon.Crosses`, `COMB.Polygon.IsTriangulation`:
  diagonals of a convex polygon with vertices `0, 1, …, N - 1` in cyclic order, crossing of
  diagonals, and triangulations as maximal sets of pairwise noncrossing diagonals.
* `COMB.Equiv.Perm.Avoids231`: avoidance of the pattern `231`.

## Main results

* `COMB.Polygon.card_triangulations`: a convex `(n + 2)`-gon has `Cₙ` triangulations.
* `COMB.Equiv.Perm.card_avoids231`: `Cₙ` permutations of `[n]` avoid `231`.
* `COMB.standardCount_rect_two`: there are `Cₙ` standard Young tableaux of shape `(n, n)`.

## References

* R. P. Stanley, *Catalan Numbers*, Theorem 1.5.1, p. 8; Chapter 2, items 1 (p. 15),
  116 (p. 37, with the solution on p. 79) and 168 (p. 44).
-/

public section

open Finset

namespace COMB

namespace Polygon

/-- A diagonal of a convex polygon with vertices `0, 1, …, N - 1` in cyclic order: a pair
`(i, j)` with `i + 2 ≤ j` that is not the side `(0, N - 1)`. -/
def IsDiagonal {N : ℕ} (d : Fin N × Fin N) : Prop :=
  d.1.val + 2 ≤ d.2.val ∧ ¬(d.1.val = 0 ∧ d.2.val + 1 = N)

/-- Unfolding lemma for `IsDiagonal`. -/
theorem isDiagonal_iff {N : ℕ} (d : Fin N × Fin N) :
    IsDiagonal d ↔ d.1.val + 2 ≤ d.2.val ∧ ¬(d.1.val = 0 ∧ d.2.val + 1 = N) :=
  Iff.rfl

/-- Being a diagonal is decidable. -/
instance {N : ℕ} : DecidablePred (IsDiagonal (N := N)) := fun d ↦
  decidable_of_iff _ (isDiagonal_iff d).symm

/-- Two diagonals `(a, b)` and `(c, d)` cross when their endpoints interlace:
`a < c < b < d` or `c < a < d < b`. -/
def Crosses {N : ℕ} (d e : Fin N × Fin N) : Prop :=
  (d.1 < e.1 ∧ e.1 < d.2 ∧ d.2 < e.2) ∨ (e.1 < d.1 ∧ d.1 < e.2 ∧ e.2 < d.2)

/-- Unfolding lemma for `Crosses`. -/
theorem crosses_iff {N : ℕ} (d e : Fin N × Fin N) :
    Crosses d e ↔ (d.1 < e.1 ∧ e.1 < d.2 ∧ d.2 < e.2) ∨ (e.1 < d.1 ∧ d.1 < e.2 ∧ e.2 < d.2) :=
  Iff.rfl

/-- Crossing of diagonals is decidable. -/
instance {N : ℕ} (d e : Fin N × Fin N) : Decidable (Crosses d e) :=
  decidable_of_iff _ (crosses_iff d e).symm

/-- A triangulation of a convex polygon with `N` vertices: a set of diagonals, no two of which
cross, to which no further diagonal can be added without a crossing. -/
def IsTriangulation {N : ℕ} (T : Finset (Fin N × Fin N)) : Prop :=
  (∀ d ∈ T, IsDiagonal d) ∧ (∀ d ∈ T, ∀ e ∈ T, ¬Crosses d e) ∧
    ∀ d, IsDiagonal d → d ∉ T → ∃ e ∈ T, Crosses d e

/-- Unfolding lemma for `IsTriangulation`. -/
theorem isTriangulation_iff {N : ℕ} (T : Finset (Fin N × Fin N)) :
    IsTriangulation T ↔ (∀ d ∈ T, IsDiagonal d) ∧ (∀ d ∈ T, ∀ e ∈ T, ¬Crosses d e) ∧
      ∀ d, IsDiagonal d → d ∉ T → ∃ e ∈ T, Crosses d e :=
  Iff.rfl

/-- Being a triangulation is decidable. -/
instance {N : ℕ} : DecidablePred (IsTriangulation (N := N)) := fun T ↦
  decidable_of_iff _ (isTriangulation_iff T).symm

/-- The triangulations of a convex polygon with `N` vertices. -/
def triangulations (N : ℕ) : Finset (Finset (Fin N × Fin N)) :=
  univ.filter IsTriangulation

/-- Membership in `triangulations N`. -/
theorem mem_triangulations {N : ℕ} {T : Finset (Fin N × Fin N)} :
    T ∈ triangulations N ↔ IsTriangulation T := by
  simp [triangulations]

/-- A diagonal `(i, j)` of the convex polygon with vertices `a, a + 1, …, b`. -/
private def IsDiag (a b : ℕ) (d : ℕ × ℕ) : Prop :=
  a ≤ d.1 ∧ d.1 + 2 ≤ d.2 ∧ d.2 ≤ b ∧ d ≠ (a, b)

/-- Crossing of two chords `(i, j)` and `(i', j')` with `i < j`, `i' < j'`. -/
private def Cr (d e : ℕ × ℕ) : Prop :=
  (d.1 < e.1 ∧ e.1 < d.2 ∧ d.2 < e.2) ∨ (e.1 < d.1 ∧ d.1 < e.2 ∧ e.2 < d.2)

/-- A triangulation of the polygon with vertices `a, …, b`: a maximal set of pairwise
noncrossing diagonals. -/
private def IsTri (a b : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  (∀ d ∈ T, IsDiag a b d) ∧ (∀ d ∈ T, ∀ e ∈ T, ¬Cr d e) ∧
    ∀ d, IsDiag a b d → d ∉ T → ∃ e ∈ T, Cr d e

/-- `k` is the apex of the triangle of `T` on the side `(a, b)`. -/
private def IsApex (a b : ℕ) (T : Finset (ℕ × ℕ)) (k : ℕ) : Prop :=
  a < k ∧ k < b ∧ (k = a + 1 ∨ (a, k) ∈ T) ∧ (b = k + 1 ∨ (k, b) ∈ T)

/-- A triangulation of a polygon with at least three vertices has an apex on the side
`(a, b)`. -/
private theorem exists_isApex {a b : ℕ} (hab : a + 2 ≤ b) {T : Finset (ℕ × ℕ)}
    (hT : IsTri a b T) :
    ∃ k, IsApex a b T k := by
  classical
  obtain ⟨hD, hN, hM⟩ := hT
  set K := (Ioo a b).filter fun j ↦ j = a + 1 ∨ (a, j) ∈ T
  have hK : K.Nonempty := ⟨a + 1, mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, Or.inl rfl⟩⟩
  obtain ⟨k, hkK, hkmax⟩ := K.exists_max_image id hK
  simp only [K, mem_filter, mem_Ioo] at hkK
  obtain ⟨⟨hak, hkb⟩, hk⟩ := hkK
  refine ⟨k, hak, hkb, hk, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hkb', hkbT⟩ := hcon
  obtain ⟨⟨c, d⟩, he, hcr⟩ := hM (k, b)
    ⟨by omega, by omega, le_rfl, fun h ↦ by simp only [Prod.mk.injEq] at h; omega⟩
    hkbT
  have hed := hD _ he
  simp only [Cr, IsDiag, ne_eq, Prod.mk.injEq] at hcr hed
  have hcd : c < k ∧ k < d ∧ d < b := by omega
  by_cases hadT : (a, d) ∈ T
  · have : d ≤ k := hkmax d (mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, hcd.2.2⟩, Or.inr hadT⟩)
    omega
  obtain ⟨⟨g, h⟩, hf, hcr'⟩ := hM (a, d)
    ⟨le_rfl, by omega, by omega, fun h ↦ by simp only [Prod.mk.injEq] at h; omega⟩ hadT
  have hfd := hD _ hf
  simp only [Cr, IsDiag, ne_eq, Prod.mk.injEq] at hcr' hfd
  have hgh : a < g ∧ g < d ∧ d < h := by omega
  rcases lt_trichotomy g k with hgk | rfl | hgk
  · rcases hk with hk | hk
    · omega
    · exact hN _ hk _ hf (by simp only [Cr]; omega)
  · rcases eq_or_lt_of_le hfd.2.2.1 with rfl | hhb
    · exact hkbT hf
    · exact hN _ he _ hf (by simp only [Cr]; omega)
  · exact hN _ he _ hf (by simp only [Cr]; omega)

/-- The apex is unique. -/
private theorem isApex_unique {a b : ℕ} {T : Finset (ℕ × ℕ)} (hT : IsTri a b T) {k k' : ℕ}
    (hk : IsApex a b T k) (hk' : IsApex a b T k') : k = k' := by
  wlog hlt : k < k' generalizing k k'
  · rcases lt_or_eq_of_le (not_lt.mp hlt) with h | h
    · exact (this hk' hk h).symm
    · exact h.symm
  obtain ⟨hak, hkb, -, hkb2⟩ := hk
  obtain ⟨hak', hkb', hak2', -⟩ := hk'
  rcases hkb2 with h | h
  · omega
  rcases hak2' with h' | h'
  · omega
  exact absurd (by simp only [Cr]; omega) (hT.2.1 _ h _ h')

/-- Being a diagonal is decidable. -/
private instance (a b : ℕ) : DecidablePred (IsDiag a b) := fun d ↦
  inferInstanceAs (Decidable (a ≤ d.1 ∧ d.1 + 2 ≤ d.2 ∧ d.2 ≤ b ∧ d ≠ (a, b)))

/-- Glue triangulations of the polygons `a, …, k` and `k, …, b` along the triangle
`(a, k, b)`. -/
private def glue (a k b : ℕ) (T₁ T₂ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  T₁ ∪ T₂ ∪ ((({(a, k)} : Finset (ℕ × ℕ)).filter fun _ ↦ a + 2 ≤ k) ∪
    ({(k, b)} : Finset (ℕ × ℕ)).filter fun _ ↦ k + 2 ≤ b)

/-- Membership in a glued triangulation. -/
private theorem mem_glue {a k b : ℕ} {T₁ T₂ : Finset (ℕ × ℕ)} {x : ℕ × ℕ} :
    x ∈ glue a k b T₁ T₂ ↔
      x ∈ T₁ ∨ x ∈ T₂ ∨ (x = (a, k) ∧ a + 2 ≤ k) ∨ (x = (k, b) ∧ k + 2 ≤ b) := by
  simp only [glue, mem_union, mem_filter, mem_singleton, or_assoc]

/-- Diagonals of the two subpolygons do not cross. -/
private theorem not_cr_of_isDiag {a k b : ℕ} {d e : ℕ × ℕ} (hd : IsDiag a k d)
    (he : IsDiag k b e) :
    ¬Cr d e ∧ ¬Cr e d := by
  obtain ⟨d1, d2⟩ := d
  obtain ⟨e1, e2⟩ := e
  simp only [IsDiag, Cr, ne_eq, Prod.mk.injEq] at hd he ⊢
  omega

/-- Each chord of a glued triangulation lies in one of the two subpolygons. -/
private theorem glue_side {a k b : ℕ} {T₁ T₂ : Finset (ℕ × ℕ)} (h₁ : ∀ d ∈ T₁, IsDiag a k d)
    (h₂ : ∀ d ∈ T₂, IsDiag k b d) {x : ℕ × ℕ} (hx : x ∈ glue a k b T₁ T₂) :
    x.1 + 2 ≤ x.2 ∧ ((a ≤ x.1 ∧ x.2 ≤ k ∧ (x ∈ T₁ ∨ x = (a, k))) ∨
      (k ≤ x.1 ∧ x.2 ≤ b ∧ (x ∈ T₂ ∨ x = (k, b)))) := by
  rcases mem_glue.mp hx with h | h | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · obtain ⟨h1, h2, h3, -⟩ := h₁ x h
    exact ⟨h2, Or.inl ⟨h1, h3, Or.inl h⟩⟩
  · obtain ⟨h1, h2, h3, -⟩ := h₂ x h
    exact ⟨h2, Or.inr ⟨h1, h3, Or.inl h⟩⟩
  · exact ⟨h, Or.inl ⟨le_rfl, le_rfl, Or.inr rfl⟩⟩
  · exact ⟨h, Or.inr ⟨le_rfl, le_rfl, Or.inr rfl⟩⟩

/-- Gluing gives a triangulation with apex `k`. -/
private theorem glue_isTri {a k b : ℕ} (hak : a < k) (hkb : k < b) {T₁ T₂ : Finset (ℕ × ℕ)}
    (h₁ : IsTri a k T₁) (h₂ : IsTri k b T₂) :
    IsTri a b (glue a k b T₁ T₂) ∧ IsApex a b (glue a k b T₁ T₂) k := by
  obtain ⟨hD₁, hN₁, hM₁⟩ := h₁
  obtain ⟨hD₂, hN₂, hM₂⟩ := h₂
  have hD : ∀ d ∈ glue a k b T₁ T₂, IsDiag a b d := by
    intro ⟨d1, d2⟩ hd
    rcases mem_glue.mp hd with h | h | h | h
    · have := hD₁ _ h
      simp only [IsDiag, ne_eq, Prod.mk.injEq] at this ⊢
      omega
    · have := hD₂ _ h
      simp only [IsDiag, ne_eq, Prod.mk.injEq] at this ⊢
      omega
    · simp only [IsDiag, ne_eq, Prod.mk.injEq] at h ⊢
      omega
    · simp only [IsDiag, ne_eq, Prod.mk.injEq] at h ⊢
      omega
  refine ⟨⟨hD, ?_, ?_⟩, hak, hkb, ?_, ?_⟩
  · intro d hd e he
    obtain ⟨hd2, ⟨hd3, hd4, hd5 | rfl⟩ | ⟨hd3, hd4, hd5 | rfl⟩⟩ := glue_side hD₁ hD₂ hd <;>
    obtain ⟨he2, ⟨he3, he4, he5 | rfl⟩ | ⟨he3, he4, he5 | rfl⟩⟩ := glue_side hD₁ hD₂ he
    all_goals first
      | exact hN₁ d hd5 e he5
      | exact hN₂ d hd5 e he5
      | (simp only [Cr]; omega)
  · intro ⟨i, j⟩ hd hnot
    have hd' := hd
    simp only [IsDiag, ne_eq, Prod.mk.injEq] at hd'
    have hn1 : (i, j) ∉ T₁ := fun h ↦ hnot (mem_glue.mpr (Or.inl h))
    have hn2 : (i, j) ∉ T₂ := fun h ↦ hnot (mem_glue.mpr (Or.inr (Or.inl h)))
    rcases Nat.lt_or_ge k j with hkj | hjk
    · rcases Nat.lt_or_ge i k with hik | hki
      · rcases Nat.lt_or_ge a i with hai | hai
        · refine ⟨(a, k), mem_glue.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))), ?_⟩
          simp only [Cr]
          omega
        · refine ⟨(k, b), mem_glue.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))), ?_⟩
          simp only [Cr]
          omega
      · by_cases hkb' : (i, j) = (k, b)
        · simp only [Prod.mk.injEq] at hkb'
          exact absurd (mem_glue.mpr (Or.inr (Or.inr (Or.inr ⟨by rw [hkb'.1, hkb'.2], by
            omega⟩)))) hnot
        obtain ⟨e, he, hce⟩ := hM₂ (i, j) ⟨hki, hd'.2.1, hd'.2.2.1, hkb'⟩ hn2
        exact ⟨e, mem_glue.mpr (Or.inr (Or.inl he)), hce⟩
    · by_cases hak' : (i, j) = (a, k)
      · simp only [Prod.mk.injEq] at hak'
        exact absurd (mem_glue.mpr (Or.inr (Or.inr (Or.inl ⟨by rw [hak'.1, hak'.2], by
          omega⟩)))) hnot
      obtain ⟨e, he, hce⟩ := hM₁ (i, j) ⟨hd'.1, hd'.2.1, hjk, hak'⟩ hn1
      exact ⟨e, mem_glue.mpr (Or.inl he), hce⟩
  · rcases Nat.lt_or_ge (a + 1) k with h | h
    · exact Or.inr (mem_glue.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))
    · exact Or.inl (by omega)
  · rcases Nat.lt_or_ge (k + 1) b with h | h
    · exact Or.inr (mem_glue.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))))
    · exact Or.inl (by omega)

/-- A triangulation with apex `k` restricts to triangulations of the two subpolygons. -/
private theorem restrict_isTri {a b k : ℕ} {T : Finset (ℕ × ℕ)} (hT : IsTri a b T)
    (hk : IsApex a b T k) :
    IsTri a k (T.filter (IsDiag a k)) ∧ IsTri k b (T.filter (IsDiag k b)) := by
  obtain ⟨hD, hN, hM⟩ := hT
  obtain ⟨hak, hkb, hak', hkb'⟩ := hk
  refine ⟨⟨fun d hd ↦ (mem_filter.mp hd).2, fun d hd e he ↦ hN d (mem_filter.mp hd).1 e
    (mem_filter.mp he).1, ?_⟩, ⟨fun d hd ↦ (mem_filter.mp hd).2, fun d hd e he ↦
    hN d (mem_filter.mp hd).1 e (mem_filter.mp he).1, ?_⟩⟩
  · intro ⟨i, j⟩ hd hnot
    have hnT : (i, j) ∉ T := fun h ↦ hnot (mem_filter.mpr ⟨h, hd⟩)
    simp only [IsDiag, ne_eq, Prod.mk.injEq] at hd
    obtain ⟨⟨c, d'⟩, he, hce⟩ := hM (i, j)
      ⟨hd.1, hd.2.1, by omega, by simp only [ne_eq, Prod.mk.injEq]; omega⟩ hnT
    have hed := hD _ he
    simp only [IsDiag, Cr, ne_eq, Prod.mk.injEq] at hed hce
    refine ⟨(c, d'), mem_filter.mpr ⟨he, ?_⟩, by simp only [Cr]; omega⟩
    by_cases hdk : d' ≤ k
    · simp only [IsDiag, ne_eq, Prod.mk.injEq]
      omega
    · rcases hak' with h | h
      · omega
      · exact absurd (by simp only [Cr]; omega) (hN _ h _ he)
  · intro ⟨i, j⟩ hd hnot
    have hnT : (i, j) ∉ T := fun h ↦ hnot (mem_filter.mpr ⟨h, hd⟩)
    simp only [IsDiag, ne_eq, Prod.mk.injEq] at hd
    obtain ⟨⟨c, d'⟩, he, hce⟩ := hM (i, j)
      ⟨by omega, hd.2.1, hd.2.2.1, by simp only [ne_eq, Prod.mk.injEq]; omega⟩ hnT
    have hed := hD _ he
    simp only [IsDiag, Cr, ne_eq, Prod.mk.injEq] at hed hce
    refine ⟨(c, d'), mem_filter.mpr ⟨he, ?_⟩, by simp only [Cr]; omega⟩
    by_cases hck : k ≤ c
    · simp only [IsDiag, ne_eq, Prod.mk.injEq]
      omega
    · rcases hkb' with h | h
      · omega
      · exact absurd (by simp only [Cr]; omega) (hN _ he _ h)

/-- Gluing the restrictions recovers the triangulation. -/
private theorem glue_restrict {a b k : ℕ} {T : Finset (ℕ × ℕ)} (hT : IsTri a b T)
    (hk : IsApex a b T k) :
    glue a k b (T.filter (IsDiag a k)) (T.filter (IsDiag k b)) = T := by
  obtain ⟨hD, hN, -⟩ := hT
  obtain ⟨hak, -, hak', hkb'⟩ := hk
  ext ⟨i, j⟩
  rw [mem_glue, mem_filter, mem_filter]
  constructor
  · rintro (h | h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact h.1
    · exact h.1
    · rcases hak' with h'' | h''
      · omega
      · rwa [h]
    · rcases hkb' with h'' | h''
      · omega
      · rwa [h]
  · intro h
    have hd := hD _ h
    simp only [IsDiag, ne_eq, Prod.mk.injEq] at hd ⊢
    by_cases hjk : j ≤ k
    · by_cases hak2 : i = a ∧ j = k
      · exact Or.inr (Or.inr (Or.inl ⟨hak2, by omega⟩))
      · exact Or.inl ⟨h, by omega, by omega, hjk, hak2⟩
    by_cases hki : k ≤ i
    · by_cases hkb2 : i = k ∧ j = b
      · exact Or.inr (Or.inr (Or.inr ⟨hkb2, by omega⟩))
      · exact Or.inr (Or.inl ⟨h, hki, by omega, by omega, hkb2⟩)
    exfalso
    rcases Nat.lt_or_ge a i with hai | hai
    · rcases hak' with h' | h'
      · omega
      · exact hN _ h _ h' (by simp only [Cr]; omega)
    · rcases hkb' with h' | h'
      · omega
      · exact hN _ h _ h' (by simp only [Cr]; omega)

/-- Restricting a glued triangulation recovers the pieces. -/
private theorem restrict_glue {a b k : ℕ} {T₁ T₂ : Finset (ℕ × ℕ)}
    (h₁ : IsTri a k T₁) (h₂ : IsTri k b T₂) :
    (glue a k b T₁ T₂).filter (IsDiag a k) = T₁ ∧ (glue a k b T₁ T₂).filter (IsDiag k b) = T₂ := by
  constructor
  · ext ⟨i, j⟩
    rw [mem_filter, mem_glue]
    constructor
    · rintro ⟨h | h | ⟨h, -⟩ | ⟨h, -⟩, hd⟩
      · exact h
      · have := h₂.1 _ h
        simp only [IsDiag, ne_eq, Prod.mk.injEq] at this hd
        omega
      · simp only [IsDiag, ne_eq, Prod.mk.injEq] at h hd
        omega
      · simp only [IsDiag, ne_eq, Prod.mk.injEq] at h hd
        omega
    · exact fun h ↦ ⟨Or.inl h, h₁.1 _ h⟩
  · ext ⟨i, j⟩
    rw [mem_filter, mem_glue]
    constructor
    · rintro ⟨h | h | ⟨h, -⟩ | ⟨h, -⟩, hd⟩
      · have := h₁.1 _ h
        simp only [IsDiag, ne_eq, Prod.mk.injEq] at this hd
        omega
      · exact h
      · simp only [IsDiag, ne_eq, Prod.mk.injEq] at h hd
        omega
      · simp only [IsDiag, ne_eq, Prod.mk.injEq] at h hd
        omega
    · exact fun h ↦ ⟨Or.inr (Or.inl h), h₂.1 _ h⟩

/-- The triangulations of the polygon with vertices `a, …, b`. -/
private noncomputable def tri (a b : ℕ) : Finset (Finset (ℕ × ℕ)) := by
  classical
  exact ((Icc a b ×ˢ Icc a b).filter (IsDiag a b)).powerset.filter (IsTri a b)

/-- Membership in `tri a b`. -/
private theorem mem_tri {a b : ℕ} {T : Finset (ℕ × ℕ)} : T ∈ tri a b ↔ IsTri a b T := by
  classical
  simp only [tri, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h x hx
  have := h.1 x hx
  simp only [IsDiag] at this
  simp only [mem_filter, mem_product, mem_Icc]
  exact ⟨⟨⟨this.1, by omega⟩, ⟨by omega, this.2.2.1⟩⟩, h.1 x hx⟩

open scoped Classical in
/-- Triangulations with apex `k` are pairs of triangulations of the subpolygons. -/
private theorem card_filter_isApex {a b k : ℕ} (hak : a < k) (hkb : k < b) :
    #((tri a b).filter fun T ↦ IsApex a b T k) = #(tri a k) * #(tri k b) := by
  classical
  rw [← card_product]
  symm
  refine card_nbij' (fun p ↦ glue a k b p.1 p.2)
    (fun T ↦ (T.filter (IsDiag a k), T.filter (IsDiag k b))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_product, mem_tri] at hp
    simp only [mem_coe, mem_filter, mem_tri]
    exact glue_isTri hak hkb hp.1 hp.2
  · intro T hT
    simp only [mem_coe, mem_filter, mem_tri] at hT
    simp only [mem_coe, mem_product, mem_tri]
    exact restrict_isTri hT.1 hT.2
  · intro p hp
    simp only [mem_coe, mem_product, mem_tri] at hp
    obtain ⟨h1, h2⟩ := restrict_glue hp.1 hp.2
    exact Prod.ext h1 h2
  · intro T hT
    simp only [mem_coe, mem_filter, mem_tri] at hT
    exact glue_restrict hT.1 hT.2

/-- The polygon with vertices `a, …, a + m + 1` has `Cₘ` triangulations. -/
private theorem card_tri : ∀ m a : ℕ, #(tri a (a + m + 1)) = catalan m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a
  rcases m with _ | m
  · rw [catalan_zero, card_eq_one]
    refine ⟨∅, eq_singleton_iff_unique_mem.mpr ⟨mem_tri.mpr ⟨by simp, by simp, ?_⟩, ?_⟩⟩
    · intro d hd
      simp only [IsDiag] at hd
      omega
    · intro T hT
      rw [mem_tri] at hT
      refine eq_empty_of_forall_notMem fun d hd ↦ ?_
      have := hT.1 d hd
      simp only [IsDiag] at this
      omega
  classical
  have hsplit : tri a (a + (m + 1) + 1) = (Ioo a (a + (m + 1) + 1)).biUnion
      fun k ↦ (tri a (a + (m + 1) + 1)).filter fun T ↦ IsApex a (a + (m + 1) + 1) T k := by
    ext T
    simp only [mem_biUnion, mem_filter, mem_Ioo]
    constructor
    · intro hT
      obtain ⟨k, hk⟩ := exists_isApex (by omega) (mem_tri.mp hT)
      exact ⟨k, ⟨hk.1, hk.2.1⟩, hT, hk⟩
    · rintro ⟨k, -, hT, -⟩
      exact hT
  rw [hsplit, card_biUnion]
  · rw [catalan_succ', Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ catalan x * catalan y),
      ← Ico_add_one_left_eq_Ioo, sum_Ico_eq_sum_range,
      show a + (m + 1) + 1 - (a + 1) = m + 1 by omega]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    rw [card_filter_isApex (by omega) (by omega), show a + 1 + i = a + i + 1 by omega,
      ih i (by omega), show a + (m + 1) + 1 = a + i + 1 + (m - i) + 1 by omega,
      ih (m - i) (by omega)]
  · intro k _ k' _ hkk'
    refine disjoint_left.mpr fun T hT hT' ↦ hkk' ?_
    rw [mem_filter] at hT hT'
    exact isApex_unique (mem_tri.mp hT.1) hT.2 hT'.2

/-- The embedding `Fin N × Fin N ↪ ℕ × ℕ`. -/
private def valEmb (N : ℕ) : Fin N × Fin N ↪ ℕ × ℕ := Fin.valEmbedding.prodMap Fin.valEmbedding

/-- Unfolding lemma for `valEmb`. -/
private theorem valEmb_apply {N : ℕ} (d : Fin N × Fin N) : valEmb N d = (d.1.val, d.2.val) :=
  rfl

/-- Triangulations of the `(n + 2)`-gon on `Fin (n + 2)` correspond to triangulations of
the polygon `0, …, n + 1`. -/
private theorem isTri_map_iff (n : ℕ) (T : Finset (Fin (n + 2) × Fin (n + 2))) :
    IsTri 0 (n + 1) (T.map (valEmb (n + 2))) ↔ IsTriangulation T := by
  have hdiag : ∀ d : Fin (n + 2) × Fin (n + 2),
      IsDiag 0 (n + 1) (valEmb _ d) ↔ IsDiagonal d := fun ⟨d1, d2⟩ ↦ by
    simp only [IsDiag, isDiagonal_iff, valEmb_apply, ne_eq, Prod.mk.injEq]
    omega
  have hcr : ∀ d e : Fin (n + 2) × Fin (n + 2), Cr (valEmb _ d) (valEmb _ e) ↔ Crosses d e :=
    fun d e ↦ by simp only [Cr, crosses_iff, valEmb_apply, Fin.lt_def]
  have hrange : ∀ x, IsDiag 0 (n + 1) x → ∃ d, valEmb (n + 2) d = x := fun ⟨x1, x2⟩ hx ↦ by
    simp only [IsDiag] at hx
    exact ⟨(⟨x1, by omega⟩, ⟨x2, by omega⟩), rfl⟩
  rw [IsTri, isTriangulation_iff]
  simp only [forall_mem_map, hdiag, hcr]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h d hd hdT ↦ ?_, fun h x hx hxT ↦ ?_⟩)
  · obtain ⟨y, hy, hc⟩ := h _ ((hdiag d).mpr hd) (by rwa [mem_map' (valEmb _)])
    obtain ⟨d', hd', rfl⟩ := mem_map.mp hy
    exact ⟨d', hd', (hcr d d').mp hc⟩
  · obtain ⟨d, rfl⟩ := hrange x hx
    obtain ⟨d', hd', hc⟩ := h d ((hdiag d).mp hx) (by rwa [mem_map' (valEmb _)] at hxT)
    exact ⟨_, mem_map_of_mem _ hd', (hcr d d').mpr hc⟩

/-- **Triangulations are counted by the Catalan numbers** (Stanley, *Catalan Numbers*,
Theorem 1.5.1, p. 8, and item 1, p. 15). A convex `(n + 2)`-gon has `Cₙ` triangulations. -/
theorem card_triangulations (n : ℕ) : (triangulations (n + 2)).card = catalan n := by
  rw [← card_tri n 0, zero_add]
  refine card_bij (fun T _ ↦ T.map (valEmb (n + 2))) (fun T hT ↦ ?_) (fun T _ T' _ h ↦
    map_injective _ h) (fun T' hT' ↦ ?_)
  · rw [mem_tri, isTri_map_iff]
    exact mem_triangulations.mp hT
  · classical
    rw [mem_tri] at hT'
    set T := (univ : Finset (Fin (n + 2) × Fin (n + 2))).filter fun d ↦ valEmb _ d ∈ T'
    have hT : T.map (valEmb (n + 2)) = T' := by
      ext x
      simp only [T, mem_map, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨d, hd, rfl⟩
        exact hd
      · intro hx
        obtain ⟨x1, x2⟩ := x
        have := hT'.1 _ hx
        simp only [IsDiag] at this
        exact ⟨(⟨x1, by omega⟩, ⟨x2, by omega⟩), hx, rfl⟩
    refine ⟨T, ?_, hT⟩
    rw [mem_triangulations, ← isTri_map_iff, hT]
    exact hT'


end Polygon

namespace Equiv.Perm

/-- A permutation `σ` of `Fin n` avoids the pattern `231` if there are no positions
`i < j < k` with `σ k < σ i < σ j`. -/
def Avoids231 {n : ℕ} (σ : _root_.Equiv.Perm (Fin n)) : Prop :=
  ¬∃ i j k, i < j ∧ j < k ∧ σ k < σ i ∧ σ i < σ j

/-- Unfolding lemma for `Avoids231`. -/
theorem avoids231_iff {n : ℕ} (σ : _root_.Equiv.Perm (Fin n)) :
    Avoids231 σ ↔ ¬∃ i j k, i < j ∧ j < k ∧ σ k < σ i ∧ σ i < σ j :=
  Iff.rfl

/-- Avoidance of `231` is decidable. -/
instance {n : ℕ} : DecidablePred (Avoids231 (n := n)) := fun σ ↦
  decidable_of_iff _ (avoids231_iff σ).symm

end Equiv.Perm

section Avoids231

open scoped List

/-- A list `l` of natural numbers avoids `231` if it has no subsequence `[a, b, c]` with
`c < a < b`. -/
private def ListAvoids231 (l : List ℕ) : Prop :=
  ∀ a b c, [a, b, c] <+ l → ¬(c < a ∧ a < b)

/-- Avoidance passes to sublists. -/
private theorem ListAvoids231.sublist {l l' : List ℕ} (h : ListAvoids231 l') (hl : l <+ l') :
    ListAvoids231 l := fun a b c habc ↦ h a b c (habc.trans hl)

/-- Avoidance is invariant under adding a constant to all entries. -/
private theorem listAvoids231_map_add {l : List ℕ} (p : ℕ) :
    ListAvoids231 (l.map (· + p)) ↔ ListAvoids231 l := by
  constructor
  · intro h a b c habc hlt
    exact h (a + p) (b + p) (c + p) (by simpa using habc.map (· + p)) (by omega)
  · intro h a b c habc hlt
    obtain ⟨l', hl', heq⟩ := List.sublist_map_iff.mp habc
    rcases l' with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l'⟩⟩⟩⟩ <;> simp at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    exact h x y z hl' (by omega)

/-- `L ++ m :: R` avoids `231` when `L` and `R` do, `m` exceeds all entries, and every entry
of `L` is smaller than every entry of `R`. -/
private theorem listAvoids231_append {L R : List ℕ} {m : ℕ} (hL : ListAvoids231 L)
    (hR : ListAvoids231 R) (hLm : ∀ x ∈ L, x < m) (hRm : ∀ z ∈ R, z < m)
    (hLR : ∀ x ∈ L, ∀ z ∈ R, x < z) : ListAvoids231 (L ++ m :: R) := by
  intro a b c h ⟨hca, hab⟩
  obtain ⟨l1, l2, heq, h1, h2⟩ := List.sublist_append_iff.mp h
  have hmem : ∀ {x : ℕ} {l : List ℕ}, l <+ m :: R → x ∈ l → x = m ∨ x ∈ R := fun hl hx ↦
    List.mem_cons.mp (hl.subset hx)
  rcases l1 with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l1⟩⟩⟩⟩
  · simp only [List.nil_append] at heq
    subst heq
    rcases List.sublist_cons_iff.mp h2 with h2 | ⟨r, hr, hr2⟩
    · exact hR a b c h2 ⟨hca, hab⟩
    · simp only [List.cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have := hRm b (hr2.subset (by simp))
      omega
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hx := hLm a (h1.subset (by simp))
    rcases hmem h2 (by simp : c ∈ [b, c]) with rfl | hc
    · omega
    · have := hLR a (h1.subset (by simp)) c hc
      omega
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hx := hLm a (h1.subset (by simp))
    rcases hmem h2 (by simp : c ∈ [c]) with rfl | hc
    · omega
    · have := hLR a (h1.subset (by simp)) c hc
      omega
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    exact hL a b c h1 ⟨hca, hab⟩
  · simp at heq

/-- The `231`-avoiding permutation of `0, …, n - 1` encoded by a binary tree with `n` nodes:
the left subtree's permutation, then the maximum, then the right subtree's permutation shifted
above the left one. -/
private def treeList : BinaryTree Unit → List ℕ
  | .nil => []
  | .node _ l r => treeList l ++ (l.numNodes + r.numNodes) :: (treeList r).map (· + l.numNodes)

/-- `treeList b` is a permutation of `0, …, numNodes b - 1`. -/
private theorem treeList_perm : ∀ b : BinaryTree Unit, treeList b ~ List.range b.numNodes
  | .nil => by simp [treeList]
  | .node _ l r => by
    rw [treeList, BinaryTree.numNodes, List.range_succ, List.range_add, List.append_assoc]
    refine (treeList_perm l).append ?_
    refine List.Perm.trans ?_ (List.perm_append_singleton _ _).symm
    refine List.Perm.cons _ ?_
    rw [show (fun x ↦ l.numNodes + x) = (· + l.numNodes) from funext fun x ↦ add_comm _ _]
    exact (treeList_perm r).map _

/-- The entries of `treeList b` are the numbers below `numNodes b`. -/
private theorem mem_treeList {b : BinaryTree Unit} {x : ℕ} : x ∈ treeList b ↔ x < b.numNodes := by
  rw [(treeList_perm b).mem_iff, List.mem_range]

/-- `treeList b` avoids `231`. -/
private theorem listAvoids231_treeList : ∀ b : BinaryTree Unit, ListAvoids231 (treeList b)
  | .nil => by simp [treeList, ListAvoids231]
  | .node _ l r => by
    rw [treeList]
    refine listAvoids231_append (listAvoids231_treeList l)
      ((listAvoids231_map_add _).mpr (listAvoids231_treeList r)) ?_ ?_ ?_
    · intro x hx
      have := mem_treeList.mp hx
      omega
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      have := mem_treeList.mp hy
      omega
    · intro x hx z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      have := mem_treeList.mp hx
      omega

/-- Distinct binary trees give distinct permutations. -/
private theorem treeList_injective : Function.Injective treeList := by
  intro b b' h
  induction b generalizing b' with
  | nil => cases b' <;> simp_all [treeList]
  | node _ l r ihl ihr =>
    cases b' with
    | nil => simp [treeList] at h
    | node _ l' r' =>
      have hn := congrArg List.length h
      simp only [(treeList_perm _).length_eq, List.length_range] at hn
      simp only [treeList] at h
      simp only [BinaryTree.numNodes] at hn
      rw [List.append_cons_inj_of_notMem (fun hm ↦ by have := mem_treeList.mp hm; omega)
        (fun hm ↦ by
          obtain ⟨y, hy, hy'⟩ := List.mem_map.mp hm
          have := mem_treeList.mp hy
          omega)] at h
      obtain ⟨h1, -, h3⟩ := h
      obtain rfl := ihl h1
      rw [ihr (List.map_injective_iff.mpr (add_left_injective _) h3)]

/-- Every `231`-avoiding permutation of `0, …, n - 1` is `treeList b` for a binary tree `b`
with `n` nodes. -/
private theorem exists_treeList (n : ℕ) : ∀ l : List ℕ, l ~ List.range n → ListAvoids231 l →
    ∃ b : BinaryTree Unit, b.numNodes = n ∧ treeList b = l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hl hav
  rcases n with _ | m
  · exact ⟨.nil, rfl, by simpa [treeList] using hl.symm⟩
  obtain ⟨L, R, rfl⟩ := List.append_of_mem (hl.mem_iff.mpr (List.mem_range.mpr m.lt_add_one))
  have hnd : (L ++ m :: R).Nodup := hl.nodup_iff.mpr List.nodup_range
  have hmem : ∀ x, x ∈ L ++ m :: R ↔ x < m + 1 := fun x ↦ by rw [hl.mem_iff, List.mem_range]
  rw [List.nodup_append, List.nodup_cons] at hnd
  obtain ⟨hLnd, ⟨hmR, hRnd⟩, hdisj⟩ := hnd
  have hLm : ∀ x ∈ L, x < m := fun x hx ↦ by
    have h1 := (hmem x).mp (List.mem_append_left _ hx)
    have h2 : x ≠ m := fun h ↦ hdisj x hx m List.mem_cons_self h
    omega
  have hRm : ∀ z ∈ R, z < m := fun z hz ↦ by
    have h1 := (hmem z).mp (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
    have h2 : z ≠ m := fun h ↦ hmR (h ▸ hz)
    omega
  have hLR : ∀ x ∈ L, ∀ z ∈ R, x < z := fun x hx z hz ↦ by
    by_contra hxz
    have hne : x ≠ z := fun h ↦ hdisj x hx z (List.mem_cons_of_mem _ hz) h
    have hsub : [x, m, z] <+ L ++ m :: R :=
      (List.singleton_sublist.mpr hx).append
        (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hz))
    exact hav x m z hsub ⟨by omega, hLm x hx⟩
  set p := L.length with hp
  have hlen : p + 1 + R.length = m + 1 := by
    have := hl.length_eq
    simp only [List.length_append, List.length_cons, List.length_range] at this
    omega
  have hLp : L ~ List.range p := by
    refine (hLnd.subperm fun x hx ↦ ?_).perm_of_length_le (by simp [hp])
    rw [List.mem_range]
    have hsub : List.range (x + 1) ⊆ L := fun y hy ↦ by
      rw [List.mem_range] at hy
      have := hLm x hx
      rcases List.mem_append.mp ((hmem y).mpr (by omega)) with h | h
      · exact h
      · rcases List.mem_cons.mp h with h | h
        · omega
        · have := hLR x hx y h
          omega
    have := (List.nodup_range.subperm hsub).length_le
    simp only [List.length_range] at this
    omega
  have hpR : ∀ z ∈ R, p ≤ z := fun z hz ↦ by
    by_contra hzp
    exact hdisj z (hLp.mem_iff.mpr (List.mem_range.mpr (by omega))) z
      (List.mem_cons_of_mem _ hz) rfl
  set R0 := R.map (· - p) with hR0
  have hRR0 : R = R0.map (· + p) := by
    rw [hR0, List.map_map]
    conv_lhs => rw [← List.map_id R]
    exact List.map_congr_left fun z hz ↦ by simp [Nat.sub_add_cancel (hpR z hz)]
  have hR0p : R0 ~ List.range (m - p) := by
    have hnd0 : R0.Nodup := hRnd.map_on fun x hx y hy hxy ↦ by
      have := hpR x hx
      have := hpR y hy
      omega
    refine (hnd0.subperm fun z hz ↦ ?_).perm_of_length_le
      (by rw [hR0, List.length_map, List.length_range]; omega)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    have := hRm y hy
    have := hpR y hy
    rw [List.mem_range]
    omega
  have havL : ListAvoids231 L := hav.sublist (List.sublist_append_left _ _)
  have havR : ListAvoids231 R0 := by
    rw [← listAvoids231_map_add p, ← hRR0]
    exact hav.sublist ((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _))
  obtain ⟨bl, hbl, hbl'⟩ := ih p (by omega) L hLp havL
  obtain ⟨br, hbr, hbr'⟩ := ih (m - p) (by omega) R0 hR0p havR
  refine ⟨.node () bl br, by simp only [BinaryTree.numNodes, hbl, hbr]; omega, ?_⟩
  rw [treeList, hbl', hbr', hbl, hbr, hRR0, show p + (m - p) = m by omega]

/-- The one-line notation of a permutation of `Fin n`, as a list of natural numbers. -/
private def permList {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i ↦ (σ i : ℕ)

/-- The one-line notation of a permutation of `Fin n` is a permutation of `0, …, n - 1`. -/
private theorem permList_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : permList σ ~ List.range n := by
  have hnd : (permList σ).Nodup := List.nodup_ofFn.mpr (Fin.val_injective.comp σ.injective)
  refine (hnd.subperm fun x hx ↦ ?_).perm_of_length_le (by simp [permList])
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact List.mem_range.mpr (σ i).2

/-- Three entries of a list at increasing positions form a sublist. -/
private theorem sublist_triple {l : List ℕ} {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hk : k < l.length) : [l[i], l[j], l[k]] <+ l := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine ⟨OrderEmbedding.ofStrictMono ![⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, hk⟩] ?_, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro a
    fin_cases a <;> simpa [Fin.lt_def]
  · intro a
    fin_cases a <;> simp

/-- A permutation avoids `231` exactly when its one-line notation does. -/
private theorem avoids231_iff_listAvoids231 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.Avoids231 σ ↔ ListAvoids231 (permList σ) := by
  rw [Equiv.Perm.avoids231_iff]
  constructor
  · intro h a b c habc hlt
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp habc
    have hlen : (permList σ).length = n := by simp [permList]
    have h0 := hf 0
    have h1 := hf 1
    have h2 := hf 2
    simp only [List.get_eq_getElem, permList, List.getElem_ofFn] at h0 h1 h2
    refine h ⟨⟨f 0, by have := (f 0).2; simp only [permList, List.length_ofFn] at this; omega⟩,
      ⟨⟨f 1, by have := (f 1).2; simp only [permList, List.length_ofFn] at this; omega⟩,
      ⟨⟨f 2, by have := (f 2).2; simp only [permList, List.length_ofFn] at this; omega⟩, ?_⟩⟩⟩
    have h01 : f 0 < f 1 := f.strictMono (by simp)
    have h12 : f 1 < f 2 := f.strictMono (show (1 : Fin 3) < 2 by decide)
    simp only [Fin.lt_def] at h01 h12 ⊢
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_one, List.getElem_cons_succ, Fin.val_two] at h0 h1 h2
    refine ⟨h01, h12, ?_, ?_⟩ <;> omega
  · rintro h ⟨i, j, k, hij, hjk, h1, h2⟩
    have hlen : (permList σ).length = n := by simp [permList]
    have := sublist_triple (l := permList σ) (i := i) (j := j) (k := k) hij hjk (by omega)
    simp only [permList, List.getElem_ofFn] at this
    exact h _ _ _ this ⟨h1, h2⟩

end Avoids231

namespace Equiv.Perm

/-- **`231`-avoiding permutations are counted by the Catalan numbers** (Stanley, *Catalan
Numbers*, item 116, p. 37, with the solution on p. 79). Exactly `Cₙ` permutations of `[n]`
avoid the pattern `231`. -/
theorem card_avoids231 (n : ℕ) :
    (univ.filter (Avoids231 (n := n))).card = catalan n := by
  rw [← BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  have hex : ∀ σ ∈ univ.filter (Avoids231 (n := n)),
      ∃ b : BinaryTree Unit, b.numNodes = n ∧ treeList b = permList σ := fun σ hσ ↦
    exists_treeList n _ (permList_perm σ)
      ((avoids231_iff_listAvoids231 σ).mp (mem_filter.mp hσ).2)
  refine card_bij (fun σ hσ ↦ Classical.choose (hex σ hσ)) (fun σ hσ ↦ ?_) ?_ ?_
  · exact BinaryTree.mem_treesOfNumNodesEq.mpr (Classical.choose_spec (hex σ hσ)).1
  · intro σ hσ τ hτ h
    have h' := (Classical.choose_spec (hex σ hσ)).2.symm.trans
      ((congrArg treeList h).trans (Classical.choose_spec (hex τ hτ)).2)
    have := List.ofFn_injective h'
    exact Equiv.ext fun i ↦ Fin.ext (congrFun this i)
  · intro b hb
    rw [BinaryTree.mem_treesOfNumNodesEq] at hb
    have hlen : (treeList b).length = n := by rw [(treeList_perm b).length_eq,
      List.length_range, hb]
    have hnd : (treeList b).Nodup := (treeList_perm b).nodup_iff.mpr List.nodup_range
    let f : Fin n → Fin n := fun i ↦ ⟨(treeList b)[i.val]'(by omega),
      hb ▸ mem_treeList.mp (List.getElem_mem _)⟩
    have hf : Function.Injective f := fun i j hij ↦ by
      have := (hnd.getElem_inj_iff).mp (congrArg Fin.val hij)
      exact Fin.ext this
    set σ := Equiv.ofBijective f hf.bijective_of_finite
    have hσ : permList σ = treeList b := List.ext_getElem (by simp [permList, hlen])
      fun i _ _ ↦ by simp [permList, σ, f]
    have hmem : σ ∈ univ.filter (Avoids231 (n := n)) := by
      rw [mem_filter, avoids231_iff_listAvoids231, hσ]
      exact ⟨mem_univ _, listAvoids231_treeList b⟩
    refine ⟨σ, hmem, treeList_injective ?_⟩
    rw [(Classical.choose_spec (hex σ hmem)).2, hσ]


end Equiv.Perm

/-- **Standard Young tableaux of shape `(n, n)`** (Stanley, *Catalan Numbers*, item 168,
p. 44). There are `Cₙ` standard Young tableaux whose shape has two rows of length `n`. -/
theorem standardCount_rect_two (n : ℕ) :
    TauCeti.standardCount (YoungDiagram.rect 2 n) = catalan n := by
  have key := TauCeti.standardCount_mul_prod_hookLength (YoungDiagram.rect 2 n)
  have hrow : ∀ i ∈ range 2, ∏ j ∈ range n, YoungDiagram.hookLength (YoungDiagram.rect 2 n) (i, j)
      = ∏ j ∈ range n, (n - 1 - j + (2 - i)) := fun i hi ↦ prod_congr rfl fun j hj ↦ by
    rw [mem_range] at hi hj
    simp only [YoungDiagram.hookLength_def, YoungDiagram.armLength_def,
      YoungDiagram.legLength_def, YoungDiagram.rowLen_rect, YoungDiagram.colLen_rect, hi, hj,
      ↓reduceIte]
    omega
  have hfact : ∀ c, ∏ j ∈ range n, (n - 1 - j + c) = ∏ j ∈ range n, (j + c) := fun c ↦
    prod_range_reflect (fun j ↦ j + c) n
  have h2 : ∏ j ∈ range n, (j + 2) = (n + 1).factorial := by
    rw [← prod_range_add_one_eq_factorial, prod_range_succ']
    simp
  rw [YoungDiagram.cells_rect, prod_product, prod_congr rfl hrow, prod_range_succ,
    prod_range_succ, prod_range_zero, one_mul, hfact, hfact, h2,
    show (2 - 1 : ℕ) = 1 from rfl, prod_range_add_one_eq_factorial, YoungDiagram.card_rect] at key
  have hc : catalan n * ((n + 1).factorial * n.factorial) = (2 * n).factorial := by
    have h1 := succ_mul_catalan_eq_centralBinom n
    have h3 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose, ← h1] at h3
    rw [← h3, Nat.factorial_succ]
    ring
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (key.trans hc.symm)

end COMB
