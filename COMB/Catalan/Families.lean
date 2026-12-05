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

/-- **Triangulations are counted by the Catalan numbers** (Stanley, *Catalan Numbers*,
Theorem 1.5.1, p. 8, and item 1, p. 15). A convex `(n + 2)`-gon has `Cₙ` triangulations. -/
theorem card_triangulations (n : ℕ) : (triangulations (n + 2)).card = catalan n := by
  sorry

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

/-- **`231`-avoiding permutations are counted by the Catalan numbers** (Stanley, *Catalan
Numbers*, item 116, p. 37, with the solution on p. 79). Exactly `Cₙ` permutations of `[n]`
avoid the pattern `231`. -/
theorem card_avoids231 (n : ℕ) :
    (univ.filter (Avoids231 (n := n))).card = catalan n := by
  sorry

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
