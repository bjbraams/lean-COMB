/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Catalan.UnlabelledRootedTree
public import Mathlib.Data.Sym.Sym2

/-!
# Grafting unlabelled rooted trees and the centroid

Joining the roots of two rooted trees `a` and `b` by an edge and keeping the root of `a` gives
the rooted tree `graft a b`, whose root subtrees are those of `a` together with `b`. Rerooting
`graft a b` at the old root of `b` gives `graft b a`. Moving the root repeatedly into a root
subtree with more than half of the vertices ends at a root none of whose subtrees holds more than
half of the vertices: a centroid. A tree has either one centroid or two adjacent centroids, and
the second case occurs exactly when the tree is `graft a b` with `a` and `b` of equal size.

This file develops these facts for unlabelled rooted trees, using only the description of a
rooted tree by the multiset of its root subtrees. The invariant `centroidPair` (the class of the
tree rooted at its centroid, or the pair of halves in the bicentroidal case) is unchanged under
rerooting at a neighbouring vertex; it is the combinatorial content of Otter's formula for
unlabelled free trees.

## Main definitions

* `COMB.UnlabelledRootedTree.graft a b`: the rooted tree whose root subtrees are those of `a`
  together with `b`.
* `COMB.UnlabelledRootedTree.HeavyStep s t`: `t` is obtained from `s` by moving the root into a
  root subtree with more than half of the vertices.
* `COMB.UnlabelledRootedTree.IsBalanced s`: no root subtree holds more than half of the vertices.
* `COMB.UnlabelledRootedTree.centroid s`: the end of the heavy steps starting from `s`.
* `COMB.UnlabelledRootedTree.centroidPair s`: `s(a, b)` if `centroid s = graft a b` with `a, b` of
  equal size, and `s(centroid s, centroid s)` otherwise.

## Main results

* `COMB.UnlabelledRootedTree.graft_eq_graft_iff_of_size_le`: `graft a b` determines `a` and `b`
  when `a` has at most as many vertices as `b`.
* `COMB.UnlabelledRootedTree.centroidPair_graft_comm`: rerooting at a neighbour of the root does
  not change `centroidPair`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, (57), p. 481, with Note VII.26,
  pp. 481–482.
* F. Bergeron, G. Labelle and P. Leroux, *Combinatorial Species and Tree-like Structures*,
  §4.1, (5), p. 279.
-/

public section

namespace COMB

namespace UnlabelledRootedTree

/-- Every unlabelled rooted tree has at least one vertex. -/
theorem size_pos (a : UnlabelledRootedTree) : 0 < size a := by
  have := sum_map_size_children a
  omega

/-- A root subtree has fewer vertices than the tree. -/
theorem size_lt_of_mem_children {a b : UnlabelledRootedTree} (h : b ∈ children a) :
    size b < size a := by
  have h1 := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem size h)
  have := sum_map_size_children a
  omega

/-! ### Grafting -/

/-- `graft a b`: the rooted tree obtained by joining the root of `a` to the root of `b` by an
edge, rooted at the root of `a`. Its root subtrees are those of `a` together with `b`. -/
noncomputable def graft (a b : UnlabelledRootedTree) : UnlabelledRootedTree :=
  (exists_children_eq (b ::ₘ children a)).choose

/-- The root subtrees of `graft a b` are those of `a` together with `b`. -/
theorem children_graft (a b : UnlabelledRootedTree) :
    children (graft a b) = b ::ₘ children a :=
  (exists_children_eq _).choose_spec

/-- `graft a b` is characterized by its root subtrees. -/
theorem graft_eq_iff {a b c : UnlabelledRootedTree} :
    graft a b = c ↔ children c = b ::ₘ children a :=
  ⟨fun h ↦ h ▸ children_graft a b, fun h ↦ children_injective (by rw [children_graft, h])⟩

/-- The size of `graft a b` is the sum of the sizes. -/
@[simp]
theorem size_graft (a b : UnlabelledRootedTree) : size (graft a b) = size a + size b := by
  have h1 := sum_map_size_children (graft a b)
  have h2 := sum_map_size_children a
  rw [children_graft, Multiset.map_cons, Multiset.sum_cons] at h1
  omega

/-- A root subtree `b` of `s` splits off: `s = graft a b` for some `a`. -/
theorem exists_graft_eq {s b : UnlabelledRootedTree} (h : b ∈ children s) :
    ∃ a, graft a b = s := by
  classical
  obtain ⟨a, ha⟩ := exists_children_eq ((children s).erase b)
  exact ⟨a, graft_eq_iff.mpr (by rw [ha, Multiset.cons_erase h])⟩

/-- `graft a b` determines `a` given `b`. -/
theorem graft_left_injective {a a' b : UnlabelledRootedTree} (h : graft a b = graft a' b) :
    a = a' := by
  have := congrArg children h
  rw [children_graft, children_graft, Multiset.cons_inj_right] at this
  exact children_injective this

/-- `graft a b` determines `a` and `b` when `a` has at most as many vertices as `b`. -/
theorem graft_eq_graft_iff_of_size_le {a b a' b' : UnlabelledRootedTree} (hab : size a ≤ size b)
    (hab' : size a' ≤ size b') : graft a b = graft a' b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩
  by_cases hb : b = b'
  · subst hb
    exact ⟨graft_left_injective h, rfl⟩
  · exfalso
    have hc := congrArg children h
    rw [children_graft, children_graft] at hc
    have h1 : b' ∈ children a :=
      (Multiset.mem_cons.mp (hc ▸ Multiset.mem_cons_self b' _)).resolve_left (Ne.symm hb)
    have h2 : b ∈ children a' :=
      (Multiset.mem_cons.mp (hc.symm ▸ Multiset.mem_cons_self b _)).resolve_left hb
    have := size_lt_of_mem_children h1
    have := size_lt_of_mem_children h2
    omega

/-! ### Moving the root towards the centroid -/

/-- `HeavyStep s t`: `s = graft a b` with `a` smaller than `b`, and `t = graft b a` is `s`
rerooted at the root of `b`, the root subtree holding more than half of the vertices. -/
def HeavyStep (s t : UnlabelledRootedTree) : Prop :=
  ∃ a b, size a < size b ∧ graft a b = s ∧ graft b a = t

/-- A rooted tree is balanced if no root subtree holds more than half of the vertices, that is,
if the root is a centroid. -/
def IsBalanced (s : UnlabelledRootedTree) : Prop :=
  ∀ b ∈ children s, 2 * size b ≤ size s

/-- The defining property of `HeavyStep`. -/
theorem heavyStep_iff {s t : UnlabelledRootedTree} :
    HeavyStep s t ↔ ∃ a b, size a < size b ∧ graft a b = s ∧ graft b a = t :=
  Iff.rfl

/-- The defining property of `IsBalanced`. -/
theorem isBalanced_iff {s : UnlabelledRootedTree} :
    IsBalanced s ↔ ∀ b ∈ children s, 2 * size b ≤ size s :=
  Iff.rfl

/-- At most one heavy step leaves a given rooted tree. -/
theorem HeavyStep.right_unique : Relator.RightUnique HeavyStep := by
  rintro s t t' ⟨a, b, hab, rfl, rfl⟩ ⟨a', b', hab', h, rfl⟩
  obtain ⟨rfl, rfl⟩ := (graft_eq_graft_iff_of_size_le hab'.le hab.le).mp h
  rfl

/-- A rooted tree is balanced exactly when no heavy step leaves it. -/
theorem isBalanced_iff_forall_not_heavyStep {s : UnlabelledRootedTree} :
    IsBalanced s ↔ ∀ t, ¬HeavyStep s t := by
  refine ⟨?_, fun h b hb ↦ ?_⟩
  · rintro h t ⟨a, b, hab, rfl, -⟩
    have := h b (by rw [children_graft]; exact Multiset.mem_cons_self b _)
    rw [size_graft] at this
    omega
  · by_contra hlt
    obtain ⟨a, rfl⟩ := exists_graft_eq hb
    rw [size_graft] at hlt
    exact h _ ⟨a, b, by omega, rfl, rfl⟩

/-- `graft a b` with `a` and `b` of equal size is balanced. -/
theorem isBalanced_graft_of_size_eq {a b : UnlabelledRootedTree} (h : size a = size b) :
    IsBalanced (graft a b) := by
  intro c hc
  rw [children_graft, Multiset.mem_cons] at hc
  rw [size_graft]
  rcases hc with rfl | hc
  · omega
  · have := size_lt_of_mem_children hc
    omega

/-- From every rooted tree, heavy steps lead to a balanced rooted tree. -/
theorem exists_reflTransGen_heavyStep_isBalanced (s : UnlabelledRootedTree) :
    ∃ c, Relation.ReflTransGen HeavyStep s c ∧ IsBalanced c := by
  suffices ∀ k s, (∀ a b, graft a b = s → size a < size b → size b < k) →
      ∃ c, Relation.ReflTransGen HeavyStep s c ∧ IsBalanced c from
    this (size s + 1) s fun a b h _ ↦ by rw [← h, size_graft]; omega
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hs
    by_cases hb : IsBalanced s
    · exact ⟨s, .refl, hb⟩
    obtain ⟨t, a, b, hab, rfl, rfl⟩ := not_forall_not.mp
      (mt isBalanced_iff_forall_not_heavyStep.mpr hb)
    obtain ⟨c, hc, hc'⟩ := ih (size b) (hs a b rfl hab) (graft b a) fun a' b' h hab' ↦ by
      have hm : b' ∈ a ::ₘ children b := by
        rw [← children_graft, ← h, children_graft]
        exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.mp hm with rfl | hm
      · exact hab
      · exact size_lt_of_mem_children hm
    exact ⟨c, .head ⟨a, b, hab, rfl, rfl⟩ hc, hc'⟩

/-- The centroid of a rooted tree: the balanced rooted tree reached by heavy steps, that is, the
same tree rerooted at a centroid. -/
noncomputable def centroid (s : UnlabelledRootedTree) : UnlabelledRootedTree :=
  (exists_reflTransGen_heavyStep_isBalanced s).choose

/-- Heavy steps lead from a rooted tree to its centroid. -/
theorem reflTransGen_centroid (s : UnlabelledRootedTree) :
    Relation.ReflTransGen HeavyStep s (centroid s) :=
  (exists_reflTransGen_heavyStep_isBalanced s).choose_spec.1

/-- The centroid is balanced. -/
theorem isBalanced_centroid (s : UnlabelledRootedTree) : IsBalanced (centroid s) :=
  (exists_reflTransGen_heavyStep_isBalanced s).choose_spec.2

/-- The centroid is the only balanced rooted tree reached by heavy steps. -/
theorem centroid_eq_of_reflTransGen {s c : UnlabelledRootedTree}
    (h : Relation.ReflTransGen HeavyStep s c) (hc : IsBalanced c) : centroid s = c := by
  have key : ∀ {u v : UnlabelledRootedTree}, IsBalanced u →
      Relation.ReflTransGen HeavyStep u v → u = v := fun hu huv ↦ by
    rcases huv.cases_head with h | ⟨w, huw, -⟩
    · exact h
    · exact absurd huw (isBalanced_iff_forall_not_heavyStep.mp hu w)
  rcases Relation.ReflTransGen.total_of_right_unique HeavyStep.right_unique
    (reflTransGen_centroid s) h with h' | h'
  · exact key (isBalanced_centroid s) h'
  · exact (key hc h').symm

/-- A balanced rooted tree is its own centroid. -/
theorem centroid_eq_self {s : UnlabelledRootedTree} (hs : IsBalanced s) : centroid s = s :=
  centroid_eq_of_reflTransGen .refl hs

/-- A heavy step does not change the centroid. -/
theorem HeavyStep.centroid_eq {s t : UnlabelledRootedTree} (h : HeavyStep s t) :
    centroid s = centroid t :=
  centroid_eq_of_reflTransGen (.head h (reflTransGen_centroid t)) (isBalanced_centroid t)

/-! ### The centroid invariant -/

open Classical in
/-- The centroid invariant of a rooted tree: `s(a, b)` if the centroid is `graft a b` with `a`
and `b` of equal size (two centroids, joined by the edge between the roots of `a` and `b`), and
`s(centroid s, centroid s)` otherwise (a single centroid). -/
noncomputable def centroidPair (s : UnlabelledRootedTree) : Sym2 UnlabelledRootedTree :=
  if h : ∃ p : UnlabelledRootedTree × UnlabelledRootedTree,
      size p.1 = size p.2 ∧ graft p.1 p.2 = centroid s then
    s(h.choose.1, h.choose.2)
  else s(centroid s, centroid s)

/-- The centroid invariant depends only on the centroid. -/
theorem centroidPair_eq_of_centroid_eq {s t : UnlabelledRootedTree}
    (h : centroid s = centroid t) : centroidPair s = centroidPair t := by
  unfold centroidPair
  rw [h]

/-- The centroid invariant of `graft a b` with `a` and `b` of equal size is `s(a, b)`. -/
theorem centroidPair_graft_of_size_eq {a b : UnlabelledRootedTree} (h : size a = size b) :
    centroidPair (graft a b) = s(a, b) := by
  have hc := centroid_eq_self (isBalanced_graft_of_size_eq h)
  have hex : ∃ p : UnlabelledRootedTree × UnlabelledRootedTree,
      size p.1 = size p.2 ∧ graft p.1 p.2 = centroid (graft a b) := ⟨(a, b), h, hc.symm⟩
  rw [centroidPair, dite_eq_left hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  obtain ⟨e1, e2⟩ := (graft_eq_graft_iff_of_size_le h1.le h.le).mp (h2.trans hc)
  rw [e1, e2]

/-- The centroid invariant of a rooted tree all of whose root subtrees hold fewer than half of
the vertices is `s(s, s)`. -/
theorem centroidPair_eq_of_forall_lt {s : UnlabelledRootedTree}
    (hs : ∀ b ∈ children s, 2 * size b < size s) : centroidPair s = s(s, s) := by
  have hc := centroid_eq_self fun b hb ↦ (hs b hb).le
  rw [centroidPair, dite_eq_right, hc]
  rintro ⟨⟨a, b⟩, h1, h2⟩
  rw [hc] at h2
  have := hs b (by rw [← h2, children_graft]; exact Multiset.mem_cons_self b _)
  rw [← h2, size_graft] at this
  dsimp only at h1 this
  omega

/-- **Rerooting invariance.** Moving the root of `graft a b` to the root of `b` does not change
the centroid invariant. -/
theorem centroidPair_graft_comm (a b : UnlabelledRootedTree) :
    centroidPair (graft a b) = centroidPair (graft b a) := by
  rcases lt_trichotomy (size a) (size b) with h | h | h
  · exact centroidPair_eq_of_centroid_eq (HeavyStep.centroid_eq ⟨a, b, h, rfl, rfl⟩)
  · rw [centroidPair_graft_of_size_eq h, centroidPair_graft_of_size_eq h.symm, Sym2.eq_swap]
  · exact (centroidPair_eq_of_centroid_eq (HeavyStep.centroid_eq ⟨b, a, h, rfl, rfl⟩)).symm

end UnlabelledRootedTree

end COMB
