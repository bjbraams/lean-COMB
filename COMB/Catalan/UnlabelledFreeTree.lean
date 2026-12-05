/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Catalan.Graft
public import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Unlabelled free trees and rerooting

An unlabelled free tree is an isomorphism class of trees. Forgetting the root sends unlabelled
rooted trees to unlabelled free trees. This file connects the graph-theoretic rerooting of a
tree at a neighbouring vertex with the operation `COMB.UnlabelledRootedTree.graft`: if `x` and
`y` are adjacent vertices of a tree `G`, then `(G, x)` is `graft a b` and `(G, y)` is
`graft b a`, where `b` is the branch at `x` containing `y` and `a` is the branch at `y` containing
`x`. Consequently the centroid invariant `COMB.UnlabelledRootedTree.centroidPair` depends only on
the underlying free tree.

## Main definitions

* `COMB.edgeJoin GA GB a b`: the disjoint union of `GA` and `GB` with an edge from `a` to `b`.
* `COMB.branch hG x y h`: the component of `y` in the tree `G` with the vertex `x` deleted,
  rooted at `y`.
* `COMB.UnlabelledTree`: isomorphism classes of trees on the vertex sets `Fin n`.
* `COMB.UnlabelledRootedTree.toUnlabelledTree`: forgetting the root.

## Main results

* `COMB.mk_edgeJoin_inl`, `COMB.mk_edgeJoin_inr`: the two rootings of `edgeJoin GA GB a b` at
  the ends of the new edge are `graft (GA, a) (GB, b)` and `graft (GB, b) (GA, a)`.
* `COMB.exists_mk_eq_graft_branch`: rerooting a tree at a neighbour of the root.
* `COMB.UnlabelledRootedTree.toUnlabelledTree_graft_comm`: `graft a b` and `graft b a` have the
  same underlying free tree.
* `COMB.UnlabelledRootedTree.centroidPair_eq_of_toUnlabelledTree_eq`: rooted trees with the same
  underlying free tree have the same centroid invariant.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, (57), p. 481, with Note VII.26,
  pp. 481–482.
* F. Bergeron, G. Labelle and P. Leroux, *Combinatorial Species and Tree-like Structures*,
  §4.1, (5), p. 279.
-/

public section

namespace COMB

open SimpleGraph UnlabelledRootedTree

universe u v

/-! ### Joining two graphs by an edge -/

section EdgeJoin

variable {α : Type u} {β : Type v} {GA : SimpleGraph α} {GB : SimpleGraph β} {a : α} {b : β}

/-- The disjoint union of `GA` and `GB` together with an edge from `a` to `b`. -/
@[expose] def edgeJoin (GA : SimpleGraph α) (GB : SimpleGraph β) (a : α) (b : β) :
    SimpleGraph (α ⊕ β) :=
  (GA ⊕g GB) ⊔ edge (.inl a) (.inr b)

/-- Adjacency in `edgeJoin` between vertices of the first graph. -/
@[simp]
theorem edgeJoin_adj_inl_inl {p q : α} :
    (edgeJoin GA GB a b).Adj (.inl p) (.inl q) ↔ GA.Adj p q := by
  simp [edgeJoin, edge_adj]

/-- Adjacency in `edgeJoin` between vertices of the second graph. -/
@[simp]
theorem edgeJoin_adj_inr_inr {p q : β} :
    (edgeJoin GA GB a b).Adj (.inr p) (.inr q) ↔ GB.Adj p q := by
  simp [edgeJoin, edge_adj]

/-- The only edge of `edgeJoin` between the two graphs joins `a` and `b`. -/
@[simp]
theorem edgeJoin_adj_inl_inr {p : α} {q : β} :
    (edgeJoin GA GB a b).Adj (.inl p) (.inr q) ↔ p = a ∧ q = b := by
  simp [edgeJoin, edge_adj]

/-- The only edge of `edgeJoin` between the two graphs joins `a` and `b`. -/
@[simp]
theorem edgeJoin_adj_inr_inl {p : β} {q : α} :
    (edgeJoin GA GB a b).Adj (.inr p) (.inl q) ↔ p = b ∧ q = a := by
  rw [adj_comm, edgeJoin_adj_inl_inr, and_comm]

/-- Exchanging the two graphs of `edgeJoin`. -/
def edgeJoinComm : edgeJoin GA GB a b ≃g edgeJoin GB GA b a where
  toEquiv := Equiv.sumComm α β
  map_rel_iff' {x y} := by
    rcases x with p | p <;> rcases y with q | q <;> simp [and_comm]

/-- Projecting a walk in `edgeJoin` to the first graph, collapsing the second graph to `a`. -/
theorem reachable_elim_of_walk_edgeJoin {x y : α ⊕ β} (w : (edgeJoin GA GB a b).Walk x y) :
    GA.Reachable (x.elim id fun _ ↦ a) (y.elim id fun _ ↦ a) := by
  induction w with
  | nil => rfl
  | @cons x z y h w ih =>
    refine Reachable.trans ?_ ih
    rcases x with p | p <;> rcases z with q | q
    · exact (edgeJoin_adj_inl_inl.mp h).reachable
    · obtain ⟨rfl, -⟩ := edgeJoin_adj_inl_inr.mp h
      exact Reachable.refl _
    · obtain ⟨-, rfl⟩ := edgeJoin_adj_inr_inl.mp h
      exact Reachable.refl _
    · rfl

/-- If `edgeJoin GA GB a b` is a tree, then so is `GA`. -/
theorem isTree_left_of_isTree_edgeJoin (h : (edgeJoin GA GB a b).IsTree) : GA.IsTree := by
  have : Nonempty α := ⟨a⟩
  refine ⟨⟨fun p q ↦ ?_⟩, h.isAcyclic.comap
    ((Hom.ofLE le_sup_left).comp (Embedding.sumInl (G := GA) (H := GB)).toHom)
    Sum.inl_injective⟩
  obtain ⟨w⟩ := h.connected.preconnected (.inl p) (.inl q)
  exact reachable_elim_of_walk_edgeJoin w

/-- If `edgeJoin GA GB a b` is a tree, then so is `GB`. -/
theorem isTree_right_of_isTree_edgeJoin (h : (edgeJoin GA GB a b).IsTree) : GB.IsTree :=
  isTree_left_of_isTree_edgeJoin (edgeJoinComm.isTree_iff.mp h)

variable [Finite α] [Finite β]

/-- The root subtrees of `edgeJoin GA GB a b` rooted at `a`: those of `(GA, a)` together with
`(GB, b)`. -/
theorem children_mk_edgeJoin_inl (hA : GA.IsTree) (hB : GB.IsTree)
    (h : (edgeJoin GA GB a b).IsTree) :
    children (mk (edgeJoin GA GB a b) (.inl a) h) = mk GB b hB ::ₘ children (mk GA a hA) := by
  rw [children_mk, children_mk, childrenOf, childrenOf]
  let ι : (GA.induce {x | x ≠ a}) ⊕g GB ≃g (edgeJoin GA GB a b).induce {x | x ≠ .inl a} :=
    { toFun := fun z ↦ z.elim (fun p ↦ ⟨.inl p.1, fun hp ↦ p.2 (Sum.inl_injective hp)⟩)
        fun q ↦ ⟨.inr q, Sum.inr_ne_inl⟩
      invFun := fun ⟨z, hz⟩ ↦ match z, hz with
        | .inl p, hp => .inl ⟨p, fun h ↦ hp (congrArg _ h)⟩
        | .inr q, _ => .inr q
      left_inv := by rintro (p | q) <;> rfl
      right_inv := by rintro ⟨p | q, h⟩ <;> rfl
      map_rel_iff' := by
        rintro (p | p) (q | q)
        · simp
        · simpa using fun h ↦ absurd h p.2
        · simpa using fun _ h ↦ absurd h q.2
        · simp }
  have hR : (Set.toFinite {c : {x | x ≠ Sum.inl a} | (edgeJoin GA GB a b).Adj (.inl a) c}).toFinset
      = ((Set.toFinite {c : {x | x ≠ a} | GA.Adj a c}).toFinset.disjSum {b}).map
        ι.toEquiv.toEmbedding := by
    ext y
    obtain ⟨x, rfl⟩ := ι.toEquiv.surjective y
    rw [Finset.mem_map_equiv, Set.Finite.mem_toFinset, Equiv.symm_apply_apply, Set.mem_ofPred_eq]
    rcases x with p | q
    · simp [ι]
    · simp [ι, eq_comm]
  rw [hR, forestClasses_map ι (isAcyclic_sum (hA.isAcyclic.induce _) hB.isAcyclic),
    forestClasses_sum (hA.isAcyclic.induce _) hB.isAcyclic, forestClasses_singleton hB,
    add_comm, Multiset.singleton_add]

/-- `edgeJoin GA GB a b` rooted at `a` is `graft (GA, a) (GB, b)`. -/
theorem mk_edgeJoin_inl (hA : GA.IsTree) (hB : GB.IsTree) (h : (edgeJoin GA GB a b).IsTree) :
    mk (edgeJoin GA GB a b) (.inl a) h = graft (mk GA a hA) (mk GB b hB) :=
  (graft_eq_iff.mpr (children_mk_edgeJoin_inl hA hB h)).symm

/-- `edgeJoin GA GB a b` rooted at `b` is `graft (GB, b) (GA, a)`. -/
theorem mk_edgeJoin_inr (hA : GA.IsTree) (hB : GB.IsTree) (h : (edgeJoin GA GB a b).IsTree) :
    mk (edgeJoin GA GB a b) (.inr b) h = graft (mk GB b hB) (mk GA a hA) := by
  rw [← mk_edgeJoin_inl hB hA (edgeJoinComm.isTree_iff.mp h)]
  exact mk_eq_mk_iff.mpr ⟨edgeJoinComm, rfl⟩

end EdgeJoin

/-! ### Rerooting at a neighbour -/

section Reroot

variable {W : Type u} [Finite W] {G : SimpleGraph W}

/-- The branch of the tree `G` at `x` containing `y ≠ x`: the component of `y` in `G` with `x`
deleted, rooted at `y`. -/
@[expose] noncomputable def branch (hG : G.IsTree) (x y : W) (h : y ≠ x) : UnlabelledRootedTree :=
  mk ((G.induce {z | z ≠ x}).connectedComponentMk ⟨y, h⟩).toSimpleGraph
    ⟨⟨y, h⟩, ConnectedComponent.connectedComponentMk_mem⟩
    ((hG.isAcyclic.induce _).isTree_connectedComponent _)

/-- The root subtrees of `(G, x)` are the branches at `x` through the neighbours of `x`. -/
theorem mem_childrenOf_iff {hG : G.IsTree} {x : W} {c : UnlabelledRootedTree} :
    c ∈ childrenOf G x hG ↔ ∃ y, ∃ h : G.Adj x y, branch hG x y h.ne' = c := by
  rw [childrenOf, forestClasses, Multiset.mem_map]
  constructor
  · rintro ⟨⟨y, hy⟩, hR, rfl⟩
    rw [Finset.mem_val, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hR
    exact ⟨y, hR, rfl⟩
  · rintro ⟨y, h, rfl⟩
    refine ⟨⟨y, h.ne'⟩, ?_, rfl⟩
    rw [Finset.mem_val, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact h

/-- **Rerooting.** If `x` and `y` are adjacent in the tree `G`, then `(G, x) = graft a b` and
`(G, y) = graft b a`, where `b` is the branch at `x` containing `y`. -/
theorem exists_mk_eq_graft_branch (hG : G.IsTree) {x y : W} (hxy : G.Adj x y) :
    ∃ a, mk G x hG = graft a (branch hG x y hxy.ne') ∧
      mk G y hG = graft (branch hG x y hxy.ne') a := by
  classical
  set K := (G.induce {z | z ≠ x}).connectedComponentMk ⟨y, hxy.ne'⟩ with hK
  let P : W → Prop := fun z ↦ ∃ hz : z ≠ x, (⟨z, hz⟩ : {z | z ≠ x}) ∈ K
  have hPx : ¬P x := fun ⟨h, _⟩ ↦ h rfl
  have hPy : P y := ⟨hxy.ne', ConnectedComponent.connectedComponentMk_mem⟩
  have hcross : ∀ z w, ¬P z → P w → (G.Adj z w ↔ z = x ∧ w = y) := by
    rintro z w hz ⟨hwx, hwK⟩
    refine ⟨fun hzw ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hxy⟩
    have hzx : z = x := by
      by_contra hzx
      refine hz ⟨hzx, ?_⟩
      rw [hK, mem_connectedComponentMk_iff] at hwK ⊢
      exact (Adj.reachable (induce_adj.mpr hzw)).trans hwK
    subst hzx
    rw [hK, mem_connectedComponentMk_iff] at hwK
    have hF := isRootedForest_induce_ne_of_isTree hG z
    have := hF.eq_of_reachable (by rw [Set.Finite.mem_toFinset]; exact hzw)
      (by rw [Set.Finite.mem_toFinset]; exact hxy) hwK
    exact ⟨rfl, congrArg Subtype.val this⟩
  let A : Set W := {z | ¬P z}
  let e : W ≃ A ⊕ K :=
    { toFun := fun z ↦ if h : P z then .inr ⟨⟨z, h.1⟩, h.2⟩ else .inl ⟨z, h⟩
      invFun := Sum.elim Subtype.val fun w ↦ w.1.1
      left_inv := fun z ↦ by by_cases h : P z <;> simp [h]
      right_inv := by
        rintro (⟨z, hz⟩ | ⟨⟨z, hz⟩, hzK⟩)
        · simp [show ¬P z from hz]
        · simp [show P z from ⟨hz, hzK⟩] }
  have he : ∀ z (h : P z), e z = .inr ⟨⟨z, h.1⟩, h.2⟩ := fun z h ↦ dite_eq_left h
  have he' : ∀ z (h : ¬P z), e z = .inl ⟨z, h⟩ := fun z h ↦ dite_eq_right h
  let σ : G ≃g edgeJoin (G.induce A) K.toSimpleGraph ⟨x, hPx⟩ ⟨⟨y, hxy.ne'⟩, hPy.2⟩ :=
    { toEquiv := e
      map_rel_iff' := fun {z w} ↦ by
        by_cases hz : P z <;> by_cases hw : P w
        · rw [he z hz, he w hw, edgeJoin_adj_inr_inr]
          simp [ConnectedComponent.toSimpleGraph]
        · rw [he z hz, he' w hw, edgeJoin_adj_inr_inl, adj_comm, hcross w z hw hz]
          simp [and_comm]
        · rw [he' z hz, he w hw, edgeJoin_adj_inl_inr, hcross z w hz hw]
          simp
        · rw [he' z hz, he' w hw, edgeJoin_adj_inl_inl]
          simp }
  have hJ := σ.isTree_iff.mp hG
  have hA := isTree_left_of_isTree_edgeJoin hJ
  have hB := isTree_right_of_isTree_edgeJoin hJ
  refine ⟨mk (G.induce A) ⟨x, hPx⟩ hA, ?_, ?_⟩
  · exact (mk_eq_mk_iff.mpr ⟨σ, he' x hPx⟩).trans (mk_edgeJoin_inl hA hB hJ)
  · exact (mk_eq_mk_iff.mpr ⟨σ, he y hPy⟩).trans (mk_edgeJoin_inr hA hB hJ)

end Reroot

/-! ### Unlabelled free trees -/

/-- Trees whose vertex set is `Fin n` for some `n`. -/
abbrev FreeTreeData : Type := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}

/-- Isomorphism of trees. -/
instance FreeTreeData.setoid : Setoid FreeTreeData where
  r a b := Nonempty (a.2.1 ≃g b.2.1)
  iseqv :=
    { refl := fun _ ↦ ⟨Iso.refl⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩ }

/-- Unlabelled free trees: isomorphism classes of trees on the vertex sets `Fin n`. -/
abbrev UnlabelledTree : Type := Quotient FreeTreeData.setoid

namespace UnlabelledTree

/-- The unlabelled free tree of a tree on a finite type. -/
@[expose] noncomputable def mk {W : Type*} [Finite W] (G : SimpleGraph W) (hG : G.IsTree) :
    UnlabelledTree :=
  Quotient.mk _ ⟨Nat.card W, G.map (Finite.equivFin W).toEmbedding,
    (Iso.map (Finite.equivFin W) G).isTree_iff.mp hG⟩

/-- Two trees have the same class exactly when they are isomorphic. -/
theorem mk_eq_mk_iff {W W' : Type*} [Finite W] [Finite W'] {G : SimpleGraph W}
    {G' : SimpleGraph W'} {hG : G.IsTree} {hG' : G'.IsTree} :
    mk G hG = mk G' hG' ↔ Nonempty (G ≃g G') := by
  rw [mk, mk, Quotient.eq]
  exact ⟨fun ⟨e⟩ ↦ ⟨((Iso.map _ G).trans e).trans (Iso.map _ G').symm⟩,
    fun ⟨e⟩ ↦ ⟨((Iso.map _ G).symm.trans e).trans (Iso.map _ G')⟩⟩

/-- The class of a tree on `Fin n`. -/
theorem mk_fin {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.IsTree) :
    (Quotient.mk _ ⟨n, G, hG⟩ : UnlabelledTree) = mk G hG :=
  Quotient.sound ⟨Iso.map (Finite.equivFin (Fin n)) G⟩

/-- Every unlabelled free tree is the class of a tree on some `Fin n`. -/
@[elab_as_elim]
theorem ind {P : UnlabelledTree → Prop}
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.IsTree), P (mk G hG))
    (a : UnlabelledTree) : P a :=
  Quotient.inductionOn a fun ⟨n, G, hG⟩ ↦ mk_fin G hG ▸ h n G hG

/-- The number of vertices of an unlabelled free tree. -/
@[expose] def size : UnlabelledTree → ℕ :=
  Quotient.lift (fun a ↦ a.1) fun _ _ ⟨e⟩ ↦ by
    simpa using Fintype.card_congr e.toEquiv

/-- The size of the class of a tree is its number of vertices. -/
@[simp]
theorem size_mk {W : Type*} [Finite W] (G : SimpleGraph W) (hG : G.IsTree) :
    size (mk G hG) = Nat.card W :=
  rfl

end UnlabelledTree

namespace UnlabelledRootedTree

/-- The unlabelled free tree underlying an unlabelled rooted tree: forget the root. -/
@[expose] def toUnlabelledTree : UnlabelledRootedTree → UnlabelledTree :=
  Quotient.map (fun a ↦ ⟨a.1, a.2.1.1, a.2.2⟩) fun _ _ ⟨e, _⟩ ↦ ⟨e⟩

/-- Forgetting the root of the class of a rooted tree. -/
@[simp]
theorem toUnlabelledTree_mk {W : Type*} [Finite W] (G : SimpleGraph W) (r : W)
    (hG : G.IsTree) : toUnlabelledTree (mk G r hG) = UnlabelledTree.mk G hG :=
  rfl

/-- Forgetting the root preserves the number of vertices. -/
@[simp]
theorem size_toUnlabelledTree (s : UnlabelledRootedTree) :
    (toUnlabelledTree s).size = size s := by
  induction s using ind with
  | h n G r hG => simp

/-- Every unlabelled free tree has a root. -/
theorem toUnlabelledTree_surjective : Function.Surjective toUnlabelledTree := by
  intro F
  induction F using UnlabelledTree.ind with
  | h n G hG =>
    obtain ⟨r⟩ := hG.connected.nonempty
    exact ⟨mk G r hG, rfl⟩

/-- `graft a b` and `graft b a` are two rootings of the same free tree. -/
theorem toUnlabelledTree_graft_comm (a b : UnlabelledRootedTree) :
    toUnlabelledTree (graft a b) = toUnlabelledTree (graft b a) := by
  obtain ⟨s, hs⟩ : ∃ s, s = graft a b := ⟨_, rfl⟩
  induction s using ind with
  | h n G r hG =>
    have hb : b ∈ childrenOf G r hG := by
      rw [← children_mk, hs, children_graft]
      exact Multiset.mem_cons_self b _
    obtain ⟨y, hry, rfl⟩ := mem_childrenOf_iff.mp hb
    obtain ⟨c, h1, h2⟩ := exists_mk_eq_graft_branch hG hry
    obtain rfl := graft_left_injective (hs.symm.trans h1)
    rw [← hs, ← h2, toUnlabelledTree_mk, toUnlabelledTree_mk]

/-- Heavy steps do not change the underlying free tree. -/
theorem toUnlabelledTree_centroid (s : UnlabelledRootedTree) :
    toUnlabelledTree (centroid s) = toUnlabelledTree s := by
  have h := reflTransGen_centroid s
  generalize centroid s = c at h ⊢
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨a, b, -, rfl, rfl⟩ := heavyStep_iff.mp h
    rw [← ih, toUnlabelledTree_graft_comm]

/-- Heavy steps do not change the number of vertices. -/
theorem size_centroid (s : UnlabelledRootedTree) : size (centroid s) = size s := by
  rw [← size_toUnlabelledTree, toUnlabelledTree_centroid, size_toUnlabelledTree]

/-- All rootings of a tree have the same centroid invariant. -/
theorem centroidPair_mk_eq {W : Type*} [Finite W] {G : SimpleGraph W} (hG : G.IsTree) (x y : W) :
    centroidPair (mk G x hG) = centroidPair (mk G y hG) := by
  obtain ⟨w⟩ := hG.connected.preconnected x y
  induction w with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨a, h1, h2⟩ := exists_mk_eq_graft_branch hG h
    rw [h1, centroidPair_graft_comm, ← h2, ih]

/-- Rooted trees with the same underlying free tree have the same centroid invariant. -/
theorem centroidPair_eq_of_toUnlabelledTree_eq {s t : UnlabelledRootedTree}
    (h : toUnlabelledTree s = toUnlabelledTree t) : centroidPair s = centroidPair t := by
  induction s using ind with
  | h n G r hG =>
    induction t using ind with
    | h m G' r' hG' =>
      rw [toUnlabelledTree_mk, toUnlabelledTree_mk, UnlabelledTree.mk_eq_mk_iff] at h
      obtain ⟨σ⟩ := h
      rw [centroidPair_mk_eq hG r (σ.symm r')]
      exact congrArg centroidPair (mk_eq_mk_iff.mpr ⟨σ, σ.apply_symm_apply r'⟩)

end UnlabelledRootedTree

end COMB
