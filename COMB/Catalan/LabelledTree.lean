/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.LagrangeInversion.General
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Labelled trees and forests

Enumeration of trees and rooted forests on the vertex set `[n] = Fin n`, and the tree function.

## Main definitions

* `COMB.treeFunction K`: the tree function `T(X) = ∑_{n ≥ 1} nⁿ⁻¹ Xⁿ / n!` over a `ℚ`-algebra.
* `COMB.IsRootedForest G R`: the simple graph `G` is a forest each of whose connected components
  contains exactly one vertex of `R`.
* `COMB.addRoots G R`: `G` on `Fin n` with a new vertex `last n` joined to the roots `R`; it is a
  tree exactly when `(G, R)` is a rooted forest (`COMB.isTree_addRoots_iff`).

## Main results

* `COMB.natCard_isTree`: Cayley's formula, `nⁿ⁻²` trees on `[n]`.
* `COMB.natCard_isTree_root`: `nⁿ⁻¹` rooted trees on `[n]`.
* `COMB.treeFunction_eq`: `T = X e^T`.
* `COMB.natCard_isTree_degree`: the number of trees on `[n]` with degrees `dᵢ` is the
  multinomial coefficient `(n - 2; d₁ - 1, …, dₙ - 1)`.
* `COMB.natCard_isRootedForest`: `C(n - 1, k - 1) nⁿ⁻ᵏ` rooted forests on `[n]` with `k` trees.
* `COMB.mul_natCard_isRootedForest_roots`: `k nⁿ⁻ᵏ⁻¹` rooted forests on `[n]` with roots
  `1, …, k`, stated as `n · (count) = k nⁿ⁻ᵏ` to include `k = n`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Proposition 5.3.1, p. 24, Proposition
  5.3.2, p. 26, and Example 5.4.4, (5.66), p. 44.
* M. Bóna (ed.), *Handbook of Enumerative Combinatorics*, Ch. 4, §4.5.1, p. 311.
* J. Pitman, *Combinatorial Stochastic Processes*, §10.1, (10.1)–(10.3), p. 208.
-/

public section

open PowerSeries

namespace COMB

section TreeDegrees

open Finset SimpleGraph

/-- Attach a new vertex `last m` to the vertex `j` of a graph on `Fin m`. -/
private def addLeaf {m : ℕ} (H : SimpleGraph (Fin m)) (j : Fin m) : SimpleGraph (Fin (m + 1)) :=
  H.map Fin.castSucc ⊔ edge j.castSucc (Fin.last m)

/-- Adjacency of old vertices in `addLeaf H j`. -/
private theorem addLeaf_adj_castSucc_castSucc {m : ℕ} (H : SimpleGraph (Fin m)) (j a b : Fin m) :
    (addLeaf H j).Adj a.castSucc b.castSucc ↔ H.Adj a b := by
  simp only [addLeaf, sup_adj, map_adj', edge_adj, Fin.castSucc_inj, ne_eq,
    Fin.castSucc_ne_last, and_false, false_and, or_self, or_false, exists_eq_right_right,
    exists_eq_right]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨H.ne_of_adj h, h⟩⟩

/-- The new vertex is adjacent exactly to `j`. -/
private theorem addLeaf_adj_castSucc_last {m : ℕ} (H : SimpleGraph (Fin m)) (j a : Fin m) :
    (addLeaf H j).Adj a.castSucc (Fin.last m) ↔ a = j := by
  simp [addLeaf, edge_adj, map_adj', Fin.castSucc_ne_last, eq_comm (a := Fin.last m)]

/-- The new vertex is adjacent exactly to `j`. -/
private theorem addLeaf_adj_last_castSucc {m : ℕ} (H : SimpleGraph (Fin m)) (j a : Fin m) :
    (addLeaf H j).Adj (Fin.last m) a.castSucc ↔ a = j := by
  rw [adj_comm, addLeaf_adj_castSucc_last]

/-- No loop at the new vertex. -/
private theorem addLeaf_not_adj_last_last {m : ℕ} (H : SimpleGraph (Fin m)) (j : Fin m) :
    ¬(addLeaf H j).Adj (Fin.last m) (Fin.last m) := (addLeaf H j).irrefl

/-- Removing the new vertex recovers `H`. -/
private theorem comap_addLeaf {m : ℕ} (H : SimpleGraph (Fin m)) (j : Fin m) :
    (addLeaf H j).comap Fin.castSucc = H := by
  ext a b
  simp only [comap_adj, addLeaf_adj_castSucc_castSucc]

/-- A graph in which `last m` is a leaf attached to `j` is obtained by attaching a leaf. -/
private theorem addLeaf_comap {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (j : Fin m)
    (hj : G.Adj j.castSucc (Fin.last m))
    (hu : ∀ x, G.Adj x (Fin.last m) → x = j.castSucc) :
    addLeaf (G.comap Fin.castSucc) j = G := by
  ext u v
  induction u using Fin.lastCases with
  | last =>
    induction v using Fin.lastCases with
    | last => exact iff_of_false (addLeaf_not_adj_last_last _ _) G.irrefl
    | cast b =>
      rw [addLeaf_adj_last_castSucc, adj_comm]
      constructor
      · rintro rfl; exact hj
      · intro h; exact Fin.castSucc_injective _ (hu _ h)
  | cast a =>
    induction v using Fin.lastCases with
    | last =>
      rw [addLeaf_adj_castSucc_last]
      constructor
      · rintro rfl; exact hj
      · intro h; exact Fin.castSucc_injective _ (hu _ h)
    | cast b =>
      rw [addLeaf_adj_castSucc_castSucc, comap_adj]

/-- Degrees of old vertices in `addLeaf H j`. -/
private theorem neighborSet_addLeaf_castSucc {m : ℕ} (H : SimpleGraph (Fin m)) (j i : Fin m) :
    ((addLeaf H j).neighborSet i.castSucc).ncard =
      (H.neighborSet i).ncard + if i = j then 1 else 0 := by
  have h : (addLeaf H j).neighborSet i.castSucc =
      Fin.castSucc '' H.neighborSet i ∪ {x | i = j ∧ x = Fin.last m} := by
    ext x
    induction x using Fin.lastCases with
    | last =>
      simp only [mem_neighborSet, addLeaf_adj_castSucc_last, Set.mem_union, Set.mem_image,
        Fin.castSucc_ne_last, and_false, exists_false, Set.mem_ofPred_eq, and_true, false_or]
    | cast b =>
      simp only [mem_neighborSet, addLeaf_adj_castSucc_castSucc, Set.mem_union, Set.mem_image,
        Fin.castSucc_inj, exists_eq_right, Set.mem_ofPred_eq, Fin.castSucc_ne_last, and_false,
        or_false]
  rw [h]
  split_ifs with hij
  · rw [Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Fin.castSucc_injective m)]
    · simp [hij]
    · rw [Set.disjoint_left]
      rintro _ ⟨y, -, rfl⟩ ⟨-, h⟩
      exact Fin.castSucc_ne_last y h
  · simp [hij, Set.ncard_image_of_injective _ (Fin.castSucc_injective m)]

/-- The new vertex has degree one. -/
private theorem neighborSet_addLeaf_last {m : ℕ} (H : SimpleGraph (Fin m)) (j : Fin m) :
    ((addLeaf H j).neighborSet (Fin.last m)).ncard = 1 := by
  rw [Set.ncard_eq_one]
  refine ⟨j.castSucc, Set.ext fun x ↦ ?_⟩
  induction x using Fin.lastCases with
  | last => simp [Fin.castSucc_ne_last, eq_comm (a := Fin.last m)]
  | cast b => simp [addLeaf_adj_last_castSucc]

/-- Attaching a leaf to a tree gives a tree. -/
private theorem isTree_addLeaf {m : ℕ} {H : SimpleGraph (Fin m)} (hH : H.IsTree) (j : Fin m) :
    (addLeaf H j).IsTree := by
  rw [isTree_iff_connected_and_card]
  constructor
  · have hφ : ∀ a b, H.Adj a b → (addLeaf H j).Adj a.castSucc b.castSucc :=
      fun a b h ↦ (addLeaf_adj_castSucc_castSucc H j a b).mpr h
    let φ : H →g addLeaf H j := ⟨Fin.castSucc, hφ _ _⟩
    have hr : ∀ u, (addLeaf H j).Reachable j.castSucc u := fun u ↦ by
      induction u using Fin.lastCases with
      | last => exact Adj.reachable ((addLeaf_adj_castSucc_last H j j).mpr rfl)
      | cast b => exact (hH.connected.preconnected j b).map φ
    exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩
  · have he : (addLeaf H j).edgeSet =
        Fin.castSuccEmb.sym2Map '' H.edgeSet ∪ {s(j.castSucc, Fin.last m)} := by
      rw [show addLeaf H j = H.map Fin.castSuccEmb ⊔ edge j.castSucc (Fin.last m) from rfl,
        edgeSet_sup, edgeSet_map, edgeSet_edge, sdiff_eq_left.mpr
        (Set.disjoint_singleton_left.mpr (by simp [Fin.castSucc_ne_last]))]
    have hcard := hH.ncard_edgeSet_add_one
    rw [Nat.card_fin] at hcard
    rw [Nat.card_coe_set_eq, he, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Function.Embedding.sym2Map Fin.castSuccEmb).injective,
      Set.ncard_singleton, Nat.card_fin]
    omega
    rw [Set.disjoint_singleton_right]
    rintro ⟨e, -, he'⟩
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.eq_iff] at he'
      rcases he' with ⟨-, h⟩ | ⟨h, -⟩ <;> exact Fin.castSucc_ne_last _ h

/-- Removing a leaf `last m` from a tree gives a tree. -/
private theorem isTree_comap_castSucc {m : ℕ} {G : SimpleGraph (Fin (m + 1))} (hG : G.IsTree)
    (hdeg : (G.neighborSet (Fin.last m)).ncard = 1) : (G.comap Fin.castSucc).IsTree := by
  classical
  refine ⟨?_, IsAcyclic.of_comap Fin.castSuccEmb hG.isAcyclic⟩
  have hd : G.degree (Fin.last m) = 1 := by rw [← ncard_neighborSet, hdeg]
  have hc := hG.connected.induce_compl_singleton_of_degree_eq_one hd
  let φ : G.induce {Fin.last m}ᶜ →g G.comap Fin.castSucc :=
    ⟨fun x ↦ x.1.castPred x.2, fun {x y} h ↦ by
      simp only [comap_adj]
      exact h⟩
  exact hc.map φ fun i ↦
    ⟨⟨i.castSucc, Fin.castSucc_ne_last i⟩, Fin.castPred_castSucc (Fin.castSucc_ne_last i)⟩

/-- The trees on `Fin n` in which vertex `i` has degree `d i`. -/
private noncomputable def treesDeg (n : ℕ) (d : Fin n → ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact univ.filter fun G ↦ G.IsTree ∧ ∀ i, (G.neighborSet i).ncard = d i

/-- Membership in `treesDeg n d`. -/
private theorem mem_treesDeg {n : ℕ} {d : Fin n → ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ treesDeg n d ↔ G.IsTree ∧ ∀ i, (G.neighborSet i).ncard = d i := by
  classical
  simp [treesDeg]

/-- A vertex of degree one has at most one neighbour. -/
private theorem eq_of_adj_last {m : ℕ} {G : SimpleGraph (Fin (m + 1))}
    (hdeg : (G.neighborSet (Fin.last m)).ncard = 1) {x y : Fin (m + 1)}
    (hx : G.Adj x (Fin.last m)) (hy : G.Adj y (Fin.last m)) : x = y := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hdeg
  have h1 : x ∈ G.neighborSet (Fin.last m) := hx.symm
  have h2 : y ∈ G.neighborSet (Fin.last m) := hy.symm
  rw [ha] at h1 h2
  exact h1.trans h2.symm

/-- Removing the leaf `last m` splits the trees with degrees `d` according to the neighbour
`j` of the leaf. -/
private theorem card_treesDeg_succ {m : ℕ} (d : Fin (m + 1) → ℕ) (hd : ∀ i, 1 ≤ d i)
    (hlast : d (Fin.last m) = 1) :
    #(treesDeg (m + 1) d) =
      ∑ j : Fin m, #(treesDeg m fun i ↦ d i.castSucc - if i = j then 1 else 0) := by
  classical
  have hsplit : treesDeg (m + 1) d = univ.biUnion fun j : Fin m ↦
      (treesDeg (m + 1) d).filter fun G ↦ G.Adj j.castSucc (Fin.last m) := by
    ext G
    simp only [mem_biUnion, mem_univ, mem_filter, true_and]
    constructor
    · intro hG
      have h1 := (mem_treesDeg.mp hG).2 (Fin.last m)
      rw [hlast] at h1
      obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h1
      have hxl : G.Adj (Fin.last m) x := by
        rw [← mem_neighborSet, hx]
        rfl
      have hx' : x ≠ Fin.last m := G.ne_of_adj hxl |>.symm
      refine ⟨x.castPred hx', hG, ?_⟩
      rw [Fin.castSucc_castPred]
      exact hxl.symm
    · rintro ⟨-, hG, -⟩
      exact hG
  rw [hsplit, card_biUnion]
  · refine sum_congr rfl fun j _ ↦ ?_
    refine card_nbij' (fun G ↦ G.comap Fin.castSucc) (fun H ↦ addLeaf H j) ?_ ?_ ?_ ?_
    · intro G hG
      simp only [mem_coe, mem_filter, mem_treesDeg] at hG ⊢
      obtain ⟨⟨hT, hdG⟩, hadj⟩ := hG
      have hl : (G.neighborSet (Fin.last m)).ncard = 1 := by rw [hdG, hlast]
      refine ⟨isTree_comap_castSucc hT hl, fun i ↦ ?_⟩
      have hGe := addLeaf_comap G j hadj fun x hx ↦ eq_of_adj_last hl hx hadj
      have := neighborSet_addLeaf_castSucc (G.comap Fin.castSucc) j i
      rw [hGe, hdG] at this
      omega
    · intro H hH
      simp only [mem_coe, mem_filter, mem_treesDeg] at hH ⊢
      obtain ⟨hT, hdH⟩ := hH
      refine ⟨⟨isTree_addLeaf hT j, fun v ↦ ?_⟩, (addLeaf_adj_castSucc_last H j j).mpr rfl⟩
      induction v using Fin.lastCases with
      | last => rw [neighborSet_addLeaf_last, hlast]
      | cast i =>
        rw [neighborSet_addLeaf_castSucc, hdH]
        have := hd i.castSucc
        split_ifs <;> omega
    · intro G hG
      simp only [mem_coe, mem_filter, mem_treesDeg] at hG
      obtain ⟨⟨-, hdG⟩, hadj⟩ := hG
      have hl : (G.neighborSet (Fin.last m)).ncard = 1 := by rw [hdG, hlast]
      exact addLeaf_comap G j hadj fun x hx ↦ eq_of_adj_last hl hx hadj
    · intro H _
      exact comap_addLeaf H j
  · intro j _ j' _ hjj'
    refine disjoint_left.mpr fun G hG hG' ↦ hjj' ?_
    rw [mem_filter] at hG hG'
    have hl : (G.neighborSet (Fin.last m)).ncard = 1 := by
      rw [(mem_treesDeg.mp hG.1).2, hlast]
    exact Fin.castSucc_injective _ (eq_of_adj_last hl hG.2 hG'.2)

/-- The number of trees with given degrees is invariant under relabelling. -/
private theorem card_treesDeg_comp {n : ℕ} (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    #(treesDeg n fun i ↦ d (σ i)) = #(treesDeg n d) := by
  have hc : ∀ (τ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (i : Fin n),
      ((G.comap τ).neighborSet i).ncard = (G.neighborSet (τ i)).ncard := fun τ G i ↦ by
    have : (G.comap τ).neighborSet i = τ ⁻¹' G.neighborSet (τ i) := by
      ext x
      simp
    rw [this, Set.ncard_preimage_of_injective_subset_range τ.injective (by simp)]
  refine card_nbij' (fun G ↦ G.comap σ.symm) (fun G ↦ G.comap σ) ?_ ?_ ?_ ?_
  · intro G hG
    simp only [mem_coe, mem_treesDeg] at hG ⊢
    refine ⟨(Iso.comap σ.symm G).isTree_iff.mpr hG.1, fun i ↦ ?_⟩
    rw [hc, hG.2, Equiv.apply_symm_apply]
  · intro G hG
    simp only [mem_coe, mem_treesDeg] at hG ⊢
    exact ⟨(Iso.comap σ G).isTree_iff.mpr hG.1, fun i ↦ by rw [hc, hG.2]⟩
  · intro G _
    ext a b
    simp
  · intro G _
    ext a b
    simp

/-- Multinomial coefficients are invariant under relabelling. -/
private theorem multinomial_comp {n : ℕ} (k : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    Nat.multinomial univ (fun i ↦ k (σ i)) = Nat.multinomial univ k := by
  simp only [Nat.multinomial]
  rw [Equiv.sum_comp σ k, Equiv.prod_comp σ fun i ↦ (k i).factorial]

/-- The Pascal recursion for multinomial coefficients. -/
private theorem multinomial_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) {N : ℕ}
    (hk : ∑ i, k i = N + 1) :
    Nat.multinomial univ k =
      ∑ j, if k j = 0 then 0 else Nat.multinomial univ fun i ↦ k i - if i = j then 1 else 0 := by
  set P := ∏ i, (k i).factorial
  have hP : 0 < P := prod_pos fun i _ ↦ Nat.factorial_pos _
  have hterm : ∀ j, P * (if k j = 0 then 0 else
      Nat.multinomial univ fun i ↦ k i - if i = j then 1 else 0) = k j * N.factorial := by
    intro j
    split_ifs with hj
    · rw [hj, mul_zero, zero_mul]
    have hsum : ∀ f : ι → ℕ, ∑ i, f i = f j + ∑ i ∈ univ.erase j, f i := fun f ↦
      (add_sum_erase _ _ (mem_univ j)).symm
    have hprod : ∀ f : ι → ℕ, ∏ i, f i = f j * ∏ i ∈ univ.erase j, f i := fun f ↦
      (mul_prod_erase _ _ (mem_univ j)).symm
    have herase : ∀ i ∈ univ.erase j, (k i - if i = j then 1 else 0) = k i := fun i hi ↦ by
      simp [ne_of_mem_erase hi]
    have hs : ∑ i, (k i - if i = j then 1 else 0) = N := by
      rw [hsum, sum_congr rfl herase] at ⊢
      rw [hsum] at hk
      simp only [↓reduceIte]
      have hk' : k j + (univ.erase j).sum k = N + 1 := hk
      omega
    have hspec := Nat.multinomial_spec univ fun i ↦ k i - if i = j then 1 else 0
    rw [hs] at hspec
    have hpr : (∏ i, (k i - if i = j then 1 else 0).factorial) * k j = P := by
      rw [hprod, prod_congr rfl fun i hi ↦ congrArg Nat.factorial (herase i hi)]
      simp only [↓reduceIte, P]
      rw [hprod fun i ↦ (k i).factorial]
      obtain ⟨t, ht⟩ : ∃ t, k j = t + 1 := ⟨k j - 1, by omega⟩
      rw [ht, Nat.add_sub_cancel, Nat.factorial_succ]
      ring
    rw [← hpr, ← hspec]
    ring
  refine Nat.eq_of_mul_eq_mul_left hP ?_
  rw [Nat.multinomial_spec, mul_sum, sum_congr rfl fun j _ ↦ hterm j, ← sum_mul, hk,
    Nat.factorial_succ]

/-- A tree with at least two vertices has no isolated vertex. -/
private theorem treesDeg_eq_empty {m : ℕ} (d : Fin (m + 2) → ℕ) {j : Fin (m + 2)} (hj : d j = 0) :
    treesDeg (m + 2) d = ∅ := by
  refine eq_empty_of_forall_notMem fun G hG ↦ ?_
  obtain ⟨hT, hdG⟩ := mem_treesDeg.mp hG
  obtain ⟨u, hu⟩ : ∃ u, u ≠ j := by
    by_cases h : j = 0
    · exact ⟨1, by rw [h]; exact Fin.zero_ne_one.symm⟩
    · exact ⟨0, Ne.symm h⟩
  have hne := (hT.connected.preconnected j u).nonempty_neighborSet_left hu.symm
  have := (Set.ncard_pos (Set.toFinite _)).mpr hne
  rw [hdG, hj] at this
  exact lt_irrefl 0 this

/-- There is one tree on one vertex. -/
private theorem card_treesDeg_one : #(treesDeg 1 fun _ ↦ 0) = 1 := by
  rw [card_eq_one]
  refine ⟨⊥, eq_singleton_iff_unique_mem.mpr ⟨mem_treesDeg.mpr ⟨IsTree.of_subsingleton, ?_⟩,
    fun G _ ↦ ?_⟩⟩
  · intro i
    simp
  · ext a b
    simp only [bot_adj, iff_false]
    intro h
    exact G.ne_of_adj h (Subsingleton.elim a b)

/-- Lowering one positive entry by one lowers the sum by one. -/
private theorem sum_sub_ite_add_one {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) {j : ι}
    (hj : k j ≠ 0) : ∑ i, (k i - if i = j then 1 else 0) + 1 = ∑ i, k i := by
  have h3 : ∑ i ∈ univ.erase j, (k i - if i = j then 1 else 0) = ∑ i ∈ univ.erase j, k i :=
    sum_congr rfl fun i hi ↦ by simp [ne_of_mem_erase hi]
  have h4 := add_sum_erase univ (fun i ↦ k i - if i = j then 1 else 0) (mem_univ j)
  have h5 := add_sum_erase univ k (mem_univ j)
  rw [h3] at h4
  simp only [↓reduceIte] at h4
  have h6 : ∑ i ∈ univ.erase j, k i = (univ.erase j).sum k := rfl
  omega

/-- Dropping a last entry `d (last m) - 1 = 0` from a multinomial coefficient. -/
private theorem multinomial_castSucc {m : ℕ} (d : Fin (m + 1) → ℕ) (hlast : d (Fin.last m) = 1) :
    Nat.multinomial univ (fun i ↦ d i - 1) = Nat.multinomial univ fun i : Fin m ↦
      d i.castSucc - 1 := by
  simp only [Nat.multinomial, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, hlast,
    Nat.sub_self, add_zero, Nat.factorial_zero, mul_one]

/-- It suffices to count trees with given degrees when `d (last) = 1`. -/
private theorem card_treesDeg_of_last {M : ℕ}
    (h : ∀ d : Fin (M + 2) → ℕ, (∀ i, 1 ≤ d i) → ∑ i, (d i - 1) = M →
      d (Fin.last (M + 1)) = 1 → #(treesDeg (M + 2) d) = Nat.multinomial univ fun i ↦ d i - 1)
    (d : Fin (M + 2) → ℕ) (hd : ∀ i, 1 ≤ d i) (hs : ∑ i, (d i - 1) = M) :
    #(treesDeg (M + 2) d) = Nat.multinomial univ fun i ↦ d i - 1 := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, d ℓ = 1 := by
    by_contra hne
    push Not at hne
    have h1 : ∑ _i : Fin (M + 2), 1 ≤ ∑ i, (d i - 1) :=
      sum_le_sum fun i _ ↦ by have := hd i; have := hne i; omega
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  set σ := Equiv.swap ℓ (Fin.last (M + 1))
  have h' := h (fun i ↦ d (σ i)) (fun i ↦ hd _)
    (by rw [Equiv.sum_comp σ fun i ↦ d i - 1]; exact hs) (by simp [σ, hℓ])
  rw [card_treesDeg_comp, multinomial_comp (fun i ↦ d i - 1) σ] at h'
  exact h'

/-- The number of trees on `Fin (m + 2)` with degrees `d` is the multinomial coefficient
`(m; d₀ - 1, d₁ - 1, …)`. -/
private theorem card_treesDeg (m : ℕ) : ∀ d : Fin (m + 2) → ℕ, (∀ i, 1 ≤ d i) →
    ∑ i, (d i - 1) = m → #(treesDeg (m + 2) d) = Nat.multinomial univ fun i ↦ d i - 1 := by
  induction m with
  | zero =>
    refine card_treesDeg_of_last fun d hd hs hlast ↦ ?_
    have h0 : ∀ i, d i - 1 = 0 := fun i ↦ (sum_eq_zero_iff.mp hs) i (mem_univ i)
    rw [card_treesDeg_succ (m := 1) d hd hlast, Fin.sum_univ_one]
    have : (fun i : Fin 1 ↦ d i.castSucc - if i = 0 then 1 else 0) = fun _ ↦ 0 := by
      funext i
      obtain rfl := Fin.fin_one_eq_zero i
      have := h0 (Fin.castSucc 0)
      simp only [↓reduceIte]
      omega
    rw [this, card_treesDeg_one]
    simp [Nat.multinomial, h0]
  | succ m ih =>
    refine card_treesDeg_of_last fun d hd hs hlast ↦ ?_
    rw [card_treesDeg_succ (m := m + 2) d hd hlast, multinomial_castSucc d hlast]
    have hk : ∑ i : Fin (m + 2), (d i.castSucc - 1) = m + 1 := by
      rw [Fin.sum_univ_castSucc, hlast, Nat.sub_self, add_zero] at hs
      exact hs
    rw [multinomial_eq_sum _ hk]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · exact card_eq_zero.mpr (treesDeg_eq_empty _ (j := j) (by simp only [↓reduceIte]; omega))
    · have hfun : (fun i ↦ (d i.castSucc - if i = j then 1 else 0) - 1) =
          fun i ↦ d i.castSucc - 1 - if i = j then 1 else 0 := by
        funext i
        split_ifs <;> omega
      have hdj : ∀ i, 1 ≤ d i.castSucc - if i = j then 1 else 0 := fun i ↦ by
        by_cases h : i = j
        · subst h
          simp only [↓reduceIte]
          omega
        · simp only [h, ↓reduceIte, Nat.sub_zero]
          exact hd _
      rw [ih _ hdj ?_, hfun]
      rw [hfun]
      have := sum_sub_ite_add_one (fun i : Fin (m + 2) ↦ d i.castSucc - 1) hj
      omega

/-- Every vertex of a tree with at least two vertices has a neighbour. -/
private theorem one_le_ncard_of_isTree {m : ℕ} {G : SimpleGraph (Fin (m + 2))} (hT : G.IsTree)
    (j : Fin (m + 2)) : 1 ≤ (G.neighborSet j).ncard := by
  obtain ⟨u, hu⟩ : ∃ u, u ≠ j := by
    by_cases h : j = 0
    · exact ⟨1, by rw [h]; exact Fin.zero_ne_one.symm⟩
    · exact ⟨0, Ne.symm h⟩
  exact (Set.ncard_pos (Set.toFinite _)).mpr
    ((hT.connected.preconnected j u).nonempty_neighborSet_left hu.symm)

/-- In a tree on `m + 2` vertices, `∑ᵢ (deg i - 1) = m`. -/
private theorem sum_ncard_sub_one_of_isTree {m : ℕ} {G : SimpleGraph (Fin (m + 2))}
    (hT : G.IsTree) :
    ∑ i, ((G.neighborSet i).ncard - 1) = m := by
  classical
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := hT.card_edgeFinset
  rw [Fintype.card_fin] at h2
  simp only [← ncard_neighborSet] at h1
  have h3 : ∑ i, ((G.neighborSet i).ncard - 1) + ∑ _i : Fin (m + 2), 1 =
      ∑ i, (G.neighborSet i).ncard := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (one_le_ncard_of_isTree hT i)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h3
  omega

end TreeDegrees

open Finset SimpleGraph in
/-- **Cayley's formula** (Stanley EC2, Proposition 5.3.2, p. 26). For `n ≥ 1` there are `nⁿ⁻²`
trees on the vertex set `[n]`. -/
theorem natCard_isTree {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {G : SimpleGraph (Fin n) // G.IsTree} = n ^ (n - 2) := by
  classical
  obtain rfl | ⟨m, rfl⟩ : n = 1 ∨ ∃ m, n = m + 2 := by
    rcases n with _ | _ | m
    · omega
    · exact Or.inl rfl
    · exact Or.inr ⟨m, rfl⟩
  · rw [show 1 - 2 = 0 from rfl, pow_zero, Nat.card_eq_one_iff_exists]
    refine ⟨⟨⊥, IsTree.of_subsingleton⟩, fun G ↦ Subtype.ext ?_⟩
    ext a b
    simp only [bot_adj, iff_false]
    intro h
    exact G.1.ne_of_adj h (Subsingleton.elim a b)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_eq_sum_card_fiberwise (f := fun G i ↦ (G.neighborSet i).ncard - 1)
      (t := piAntidiag univ m) fun G hG ↦ by
        rw [mem_coe, mem_filter] at hG
        rw [mem_coe, mem_piAntidiag]
        exact ⟨sum_ncard_sub_one_of_isTree hG.2, fun i _ ↦ mem_univ i⟩]
  rw [show m + 2 - 2 = m by omega]
  have hpow := Finset.sum_pow_eq_sum_piAntidiag (univ : Finset (Fin (m + 2))) (fun _ ↦ (1 : ℕ)) m
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, one_pow,
    prod_const_one] at hpow
  rw [hpow]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_piAntidiag] at hk
  have : (univ.filter fun G : SimpleGraph (Fin (m + 2)) ↦ G.IsTree).filter
      (fun G ↦ (fun i ↦ (G.neighborSet i).ncard - 1) = k) = treesDeg (m + 2) fun i ↦ k i + 1 := by
    ext G
    simp only [mem_filter, mem_univ, true_and, mem_treesDeg]
    constructor
    · rintro ⟨hT, hk'⟩
      refine ⟨hT, fun i ↦ ?_⟩
      have h1 : (G.neighborSet i).ncard - 1 = k i := congrFun hk' i
      have := one_le_ncard_of_isTree hT i
      omega
    · rintro ⟨hT, hk'⟩
      refine ⟨hT, funext fun i ↦ ?_⟩
      rw [hk' i, Nat.add_sub_cancel]
  rw [this, card_treesDeg m _ (fun i ↦ Nat.le_add_left 1 (k i)) (by simpa using hk.1)]
  simp

/-- **Rooted trees** (Stanley EC2, Proposition 5.3.2, p. 26). For `n ≥ 1` there are `nⁿ⁻¹`
rooted trees on the vertex set `[n]`, that is, pairs of a tree on `[n]` and a root. -/
theorem natCard_isTree_root {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree} = n ^ (n - 1) := by
  rw [Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := SimpleGraph.IsTree)),
    Nat.card_prod, natCard_isTree hn, Nat.card_eq_fintype_card, Fintype.card_fin]
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    simp
  · rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]

/-- The tree function `T(X) = ∑_{n ≥ 1} nⁿ⁻¹ Xⁿ / n!`, the exponential generating function of
rooted labelled trees, over a `ℚ`-algebra `K`. -/
noncomputable def treeFunction (K : Type*) [CommRing K] [Algebra ℚ K] : K⟦X⟧ :=
  mk fun n ↦ algebraMap ℚ K (if n = 0 then 0 else (n : ℚ) ^ (n - 1) / n.factorial)

/-- The coefficients of the tree function. -/
theorem coeff_treeFunction (K : Type*) [CommRing K] [Algebra ℚ K] (n : ℕ) :
    coeff n (treeFunction K) =
      algebraMap ℚ K (if n = 0 then 0 else (n : ℚ) ^ (n - 1) / n.factorial) :=
  coeff_mk _ _

/-- **The tree function satisfies `T = X e^T`** (Stanley EC2, Proposition 5.3.1, p. 24, and
Example 5.4.4, (5.66), p. 44). Over a `ℚ`-algebra, `T = X exp(T)`. -/
theorem treeFunction_eq (K : Type*) [CommRing K] [Algebra ℚ K] :
    treeFunction K = X * (exp K).subst (treeFunction K) := by
  suffices h : treeFunction K = PowerSeries.lagrangeSolution (exp K) by
    rw [h]
    exact PowerSeries.lagrangeSolution_eq _
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coeff_treeFunction]
  have h := PowerSeries.coeff_pow_of_eq_X_mul_subst
    (PowerSeries.constantCoeff_lagrangeSolution (exp K))
    (PowerSeries.lagrangeSolution_eq (exp K)) le_rfl hn
  rw [pow_one] at h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [h, coeff_treeFunction, exp_pow_eq_rescale_exp, coeff_rescale, coeff_exp]
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  rw [Algebra.smul_def, ← map_natCast (algebraMap ℚ K), ← map_pow, ← map_mul, ← map_mul]
  congr 1
  rw [show 0 + m + 1 - 1 = m by omega, Nat.factorial_succ, zero_add]
  push_cast
  field_simp

open Finset SimpleGraph in
/-- **Trees with given degrees** (Bóna (ed.), *Handbook of Enumerative Combinatorics*, Ch. 4,
§4.5.1, p. 311; Pitman, §10.1, p. 208). For `n ≥ 2` and `d₁, …, dₙ ≥ 1` with
`∑ᵢ (dᵢ - 1) = n - 2`, the number of trees on `[n]` in which vertex `i` has degree `dᵢ` is the
multinomial coefficient `(n - 2; d₁ - 1, …, dₙ - 1)`. -/
theorem natCard_isTree_degree {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i)
    (hsum : ∑ i, (d i - 1) = n - 2) :
    Nat.card {G : SimpleGraph (Fin n) // G.IsTree ∧ ∀ i, (G.neighborSet i).ncard = d i} =
      Nat.multinomial Finset.univ fun i ↦ d i - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ mem_treesDeg.symm),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_treesDeg m d hd (by rw [hsum]; rfl)

/-- A rooted forest on a vertex type `V` with root set `R`: an acyclic simple graph each of
whose connected components contains exactly one vertex of `R`. -/
def IsRootedForest {V : Type*} (G : SimpleGraph V) (R : Finset V) : Prop :=
  G.IsAcyclic ∧ ∀ v, ∃! r, r ∈ R ∧ G.Reachable v r

/-- The defining property of rooted forests. -/
theorem isRootedForest_iff {V : Type*} (G : SimpleGraph V) (R : Finset V) :
    IsRootedForest G R ↔ G.IsAcyclic ∧ ∀ v, ∃! r, r ∈ R ∧ G.Reachable v r :=
  Iff.rfl

section RootedForests

open Finset SimpleGraph

/-- Join a new vertex `last n` to every root in `R`. -/
def addRoots {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :
    SimpleGraph (Fin (n + 1)) :=
  G.map Fin.castSucc ⊔ fromEdgeSet ((fun r : Fin n ↦ s(r.castSucc, Fin.last n)) '' (R : Set _))

/-- Adjacency of old vertices in `addRoots G R`. -/
theorem addRoots_adj_castSucc_castSucc {n : ℕ} (G : SimpleGraph (Fin n))
    (R : Finset (Fin n)) (a b : Fin n) : (addRoots G R).Adj a.castSucc b.castSucc ↔ G.Adj a b := by
  have h1 : ∀ c : Fin n, Fin.last n ≠ c.castSucc := fun c h ↦ Fin.castSucc_ne_last c h.symm
  simp only [addRoots, sup_adj, map_adj', fromEdgeSet_adj, Set.mem_image, Sym2.eq_iff,
    Fin.castSucc_inj, ne_eq, h1, and_false, or_false, exists_false, false_and,
    exists_eq_right_right, exists_eq_right]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩

/-- The new vertex is adjacent exactly to the roots. -/
theorem addRoots_adj_castSucc_last {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))
    (a : Fin n) : (addRoots G R).Adj a.castSucc (Fin.last n) ↔ a ∈ R := by
  simp [addRoots, map_adj', fromEdgeSet_adj, Fin.castSucc_ne_last,
    eq_comm (a := Fin.last n)]

/-- Removing the new vertex recovers `G`. -/
private theorem comap_addRoots {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :
    (addRoots G R).comap Fin.castSucc = G := by
  ext a b
  simp only [comap_adj, addRoots_adj_castSucc_castSucc]

open scoped Classical in
/-- Every graph on `Fin (n + 1)` arises from its restriction and the neighbours of `last n`. -/
private theorem addRoots_comap {n : ℕ} (T : SimpleGraph (Fin (n + 1))) :
    addRoots (T.comap Fin.castSucc) (univ.filter fun r ↦ T.Adj r.castSucc (Fin.last n)) = T := by
  ext u v
  induction u using Fin.lastCases with
  | last =>
    induction v using Fin.lastCases with
    | last => exact iff_of_false (addRoots _ _).irrefl T.irrefl
    | cast b =>
      rw [adj_comm, addRoots_adj_castSucc_last, mem_filter, adj_comm]
      simp
  | cast a =>
    induction v using Fin.lastCases with
    | last =>
      rw [addRoots_adj_castSucc_last, mem_filter]
      simp
    | cast b => rw [addRoots_adj_castSucc_castSucc, comap_adj]

/-- The degree of the new vertex is the number of roots. -/
private theorem neighborSet_addRoots_last {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :
    ((addRoots G R).neighborSet (Fin.last n)).ncard = R.card := by
  have : (addRoots G R).neighborSet (Fin.last n) = Fin.castSucc '' (R : Set (Fin n)) := by
    ext x
    induction x using Fin.lastCases with
    | last => simp [Fin.castSucc_ne_last]
    | cast b => simp [mem_neighborSet, adj_comm, addRoots_adj_castSucc_last]
  rw [this, Set.ncard_image_of_injective _ (Fin.castSucc_injective n), Set.ncard_coe_finset]

/-- `addRoots G R` has `|R|` more edges than `G`. -/
private theorem ncard_edgeSet_addRoots {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :
    (addRoots G R).edgeSet.ncard = G.edgeSet.ncard + R.card := by
  have he : (addRoots G R).edgeSet = Fin.castSuccEmb.sym2Map '' G.edgeSet ∪
      (fun r : Fin n ↦ s(r.castSucc, Fin.last n)) '' (R : Set _) := by
    rw [show addRoots G R = G.map Fin.castSuccEmb ⊔
        fromEdgeSet ((fun r : Fin n ↦ s(r.castSucc, Fin.last n)) '' (R : Set _)) from rfl,
      edgeSet_sup, edgeSet_map, edgeSet_fromEdgeSet, sdiff_eq_left.mpr]
    rw [Set.disjoint_left]
    rintro _ ⟨r, -, rfl⟩
    simp [Fin.castSucc_ne_last]
  have hinj : Function.Injective fun r : Fin n ↦ s(r.castSucc, Fin.last n) := fun a b h ↦ by
    simp only [Sym2.eq_iff, Fin.castSucc_inj] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (Fin.castSucc_ne_last a)
  rw [he, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Function.Embedding.sym2Map Fin.castSuccEmb).injective,
    Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  rw [Set.disjoint_left]
  rintro _ ⟨e, -, rfl⟩ ⟨r, -, he'⟩
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.eq_iff] at he'
    rcases he' with ⟨-, h⟩ | ⟨-, h⟩ <;> exact Fin.castSucc_ne_last _ h.symm

/-- A rooted forest has one connected component per root. -/
private theorem card_cc_of_isRootedForest {n : ℕ} {G : SimpleGraph (Fin n)} {R : Finset (Fin n)}
    (h : IsRootedForest G R) : Nat.card G.ConnectedComponent = R.card := by
  have hb : Function.Bijective fun r : R ↦ G.connectedComponentMk r.1 := by
    refine ⟨fun r₁ r₂ he ↦ Subtype.ext ?_, fun c ↦ ?_⟩
    · exact (h.2 r₁).unique ⟨r₁.2, Reachable.refl _⟩ ⟨r₂.2, ConnectedComponent.eq.mp he⟩
    · induction c using ConnectedComponent.ind with
      | h v =>
        obtain ⟨r, ⟨hr, hvr⟩, -⟩ := h.2 v
        exact ⟨⟨r, hr⟩, ConnectedComponent.eq.mpr hvr.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- An acyclic graph in which every vertex reaches a root, with as many components as roots,
is a rooted forest. -/
private theorem isRootedForest_of_card {n : ℕ} {G : SimpleGraph (Fin n)} {R : Finset (Fin n)}
    (hA : G.IsAcyclic) (hex : ∀ v, ∃ r ∈ R, G.Reachable v r)
    (hc : Nat.card G.ConnectedComponent = R.card) : IsRootedForest G R := by
  have hs : Function.Surjective fun r : R ↦ G.connectedComponentMk r.1 := fun c ↦ by
    induction c using ConnectedComponent.ind with
    | h v =>
      obtain ⟨r, hr, hvr⟩ := hex v
      exact ⟨⟨r, hr⟩, ConnectedComponent.eq.mpr hvr.symm⟩
  have hb := (Nat.bijective_iff_surjective_and_card _).mpr
    ⟨hs, by rw [hc, Nat.card_eq_fintype_card, Fintype.card_coe]⟩
  refine ⟨hA, fun v ↦ ?_⟩
  obtain ⟨r, hr, hvr⟩ := hex v
  refine ⟨r, ⟨hr, hvr⟩, fun r' ⟨hr', hvr'⟩ ↦ ?_⟩
  have := @hb.1 ⟨r', hr'⟩ ⟨r, hr⟩ (ConnectedComponent.eq.mpr (hvr'.symm.trans hvr))
  exact congrArg Subtype.val this

/-- A walk to the new vertex in `addRoots G R` gives a path in `G` to some root. -/
private theorem reachable_of_walk_addRoots {n : ℕ} {G : SimpleGraph (Fin n)} {R : Finset (Fin n)}
    {x y : Fin (n + 1)} (p : (addRoots G R).Walk x y) (hy : y = Fin.last n) :
    ∀ v, x = v.castSucc → ∃ r ∈ R, G.Reachable v r := by
  induction p with
  | nil =>
    intro v hv
    exact absurd (hv.symm.trans hy) (Fin.castSucc_ne_last v)
  | @cons u z t hadj p ih =>
    intro v hv
    subst hv
    obtain ⟨w, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last z
    · obtain ⟨r, hr, hwr⟩ := ih hy w rfl
      exact ⟨r, hr, (Adj.reachable ((addRoots_adj_castSucc_castSucc G R v w).mp hadj)).trans hwr⟩
    · exact ⟨v, (addRoots_adj_castSucc_last G R v).mp hadj, Reachable.refl _⟩

/-- Joining the roots of `G` to a new vertex gives a tree exactly when `(G, R)` is a rooted
forest. -/
theorem isTree_addRoots_iff {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :
    (addRoots G R).IsTree ↔ IsRootedForest G R := by
  have hE := ncard_edgeSet_addRoots G R
  constructor
  · intro hT
    have hA : G.IsAcyclic := by
      rw [← comap_addRoots G R]
      exact IsAcyclic.of_comap Fin.castSuccEmb hT.isAcyclic
    have h1 := hT.ncard_edgeSet_add_one
    have h2 := hA.ncard_edgeSet_add_card_connectedComponent
    rw [Nat.card_fin] at h1 h2
    refine isRootedForest_of_card hA (fun v ↦ ?_) (by omega)
    obtain ⟨p⟩ := hT.connected.preconnected v.castSucc (Fin.last n)
    exact reachable_of_walk_addRoots p rfl v rfl
  · intro h
    have h2 := h.1.ncard_edgeSet_add_card_connectedComponent
    rw [Nat.card_fin, card_cc_of_isRootedForest h] at h2
    have hl : ∀ x, (addRoots G R).Reachable x (Fin.last n) := fun x ↦ by
      obtain ⟨v, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last x
      · obtain ⟨r, ⟨hr, hvr⟩, -⟩ := h.2 v
        let φ : G →g addRoots G R :=
          ⟨Fin.castSucc, fun hab ↦ (addRoots_adj_castSucc_castSucc G R _ _).mpr hab⟩
        exact (hvr.map φ).trans ((addRoots_adj_castSucc_last G R r).mpr hr).reachable
      · exact Reachable.refl _
    refine isTree_iff_connected_and_card.mpr ⟨⟨fun x y ↦ (hl x).trans (hl y).symm⟩, ?_⟩
    rw [Nat.card_coe_set_eq, hE, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

/-- Splitting off the last entry of a multinomial coefficient. -/
private theorem multinomial_snoc {p : ℕ} (e : Fin p → ℕ) (a : ℕ) :
    Nat.multinomial univ (Fin.snoc (α := fun _ ↦ ℕ) e a) =
      (∑ i, e i + a).choose a * Nat.multinomial univ e := by
  have h1 := Nat.multinomial_spec univ (Fin.snoc (α := fun _ ↦ ℕ) e a)
  have h2 := Nat.multinomial_spec univ e
  simp only [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last] at h1
  have h3 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left a (∑ i, e i))
  rw [Nat.add_sub_cancel] at h3
  have hP : 0 < (∏ i, (e i).factorial) * a.factorial :=
    Nat.mul_pos (prod_pos fun i _ ↦ Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_left hP ?_
  rw [h1]
  calc (∑ i, e i + a).factorial
      = (∑ i, e i + a).choose a * a.factorial * (∑ i, e i).factorial := h3.symm
    _ = (∑ i, e i + a).choose a * a.factorial * ((∏ i, (e i).factorial) *
          Nat.multinomial univ e) := by rw [h2]
    _ = _ := by ring

/-- Summing multinomial coefficients with a fixed last entry. -/
private theorem sum_multinomial_snoc (m j : ℕ) (hj : j ≤ m) :
    ∑ d ∈ (piAntidiag (univ : Finset (Fin (m + 2))) m).filter (fun d ↦ d (Fin.last _) = j),
      Nat.multinomial univ d = m.choose j * (m + 1) ^ (m - j) := by
  have hpow := Finset.sum_pow_eq_sum_piAntidiag (univ : Finset (Fin (m + 1))) (fun _ ↦ (1 : ℕ))
    (m - j)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, one_pow,
    prod_const_one] at hpow
  rw [hpow, mul_sum]
  refine sum_nbij' (fun d ↦ Fin.init d) (fun e ↦ Fin.snoc (α := fun _ ↦ ℕ) e j) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_filter, mem_piAntidiag, mem_univ, imp_true_iff, and_true,
      Fin.sum_univ_castSucc] at hd ⊢
    simp only [Fin.init]
    omega
  · intro e he
    simp only [mem_filter, mem_piAntidiag, mem_univ, imp_true_iff, and_true,
      Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at he ⊢
    omega
  · intro d hd
    simp only [mem_filter] at hd
    rw [← hd.2, Fin.snoc_init_self]
  · intro e _
    exact Fin.init_snoc _ _
  · intro d hd
    simp only [mem_filter, mem_piAntidiag, mem_univ, imp_true_iff, and_true] at hd
    conv_lhs => rw [← Fin.snoc_init_self d, hd.2]
    rw [multinomial_snoc]
    congr 2
    rw [Fin.sum_univ_castSucc, hd.2] at hd
    simp only [Fin.init]
    omega

open scoped Classical in
/-- The number of trees on `Fin (m + 2)` in which `last` has degree `j + 1`. -/
private theorem card_isTree_ncard_last (m j : ℕ) (hj : j ≤ m) :
    #(univ.filter fun T : SimpleGraph (Fin (m + 2)) ↦
      T.IsTree ∧ (T.neighborSet (Fin.last _)).ncard = j + 1) =
      m.choose j * (m + 1) ^ (m - j) := by
  rw [card_eq_sum_card_fiberwise (f := fun G i ↦ (G.neighborSet i).ncard - 1)
      (t := (piAntidiag univ m).filter fun d ↦ d (Fin.last _) = j) fun G hG ↦ by
        rw [mem_coe, mem_filter] at hG
        rw [mem_coe, mem_filter, mem_piAntidiag]
        exact ⟨⟨sum_ncard_sub_one_of_isTree hG.2.1, fun i _ ↦ mem_univ i⟩,
          by simp only [hG.2.2, Nat.add_sub_cancel]⟩]
  rw [← sum_multinomial_snoc m j hj]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_filter, mem_piAntidiag] at hk
  have : (univ.filter fun T : SimpleGraph (Fin (m + 2)) ↦
      T.IsTree ∧ (T.neighborSet (Fin.last _)).ncard = j + 1).filter
      (fun G ↦ (fun i ↦ (G.neighborSet i).ncard - 1) = k) = treesDeg (m + 2) fun i ↦ k i + 1 := by
    ext G
    simp only [mem_filter, mem_univ, true_and, mem_treesDeg]
    constructor
    · rintro ⟨⟨hT, -⟩, hk'⟩
      refine ⟨hT, fun i ↦ ?_⟩
      have h1 : (G.neighborSet i).ncard - 1 = k i := congrFun hk' i
      have := one_le_ncard_of_isTree hT i
      omega
    · rintro ⟨hT, hk'⟩
      refine ⟨⟨hT, by rw [hk', hk.2]⟩, funext fun i ↦ ?_⟩
      rw [hk' i, Nat.add_sub_cancel]
  rw [this, card_treesDeg m _ (fun i ↦ Nat.le_add_left 1 (k i)) (by simpa using hk.1.1)]
  simp

/-- Rooted forests on `Fin n` with `k` roots correspond to trees on `Fin (n + 1)` in which
`last n` has degree `k`. -/
private noncomputable def forestEquiv (n k : ℕ) :
    {p : SimpleGraph (Fin n) × Finset (Fin n) // p.2.card = k ∧ IsRootedForest p.1 p.2} ≃
      {T : SimpleGraph (Fin (n + 1)) // T.IsTree ∧ (T.neighborSet (Fin.last n)).ncard = k} := by
  classical
  exact
  { toFun := fun p ↦ ⟨addRoots p.1.1 p.1.2, (isTree_addRoots_iff _ _).mpr p.2.2,
      by rw [neighborSet_addRoots_last, p.2.1]⟩
    invFun := fun T ↦ ⟨(T.1.comap Fin.castSucc, univ.filter fun r ↦ T.1.Adj r.castSucc
        (Fin.last n)), by
      obtain ⟨T, hT1, hT2⟩ := T
      have hT := addRoots_comap T
      refine ⟨?_, (isTree_addRoots_iff _ _).mp (by rw [hT]; exact hT1)⟩
      rw [← neighborSet_addRoots_last (T.comap Fin.castSucc), hT, hT2]⟩
    left_inv := fun p ↦ by
      refine Subtype.ext (Prod.ext (comap_addRoots _ _) ?_)
      ext r
      simp [addRoots_adj_castSucc_last]
    right_inv := fun T ↦ Subtype.ext (addRoots_comap T.1) }

/-- Relabelling a rooted forest. -/
private theorem isRootedForest_comap {n : ℕ} {G : SimpleGraph (Fin n)} {R R₀ : Finset (Fin n)}
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ x, σ x ∈ R ↔ x ∈ R₀) (h : IsRootedForest G R) :
    IsRootedForest (G.comap σ) R₀ := by
  have hr : ∀ u v, (G.comap σ).Reachable u v ↔ G.Reachable (σ u) (σ v) := fun u v ↦
    (Iso.comap σ G).reachable_iff.symm
  refine ⟨IsAcyclic.of_comap σ.toEmbedding h.1, fun v ↦ ?_⟩
  obtain ⟨r, ⟨hrR, hvr⟩, hu⟩ := h.2 (σ v)
  refine ⟨σ.symm r, ⟨(hσ _).mp (by rwa [Equiv.apply_symm_apply]),
    (hr _ _).mpr (by rwa [Equiv.apply_symm_apply])⟩, fun r' ⟨hr', hvr'⟩ ↦ ?_⟩
  rw [Equiv.eq_symm_apply]
  exact hu _ ⟨(hσ r').mpr hr', (hr _ _).mp hvr'⟩

/-- The number of forests rooted at `R` depends only on the size of `R`. -/
private theorem natCard_isRootedForest_eq {n : ℕ} {R R₀ : Finset (Fin n)} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x, σ x ∈ R ↔ x ∈ R₀) :
    Nat.card {G : SimpleGraph (Fin n) // IsRootedForest G R} =
      Nat.card {G : SimpleGraph (Fin n) // IsRootedForest G R₀} := by
  have hσ' : ∀ x, σ.symm x ∈ R₀ ↔ x ∈ R := fun x ↦ by rw [← hσ, Equiv.apply_symm_apply]
  refine Nat.card_congr
    { toFun := fun G ↦ ⟨G.1.comap σ, isRootedForest_comap σ hσ G.2⟩
      invFun := fun G ↦ ⟨G.1.comap σ.symm, isRootedForest_comap σ.symm hσ' G.2⟩
      left_inv := fun G ↦ Subtype.ext ?_
      right_inv := fun G ↦ Subtype.ext ?_ }
  · ext a b
    simp
  · ext a b
    simp

/-- Two finsets of the same size are related by a permutation. -/
private theorem exists_perm_mem_iff {n : ℕ} {R R₀ : Finset (Fin n)} (h : R.card = R₀.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ x, σ x ∈ R ↔ x ∈ R₀ := by
  classical
  have e : {x // x ∈ R₀} ≃ {x // x ∈ R} := Fintype.equivOfCardEq (by simp [h])
  have f : {x // x ∉ R₀} ≃ {x // x ∉ R} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp [h])
  refine ⟨Equiv.subtypeCongr e f, fun x ↦ ?_⟩
  by_cases hx : x ∈ R₀
  · simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl, Equiv.coe_fn_symm_mk,
      Equiv.coe_fn_mk, hx, dite_true, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
    exact iff_of_true (e _).2 trivial
  · simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl, Equiv.coe_fn_symm_mk,
      Equiv.coe_fn_mk, hx, dite_false, Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
    exact iff_of_false (f _).2 not_false

end RootedForests

open Finset SimpleGraph in
/-- **Rooted forests with `k` trees** (Stanley EC2, Proposition 5.3.2, p. 26). For
`1 ≤ k ≤ n`, the number of rooted forests on `[n]` with `k` trees is `C(n - 1, k - 1) nⁿ⁻ᵏ`. -/
theorem natCard_isRootedForest {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Nat.card {p : SimpleGraph (Fin n) × Finset (Fin n) // p.2.card = k ∧ IsRootedForest p.1 p.2} =
      (n - 1).choose (k - 1) * n ^ (n - k) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.card_congr (forestEquiv _ _), Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_add_right,
    ← card_isTree_ncard_last m j (by omega)]

open Finset SimpleGraph in
/-- **Rooted forests with prescribed roots** (Stanley EC2, Proposition 5.3.2, p. 26). For
`1 ≤ k ≤ n`, the number `p` of rooted forests on `[n]` whose roots are `1, …, k` (the elements
`0, …, k - 1` of `Fin n`) is `k nⁿ⁻ᵏ⁻¹`; this is stated as `n p = k nⁿ⁻ᵏ`, which also covers
`k = n`, where `p = 1`. -/
theorem mul_natCard_isRootedForest_roots {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    n * Nat.card {G : SimpleGraph (Fin n) //
        IsRootedForest G (Finset.univ.filter fun i : Fin n ↦ i.val < k)} =
      k * n ^ (n - k) := by
  classical
  set R₀ : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.val < k
  have hR₀ : R₀.card = k := by
    rw [Fin.card_filter_val_lt]
    exact min_eq_right hkn
  have htot := natCard_isRootedForest hk hkn
  rw [Nat.card_congr (show {p : SimpleGraph (Fin n) × Finset (Fin n) //
      p.2.card = k ∧ IsRootedForest p.1 p.2} ≃
      Σ R : {R : Finset (Fin n) // R.card = k}, {G : SimpleGraph (Fin n) // IsRootedForest G R} from
    { toFun := fun p ↦ ⟨⟨p.1.2, p.2.1⟩, ⟨p.1.1, p.2.2⟩⟩
      invFun := fun s ↦ ⟨(s.2.1, s.1.1), s.1.2, s.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }), Nat.card_sigma] at htot
  rw [sum_congr rfl fun R _ ↦ natCard_isRootedForest_eq _
    (exists_perm_mem_iff (R := R.1) (R₀ := R₀) (by rw [R.2, hR₀])).choose_spec, sum_const,
    card_univ, Fintype.card_finset_len, Fintype.card_fin, smul_eq_mul] at htot
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at htot
  have hc := Nat.add_one_mul_choose_eq m j
  have hpos : 0 < (m + 1).choose (j + 1) := Nat.choose_pos hkn
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  calc (m + 1).choose (j + 1) * ((m + 1) * Nat.card {G : SimpleGraph (Fin (m + 1)) //
        IsRootedForest G R₀})
      = (m + 1) * ((m + 1).choose (j + 1) * Nat.card {G : SimpleGraph (Fin (m + 1)) //
        IsRootedForest G R₀}) := by ring
    _ = (m + 1) * m.choose j * (m + 1) ^ (m + 1 - (j + 1)) := by rw [htot]; ring
    _ = _ := by rw [hc]; ring

end COMB
