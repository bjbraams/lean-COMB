/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Catalan.LabelledTree
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Decomposing rooted forests into their trees

A rooted forest `(H, R)` (an acyclic graph each of whose connected components contains exactly
one vertex of `R`, `COMB.IsRootedForest`) is the disjoint union of its components, each rooted
at its vertex of `R`. This file provides the graph-theoretic facts behind the decomposition of
unlabelled rooted trees and forests: disjoint unions of graphs indexed by a type (`sigmaGraph`),
the components of a binary disjoint union `H₁ ⊕g H₂`, acyclicity from the components, and the
isomorphism of a rooted forest with the disjoint union of its rooted components.

## Main definitions

* `COMB.sigmaGraph G`: the disjoint union of a family of graphs `G i` on `Σ i, V i`.
* `COMB.componentIso σ r`: an isomorphism `σ : H ≃g H'` restricted to the component of `r`.

## Main results

* `COMB.isAcyclic_of_forall_toSimpleGraph`: a graph whose components are acyclic is acyclic.
* `COMB.isRootedForest_sum`: the disjoint union of two rooted forests is a rooted forest.
* `COMB.IsRootedForest.exists_sigmaIso`: a rooted forest is isomorphic to the disjoint union of its
  components, indexed by the roots.
-/

public section

open SimpleGraph

namespace COMB

universe u v w

/-! ### Disjoint unions indexed by a type -/

section Sigma

variable {ι : Type u} {V : ι → Type v}

/-- The disjoint union of a family of graphs `G i` on `V i`: a graph on `Σ i, V i` in which
`⟨i, a⟩` and `⟨j, b⟩` are adjacent when `i = j` and `a, b` are adjacent in `G i`. -/
@[expose] def sigmaGraph (G : ∀ i, SimpleGraph (V i)) : SimpleGraph (Σ i, V i) where
  Adj a b := ∃ h : a.1 = b.1, (G b.1).Adj (h ▸ a.2) b.2
  symm := ⟨by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨h, hab⟩
    dsimp only at h hab
    subst h
    exact ⟨rfl, hab.symm⟩⟩
  loopless := ⟨fun ⟨i, a⟩ ⟨_, h⟩ ↦ (G i).loopless.irrefl a h⟩

variable {G : ∀ i, SimpleGraph (V i)}

/-- Adjacency within one summand of `sigmaGraph G`. -/
@[simp]
theorem sigmaGraph_adj_mk {i : ι} {a b : V i} :
    (sigmaGraph G).Adj ⟨i, a⟩ ⟨i, b⟩ ↔ (G i).Adj a b :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- Vertices in different summands of `sigmaGraph G` are not adjacent. -/
theorem sigmaGraph_not_adj {i j : ι} (hij : i ≠ j) (a : V i) (b : V j) :
    ¬(sigmaGraph G).Adj ⟨i, a⟩ ⟨j, b⟩ :=
  fun ⟨h, _⟩ ↦ hij h

/-- Adjacent vertices of `sigmaGraph G` lie in the same summand. -/
theorem sigmaGraph_adj_fst_eq {a b : Σ i, V i} (h : (sigmaGraph G).Adj a b) : a.1 = b.1 :=
  h.1

/-- Isomorphic families of graphs, reindexed along an equivalence, have isomorphic disjoint
unions. -/
@[expose] def sigmaGraphCongr {κ : Type w} {W : κ → Type*} {G' : ∀ k, SimpleGraph (W k)} (τ : ι ≃ κ)
    (e : ∀ i, G i ≃g G' (τ i)) : sigmaGraph G ≃g sigmaGraph G' where
  toEquiv := Equiv.sigmaCongr τ fun i ↦ (e i).toEquiv
  map_rel_iff' := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      exact (sigmaGraph_adj_mk).trans ((e i).map_rel_iff.trans sigmaGraph_adj_mk.symm)
    · exact iff_of_false (sigmaGraph_not_adj (τ.injective.ne hij) _ _)
        (sigmaGraph_not_adj hij _ _)

/-- `sigmaGraphCongr τ e` acts summandwise. -/
@[simp]
theorem sigmaGraphCongr_apply {κ : Type w} {W : κ → Type*} {G' : ∀ k, SimpleGraph (W k)}
    (τ : ι ≃ κ) (e : ∀ i, G i ≃g G' (τ i)) (i : ι) (a : V i) :
    sigmaGraphCongr τ e ⟨i, a⟩ = ⟨τ i, e i a⟩ :=
  rfl

end Sigma

/-! ### Components -/

section Components

variable {X : Type u} {Y : Type v} {H : SimpleGraph X} {H' : SimpleGraph Y}

/-- Membership in the component of `r`. -/
theorem mem_connectedComponentMk_iff {r x : X} :
    x ∈ H.connectedComponentMk r ↔ H.Reachable x r := by
  exact ConnectedComponent.eq

/-- A graph all of whose connected components are acyclic is acyclic. -/
theorem isAcyclic_of_forall_toSimpleGraph
    (h : ∀ C : H.ConnectedComponent, C.toSimpleGraph.IsAcyclic) : H.IsAcyclic := by
  classical
  intro v c hc
  have hs : ∀ x ∈ c.support, x ∈ (H.connectedComponentMk v).supp := fun x hx ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact (c.takeUntil x hx).reachable.symm
  exact h _ (c.induce _ hs) (Walk.isCycle_induce.mpr hc)

/-- A graph isomorphism restricts to an isomorphism between the components of `r` and `σ r`. -/
@[expose] def componentIso (σ : H ≃g H') (r : X) :
    (H.connectedComponentMk r).toSimpleGraph ≃g (H'.connectedComponentMk (σ r)).toSimpleGraph where
  toEquiv := σ.toEquiv.subtypeEquiv fun x ↦ by
    simp only [mem_connectedComponentMk_iff]
    exact Iso.reachable_iff.symm
  map_rel_iff' := σ.map_rel_iff'

/-- `componentIso σ r` acts as `σ`. -/
@[simp]
theorem componentIso_apply_coe (σ : H ≃g H') (r : X) (x : H.connectedComponentMk r) :
    (componentIso σ r x : Y) = σ x :=
  rfl

end Components

/-! ### Rooted forests: basic API -/

section Basic

variable {X : Type u} {H : SimpleGraph X} {R : Finset X}

/-- A rooted forest is acyclic. -/
theorem IsRootedForest.isAcyclic (h : IsRootedForest H R) : H.IsAcyclic :=
  ((isRootedForest_iff H R).mp h).1

/-- In a rooted forest every vertex reaches exactly one root. -/
theorem IsRootedForest.existsUnique (h : IsRootedForest H R) (x : X) :
    ∃! r, r ∈ R ∧ H.Reachable x r :=
  ((isRootedForest_iff H R).mp h).2 x

/-- Introduction rule for rooted forests. -/
theorem IsRootedForest.intro (hH : H.IsAcyclic) (hR : ∀ x, ∃! r, r ∈ R ∧ H.Reachable x r) :
    IsRootedForest H R :=
  (isRootedForest_iff H R).mpr ⟨hH, hR⟩

end Basic

/-! ### Binary disjoint unions -/

section Sum

variable {X₁ : Type u} {X₂ : Type v} {H₁ : SimpleGraph X₁} {H₂ : SimpleGraph X₂}

/-- A walk in `H₁ ⊕g H₂` starting in the left summand stays there. -/
theorem exists_reachable_of_walk_sum {x y : X₁ ⊕ X₂} (p : (H₁ ⊕g H₂).Walk x y) :
    ∀ a, x = Sum.inl a → ∃ b, y = Sum.inl b ∧ H₁.Reachable a b := by
  induction p with
  | nil => exact fun a ha ↦ ⟨a, ha, Reachable.refl _⟩
  | @cons x z y hadj p ih =>
    intro a ha
    subst ha
    cases z with
    | inl c =>
      obtain ⟨b, hb, hcb⟩ := ih c rfl
      exact ⟨b, hb, (sum_adj_inl.mp hadj).reachable.trans hcb⟩
    | inr c => simp at hadj

/-- Reachability between vertices of the left summand of `H₁ ⊕g H₂`. -/
theorem reachable_sum_inl_inl {a b : X₁} :
    (H₁ ⊕g H₂).Reachable (.inl a) (.inl b) ↔ H₁.Reachable a b := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h.map Embedding.sumInl.toHom⟩
  obtain ⟨c, hc, h⟩ := exists_reachable_of_walk_sum p a rfl
  rwa [Sum.inl_injective hc]

/-- Reachability between vertices of the right summand of `H₁ ⊕g H₂`. -/
theorem reachable_sum_inr_inr {a b : X₂} :
    (H₁ ⊕g H₂).Reachable (.inr a) (.inr b) ↔ H₂.Reachable a b :=
  (Iso.reachable_iff (φ := Iso.sumComm (G := H₁) (H := H₂))).symm.trans reachable_sum_inl_inl

/-- The component of `inl a` in `H₁ ⊕g H₂` is isomorphic to the component of `a` in `H₁`. -/
theorem exists_iso_component_sum_inl (a : X₁) :
    ∃ e : (H₁.connectedComponentMk a).toSimpleGraph ≃g
      ((H₁ ⊕g H₂).connectedComponentMk (.inl a)).toSimpleGraph,
      ∀ x, (e x : X₁ ⊕ X₂) = .inl x := by
  let f : H₁.connectedComponentMk a → (H₁ ⊕g H₂).connectedComponentMk (.inl a) := fun x ↦
    ⟨.inl x, mem_connectedComponentMk_iff.mpr
      (reachable_sum_inl_inl.mpr (mem_connectedComponentMk_iff.mp x.2))⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ Subtype.ext (Sum.inl_injective (congrArg Subtype.val hxy)), ?_⟩
    rintro ⟨x, hx⟩
    rw [mem_connectedComponentMk_iff] at hx
    cases x with
    | inl b =>
      exact ⟨⟨b, mem_connectedComponentMk_iff.mpr (reachable_sum_inl_inl.mp hx)⟩, rfl⟩
    | inr b => exact absurd hx.symm (not_reachable_sum_inl_inr _ _)
  exact ⟨⟨Equiv.ofBijective f hf, fun {x y} ↦ sum_adj_inl (G := H₁) (H := H₂) (v := x.1)
    (v' := y.1)⟩, fun _ ↦ rfl⟩

/-- The component of `inr a` in `H₁ ⊕g H₂` is isomorphic to the component of `a` in `H₂`. -/
theorem exists_iso_component_sum_inr (a : X₂) :
    ∃ e : (H₂.connectedComponentMk a).toSimpleGraph ≃g
      ((H₁ ⊕g H₂).connectedComponentMk (.inr a)).toSimpleGraph,
      ∀ x, (e x : X₁ ⊕ X₂) = .inr x := by
  obtain ⟨e, he⟩ := exists_iso_component_sum_inl (H₁ := H₂) (H₂ := H₁) a
  refine ⟨e.trans (componentIso (Iso.sumComm (G := H₂) (H := H₁)) (.inl a)), fun x ↦ ?_⟩
  exact congrArg (Iso.sumComm (G := H₂) (H := H₁)) (he x)

/-- The disjoint union of two acyclic graphs is acyclic. -/
theorem isAcyclic_sum (h₁ : H₁.IsAcyclic) (h₂ : H₂.IsAcyclic) : (H₁ ⊕g H₂).IsAcyclic := by
  refine isAcyclic_of_forall_toSimpleGraph fun C ↦ ?_
  induction C using ConnectedComponent.ind with
  | h x =>
    cases x with
    | inl a =>
      obtain ⟨e, -⟩ := exists_iso_component_sum_inl (H₂ := H₂) a
      exact e.isAcyclic_iff.mp (h₁.isTree_connectedComponent _).isAcyclic
    | inr a =>
      obtain ⟨e, -⟩ := exists_iso_component_sum_inr (H₁ := H₁) a
      exact e.isAcyclic_iff.mp (h₂.isTree_connectedComponent _).isAcyclic

/-- The disjoint union of two rooted forests is a rooted forest. -/
theorem isRootedForest_sum {R₁ : Finset X₁} {R₂ : Finset X₂} (h₁ : IsRootedForest H₁ R₁)
    (h₂ : IsRootedForest H₂ R₂) : IsRootedForest (H₁ ⊕g H₂) (R₁.disjSum R₂) := by
  refine .intro (isAcyclic_sum h₁.isAcyclic h₂.isAcyclic) fun x ↦ ?_
  cases x with
  | inl a =>
    obtain ⟨r, ⟨hr, har⟩, hu⟩ := h₁.existsUnique a
    refine ⟨.inl r, ⟨Finset.inl_mem_disjSum.mpr hr, reachable_sum_inl_inl.mpr har⟩, ?_⟩
    rintro (r' | r') ⟨hr', har'⟩
    · rw [hu r' ⟨Finset.inl_mem_disjSum.mp hr', reachable_sum_inl_inl.mp har'⟩]
    · exact absurd har' (not_reachable_sum_inl_inr _ _)
  | inr a =>
    obtain ⟨r, ⟨hr, har⟩, hu⟩ := h₂.existsUnique a
    refine ⟨.inr r, ⟨Finset.inr_mem_disjSum.mpr hr, reachable_sum_inr_inr.mpr har⟩, ?_⟩
    rintro (r' | r') ⟨hr', har'⟩
    · exact absurd har'.symm (not_reachable_sum_inl_inr _ _)
    · rw [hu r' ⟨Finset.inr_mem_disjSum.mp hr', reachable_sum_inr_inr.mp har'⟩]

end Sum

/-! ### Rooted forests -/

section RootedForest

variable {X : Type u} {Y : Type v} {H : SimpleGraph X} {H' : SimpleGraph Y} {R : Finset X}

/-- A tree rooted at `r` is a rooted forest with the single root `r`. -/
theorem isRootedForest_singleton_of_isTree (hH : H.IsTree) (r : X) : IsRootedForest H {r} :=
  .intro hH.isAcyclic fun x ↦ ⟨r, ⟨Finset.mem_singleton_self r,
    hH.connected.preconnected x r⟩, fun _ h ↦ Finset.mem_singleton.mp h.1⟩

/-- Distinct roots of a rooted forest lie in distinct components. -/
theorem IsRootedForest.eq_of_reachable (h : IsRootedForest H R) {r s : X} (hr : r ∈ R)
    (hs : s ∈ R) (hrs : H.Reachable r s) : r = s :=
  (h.existsUnique r).unique ⟨hr, Reachable.refl _⟩ ⟨hs, hrs⟩

/-- Rooted forests are carried to rooted forests by graph isomorphisms. -/
theorem IsRootedForest.map (h : IsRootedForest H R) (σ : H ≃g H') :
    IsRootedForest H' (R.map σ.toEquiv.toEmbedding) := by
  refine .intro (σ.isAcyclic_iff.mp h.isAcyclic) fun y ↦ ?_
  obtain ⟨r, ⟨hr, hyr⟩, hu⟩ := h.existsUnique (σ.symm y)
  refine ⟨σ r, ⟨Finset.mem_map_of_mem _ hr, ?_⟩, ?_⟩
  · exact Iso.symm_apply_reachable.mp hyr
  · rintro r' ⟨hr', hyr'⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hr'
    exact congrArg σ (hu s ⟨hs, Iso.symm_apply_reachable.mpr hyr'⟩)

/-- A rooted forest is isomorphic to the disjoint union of its components, indexed by the
roots. -/
theorem IsRootedForest.exists_sigmaIso (h : IsRootedForest H R) :
    ∃ φ : sigmaGraph (fun r : R ↦ (H.connectedComponentMk r.1).toSimpleGraph) ≃g H,
      ∀ r x, φ ⟨r, x⟩ = x.1 := by
  let f : (Σ r : R, H.connectedComponentMk r.1) → X := fun x ↦ x.2.1
  have key : ∀ {r s : R} {x y : X}, x ∈ H.connectedComponentMk r.1 →
      y ∈ H.connectedComponentMk s.1 → H.Reachable x y → r = s := fun {r s x y} hx hy hxy ↦
    Subtype.ext (h.eq_of_reachable r.2 s.2 ((mem_connectedComponentMk_iff.mp hx).symm.trans
      (hxy.trans (mem_connectedComponentMk_iff.mp hy))))
  have hf : Function.Bijective f := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rintro ⟨r, x, hx⟩ ⟨s, y, hy⟩ (hxy : x = y)
      subst hxy
      obtain rfl := key hx hy (Reachable.refl _)
      rfl
    · obtain ⟨r, ⟨hr, hxr⟩, -⟩ := h.existsUnique x
      exact ⟨⟨⟨r, hr⟩, x, mem_connectedComponentMk_iff.mpr hxr⟩, rfl⟩
  refine ⟨⟨Equiv.ofBijective f hf, ?_⟩, fun _ _ ↦ rfl⟩
  rintro ⟨r, x, hx⟩ ⟨s, y, hy⟩
  refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
  · obtain rfl := key hx hy hxy.reachable
    exact sigmaGraph_adj_mk.mpr hxy
  · have hrs : r = s := hxy.1
    subst hrs
    exact sigmaGraph_adj_mk.mp hxy

end RootedForest

/-! ### Deleting the root of a tree -/

section DeleteRoot

variable {W : Type u} {G : SimpleGraph W}

/-- A walk from `v ≠ r` to `r` gives a neighbour of `r` reachable from `v` avoiding `r`. -/
theorem exists_adj_reachable_induce_ne_of_walk {r v y : W} (p : G.Walk v y) (hy : y = r)
    (hv : v ≠ r) : ∃ c : {x | x ≠ r}, G.Adj r c ∧ (G.induce {x | x ≠ r}).Reachable ⟨v, hv⟩ c := by
  induction p with
  | nil => exact absurd hy hv
  | @cons v z y hadj p ih =>
    by_cases hz : z = r
    · subst hz
      exact ⟨⟨v, hv⟩, hadj.symm, Reachable.refl _⟩
    · obtain ⟨c, hc, hzc⟩ := ih hy hz
      exact ⟨c, hc, (Adj.reachable (induce_adj.mpr hadj)).trans hzc⟩

/-- Deleting the root `r` of a tree leaves a rooted forest whose roots are the neighbours of
`r`. -/
theorem isRootedForest_induce_ne_of_isTree [Finite W] (hG : G.IsTree) (r : W) :
    IsRootedForest (G.induce {x | x ≠ r})
      (Set.toFinite {c : {x | x ≠ r} | G.Adj r c}).toFinset := by
  refine .intro (hG.isAcyclic.induce _) fun ⟨v, hv⟩ ↦ ?_
  obtain ⟨p⟩ := hG.connected.preconnected v r
  obtain ⟨c, hc, hvc⟩ := exists_adj_reachable_induce_ne_of_walk p rfl hv
  refine ⟨c, ⟨(Set.Finite.mem_toFinset _).mpr hc, hvc⟩, fun c' ⟨hc', hvc'⟩ ↦ ?_⟩
  rw [Set.Finite.mem_toFinset] at hc'
  by_contra hne
  have hb := isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic hc
  rw [isBridge_iff] at hb
  refine hb ?_
  let φ : G.induce {x | x ≠ r} →g G.deleteEdges {s(r, c)} :=
    ⟨Subtype.val, fun {a b} hab ↦ deleteEdges_adj.mpr ⟨hab, fun h ↦ by
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨h, -⟩ | ⟨-, h⟩
      · exact a.2 h
      · exact b.2 h⟩⟩
  have h1 : (G.deleteEdges {s(r, c)}).Adj r c' := deleteEdges_adj.mpr ⟨hc', fun h ↦ by
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨-, h⟩ | ⟨h, -⟩
    · exact hne (Subtype.ext h)
    · exact c.2 h.symm⟩
  exact h1.reachable.trans ((hvc'.symm.trans hvc).map φ)

end DeleteRoot

end COMB
