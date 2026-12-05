/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Catalan.RootedForest

/-!
# Unlabelled rooted trees as multisets of subtrees

An unlabelled rooted tree is an isomorphism class of rooted trees. Deleting the root of a rooted
tree leaves a rooted forest whose roots are the neighbours of the deleted root, and the
components of that forest are the root subtrees. This file shows that the multiset of the
isomorphism classes of the root subtrees determines the isomorphism class of the tree, and that
every finite multiset of unlabelled rooted trees arises: unlabelled rooted trees with `n + 1`
vertices correspond to multisets of unlabelled rooted trees with `n` vertices in total. This is
the combinatorial content of Pólya's equation `t(X) = X exp(∑_{k ≥ 1} t(Xᵏ)/k)`.

## Main definitions

* `COMB.UnlabelledRootedTree`: isomorphism classes of rooted trees on the vertex sets `Fin n`.
* `COMB.UnlabelledRootedTree.mk G r hG`: the class of a rooted tree on any finite type.
* `COMB.UnlabelledRootedTree.size`: the number of vertices.
* `COMB.forestClasses H hH R`: the multiset of the classes of the rooted components of a forest.
* `COMB.UnlabelledRootedTree.children`: the multiset of the classes of the root subtrees.

## Main results

* `COMB.UnlabelledRootedTree.mk_eq_mk_iff`: two rooted trees have the same class exactly when
  they are isomorphic by a root-preserving isomorphism.
* `COMB.UnlabelledRootedTree.children_injective`: a rooted tree is determined up to isomorphism
  by the multiset of its root subtrees.
* `COMB.UnlabelledRootedTree.exists_children_eq`: every multiset of unlabelled rooted trees is
  the multiset of root subtrees of a rooted tree.
* `COMB.UnlabelledRootedTree.sum_map_size_children`: the sizes of the root subtrees add up to
  the size of the tree minus one.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, (73), p. 71.
* F. Bergeron, G. Labelle and P. Leroux, *Combinatorial Species and Tree-like Structures*,
  §4.1, (3)(b), p. 278.
-/

public section

open SimpleGraph

namespace COMB

/-- Rooted trees whose vertex set is `Fin n` for some `n`. -/
abbrev RootedTreeData : Type := Σ n : ℕ, {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree}

/-- Root-preserving isomorphism of rooted trees. -/
instance RootedTreeData.setoid : Setoid RootedTreeData where
  r a b := ∃ e : a.2.1.1 ≃g b.2.1.1, e a.2.1.2 = b.2.1.2
  iseqv :=
    { refl := fun _ ↦ ⟨Iso.refl, rfl⟩
      symm := fun ⟨e, he⟩ ↦ ⟨e.symm, by rw [← he, RelIso.symm_apply_apply]⟩
      trans := fun ⟨e, he⟩ ⟨f, hf⟩ ↦ ⟨e.trans f, by rw [RelIso.trans_apply, he, hf]⟩ }

/-- Unlabelled rooted trees: isomorphism classes of rooted trees on the vertex sets `Fin n`. -/
abbrev UnlabelledRootedTree : Type := Quotient RootedTreeData.setoid

namespace UnlabelledRootedTree

/-- The unlabelled rooted tree of a rooted tree `(G, r)` on a finite type. -/
@[expose] noncomputable def mk {W : Type*} [Finite W] (G : SimpleGraph W) (r : W)
    (hG : G.IsTree) : UnlabelledRootedTree :=
  Quotient.mk _ ⟨Nat.card W, (G.map (Finite.equivFin W).toEmbedding, Finite.equivFin W r),
    (Iso.map (Finite.equivFin W) G).isTree_iff.mp hG⟩

/-- Two rooted trees have the same class exactly when they are isomorphic by a root-preserving
isomorphism. -/
theorem mk_eq_mk_iff {W W' : Type*} [Finite W] [Finite W'] {G : SimpleGraph W}
    {G' : SimpleGraph W'} {r : W} {r' : W'} {hG : G.IsTree} {hG' : G'.IsTree} :
    mk G r hG = mk G' r' hG' ↔ ∃ e : G ≃g G', e r = r' := by
  rw [mk, mk, Quotient.eq]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨((Iso.map _ G).trans e).trans (Iso.map _ G').symm, ?_⟩
    simp only [RelIso.trans_apply, Iso.map_apply]
    rw [he]
    exact RelIso.symm_apply_apply _ r'
  · rintro ⟨e, he⟩
    exact ⟨((Iso.map _ G).symm.trans e).trans (Iso.map _ G'), by simp [he]⟩

/-- The class of a rooted tree on `Fin n`. -/
theorem mk_fin {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (hG : G.IsTree) :
    (Quotient.mk _ ⟨n, (G, r), hG⟩ : UnlabelledRootedTree) = mk G r hG :=
  Quotient.sound ⟨Iso.map (Finite.equivFin (Fin n)) G, rfl⟩

/-- Every unlabelled rooted tree is the class of a rooted tree on some `Fin n`. -/
@[elab_as_elim]
theorem ind {P : UnlabelledRootedTree → Prop}
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (r : Fin n) (hG : G.IsTree), P (mk G r hG))
    (a : UnlabelledRootedTree) : P a :=
  Quotient.inductionOn a fun ⟨n, ⟨(G, r), hG⟩⟩ ↦ mk_fin G r hG ▸ h n G r hG

/-- The number of vertices of an unlabelled rooted tree. -/
@[expose] def size : UnlabelledRootedTree → ℕ :=
  Quotient.lift (fun a ↦ a.1) fun _ _ ⟨e, _⟩ ↦ by
    simpa using Fintype.card_congr e.toEquiv

/-- The size of the class of a rooted tree is its number of vertices. -/
@[simp]
theorem size_mk {W : Type*} [Finite W] (G : SimpleGraph W) (r : W) (hG : G.IsTree) :
    size (mk G r hG) = Nat.card W :=
  rfl

end UnlabelledRootedTree

open UnlabelledRootedTree

/-! ### The rooted components of a forest -/

section Forest

variable {X : Type*} {Y : Type*} [Finite X] [Finite Y]

/-- The multiset of the unlabelled rooted trees formed by the components of an acyclic graph
`H` containing the vertices of `R`, each component rooted at that vertex. -/
@[expose] noncomputable def forestClasses (H : SimpleGraph X) (hH : H.IsAcyclic) (R : Finset X) :
    Multiset UnlabelledRootedTree :=
  R.val.map fun r ↦ mk (H.connectedComponentMk r).toSimpleGraph
    ⟨r, ConnectedComponent.connectedComponentMk_mem⟩ (hH.isTree_connectedComponent _)

/-- `forestClasses` is invariant under graph isomorphisms. -/
theorem forestClasses_map {H : SimpleGraph X} {H' : SimpleGraph Y} (σ : H ≃g H')
    (hH : H.IsAcyclic) (hH' : H'.IsAcyclic) (R : Finset X) :
    forestClasses H' hH' (R.map σ.toEquiv.toEmbedding) = forestClasses H hH R := by
  rw [forestClasses, forestClasses, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun r _ ↦ ?_
  simp only [Function.comp_apply, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  refine (mk_eq_mk_iff.mpr ⟨componentIso σ r, ?_⟩).symm
  rfl

/-- `forestClasses` of a disjoint union is the sum of the `forestClasses` of the summands. -/
theorem forestClasses_sum {H₁ : SimpleGraph X} {H₂ : SimpleGraph Y} (h₁ : H₁.IsAcyclic)
    (h₂ : H₂.IsAcyclic) (h : (H₁ ⊕g H₂).IsAcyclic) (R₁ : Finset X) (R₂ : Finset Y) :
    forestClasses (H₁ ⊕g H₂) h (R₁.disjSum R₂) =
      forestClasses H₁ h₁ R₁ + forestClasses H₂ h₂ R₂ := by
  rw [forestClasses, forestClasses, forestClasses, Finset.val_disjSum, Multiset.disjSum,
    Multiset.map_add, Multiset.map_map, Multiset.map_map]
  congr 1
  · refine Multiset.map_congr rfl fun r _ ↦ ?_
    dsimp only [Function.comp_apply]
    obtain ⟨e, he⟩ := exists_iso_component_sum_inl (H₂ := H₂) r
    refine (mk_eq_mk_iff.mpr ⟨e, Subtype.ext ?_⟩).symm
    exact he _
  · refine Multiset.map_congr rfl fun r _ ↦ ?_
    dsimp only [Function.comp_apply]
    obtain ⟨e, he⟩ := exists_iso_component_sum_inr (H₁ := H₁) r
    refine (mk_eq_mk_iff.mpr ⟨e, Subtype.ext ?_⟩).symm
    exact he _

/-- The rooted components of a tree with a single root: the tree itself. -/
theorem forestClasses_singleton {G : SimpleGraph X} (hG : G.IsTree) (r : X) :
    forestClasses G hG.isAcyclic {r} = {mk G r hG} := by
  rw [forestClasses, Finset.singleton_val, Multiset.map_singleton, Multiset.singleton_inj]
  have hall : ∀ x, x ∈ G.connectedComponentMk r := fun x ↦
    mem_connectedComponentMk_iff.mpr (hG.connected.preconnected x r)
  exact mk_eq_mk_iff.mpr ⟨⟨Equiv.subtypeUnivEquiv hall, Iff.rfl⟩, rfl⟩

/-- The sizes of the rooted components of a rooted forest add up to the number of vertices. -/
theorem sum_map_size_forestClasses {H : SimpleGraph X} {R : Finset X} (h : IsRootedForest H R) :
    ((forestClasses H h.isAcyclic R).map size).sum = Nat.card X := by
  obtain ⟨φ, -⟩ := h.exists_sigmaIso
  rw [← Nat.card_congr φ.toEquiv, Nat.card_sigma, forestClasses, Multiset.map_map]
  exact (Finset.sum_coe_sort R fun r ↦ Nat.card (H.connectedComponentMk r)).symm

/-- The number of indices in a finset at which a function takes a given value. -/
theorem natCard_fiber_eq {α γ : Type*} [DecidableEq γ] (s : Finset α) (f : α → γ) (c : γ) :
    Nat.card {a : s // f a = c} = (s.val.filter fun a ↦ c = f a).card := by
  rw [← Finset.filter_val, ← Finset.card_def, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ s) fun a ↦ f a = c).trans
    (Equiv.subtypeEquivRight fun a ↦ by simp [Finset.mem_filter, eq_comm]))

/-- Two finite families with the same multiset of values are related by a bijection of their
index sets. -/
theorem exists_equiv_of_map_val_eq {α β γ : Type*} {s : Finset α} {t : Finset β} {f : α → γ}
    {g : β → γ} (h : s.val.map f = t.val.map g) : ∃ τ : s ≃ t, ∀ a, g (τ a) = f a := by
  classical
  have hc : ∀ c, Nat.card {a : s // f a = c} = Nat.card {b : t // g b = c} := fun c ↦ by
    have := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [natCard_fiber_eq, natCard_fiber_eq]
    convert this
  exact ⟨Equiv.ofFiberEquiv fun c ↦ (Finite.card_eq.mp (hc c)).some,
    fun a ↦ Equiv.ofFiberEquiv_map (f := fun a : s ↦ f a) (g := fun b : t ↦ g b) _ a⟩

/-- Two rooted forests with the same multiset of rooted components are isomorphic, by an
isomorphism carrying roots to roots. -/
theorem exists_iso_of_forestClasses_eq {H : SimpleGraph X} {H' : SimpleGraph Y} {R : Finset X}
    {R' : Finset Y} (h : IsRootedForest H R) (h' : IsRootedForest H' R')
    (heq : forestClasses H h.isAcyclic R = forestClasses H' h'.isAcyclic R') :
    ∃ σ : H ≃g H', ∀ x, σ x ∈ R' ↔ x ∈ R := by
  obtain ⟨τ, hτ⟩ := exists_equiv_of_map_val_eq heq
  have he := fun r : R ↦ mk_eq_mk_iff.mp (hτ r)
  choose e he using he
  obtain ⟨φ, hφ⟩ := h.exists_sigmaIso
  obtain ⟨φ', hφ'⟩ := h'.exists_sigmaIso
  let σ : H ≃g H' := φ.symm.trans ((sigmaGraphCongr τ fun r ↦ (e r).symm).trans φ')
  have hσ : ∀ r : R, σ r = τ r := fun r ↦ by
    have h1 : φ.symm r = ⟨r, ⟨r, ConnectedComponent.connectedComponentMk_mem⟩⟩ :=
      φ.symm_apply_eq.mpr (hφ r ⟨r, ConnectedComponent.connectedComponentMk_mem⟩).symm
    simp only [σ, RelIso.trans_apply, h1, sigmaGraphCongr_apply, hφ']
    rw [← he r, RelIso.symm_apply_apply]
  refine ⟨σ, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ hσ ⟨x, hx⟩ ▸ (τ ⟨x, hx⟩).2⟩⟩
  obtain ⟨r, hr⟩ := τ.surjective ⟨σ x, hx⟩
  have : σ x = σ r := by rw [hσ, hr]
  exact σ.injective this ▸ r.2

/-- Every finite multiset of unlabelled rooted trees is the multiset of rooted components of a
rooted forest on some `Fin n`. -/
theorem exists_forestClasses_eq (M : Multiset UnlabelledRootedTree) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (R : Finset (Fin n)) (h : IsRootedForest H R),
      forestClasses H h.isAcyclic R = M := by
  induction M using Multiset.induction_on with
  | empty =>
    exact ⟨0, ⊥, ∅, .intro isAcyclic_bot fun x ↦ x.elim0, rfl⟩
  | cons a M ih =>
    obtain ⟨n, H, R, h, rfl⟩ := ih
    induction a using UnlabelledRootedTree.ind with
    | h k G r hG =>
      have h0 := isRootedForest_sum (isRootedForest_singleton_of_isTree hG r) h
      let σ := Iso.map finSumFinEquiv (G ⊕g H)
      refine ⟨k + n, _, _, h0.map σ, ?_⟩
      rw [forestClasses_map σ h0.isAcyclic, forestClasses_sum hG.isAcyclic h.isAcyclic,
        forestClasses_singleton hG, Multiset.singleton_add]

end Forest

/-! ### Root subtrees -/

section Children

variable {W : Type*} {W' : Type*} [Finite W] [Finite W']

/-- The multiset of the unlabelled root subtrees of a rooted tree `(G, r)`: the rooted
components of the forest left by deleting `r`, rooted at the neighbours of `r`. -/
@[expose] noncomputable def childrenOf (G : SimpleGraph W) (r : W) (hG : G.IsTree) :
    Multiset UnlabelledRootedTree :=
  forestClasses (G.induce {x | x ≠ r}) (hG.isAcyclic.induce _)
    (Set.toFinite {c : {x | x ≠ r} | G.Adj r c}).toFinset

/-- The root subtrees are invariant under root-preserving isomorphisms. -/
theorem childrenOf_eq_of_iso {G : SimpleGraph W} {G' : SimpleGraph W'} {r : W} {r' : W'}
    (hG : G.IsTree) (hG' : G'.IsTree) (e : G ≃g G') (he : e r = r') :
    childrenOf G' r' hG' = childrenOf G r hG := by
  let ι : G.induce {x | x ≠ r} ≃g G'.induce {x | x ≠ r'} :=
    ⟨e.toEquiv.subtypeEquiv fun x ↦ by
      simp only [Set.mem_ofPred_eq, ← he, ne_eq, RelIso.coe_fn_toEquiv, e.injective.eq_iff],
      e.map_rel_iff'⟩
  have hR : (Set.toFinite {c : {x | x ≠ r'} | G'.Adj r' c}).toFinset =
      (Set.toFinite {c : {x | x ≠ r} | G.Adj r c}).toFinset.map ι.toEquiv.toEmbedding := by
    ext y
    obtain ⟨x, rfl⟩ := ι.toEquiv.surjective y
    rw [Finset.mem_map_equiv, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
      Equiv.symm_apply_apply, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    subst he
    exact e.map_rel_iff
  rw [childrenOf, childrenOf, hR]
  exact forestClasses_map ι _ _ _

/-- The sizes of the root subtrees add up to the number of vertices minus one. -/
theorem sum_map_size_childrenOf (G : SimpleGraph W) (r : W) (hG : G.IsTree) :
    ((childrenOf G r hG).map size).sum + 1 = Nat.card W := by
  classical
  rw [childrenOf, sum_map_size_forestClasses (isRootedForest_induce_ne_of_isTree hG r),
    ← Nat.card_congr (Equiv.optionSubtypeNe r), Finite.card_option]
  rfl

/-- A rooted tree is determined up to isomorphism by the multiset of its root subtrees. -/
theorem exists_iso_of_childrenOf_eq {G : SimpleGraph W} {G' : SimpleGraph W'} {r : W} {r' : W'}
    (hG : G.IsTree) (hG' : G'.IsTree) (heq : childrenOf G r hG = childrenOf G' r' hG') :
    ∃ e : G ≃g G', e r = r' := by
  classical
  obtain ⟨σ, hσ⟩ := exists_iso_of_forestClasses_eq (isRootedForest_induce_ne_of_isTree hG r)
    (isRootedForest_induce_ne_of_isTree hG' r') heq
  let E : W ≃ W' := (Equiv.optionSubtypeNe r).symm.trans
    ((Equiv.optionCongr σ.toEquiv).trans (Equiv.optionSubtypeNe r'))
  have hE : ∀ x, E (Equiv.optionSubtypeNe r x) = Equiv.optionSubtypeNe r' (x.map σ) := fun x ↦ by
    simp only [E, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.optionCongr_apply]
    rfl
  have hσR : ∀ a : {x | x ≠ r}, G'.Adj r' (σ a) ↔ G.Adj r a := fun a ↦ by
    have := hσ a
    rwa [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at this
  refine ⟨⟨E, fun {a b} ↦ ?_⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := (Equiv.optionSubtypeNe r).surjective a
    obtain ⟨y, rfl⟩ := (Equiv.optionSubtypeNe r).surjective b
    rw [hE, hE]
    rcases x with _ | x <;> rcases y with _ | y
    · simp
    · exact hσR y
    · exact (G'.adj_comm _ _).trans ((hσR x).trans (G.adj_comm _ _))
    · exact σ.map_rel_iff
  · exact hE none

namespace UnlabelledRootedTree

/-- The multiset of the root subtrees of an unlabelled rooted tree. -/
@[expose] noncomputable def children : UnlabelledRootedTree → Multiset UnlabelledRootedTree :=
  Quotient.lift (fun a ↦ childrenOf a.2.1.1 a.2.1.2 a.2.2) fun _ _ ⟨e, he⟩ ↦
    (childrenOf_eq_of_iso _ _ e he).symm

/-- The root subtrees of the class of a rooted tree. -/
theorem children_mk (G : SimpleGraph W) (r : W) (hG : G.IsTree) :
    children (mk G r hG) = childrenOf G r hG :=
  childrenOf_eq_of_iso hG ((Iso.map (Finite.equivFin W) G).isTree_iff.mp hG) (Iso.map _ G) rfl

/-- The sizes of the root subtrees add up to the size of the tree minus one. -/
theorem sum_map_size_children (a : UnlabelledRootedTree) :
    ((children a).map size).sum + 1 = size a := by
  induction a using ind with
  | h n G r hG =>
    rw [children_mk, size_mk]
    exact sum_map_size_childrenOf G r hG

/-- An unlabelled rooted tree is determined by the multiset of its root subtrees. -/
theorem children_injective : Function.Injective children := by
  intro a b h
  induction a using ind with
  | h n G r hG =>
    induction b using ind with
    | h m G' r' hG' =>
      rw [children_mk, children_mk] at h
      exact mk_eq_mk_iff.mpr (exists_iso_of_childrenOf_eq hG hG' h)

/-- Every finite multiset of unlabelled rooted trees is the multiset of root subtrees of an
unlabelled rooted tree. -/
theorem exists_children_eq (M : Multiset UnlabelledRootedTree) : ∃ a, children a = M := by
  obtain ⟨n, H, R, h, rfl⟩ := exists_forestClasses_eq M
  have hT := (isTree_addRoots_iff H R).mpr h
  refine ⟨mk (addRoots H R) (Fin.last n) hT, ?_⟩
  rw [children_mk, childrenOf]
  let ι : H ≃g (addRoots H R).induce {x | x ≠ Fin.last n} :=
    ⟨⟨fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩, fun x ↦ x.1.castPred x.2, fun i ↦ by simp,
      fun x ↦ by simp⟩, fun {a b} ↦ addRoots_adj_castSucc_castSucc H R a b⟩
  have hR : (Set.toFinite {c : {x | x ≠ Fin.last n} | (addRoots H R).Adj (Fin.last n) c}).toFinset =
      R.map ι.toEquiv.toEmbedding := by
    ext y
    obtain ⟨x, rfl⟩ := ι.toEquiv.surjective y
    rw [Finset.mem_map_equiv, Set.Finite.mem_toFinset, Equiv.symm_apply_apply, Set.mem_ofPred_eq,
      adj_comm]
    exact addRoots_adj_castSucc_last H R x
  rw [hR]
  exact forestClasses_map ι _ _ _

end UnlabelledRootedTree

end Children

end COMB
