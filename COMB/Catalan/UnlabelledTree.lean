/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
import COMB.Catalan.UnlabelledFreeTree
import COMB.GeneratingFunctions.Unlabelled
import Mathlib.Data.Sym.Card

/-!
# Unlabelled trees (Pólya, Otter)

An unlabelled rooted tree with `n` vertices is an isomorphism class of rooted trees on `n`
vertices; an unlabelled free tree is an isomorphism class of trees. Their ordinary generating
functions `t(X)` and `u(X)` satisfy Pólya's equation `t(X) = X exp(∑_{k ≥ 1} t(Xᵏ)/k)` and Otter's
formula `u(X) = t(X) - (t(X)² - t(X²))/2`.

## Main definitions

* `COMB.numRootedTrees n`, `COMB.numFreeTrees n`: the numbers of isomorphism classes of rooted
  trees and of trees on `n` vertices.
* `COMB.rootedTreeSeries`, `COMB.freeTreeSeries`: their generating functions over `ℚ`.
* `COMB.polyaExponent t`: the series `∑_{k ≥ 1} t(Xᵏ)/k`, whose coefficient of `Xⁿ` is
  `∑_{k ∣ n} [X^{n/k}] t / k`.

## Main results

* `COMB.rootedTreeSeries_eq`: `t = X exp(∑_{k ≥ 1} t(Xᵏ)/k)`.
* `COMB.freeTreeSeries_eq`: `u = t - (t² - t(X²))/2`.

## Implementation notes

Pólya's equation is proved through the bijection between unlabelled rooted trees with `n + 1`
vertices and multisets of unlabelled rooted trees with `n` vertices in total
(`COMB.UnlabelledRootedTree.children` in `COMB.Catalan.UnlabelledRootedTree`), followed by the
multiset construction `COMB.CombinatorialClass.ogf_mset_eq_exp`.

Otter's formula is proved through the centroid (`COMB.Catalan.Graft`,
`COMB.Catalan.UnlabelledFreeTree`). A rooted tree on `n` vertices either has every root subtree
of size `< n/2`, or is `graft a b` with `size a ≤ size b`, in a unique way. A free tree on `n`
vertices either has a unique centroid, and is counted once by the rooted trees of the first
kind, or has two adjacent centroids, and is determined by the unordered pair of its two halves of
size `n/2`. Comparing the two counts gives `u = t - (t² - t(X²))/2`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, (73), p. 71, and (57), p. 481, with
  Note VII.26, pp. 481–482.
* F. Bergeron, G. Labelle and P. Leroux, *Combinatorial Species and Tree-like Structures*,
  §4.1, (3)(b), p. 278, and (5), p. 279, with Theorem 1, (7), p. 280.
-/

public section

open PowerSeries

namespace COMB

/-- Isomorphism of rooted trees on `Fin n`: a graph isomorphism carrying root to root. -/
def rootedTreeSetoid (n : ℕ) : Setoid {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree} where
  r p q := ∃ e : p.1.1 ≃g q.1.1, e p.1.2 = q.1.2
  iseqv :=
    { refl := fun p ↦ ⟨SimpleGraph.Iso.refl, rfl⟩
      symm := fun ⟨e, he⟩ ↦ ⟨e.symm, by rw [← he, RelIso.symm_apply_apply]⟩
      trans := fun ⟨e, he⟩ ⟨f, hf⟩ ↦ ⟨e.trans f, by rw [RelIso.trans_apply, he, hf]⟩ }

/-- Isomorphism of trees on `Fin n`. -/
def freeTreeSetoid (n : ℕ) : Setoid {G : SimpleGraph (Fin n) // G.IsTree} where
  r G H := Nonempty (G.1 ≃g H.1)
  iseqv :=
    { refl := fun _ ↦ ⟨SimpleGraph.Iso.refl⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩ }

/-- The number of unlabelled rooted trees with `n` vertices: isomorphism classes of rooted trees
on `Fin n`. -/
noncomputable def numRootedTrees (n : ℕ) : ℕ :=
  Nat.card (Quotient (rootedTreeSetoid n))

/-- The number of unlabelled free trees with `n` vertices: isomorphism classes of trees on
`Fin n`. -/
noncomputable def numFreeTrees (n : ℕ) : ℕ :=
  Nat.card (Quotient (freeTreeSetoid n))

/-- The generating function `t(X) = ∑ₙ numRootedTrees n Xⁿ` of unlabelled rooted trees. -/
noncomputable def rootedTreeSeries : ℚ⟦X⟧ :=
  mk fun n ↦ (numRootedTrees n : ℚ)

/-- The generating function `u(X) = ∑ₙ numFreeTrees n Xⁿ` of unlabelled free trees. -/
noncomputable def freeTreeSeries : ℚ⟦X⟧ :=
  mk fun n ↦ (numFreeTrees n : ℚ)

/-- The series `∑_{k ≥ 1} t(Xᵏ)/k` of Pólya's multiset construction. Its coefficient of `Xⁿ`
is `∑_{k ∣ n} [X^{n/k}] t / k`; the constant coefficient is `0`. -/
noncomputable def polyaExponent (t : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  mk fun n ↦ ∑ k ∈ n.divisors, coeff (n / k) t / k

/-- The coefficients of `polyaExponent t`. -/
theorem coeff_polyaExponent (t : ℚ⟦X⟧) (n : ℕ) :
    coeff n (polyaExponent t) = ∑ k ∈ n.divisors, coeff (n / k) t / k :=
  coeff_mk _ _

section Polya

open UnlabelledRootedTree
open scoped PowerSeries.WithPiTopology

/-- Isomorphism classes of rooted trees on `Fin n` are the unlabelled rooted trees of size
`n`. -/
private theorem bijective_quotient_rootedTreeSetoid (n : ℕ) :
    Function.Bijective (Quotient.lift (s := rootedTreeSetoid n)
      (fun p ↦ (⟨Quotient.mk _ ⟨n, p⟩, rfl⟩ : {a : UnlabelledRootedTree // a.size = n}))
      fun _ _ h ↦ Subtype.ext (Quotient.sound h)) := by
  refine ⟨fun a b hab ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · induction a using Quotient.inductionOn with
    | h p =>
      induction b using Quotient.inductionOn with
      | h q =>
        rw [Quotient.lift_mk, Quotient.lift_mk] at hab
        have h2 : (Quotient.mk RootedTreeData.setoid ⟨n, p⟩) = Quotient.mk _ ⟨n, q⟩ :=
          congrArg Subtype.val hab
        obtain ⟨e, he⟩ := Quotient.exact h2
        exact Quotient.sound ⟨e, he⟩
  · induction a using Quotient.inductionOn with
    | h q =>
      obtain ⟨m, q⟩ := q
      obtain rfl : m = n := ha
      exact ⟨Quotient.mk _ q, rfl⟩

/-- Unlabelled rooted trees as a combinatorial class, with size the number of vertices. -/
private noncomputable def rootedTreeClass : CombinatorialClass :=
  ⟨UnlabelledRootedTree, UnlabelledRootedTree.size⟩

private theorem finite_rootedTreeClass (n : ℕ) :
    Finite {a : rootedTreeClass.carrier // rootedTreeClass.size a = n} :=
  Finite.of_surjective _ (bijective_quotient_rootedTreeSetoid n).2

private theorem size_ne_zero_rootedTreeClass (a : rootedTreeClass.carrier) :
    rootedTreeClass.size a ≠ 0 := by
  induction a using UnlabelledRootedTree.ind with
  | h n G r hG =>
    have : 0 < Nat.card (Fin n) := Nat.card_pos_iff.mpr ⟨⟨r⟩, inferInstance⟩
    exact this.ne'

private theorem count_rootedTreeClass (n : ℕ) : rootedTreeClass.count n = numRootedTrees n := by
  rcases n with _ | n
  · rw [CombinatorialClass.count_zero size_ne_zero_rootedTreeClass, numRootedTrees, eq_comm,
      Nat.card_eq_zero]
    exact Or.inl ⟨fun q ↦ Quotient.inductionOn q fun p ↦ p.1.2.elim0⟩
  rw [CombinatorialClass.count_eq_card_filter finite_rootedTreeClass size_ne_zero_rootedTreeClass
    (Nat.lt_succ_self n), ← Nat.card_eq_finsetCard, numRootedTrees,
    Nat.card_congr (Equiv.ofBijective _ (bijective_quotient_rootedTreeSetoid (n + 1)))]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ ?_)
  rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have := size_ne_zero_rootedTreeClass a
  have e : rootedTreeClass.size a = size a := rfl
  omega

/-- Unlabelled rooted trees with `n + 1` vertices correspond to multisets of unlabelled rooted
trees with `n` vertices in total, through their root subtrees. -/
private theorem natCard_succ_eq (n : ℕ) :
    Nat.card {a : UnlabelledRootedTree // size a = n + 1} =
      Nat.card {M : Multiset UnlabelledRootedTree // (M.map size).sum = n} := by
  let f : {a : UnlabelledRootedTree // size a = n + 1} →
      {M : Multiset UnlabelledRootedTree // (M.map size).sum = n} := fun a ↦
    ⟨children a.1, by have := sum_map_size_children a.1; have := a.2; omega⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun a b hab ↦ ?_, fun ⟨M, hM⟩ ↦ ?_⟩)
  · exact Subtype.ext (children_injective (congrArg Subtype.val hab))
  · obtain ⟨a, rfl⟩ := exists_children_eq M
    have := sum_map_size_children a
    exact ⟨⟨a, by omega⟩, rfl⟩

end Polya

open UnlabelledRootedTree PowerSeries.WithPiTopology in
/-- **Pólya's equation for unlabelled rooted trees** (Flajolet–Sedgewick, (73), p. 71;
Bergeron–Labelle–Leroux, §4.1, (3)(b), p. 278). The generating function `t` of unlabelled rooted
trees by vertices satisfies `t(X) = X exp(∑_{k ≥ 1} t(Xᵏ)/k)`. -/
theorem rootedTreeSeries_eq :
    rootedTreeSeries = X * (exp ℚ).subst (polyaExponent rootedTreeSeries) := by
  have hA := finite_rootedTreeClass
  have h0 := size_ne_zero_rootedTreeClass
  have hT : rootedTreeClass.ogf = rootedTreeSeries := by
    rw [CombinatorialClass.ogf_eq_mk, rootedTreeSeries]
    simp_rw [count_rootedTreeClass]
  have hM : rootedTreeClass.mset.ogf =
      mk fun d ↦ (Nat.card {M : Multiset UnlabelledRootedTree // (M.map size).sum = d} : ℚ) :=
    CombinatorialClass.ogf_eq_mk.trans (congrArg mk (funext fun d ↦ by
      rw [CombinatorialClass.count_def]; rfl))
  have hc : constantCoeff rootedTreeSeries = 0 := by
    rw [← hT, ← coeff_zero_eq_constantCoeff_apply, CombinatorialClass.coeff_ogf,
      CombinatorialClass.count_zero h0, Nat.cast_zero]
  have hP : (∑' k : ℕ, ((k + 1 : ℚ)⁻¹) • rootedTreeSeries.subst (X ^ (k + 1) : ℚ⟦X⟧)) =
      polyaExponent rootedTreeSeries := by
    have := COMB.PowerSeries.hasSum_smul_subst_X_pow (g := mk fun k ↦ (k : ℚ)⁻¹) hc
    simp only [coeff_mk, Nat.cast_add, Nat.cast_one] at this
    rw [this.tsum_eq]
    ext n
    rw [coeff_polyaExponent, coeff_mk]
    refine (COMB.PowerSeries.sum_divisors_mul_div_comm (fun p ↦ coeff p rootedTreeSeries)
      (fun p : ℕ ↦ (p : ℚ)⁻¹) n).trans ?_
    simp only [div_eq_mul_inv]
  have hX : rootedTreeSeries = X * rootedTreeClass.mset.ogf := by
    ext n
    rcases n with _ | n
    · rw [coeff_zero_eq_constantCoeff_apply, hc, coeff_zero_X_mul]
    · rw [coeff_succ_X_mul, hM, coeff_mk, rootedTreeSeries, coeff_mk, ← natCard_succ_eq,
        numRootedTrees,
        Nat.card_congr (Equiv.ofBijective _ (bijective_quotient_rootedTreeSetoid (n + 1)))]
  refine hX.trans ?_
  rw [CombinatorialClass.ogf_mset_eq_exp hA h0, hT, hP]

section Otter

open UnlabelledRootedTree

/-- Isomorphism classes of trees on `Fin n` are the unlabelled free trees of size `n`. -/
private theorem bijective_quotient_freeTreeSetoid (n : ℕ) :
    Function.Bijective (Quotient.lift (s := freeTreeSetoid n)
      (fun G ↦ (⟨Quotient.mk _ ⟨n, G⟩, rfl⟩ : {F : UnlabelledTree // F.size = n}))
      fun _ _ h ↦ Subtype.ext (Quotient.sound h)) := by
  refine ⟨fun a b hab ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · induction a using Quotient.inductionOn with
    | h G =>
      induction b using Quotient.inductionOn with
      | h H =>
        rw [Quotient.lift_mk, Quotient.lift_mk] at hab
        have h2 : (Quotient.mk FreeTreeData.setoid ⟨n, G⟩) = Quotient.mk _ ⟨n, H⟩ :=
          congrArg Subtype.val hab
        obtain ⟨e⟩ := Quotient.exact h2
        exact Quotient.sound ⟨e⟩
  · induction a using Quotient.inductionOn with
    | h q =>
      obtain ⟨m, q⟩ := q
      obtain rfl : m = n := ha
      exact ⟨Quotient.mk _ q, rfl⟩

private theorem numRootedTrees_eq (n : ℕ) :
    numRootedTrees n = Nat.card {a : UnlabelledRootedTree // size a = n} :=
  Nat.card_congr (Equiv.ofBijective _ (bijective_quotient_rootedTreeSetoid n))

private theorem numFreeTrees_eq (n : ℕ) :
    numFreeTrees n = Nat.card {F : UnlabelledTree // F.size = n} :=
  Nat.card_congr (Equiv.ofBijective _ (bijective_quotient_freeTreeSetoid n))

private theorem finite_size_eq (n : ℕ) : Finite {a : UnlabelledRootedTree // size a = n} :=
  finite_rootedTreeClass n

/-- Counting the image of an injective map on a sum. -/
private theorem natCard_eq_add_of_injective {α β γ : Type*} (f : α ⊕ β → γ)
    (hf : Function.Injective f) (p : γ → Prop) [Finite {c // p c}]
    (hp : ∀ c, p c ↔ ∃ x, f x = c) : Nat.card {c // p c} = Nat.card α + Nat.card β := by
  let e : α ⊕ β ≃ {c // p c} :=
    (Equiv.ofInjective f hf).trans (Equiv.subtypeEquivRight fun c ↦ (hp c).symm)
  have : Finite (α ⊕ β) := Finite.of_equiv _ e.symm
  have : Finite α := Finite.of_injective (Sum.inl : α → α ⊕ β) Sum.inl_injective
  have : Finite β := Finite.of_injective (Sum.inr : β → α ⊕ β) Sum.inr_injective
  rw [← Nat.card_congr e, Nat.card_sum]

/-- Rooted trees all of whose root subtrees hold fewer than half of the `n` vertices. -/
private abbrev Strict (n : ℕ) : Type :=
  {s : UnlabelledRootedTree // size s = n ∧ ∀ b ∈ children s, 2 * size b < n}

/-- Rooted trees with `n / 2` vertices. -/
private abbrev Half (n : ℕ) : Type := {a : UnlabelledRootedTree // 2 * size a = n}

/-- Pairs of rooted trees with `n` vertices in total. -/
private abbrev Pairs (n : ℕ) : Type :=
  {p : UnlabelledRootedTree × UnlabelledRootedTree // size p.1 + size p.2 = n}

/-- Pairs `(a, b)` of total size `n` with `a` at most as large as `b`. -/
private abbrev PairsLe (n : ℕ) : Type :=
  {p : UnlabelledRootedTree × UnlabelledRootedTree // size p.1 + size p.2 = n ∧
    size p.1 ≤ size p.2}

/-- Pairs `(a, b)` of total size `n` with `a` smaller than `b`. -/
private abbrev PairsLt (n : ℕ) : Type :=
  {p : UnlabelledRootedTree × UnlabelledRootedTree // size p.1 + size p.2 = n ∧
    size p.1 < size p.2}

private theorem finite_pairs (n : ℕ) : Finite (Pairs n) :=
  (CombinatorialClass.finite_and_card_subtype_add_eq size size n fun _ _ ↦
    have := finite_size_eq; inferInstance).1

private theorem natCard_pairs (n : ℕ) :
    (Nat.card (Pairs n) : ℚ) = coeff n (rootedTreeSeries ^ 2) := by
  rw [(CombinatorialClass.finite_and_card_subtype_add_eq size size n fun _ _ ↦
    have := finite_size_eq; inferInstance).2, pow_two, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i rootedTreeSeries *
      coeff j rootedTreeSeries)]
  simp [rootedTreeSeries, numRootedTrees_eq]

private theorem natCard_half (n : ℕ) :
    (Nat.card (Half n) : ℚ) = coeff n (rootedTreeSeries.subst (X ^ 2 : ℚ⟦X⟧)) := by
  rw [coeff_subst_X_pow two_ne_zero]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [Algebra.algebraMap_self, RingHom.id_apply, rootedTreeSeries, coeff_mk,
      Nat.mul_div_cancel_left m two_pos, numRootedTrees_eq]
    exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ by omega))
  · rw [Nat.cast_eq_zero, Nat.card_eq_zero]
    exact Or.inl ⟨fun a ↦ h ⟨size a.1, a.2.symm⟩⟩

/-- Rooted trees of size `n`: those rooted at a unique centroid, and `graft a b` with
`a` at most as large as `b`. -/
private theorem natCard_size_eq (n : ℕ) :
    Nat.card {s : UnlabelledRootedTree // size s = n} =
      Nat.card (Strict n) + Nat.card (PairsLe n) := by
  have := finite_size_eq n
  refine natCard_eq_add_of_injective (Sum.elim (fun s ↦ s.1) fun p ↦ graft p.1.1 p.1.2) ?_ _
    fun s ↦ ⟨fun hs ↦ ?_, ?_⟩
  · rintro (⟨s, hs, hs'⟩ | ⟨⟨a, b⟩, h1, h2⟩) (⟨t, ht, ht'⟩ | ⟨⟨a', b'⟩, h1', h2'⟩) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · subst h; rfl
    · subst h
      have := hs' b' (by rw [children_graft]; exact Multiset.mem_cons_self _ _)
      dsimp only at h1' h2'
      omega
    · subst h
      have := ht' b (by rw [children_graft]; exact Multiset.mem_cons_self _ _)
      dsimp only at h1 h2
      omega
    · obtain ⟨rfl, rfl⟩ := (graft_eq_graft_iff_of_size_le h2 h2').mp h
      rfl
  · by_cases h : ∀ b ∈ children s, 2 * size b < n
    · exact ⟨.inl ⟨s, hs, h⟩, rfl⟩
    · push Not at h
      obtain ⟨b, hb, hbn⟩ := h
      obtain ⟨a, rfl⟩ := exists_graft_eq hb
      rw [size_graft] at hs
      exact ⟨.inr ⟨(a, b), hs, (by omega : size a ≤ size b)⟩, rfl⟩
  · rintro ⟨(s | p), rfl⟩
    · exact s.2.1
    · simpa using p.2.1

/-- Free trees of size `n`: those with a unique centroid, and those with two centroids, given by
the unordered pair of halves. -/
private theorem natCard_free_size_eq (n : ℕ) :
    Nat.card {F : UnlabelledTree // F.size = n} =
      Nat.card (Strict n) + Nat.card (Sym2 (Half n)) := by
  have : Finite {F : UnlabelledTree // F.size = n} :=
    Finite.of_surjective _ (bijective_quotient_freeTreeSetoid n).2
  let g : Half n → Half n → UnlabelledTree := fun a b ↦ toUnlabelledTree (graft a.1 b.1)
  have hg : ∀ a b, g a b = g b a := fun a b ↦ toUnlabelledTree_graft_comm _ _
  have hcp : ∀ a b : Half n, centroidPair (graft a.1 b.1) = s(a.1, b.1) := fun a b ↦
    centroidPair_graft_of_size_eq (by have := a.2; have := b.2; omega)
  have hcs : ∀ s : Strict n, centroidPair s.1 = s(s.1, s.1) := fun s ↦
    centroidPair_eq_of_forall_lt fun b hb ↦ by rw [s.2.1]; exact s.2.2 b hb
  refine natCard_eq_add_of_injective (Sum.elim (fun s ↦ toUnlabelledTree s.1)
    (Sym2.lift ⟨g, hg⟩)) ?_ _ fun F ↦ ⟨fun hF ↦ ?_, ?_⟩
  · rintro (s | q) (t | q') h
    · have := centroidPair_eq_of_toUnlabelledTree_eq h
      rw [hcs, hcs, Sym2.eq_iff] at this
      simp only [and_self, or_self] at this
      exact congrArg Sum.inl (Subtype.ext this)
    · exfalso
      induction q' using Sym2.ind with
      | h a b =>
        have := centroidPair_eq_of_toUnlabelledTree_eq h
        rw [hcs, hcp, Sym2.eq_iff] at this
        dsimp only at this
        have := s.2.1; have := a.2; have := b.2; have := size_pos s.1
        rcases ‹_ ∨ _› with h1 | h1 <;> have := congrArg size h1.1 <;> omega
    · exfalso
      induction q using Sym2.ind with
      | h a b =>
        have := centroidPair_eq_of_toUnlabelledTree_eq h
        rw [hcs, hcp, Sym2.eq_iff] at this
        dsimp only at this
        have := t.2.1; have := a.2; have := b.2; have := size_pos t.1
        rcases ‹_ ∨ _› with h1 | h1 <;> have := congrArg size h1.1 <;> omega
    · induction q using Sym2.ind with
      | h a b =>
        induction q' using Sym2.ind with
        | h a' b' =>
          have := centroidPair_eq_of_toUnlabelledTree_eq h
          rw [hcp, hcp, Sym2.eq_iff, ← Subtype.ext_iff, ← Subtype.ext_iff, ← Subtype.ext_iff,
            ← Subtype.ext_iff, ← Sym2.eq_iff] at this
          rw [this]
  · obtain ⟨s, rfl⟩ := toUnlabelledTree_surjective F
    rw [size_toUnlabelledTree] at hF
    have hc := size_centroid s
    by_cases h : ∀ b ∈ children (centroid s), 2 * size b < n
    · exact ⟨.inl ⟨centroid s, hc.trans hF, h⟩, toUnlabelledTree_centroid s⟩
    · push Not at h
      obtain ⟨b, hb, hbn⟩ := h
      have hb' := isBalanced_iff.mp (isBalanced_centroid s) b hb
      obtain ⟨a, ha⟩ := exists_graft_eq hb
      have hs := congrArg size ha
      rw [size_graft] at hs
      refine ⟨.inr s(⟨a, by omega⟩, ⟨b, by omega⟩), ?_⟩
      simp only [Sum.elim_inr, Sym2.lift_mk, g, ha, toUnlabelledTree_centroid]
  · rintro ⟨(s | q), rfl⟩
    · simpa using s.2.1
    · induction q using Sym2.ind with
      | h a b =>
        have := a.2; have := b.2
        simp only [Sum.elim_inr, Sym2.lift_mk, g, size_toUnlabelledTree, size_graft]
        omega

/-- Pairs of total size `n`: those with the first entry at most as large as the second, and
those with the first entry larger. -/
private theorem natCard_pairs_eq (n : ℕ) :
    Nat.card (Pairs n) = Nat.card (PairsLe n) + Nat.card (PairsLt n) := by
  have := finite_pairs n
  refine natCard_eq_add_of_injective (Sum.elim (fun p ↦ p.1) fun p ↦ p.1.swap) ?_ _
    fun p ↦ ⟨fun hp ↦ ?_, ?_⟩
  · rintro (⟨⟨a, b⟩, h1, h2⟩ | ⟨⟨a, b⟩, h1, h2⟩) (⟨⟨a', b'⟩, h1', h2'⟩ | ⟨⟨a', b'⟩, h1', h2'⟩) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.swap_prod_mk, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · rfl
    · dsimp only at h2 h2'; omega
    · dsimp only at h2 h2'; omega
    · rfl
  · by_cases h : size p.1 ≤ size p.2
    · exact ⟨.inl ⟨p, hp, h⟩, rfl⟩
    · exact ⟨.inr ⟨p.swap, by simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩, rfl⟩
  · rintro ⟨(p | p), rfl⟩
    · exact p.2.1
    · simp only [Sum.elim_inr, Prod.fst_swap, Prod.snd_swap]
      omega

/-- Pairs `(a, b)` of total size `n` with `a` at most as large as `b`: pairs of halves, and
those with `a` smaller than `b`. -/
private theorem natCard_pairsLe_eq (n : ℕ) :
    Nat.card (PairsLe n) = Nat.card (Half n × Half n) + Nat.card (PairsLt n) := by
  have : Finite (PairsLe n) := by
    have := finite_pairs n
    exact Finite.of_injective (fun p : PairsLe n ↦ (⟨p.1, p.2.1⟩ : Pairs n))
      fun p q h ↦ Subtype.ext (Subtype.ext_iff.mp h :)
  refine natCard_eq_add_of_injective (Sum.elim (fun p ↦ (p.1.1, p.2.1)) fun p ↦ p.1) ?_ _
    fun p ↦ ⟨fun hp ↦ ?_, ?_⟩
  · rintro (⟨a, b⟩ | ⟨p, h1, h2⟩) (⟨a', b'⟩ | ⟨p', h1', h2'⟩) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · simp only [Prod.mk.injEq] at h
      rw [Subtype.ext h.1, Subtype.ext h.2]
    · subst h
      have := a.2; have := b.2
      dsimp only at h2'
      omega
    · subst h
      have := a'.2; have := b'.2
      dsimp only at h2
      omega
    · subst h
      rfl
  · by_cases h : size p.1 < size p.2
    · exact ⟨.inr ⟨p, hp.1, h⟩, rfl⟩
    · exact ⟨.inl (⟨p.1, by omega⟩, ⟨p.2, by omega⟩), rfl⟩
  · rintro ⟨(⟨a, b⟩ | p), rfl⟩
    · have := a.2; have := b.2
      simp only [Sum.elim_inl]
      omega
    · exact ⟨p.2.1, p.2.2.le⟩

/-- The number of unordered pairs from a finite type with `c` elements is `c (c + 1) / 2`. -/
private theorem two_mul_natCard_sym2 {α : Type*} [Finite α] :
    2 * Nat.card (Sym2 α) = Nat.card α * (Nat.card α + 1) := by
  classical
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Sym2.card, ← Nat.card_eq_fintype_card]
  have := Nat.add_one_mul_choose_eq (Nat.card α) 1
  rw [Nat.choose_one_right] at this
  linarith

end Otter

/-- **Otter's formula for unlabelled free trees** (Flajolet–Sedgewick, (57), p. 481;
Bergeron–Labelle–Leroux, §4.1, (5), p. 279). The generating function of unlabelled free trees by
vertices is `t(X) - (t(X)² - t(X²))/2`, where `t` counts unlabelled rooted trees. -/
theorem freeTreeSeries_eq :
    freeTreeSeries =
      rootedTreeSeries - (1 / 2 : ℚ) • (rootedTreeSeries ^ 2 - rootedTreeSeries.subst (X ^ 2)) := by
  open UnlabelledRootedTree in
  ext n
  have hhalf : Finite (Half n) := by
    have := finite_size_eq (n / 2)
    exact Finite.of_injective (fun a : Half n ↦ (⟨a.1, by have := a.2; omega⟩ :
      {a : UnlabelledRootedTree // size a = n / 2}))
      fun a b h ↦ Subtype.ext (Subtype.ext_iff.mp h :)
  have h1 := natCard_size_eq n
  have h2 := natCard_free_size_eq n
  have h3 := natCard_pairs_eq n
  have h4 := natCard_pairsLe_eq n
  have h5 := two_mul_natCard_sym2 (α := Half n)
  rw [Nat.card_prod] at h4
  have key : 2 * numFreeTrees n + Nat.card (Pairs n) =
      2 * numRootedTrees n + Nat.card (Half n) := by
    rw [numFreeTrees_eq, numRootedTrees_eq]
    nlinarith
  have hq : ((2 * numFreeTrees n + Nat.card (Pairs n) : ℕ) : ℚ) =
      ((2 * numRootedTrees n + Nat.card (Half n) : ℕ) : ℚ) := congrArg _ key
  push_cast at hq
  rw [natCard_pairs, natCard_half] at hq
  have ht : coeff n rootedTreeSeries = numRootedTrees n := coeff_mk _ _
  rw [map_sub, map_smul, map_sub, freeTreeSeries, coeff_mk, smul_eq_mul, ht]
  linarith

end COMB
