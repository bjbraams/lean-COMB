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
import COMB.Catalan.UnlabelledRootedTree
import COMB.GeneratingFunctions.Unlabelled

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

/-- The multisets of unlabelled rooted trees with a given total size. -/
private theorem hasProd_natCard_multiset :
    HasProd (fun n : ℕ ↦ ((1 - X ^ (n + 1) : ℚ⟦X⟧)⁻¹) ^ rootedTreeClass.count (n + 1))
      (mk fun d ↦ (Nat.card {M : Multiset UnlabelledRootedTree // (M.map size).sum = d} : ℚ)) := by
  classical
  have hA := finite_rootedTreeClass
  have h0 := size_ne_zero_rootedTreeClass
  refine COMB.PowerSeries.hasProd_of_coeff (fun n ↦ ?_) fun d ↦ ?_
  · have hc : constantCoeff (1 - X ^ (n + 1) : ℚ⟦X⟧) ≠ 0 := by simp
    have h1 : (1 - X ^ (n + 1) : ℚ⟦X⟧)⁻¹ - 1 = X ^ (n + 1) * (1 - X ^ (n + 1) : ℚ⟦X⟧)⁻¹ := by
      have := PowerSeries.inv_mul_cancel _ hc
      linear_combination this
    have := sub_dvd_pow_sub_pow ((1 - X ^ (n + 1) : ℚ⟦X⟧)⁻¹) 1 (rootedTreeClass.count (n + 1))
    rw [one_pow, h1] at this
    exact (dvd_mul_right _ _).trans this
  · rw [← CombinatorialClass.prod_sizeLe_eq_prod_range hA h0 (fun m ↦ (1 - X ^ m)⁻¹),
      coeff_prod, coeff_mk]
    simp_rw [COMB.PowerSeries.coeff_inv_one_sub_X_pow (h0 _), Finset.prod_boole,
      Finset.sum_boole]
    exact congrArg Nat.cast (natCard_multiset_weight_eq
      (CombinatorialClass.finite_setOf_size_le hA d).toFinset size d h0 fun a ha ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact ha).symm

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
    (CombinatorialClass.hasProd_ogf_mset hA h0).unique hasProd_natCard_multiset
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

/-- **Otter's formula for unlabelled free trees** (Flajolet–Sedgewick, (57), p. 481;
Bergeron–Labelle–Leroux, §4.1, (5), p. 279). The generating function of unlabelled free trees by
vertices is `t(X) - (t(X)² - t(X²))/2`, where `t` counts unlabelled rooted trees. -/
theorem freeTreeSeries_eq :
    freeTreeSeries =
      rootedTreeSeries - (1 / 2 : ℚ) • (rootedTreeSeries ^ 2 - rootedTreeSeries.subst (X ^ 2)) := by
  sorry

end COMB
