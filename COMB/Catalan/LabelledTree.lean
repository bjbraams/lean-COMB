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

/-!
# Labelled trees and forests

Enumeration of trees and rooted forests on the vertex set `[n] = Fin n`, and the tree function.

## Main definitions

* `COMB.treeFunction K`: the tree function `T(X) = ∑_{n ≥ 1} nⁿ⁻¹ Xⁿ / n!` over a `ℚ`-algebra.
* `COMB.IsRootedForest G R`: the simple graph `G` is a forest each of whose connected components
  contains exactly one vertex of `R`.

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

/-- **Cayley's formula** (Stanley EC2, Proposition 5.3.2, p. 26). For `n ≥ 1` there are `nⁿ⁻²`
trees on the vertex set `[n]`. -/
theorem natCard_isTree {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {G : SimpleGraph (Fin n) // G.IsTree} = n ^ (n - 2) := by
  sorry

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

/-- **Trees with given degrees** (Bóna (ed.), *Handbook of Enumerative Combinatorics*, Ch. 4,
§4.5.1, p. 311; Pitman, §10.1, p. 208). For `n ≥ 2` and `d₁, …, dₙ ≥ 1` with
`∑ᵢ (dᵢ - 1) = n - 2`, the number of trees on `[n]` in which vertex `i` has degree `dᵢ` is the
multinomial coefficient `(n - 2; d₁ - 1, …, dₙ - 1)`. -/
theorem natCard_isTree_degree {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i)
    (hsum : ∑ i, (d i - 1) = n - 2) :
    Nat.card {G : SimpleGraph (Fin n) // G.IsTree ∧ ∀ i, (G.neighborSet i).ncard = d i} =
      Nat.multinomial Finset.univ fun i ↦ d i - 1 := by
  sorry

/-- A rooted forest on a vertex type `V` with root set `R`: an acyclic simple graph each of
whose connected components contains exactly one vertex of `R`. -/
def IsRootedForest {V : Type*} (G : SimpleGraph V) (R : Finset V) : Prop :=
  G.IsAcyclic ∧ ∀ v, ∃! r, r ∈ R ∧ G.Reachable v r

/-- The defining property of rooted forests. -/
theorem isRootedForest_iff {V : Type*} (G : SimpleGraph V) (R : Finset V) :
    IsRootedForest G R ↔ G.IsAcyclic ∧ ∀ v, ∃! r, r ∈ R ∧ G.Reachable v r :=
  Iff.rfl

/-- **Rooted forests with `k` trees** (Stanley EC2, Proposition 5.3.2, p. 26). For
`1 ≤ k ≤ n`, the number of rooted forests on `[n]` with `k` trees is `C(n - 1, k - 1) nⁿ⁻ᵏ`. -/
theorem natCard_isRootedForest {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Nat.card {p : SimpleGraph (Fin n) × Finset (Fin n) // p.2.card = k ∧ IsRootedForest p.1 p.2} =
      (n - 1).choose (k - 1) * n ^ (n - k) := by
  sorry

/-- **Rooted forests with prescribed roots** (Stanley EC2, Proposition 5.3.2, p. 26). For
`1 ≤ k ≤ n`, the number `p` of rooted forests on `[n]` whose roots are `1, …, k` (the elements
`0, …, k - 1` of `Fin n`) is `k nⁿ⁻ᵏ⁻¹`; this is stated as `n p = k nⁿ⁻ᵏ`, which also covers
`k = n`, where `p = 1`. -/
theorem mul_natCard_isRootedForest_roots {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    n * Nat.card {G : SimpleGraph (Fin n) //
        IsRootedForest G (Finset.univ.filter fun i : Fin n ↦ i.val < k)} =
      k * n ^ (n - k) := by
  sorry

end COMB
