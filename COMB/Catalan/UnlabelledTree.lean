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

/-- **Pólya's equation for unlabelled rooted trees** (Flajolet–Sedgewick, (73), p. 71;
Bergeron–Labelle–Leroux, §4.1, (3)(b), p. 278). The generating function `t` of unlabelled rooted
trees by vertices satisfies `t(X) = X exp(∑_{k ≥ 1} t(Xᵏ)/k)`. -/
theorem rootedTreeSeries_eq :
    rootedTreeSeries = X * (exp ℚ).subst (polyaExponent rootedTreeSeries) := by
  sorry

/-- **Otter's formula for unlabelled free trees** (Flajolet–Sedgewick, (57), p. 481;
Bergeron–Labelle–Leroux, §4.1, (5), p. 279). The generating function of unlabelled free trees by
vertices is `t(X) - (t(X)² - t(X²))/2`, where `t` counts unlabelled rooted trees. -/
theorem freeTreeSeries_eq :
    freeTreeSeries =
      rootedTreeSeries - (1 / 2 : ℚ) • (rootedTreeSeries ^ 2 - rootedTreeSeries.subst (X ^ 2)) := by
  sorry

end COMB
