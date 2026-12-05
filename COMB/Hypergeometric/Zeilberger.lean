/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Hypergeometric.ProperHypergeometric
public import Mathlib.Algebra.BigOperators.Finprod

import COMB.Hypergeometric.SisterCeline
import COMB.Hypergeometric.Telescoper

/-!
# Zeilberger's creative telescoping

A *proper hypergeometric term* is a function of the form
`F(n, k) = P(n, k) ∏ᵢ (aᵢ n + bᵢ k + cᵢ)! / ∏ᵢ (uᵢ n + vᵢ k + wᵢ)! · z^k` with a polynomial `P`,
integers `aᵢ, bᵢ, uᵢ, vᵢ` and constants `cᵢ, wᵢ, z`. Zeilberger's theorem (synopsis item 6.4)
asserts that such an `F` has a *telescoper*: there are `J ≥ 0`, polynomials `a₀(n), …, a_J(n)`,
not all zero, and a rational function `R(n, k)` such that, with `G = R F`,
`∑_{j ≤ J} aⱼ(n) F(n + j, k) = G(n, k + 1) - G(n, k)`. Consequently the sum
`f(n) = ∑_k F(n, k)` satisfies `∑_j aⱼ(n) f(n + j) = 0` whenever `F(n, ·)` and `G(n, ·)` have finite
support.

The existence theorem is stated for the rational functions `F(n + s, k + t) / F(n, k)` that a proper
hypergeometric term determines (see `COMB.Hypergeometric.ProperHypergeometric`): the telescoping
relation divided by `F(n, k)` becomes the identity of rational functions in `n, k`
`∑_j aⱼ(n) F(n + j, k) / F(n, k) = R(n, k + 1) F(n, k + 1) / F(n, k) - R(n, k)`.

The proof combines Sister Celine's theorem
(`COMB.ProperHypergeometricTerm.exists_annihilator`), which provides a nonzero operator
`∑_{i, j} c_{ij}(n) N^j K^i` annihilating `F`, with the reduction of such an operator to a
telescoper (`COMB.ProperHypergeometricTerm.exists_telescoper_of_annihilator`).

## Main results

* `COMB.ProperHypergeometricTerm.exists_telescoper`: existence of a telescoper.
* `COMB.sum_mul_finsum_eq_zero_of_telescoping`: the recurrence for the sums `f(n) = ∑_k F(n, k)`.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, the telescoped recurrence (6.1.3), p. 104;
  Theorem 6.2.1, p. 107.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Theorem 5.1, p. 107.
-/

public section

open Finset MvPolynomial

namespace COMB

namespace ProperHypergeometricTerm

variable {K : Type*} [Field K]

/-- **Zeilberger's theorem** (existence of the telescoped recurrence). Over a field of
characteristic zero, every proper hypergeometric term `F(n, k)` has a telescoper: there are
`J ≥ 0`, polynomials `a₀(n), …, a_J(n)`, not all zero, and a rational function `R = u / v` of
`n, k` such that `∑_{j ≤ J} aⱼ(n) F(n + j, k) = G(n, k + 1) - G(n, k)` with `G = R F`, as the
identity of rational functions obtained on division by `F(n, k)`:
`∑_j aⱼ(n) F(n + j, k) / F(n, k) = R(n, k + 1) F(n, k + 1) / F(n, k) - R(n, k)`.
See Petkovšek–Wilf–Zeilberger, Theorem 6.2.1, p. 107, and Kauers–Paule, Theorem 5.1, p. 107. -/
theorem exists_telescoper [CharZero K] (F : ProperHypergeometricTerm K) :
    ∃ (J : ℕ) (a : Fin (J + 1) → Polynomial K), (∃ j, a j ≠ 0) ∧
      ∃ u v : MvPolynomial (Fin 2) K, v ≠ 0 ∧
        ∑ j, algebraMap _ (FractionRing (MvPolynomial (Fin 2) K))
            (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (a j)) * F.shiftRatio j 0 =
          algebraMap _ _ (shift 0 1 u) / algebraMap _ _ (shift 0 1 v) * F.shiftRatio 0 1 -
            algebraMap _ _ u / algebraMap _ _ v := by
  by_cases hF : F.poly = 0
  · exact F.exists_telescoper_of_poly_eq_zero hF
  obtain ⟨I, J, c, hc, hL⟩ := F.exists_annihilator hF
  exact F.exists_telescoper_of_annihilator hF I J c hc hL

end ProperHypergeometricTerm

/-- **Recurrence for definite sums from a telescoping relation.** Let `F, G : ℕ → ℤ → R` with
values in a commutative ring satisfy `∑_{j ≤ J} aⱼ(n) F(n + j, k) = G(n, k + 1) - G(n, k)` for all
`n ∈ ℕ` and `k ∈ ℤ`, where the `aⱼ` are polynomials, and let `F(n, ·)` and `G(n, ·)` have finite
support for each `n`. Then `f(n) = ∑_k F(n, k)` satisfies `∑_j aⱼ(n) f(n + j) = 0`.
See Petkovšek–Wilf–Zeilberger, (6.1.3) and (6.1.4), pp. 104–105. -/
theorem sum_mul_finsum_eq_zero_of_telescoping {R : Type*} [CommRing R] {J : ℕ}
    (a : Fin (J + 1) → Polynomial R) {F G : ℕ → ℤ → R}
    (h : ∀ (n : ℕ) (k : ℤ), ∑ j, (a j).eval (n : R) * F (n + (j : ℕ)) k = G n (k + 1) - G n k)
    (hF : ∀ n, (F n).HasFiniteSupport) (hG : ∀ n, (G n).HasFiniteSupport)
    (n : ℕ) :
    ∑ j, (a j).eval (n : R) * ∑ᶠ k, F (n + (j : ℕ)) k = 0 := by
  have hshift : Function.HasFiniteSupport fun k : ℤ ↦ G n (k + 1) :=
    (hG n).preimage (add_left_injective (1 : ℤ)).injOn
  calc ∑ j, (a j).eval (n : R) * ∑ᶠ k, F (n + (j : ℕ)) k
      = ∑ᶠ k, ∑ j, (a j).eval (n : R) * F (n + (j : ℕ)) k := by
        rw [finsum_sum_comm _ _ fun j _ ↦
          Set.Finite.subset (hF _) fun k hk ↦ right_ne_zero_of_mul hk]
        exact Finset.sum_congr rfl fun j _ ↦ mul_finsum' _ _ (hF _)
    _ = ∑ᶠ k, (G n (k + 1) - G n k) := finsum_congr (h n)
    _ = 0 := by
      rw [finsum_sub_distrib hshift (hG n), sub_eq_zero]
      exact finsum_comp_equiv (Equiv.addRight 1)

end COMB
