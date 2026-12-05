/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The Jacobi triple product identity

We work in the ring `R[z, z⁻¹]⟦q⟧` of formal power series in `q` whose coefficients are Laurent
polynomials in `z` over a commutative ring `R`. The theta series `∑_{n ∈ ℤ} zⁿ q^{n²}` is the
power series `COMB.PowerSeries.jacobiThetaSeries R` whose coefficient of `qᵐ` is the sum of `zⁿ`
over the integers `n` with `n² = m`. The Jacobi triple product identity states
`∏_{n ≥ 1} (1 - q^{2n}) (1 + z q^{2n-1}) (1 + z⁻¹ q^{2n-1}) = ∑_{n ∈ ℤ} zⁿ q^{n²}`, the product
converging coefficientwise. Since `R[z, z⁻¹]` carries no topology, convergence is stated
directly: every coefficient of the partial products is eventually that of the theta series.

## Main definitions

* `COMB.PowerSeries.jacobiThetaSeries R`: the formal theta series `∑_{n ∈ ℤ} zⁿ q^{n²}`.

## Main results

* `COMB.PowerSeries.coeff_jacobiThetaSeries_sq`: the coefficient of `q^{n²}` is `zⁿ + z⁻ⁿ` for
  `n ≠ 0`.
* `COMB.PowerSeries.coeff_prod_jacobiTriple_eventually_eq`: the Jacobi triple product identity.

## References

* I. P. Goulden and D. M. Jackson, *Combinatorial Enumeration*, 2.5.24, pp. 91–92.
* Ch. A. Charalambides, *Enumerative Combinatorics*, Theorem 10.11, equation (10.38), p. 394.
* I. Pak, *Partition bijections, a survey*, §6.1.1, p. 38.
-/

public section

open Finset Filter _root_.PowerSeries
open LaurentPolynomial (T)

namespace COMB

namespace PowerSeries

variable (R : Type*) [CommRing R]

/-- The formal theta series `∑_{n ∈ ℤ} zⁿ q^{n²}` in `R[z, z⁻¹]⟦q⟧`: its coefficient of `qᵐ` is
the sum of `zⁿ` over the integers `n` with `n² = m`. -/
noncomputable def jacobiThetaSeries : (LaurentPolynomial R)⟦X⟧ :=
  mk fun m ↦ ∑ n ∈ Icc (-(m : ℤ)) m with n.natAbs ^ 2 = m, T n

theorem coeff_jacobiThetaSeries (m : ℕ) :
    coeff m (jacobiThetaSeries R) = ∑ n ∈ Icc (-(m : ℤ)) m with n.natAbs ^ 2 = m, T n := by
  simp [jacobiThetaSeries]

/-- The coefficient of `q^{n²}` in the theta series is `zⁿ + z⁻ⁿ` for every integer `n ≠ 0`. -/
theorem coeff_jacobiThetaSeries_sq {n : ℤ} (hn : n ≠ 0) :
    coeff (n.natAbs ^ 2) (jacobiThetaSeries R) = T n + T (-n) := by
  have hs : {m ∈ Icc (-((n.natAbs ^ 2 : ℕ) : ℤ)) (n.natAbs ^ 2 : ℕ) | m.natAbs ^ 2 = n.natAbs ^ 2}
      = {n, -n} := by
    ext m
    simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
    rw [Nat.pow_left_injective two_ne_zero |>.eq_iff, Int.natAbs_eq_natAbs_iff]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    have h1 : (m.natAbs : ℤ) = n.natAbs := by
      rcases h with rfl | rfl <;> simp
    have h2 : (n.natAbs : ℤ) ≤ ((n.natAbs ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_self_pow two_ne_zero _
    constructor <;> cases m.natAbs_eq <;> omega
  rw [coeff_jacobiThetaSeries, hs, sum_pair]
  omega

/-- The coefficient of `qᵐ` in the theta series vanishes when `m` is not a square. -/
theorem coeff_jacobiThetaSeries_of_not_isSquare {m : ℕ} (hm : ¬ IsSquare m) :
    coeff m (jacobiThetaSeries R) = 0 := by
  rw [coeff_jacobiThetaSeries, sum_eq_zero]
  intro n hn
  exact absurd ⟨n.natAbs, by rw [← (mem_filter.mp hn).2, sq]⟩ hm

/-- **Jacobi triple product identity.** In `R[z, z⁻¹]⟦q⟧`, the partial products of
`∏_{n ≥ 1} (1 - q^{2n}) (1 + z q^{2n-1}) (1 + z⁻¹ q^{2n-1})` converge coefficientwise to the
theta series `∑_{n ∈ ℤ} zⁿ q^{n²}`: for every `m` the coefficient of `qᵐ` of the product over
`n ≤ N` equals that of the theta series for all large `N`. -/
theorem coeff_prod_jacobiTriple_eventually_eq (m : ℕ) :
    ∀ᶠ N in atTop, coeff m (∏ n ∈ range N,
        ((1 - X ^ (2 * n + 2)) * (1 + C (T 1) * X ^ (2 * n + 1)) *
          (1 + C (T (-1)) * X ^ (2 * n + 1)) : (LaurentPolynomial R)⟦X⟧)) =
      coeff m (jacobiThetaSeries R) := by
  sorry

end PowerSeries

end COMB
