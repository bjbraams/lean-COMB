/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import TauCeti.RingTheory.Polynomial.Pochhammer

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

Factorials of non-integral arguments are not available over a general field, and a proper
hypergeometric term is singular at some lattice points. The existence theorem is therefore stated
for the rational functions `F(n + s, k + t) / F(n, k)` that a proper hypergeometric term determines:
the telescoping relation divided by `F(n, k)` becomes the identity of rational functions in `n, k`
`∑_j aⱼ(n) F(n + j, k) / F(n, k) = R(n, k + 1) F(n, k + 1) / F(n, k) - R(n, k)`. Here
`(ℓ + d)! / ℓ!` is the rising factorial `(ℓ + 1)_d` for `d ≥ 0` and `1 / (ℓ + d + 1)_{-d}` for
`d < 0`. Rational functions of `n, k` are elements of the fraction field of
`MvPolynomial (Fin 2) K`, with `n = X 0` and `k = X 1`.

## Main definitions

* `COMB.ProperHypergeometricTerm`: the data `P`, `(aᵢ, bᵢ, cᵢ)`, `(uᵢ, vᵢ, wᵢ)`, `z` of a proper
  hypergeometric term over a field `K`.
* `COMB.ProperHypergeometricTerm.shiftRatio`: the rational function `F(n + s, k + t) / F(n, k)`.

## Main results

* `COMB.ProperHypergeometricTerm.exists_telescoper`: existence of a telescoper.
* `COMB.ProperHypergeometricTerm.factorialRatio_natCast_add`, `shift_comp_shift`: the cocycle
  identities for factorial ratios and shifts.
* `COMB.sum_mul_finsum_eq_zero_of_telescoping`: the recurrence for the sums `f(n) = ∑_k F(n, k)`.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, the definition of proper hypergeometric
  terms, p. 64; the telescoped recurrence (6.1.3), p. 104; Theorem 6.2.1, p. 107.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Theorem 5.1, p. 107.
-/

public section

open Finset MvPolynomial

namespace COMB

/-- The data of a *proper hypergeometric term*
`F(n, k) = P(n, k) ∏ᵢ (aᵢ n + bᵢ k + cᵢ)! / ∏ᵢ (uᵢ n + vᵢ k + wᵢ)! · z^k` over a field `K`: a
polynomial `P` in `n = X 0` and `k = X 1`, finite lists of numerator and denominator factorial
arguments `(aᵢ, bᵢ, cᵢ)` with `aᵢ, bᵢ ∈ ℤ` and `cᵢ ∈ K`, and the base `z ∈ K`.
See Petkovšek–Wilf–Zeilberger, p. 64. -/
structure ProperHypergeometricTerm (K : Type*) [Field K] where
  /-- The polynomial factor `P(n, k)`. -/
  poly : MvPolynomial (Fin 2) K
  /-- The arguments `aᵢ n + bᵢ k + cᵢ` of the factorials in the numerator. -/
  num : List (ℤ × ℤ × K)
  /-- The arguments `uᵢ n + vᵢ k + wᵢ` of the factorials in the denominator. -/
  den : List (ℤ × ℤ × K)
  /-- The base `z` of the geometric factor `z^k`. -/
  base : K

namespace ProperHypergeometricTerm

variable {K : Type*} [Field K]

/-- The affine form `a n + b k + c` in `n = X 0` and `k = X 1`. -/
noncomputable def linearForm (abc : ℤ × ℤ × K) : MvPolynomial (Fin 2) K :=
  abc.1 • X 0 + abc.2.1 • X 1 + C abc.2.2

/-- The ratio `(ℓ + d)! / ℓ!` of factorials, as an element of a field: the rising factorial
`(ℓ + 1)_d` for `d ≥ 0`, and `1 / (ℓ + d + 1)_{-d}` for `d < 0`. -/
noncomputable def factorialRatio {L : Type*} [Field L] (ℓ : L) (d : ℤ) : L :=
  if 0 ≤ d then (ascPochhammer L d.toNat).eval (ℓ + 1)
  else ((ascPochhammer L (-d).toNat).eval (ℓ + d + 1))⁻¹

/-- The shift `P(n, k) ↦ P(n + s, k + t)` of bivariate polynomials. -/
noncomputable def shift (s t : ℕ) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 0 + C (s : K), X 1 + C (t : K)]

/-- The rational function `F(n + s, k + t) / F(n, k)` determined by a proper hypergeometric term
`F`, in the fraction field of `MvPolynomial (Fin 2) K`:
`P(n + s, k + t) / P(n, k) · ∏ᵢ (ℓᵢ + aᵢ s + bᵢ t)! / ℓᵢ! / ∏ᵢ (mᵢ + uᵢ s + vᵢ t)! / mᵢ! · z^t`,
where `ℓᵢ = aᵢ n + bᵢ k + cᵢ` and `mᵢ = uᵢ n + vᵢ k + wᵢ`. It is `0` if `P = 0`. -/
noncomputable def shiftRatio (F : ProperHypergeometricTerm K) (s t : ℕ) :
    FractionRing (MvPolynomial (Fin 2) K) :=
  algebraMap _ _ (shift s t F.poly) / algebraMap _ _ F.poly *
    (F.num.map fun abc ↦ factorialRatio (algebraMap _ _ (linearForm abc))
      (abc.1 * s + abc.2.1 * t)).prod /
    (F.den.map fun abc ↦ factorialRatio (algebraMap _ _ (linearForm abc))
      (abc.1 * s + abc.2.1 * t)).prod *
    algebraMap K _ F.base ^ t

/-- `(ℓ + 0)! / ℓ! = 1`. -/
@[simp]
theorem factorialRatio_zero {L : Type*} [Field L] (ℓ : L) : factorialRatio ℓ 0 = 1 := by
  simp [factorialRatio]

/-- For `d ∈ ℕ`, `(ℓ + d)! / ℓ!` is the rising factorial `(ℓ + 1)_d`. -/
theorem factorialRatio_natCast {L : Type*} [Field L] (ℓ : L) (d : ℕ) :
    factorialRatio ℓ d = (ascPochhammer L d).eval (ℓ + 1) := by
  simp [factorialRatio]

/-- The cocycle identity `(ℓ + d + e)! / ℓ! = ((ℓ + d)! / ℓ!) ((ℓ + d + e)! / (ℓ + d)!)` for
`d, e ∈ ℕ`. -/
theorem factorialRatio_natCast_add {L : Type*} [Field L] (ℓ : L) (d e : ℕ) :
    factorialRatio ℓ (d + e : ℕ) = factorialRatio ℓ d * factorialRatio (ℓ + d) e := by
  rw [factorialRatio_natCast, factorialRatio_natCast, factorialRatio_natCast,
    TauCeti.ascPochhammer_add_eval, add_right_comm]

/-- The shift by `(0, 0)` is the identity. -/
@[simp]
theorem shift_zero_zero : shift (K := K) 0 0 = AlgHom.id K _ := by
  ext i : 2
  fin_cases i <;> simp [shift]

/-- Shifts compose additively: `P(n + s', k + t')` shifted by `(s, t)` is
`P(n + s + s', k + t + t')`. -/
theorem shift_comp_shift (s t s' t' : ℕ) :
    (shift (K := K) s t).comp (shift s' t') = shift (s + s') (t + t') := by
  ext i : 2
  fin_cases i <;> simp [shift] <;> ring

/-- `F(n, k) / F(n, k) = 1` for a proper hypergeometric term with nonzero polynomial factor. -/
theorem shiftRatio_zero_zero (F : ProperHypergeometricTerm K) (hF : F.poly ≠ 0) :
    F.shiftRatio 0 0 = 1 := by
  simp [shiftRatio, hF]

/-- All shift ratios vanish when the polynomial factor `P` is zero. -/
theorem shiftRatio_of_poly_eq_zero (F : ProperHypergeometricTerm K) (hF : F.poly = 0)
    (s t : ℕ) : F.shiftRatio s t = 0 := by
  simp [shiftRatio, hF]

/-- Zeilberger's theorem in the degenerate case `P = 0`, where every shift ratio vanishes: the
telescoper `a₀ = 1` with `R = 0` works. -/
theorem exists_telescoper_of_poly_eq_zero (F : ProperHypergeometricTerm K) (hF : F.poly = 0) :
    ∃ (J : ℕ) (a : Fin (J + 1) → Polynomial K), (∃ j, a j ≠ 0) ∧
      ∃ u v : MvPolynomial (Fin 2) K, v ≠ 0 ∧
        ∑ j, algebraMap _ (FractionRing (MvPolynomial (Fin 2) K))
            (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (a j)) * F.shiftRatio j 0 =
          algebraMap _ _ (shift 0 1 u) / algebraMap _ _ (shift 0 1 v) * F.shiftRatio 0 1 -
            algebraMap _ _ u / algebraMap _ _ v :=
  ⟨0, fun _ ↦ 1, ⟨0, one_ne_zero⟩, 0, 1, one_ne_zero, by
    simp [shiftRatio_of_poly_eq_zero F hF]⟩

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
  sorry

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
