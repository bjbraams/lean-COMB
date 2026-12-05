/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Proper hypergeometric terms

A *proper hypergeometric term* is a function of the form
`F(n, k) = P(n, k) ∏ᵢ (aᵢ n + bᵢ k + cᵢ)! / ∏ᵢ (uᵢ n + vᵢ k + wᵢ)! · z^k` with a polynomial `P`,
integers `aᵢ, bᵢ, uᵢ, vᵢ` and constants `cᵢ, wᵢ, z`. Factorials of non-integral arguments are not
available over a general field, and a proper hypergeometric term is singular at some lattice points.
A proper hypergeometric term is therefore represented by its data, and it is studied through the
rational functions `F(n + s, k + t) / F(n, k)` that it determines. Here `(ℓ + d)! / ℓ!` is the
rising factorial `(ℓ + 1)_d` for `d ≥ 0` and `1 / (ℓ + d + 1)_{-d}` for `d < 0`. Rational functions
of `n, k` are elements of the fraction field of `MvPolynomial (Fin 2) K`, with `n = X 0` and
`k = X 1`.

## Main definitions

* `COMB.ProperHypergeometricTerm`: the data `P`, `(aᵢ, bᵢ, cᵢ)`, `(uᵢ, vᵢ, wᵢ)`, `z` of a proper
  hypergeometric term over a field `K`.
* `COMB.ProperHypergeometricTerm.factorialRatio`: the factorial ratio `(ℓ + d)! / ℓ!`, `d ∈ ℤ`.
* `COMB.ProperHypergeometricTerm.shift`: the shift `P(n, k) ↦ P(n + s, k + t)`.
* `COMB.ProperHypergeometricTerm.shiftRatio`: the rational function `F(n + s, k + t) / F(n, k)`.

## Main results

* `COMB.ProperHypergeometricTerm.factorialRatio_natCast_add`, `shift_comp_shift`: the cocycle
  identities for factorial ratios and shifts by natural numbers.
* `COMB.ProperHypergeometricTerm.exists_telescoper_of_poly_eq_zero`: the degenerate case `P = 0`
  of Zeilberger's theorem.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, the definition of proper hypergeometric
  terms, p. 64.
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

/-- The defining equation of `linearForm`. -/
theorem linearForm_def (abc : ℤ × ℤ × K) :
    linearForm abc = abc.1 • X 0 + abc.2.1 • X 1 + C abc.2.2 := by
  rw [linearForm]

/-- The defining equation of `factorialRatio`. -/
theorem factorialRatio_def {L : Type*} [Field L] (ℓ : L) (d : ℤ) :
    factorialRatio ℓ d = if 0 ≤ d then (ascPochhammer L d.toNat).eval (ℓ + 1)
      else ((ascPochhammer L (-d).toNat).eval (ℓ + d + 1))⁻¹ := by
  rw [factorialRatio]

/-- The defining equation of `shift`. -/
theorem shift_def (s t : ℕ) :
    shift (K := K) s t = aeval ![X 0 + C (s : K), X 1 + C (t : K)] := by
  rw [shift]

/-- The shift sends `n` to `n + s`. -/
@[simp]
theorem shift_X_zero (s t : ℕ) : shift (K := K) s t (X 0) = X 0 + C (s : K) := by
  simp [shift]

/-- The shift sends `k` to `k + t`. -/
@[simp]
theorem shift_X_one (s t : ℕ) : shift (K := K) s t (X 1) = X 1 + C (t : K) := by
  simp [shift]

/-- The defining equation of `shiftRatio`. -/
theorem shiftRatio_def (F : ProperHypergeometricTerm K) (s t : ℕ) :
    F.shiftRatio s t =
      algebraMap _ _ (shift s t F.poly) / algebraMap _ _ F.poly *
        (F.num.map fun abc ↦ factorialRatio (algebraMap _ _ (linearForm abc))
          (abc.1 * s + abc.2.1 * t)).prod /
        (F.den.map fun abc ↦ factorialRatio (algebraMap _ _ (linearForm abc))
          (abc.1 * s + abc.2.1 * t)).prod *
        algebraMap K _ F.base ^ t := by
  rw [shiftRatio]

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

end ProperHypergeometricTerm

end COMB
