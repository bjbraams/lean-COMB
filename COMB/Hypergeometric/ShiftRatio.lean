/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Hypergeometric.ProperHypergeometric

import Mathlib.Tactic.FieldSimp

/-!
# Cocycle identities for shift ratios

For a proper hypergeometric term `F`, the shift ratios `ρ(s, t) = F(n + s, k + t) / F(n, k)`
satisfy the cocycle identity `ρ(s + s', t + t') = ρ(s', t')(n + s, k + t) · ρ(s, t)`. This file
extends the shift `P(n, k) ↦ P(n + s, k + t)` to the field of rational functions and proves this
identity, together with the underlying identity `(ℓ + d + e)! / ℓ! = ((ℓ + d)! / ℓ!)
((ℓ + d + e)! / (ℓ + d)!)` for factorial ratios with integer `d, e`.

## Main definitions

* `COMB.ProperHypergeometricTerm.shiftFrac`: the shift `R(n, k) ↦ R(n + s, k + t)` of rational
  functions.
* `COMB.ProperHypergeometricTerm.polyInN`: a polynomial in `n` as a rational function of `n, k`.

## Main results

* `COMB.ProperHypergeometricTerm.factorialRatio_add`: the cocycle identity for factorial ratios.
* `COMB.ProperHypergeometricTerm.shiftRatio_add`: the cocycle identity for shift ratios.
* `COMB.ProperHypergeometricTerm.shiftRatio_ne_zero`: shift ratios of a term with `P ≠ 0` do not
  vanish.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, the definition of proper hypergeometric
  terms, p. 64.
-/

public section

open MvPolynomial

namespace COMB

namespace ProperHypergeometricTerm

section FactorialRatio

variable {L : Type*} [Field L]

/-- For `m ∈ ℕ`, `(ℓ - m)! / ℓ!` is `1 / (ℓ - m + 1)_m`. -/
theorem factorialRatio_neg_natCast (ℓ : L) (m : ℕ) :
    factorialRatio ℓ (-(m : ℤ)) = ((ascPochhammer L m).eval (ℓ - m + 1))⁻¹ := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · rw [factorialRatio_def, ite_eq_right (by omega), neg_neg, Int.toNat_natCast]
    push_cast
    ring_nf

/-- The recursion `(ℓ + d + 1)! / ℓ! = ((ℓ + d)! / ℓ!) (ℓ + d + 1)` for `d ∈ ℤ`, provided
`ℓ + d + 1 ≠ 0`. -/
theorem factorialRatio_add_one (ℓ : L) (d : ℤ) (h : ℓ + ((d + 1 : ℤ) : L) ≠ 0) :
    factorialRatio ℓ (d + 1) = factorialRatio ℓ d * (ℓ + ((d + 1 : ℤ) : L)) := by
  rcases le_or_gt 0 d with hd | hd
  · lift d to ℕ using hd
    rw [← Nat.cast_one, ← Nat.cast_add, factorialRatio_natCast, factorialRatio_natCast,
      ascPochhammer_succ_eval]
    push_cast
    ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = -((m + 1 : ℕ) : ℤ) := ⟨(-d - 1).toNat, by omega⟩
    have h1 : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
    have h2 : ℓ + ((-(m : ℤ) : ℤ) : L) = ℓ - m := by push_cast; ring
    rw [h1, h2] at h ⊢
    rw [factorialRatio_neg_natCast, factorialRatio_neg_natCast, ascPochhammer_succ_left]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_one, Nat.cast_add, Nat.cast_one]
    rw [show ℓ - ((m : L) + 1) + 1 = ℓ - m by ring]
    field_simp

/-- The **cocycle identity** `(ℓ + d + e)! / ℓ! = ((ℓ + d)! / ℓ!) ((ℓ + d + e)! / (ℓ + d)!)` for
`d, e ∈ ℤ`, provided `ℓ + m ≠ 0` for every integer `m`. -/
theorem factorialRatio_add (ℓ : L) (h : ∀ m : ℤ, ℓ + m ≠ 0) (d e : ℤ) :
    factorialRatio ℓ (d + e) = factorialRatio ℓ d * factorialRatio (ℓ + d) e := by
  have h' : ∀ m : ℤ, ℓ + (d : L) + m ≠ 0 := fun m ↦ by
    simpa [add_assoc] using h (d + m)
  induction e using Int.induction_on with
  | zero => simp
  | succ e ih =>
    rw [← add_assoc, factorialRatio_add_one _ _ (h _), factorialRatio_add_one _ _ (h' _), ih]
    push_cast
    ring
  | pred e ih =>
    have e1 := factorialRatio_add_one ℓ (d + (-(e : ℤ) - 1)) (h _)
    have e2 := factorialRatio_add_one (ℓ + d) (-(e : ℤ) - 1) (h' _)
    rw [show d + (-(e : ℤ) - 1) + 1 = d + -(e : ℤ) by ring, ih] at e1
    rw [show -(e : ℤ) - 1 + 1 = -(e : ℤ) by ring] at e2
    rw [e2] at e1
    have e3 : ℓ + ((d + -(e : ℤ) : ℤ) : L) = ℓ + d + ((-(e : ℤ) : ℤ) : L) := by
      push_cast
      ring
    rw [e3, ← mul_assoc] at e1
    exact (mul_right_cancel₀ (h' _) e1).symm

/-- A factorial ratio `(ℓ + d)! / ℓ!` does not vanish when `ℓ + m ≠ 0` for every integer `m`. -/
theorem factorialRatio_ne_zero (ℓ : L) (h : ∀ m : ℤ, ℓ + m ≠ 0) (d : ℤ) :
    factorialRatio ℓ d ≠ 0 := by
  have := factorialRatio_add ℓ h d (-d)
  rw [add_neg_cancel, factorialRatio_zero] at this
  exact left_ne_zero_of_mul_eq_one this.symm

/-- Ring homomorphisms of fields commute with factorial ratios. -/
theorem map_factorialRatio {L' : Type*} [Field L'] {Φ : Type*} [FunLike Φ L L']
    [RingHomClass Φ L L'] (φ : Φ) (ℓ : L) (d : ℤ) :
    φ (factorialRatio ℓ d) = factorialRatio (φ ℓ) d := by
  have key (n : ℕ) (x : L) : φ ((ascPochhammer L n).eval x) = (ascPochhammer L' n).eval (φ x) := by
    induction n with
    | zero => simp
    | succ n ih => simp [ascPochhammer_succ_eval, ih]
  rw [factorialRatio_def, factorialRatio_def]
  split_ifs <;> simp [key]

end FactorialRatio

variable {K : Type*} [Field K]

set_option hygiene false in
/-- The field of rational functions in `n = X 0` and `k = X 1`. -/
local notation "𝔽" => FractionRing (MvPolynomial (Fin 2) K)

/-- The shift `P(n, k) ↦ P(n + s, k + t)` is injective: it has the inverse shift as a left
inverse. -/
theorem shift_injective (s t : ℕ) : Function.Injective (shift (K := K) s t) := by
  have h : (aeval ![X 0 - C (s : K), X 1 - C (t : K)]).comp (shift (K := K) s t) =
      AlgHom.id K _ := by
    ext i : 2
    fin_cases i <;> simp
  exact Function.LeftInverse.injective (g := aeval ![X 0 - C (s : K), X 1 - C (t : K)])
    fun p ↦ congr($h p)

/-- The shift of polynomials followed by the embedding into rational functions is injective. -/
theorem shift_algebraMap_injective (s t : ℕ) :
    Function.Injective
      ((IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) 𝔽).comp (shift s t)) :=
  fun _ _ h ↦ shift_injective s t (IsFractionRing.injective _ 𝔽 h)

/-- The shift `R(n, k) ↦ R(n + s, k + t)` of rational functions of `n, k`. -/
noncomputable def shiftFrac (s t : ℕ) : 𝔽 →ₐ[K] 𝔽 :=
  IsFractionRing.liftAlgHom (shift_algebraMap_injective s t)

/-- The shift of rational functions extends the shift of polynomials. -/
@[simp]
theorem shiftFrac_algebraMap (s t : ℕ) (p : MvPolynomial (Fin 2) K) :
    shiftFrac s t (algebraMap _ 𝔽 p) = algebraMap _ 𝔽 (shift s t p) := by
  rw [shiftFrac, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
  rfl

/-- The shift of a quotient of polynomials. -/
theorem shiftFrac_div (s t : ℕ) (p q : MvPolynomial (Fin 2) K) :
    shiftFrac s t (algebraMap _ 𝔽 p / algebraMap _ 𝔽 q) =
      algebraMap _ 𝔽 (shift s t p) / algebraMap _ 𝔽 (shift s t q) := by
  rw [map_div₀, shiftFrac_algebraMap, shiftFrac_algebraMap]

/-- Shifts of rational functions compose additively. -/
theorem shiftFrac_shiftFrac (s t s' t' : ℕ) (x : 𝔽) :
    shiftFrac s t (shiftFrac s' t' x) = shiftFrac (s + s') (t + t') x := by
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) K) x
  simp only [shiftFrac_div, ← shift_comp_shift s t s' t', AlgHom.comp_apply]

/-- The shift of rational functions is injective. -/
theorem shiftFrac_injective (s t : ℕ) : Function.Injective (shiftFrac (K := K) s t) :=
  (shiftFrac (K := K) s t).toRingHom.injective

/-- A polynomial `p(n)` in `n = X 0`, as a rational function of `n, k`. -/
noncomputable def polyInN (p : Polynomial K) : 𝔽 :=
  algebraMap _ 𝔽 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) p)

/-- The defining equation of `polyInN`. -/
theorem polyInN_def (p : Polynomial K) :
    polyInN p = algebraMap _ 𝔽 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) p) := by
  rw [polyInN]

/-- The embedding of polynomials in `n` is a ring homomorphism. -/
noncomputable def polyInNHom : Polynomial K →+* 𝔽 :=
  (algebraMap _ 𝔽).comp (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)).toRingHom

/-- `polyInNHom` is `polyInN`. -/
@[simp]
theorem polyInNHom_apply (p : Polynomial K) : polyInNHom p = polyInN p := by
  rw [polyInNHom, polyInN]
  rfl

/-- `polyInN` preserves zero. -/
@[simp]
theorem polyInN_zero : polyInN (0 : Polynomial K) = 0 := by simp [polyInN]

/-- `polyInN` preserves sums. -/
@[simp]
theorem polyInN_add (p q : Polynomial K) : polyInN (p + q) = polyInN p + polyInN q := by
  simp [polyInN]

/-- `polyInN` preserves differences. -/
@[simp]
theorem polyInN_sub (p q : Polynomial K) : polyInN (p - q) = polyInN p - polyInN q := by
  simp [polyInN]

/-- `polyInN` preserves negation. -/
@[simp]
theorem polyInN_neg (p : Polynomial K) : polyInN (-p) = -polyInN p := by
  simp [polyInN]

/-- `polyInN` preserves products. -/
@[simp]
theorem polyInN_mul (p q : Polynomial K) : polyInN (p * q) = polyInN p * polyInN q := by
  simp [polyInN]

/-- `polyInN` preserves finite sums. -/
theorem polyInN_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial K) :
    polyInN (∑ i ∈ s, f i) = ∑ i ∈ s, polyInN (f i) :=
  map_sum (polyInNHom (K := K)) f s

/-- The embedding of polynomials in `n` is injective. -/
theorem polyInN_injective : Function.Injective (polyInN (K := K)) := by
  intro p q h
  have h' : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) p =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) q := IsFractionRing.injective _ _ h
  have hev : ∀ r : Polynomial K,
      (MvPolynomial.aeval ![Polynomial.X, 0]) (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) r) =
        r := fun r ↦ by
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    simp
  rw [← hev p, ← hev q, h']

/-- A polynomial in `n` vanishes as a rational function only if it is zero. -/
@[simp]
theorem polyInN_eq_zero_iff (p : Polynomial K) : polyInN p = 0 ↔ p = 0 :=
  ⟨fun h ↦ polyInN_injective (h.trans polyInN_zero.symm), fun h ↦ h ▸ polyInN_zero⟩

/-- The shift `n ↦ n + s` of a polynomial in `n`. -/
theorem shiftFrac_polyInN (s t : ℕ) (p : Polynomial K) :
    shiftFrac s t (polyInN p) = polyInN (p.comp (Polynomial.X + Polynomial.C (s : K))) := by
  rw [polyInN, polyInN, shiftFrac_algebraMap, ← Polynomial.aeval_algHom_apply,
    Polynomial.aeval_comp]
  simp

/-- A polynomial in `n` is invariant under shifts in `k`. -/
@[simp]
theorem shiftFrac_zero_polyInN (t : ℕ) (p : Polynomial K) :
    shiftFrac 0 t (polyInN p) = polyInN p := by
  simp [shiftFrac_polyInN]

/-- The shift of an affine form: `ℓ(n + s, k + t) = ℓ(n, k) + a s + b t`. -/
theorem shift_linearForm (s t : ℕ) (abc : ℤ × ℤ × K) :
    shift s t (linearForm abc) = linearForm abc + C (((abc.1 * s + abc.2.1 * t : ℤ)) : K) := by
  rw [linearForm_def, map_add, map_add, map_zsmul, map_zsmul, shift_X_zero, shift_X_one,
    MvPolynomial.algHom_C]
  simp only [zsmul_eq_mul, map_add, map_mul, map_intCast, map_natCast, Int.cast_add, Int.cast_mul,
    algebraMap_eq,
    Int.cast_natCast]
  ring

/-- An affine form `a n + b k + c` with `(a, b) ≠ (0, 0)` stays nonzero after adding any integer,
over a field of characteristic zero. -/
theorem algebraMap_linearForm_add_intCast_ne_zero [CharZero K] (abc : ℤ × ℤ × K)
    (h : ¬(abc.1 = 0 ∧ abc.2.1 = 0)) (m : ℤ) :
    algebraMap _ 𝔽 (linearForm abc) + m ≠ 0 := by
  rw [← map_intCast (algebraMap (MvPolynomial (Fin 2) K) 𝔽), ← map_add, Ne,
    (IsFractionRing.injective (MvPolynomial (Fin 2) K) 𝔽).eq_iff' (map_zero _)]
  intro h0
  have e00 := congrArg (MvPolynomial.eval ![0, 0]) h0
  have e10 := congrArg (MvPolynomial.eval ![1, 0]) h0
  have e01 := congrArg (MvPolynomial.eval ![0, 1]) h0
  simp [linearForm_def] at e00 e10 e01
  refine h ⟨?_, ?_⟩
  · simpa [add_assoc] using e10.trans e00.symm
  · simpa [add_assoc] using e01.trans e00.symm

/-- The shift of the affine form `ℓ = a n + b k + c` as a rational function:
`ℓ(n + s, k + t) = ℓ + a s + b t`. -/
theorem shiftFrac_linearForm (s t : ℕ) (abc : ℤ × ℤ × K) :
    shiftFrac s t (algebraMap _ 𝔽 (linearForm abc)) =
      algebraMap _ 𝔽 (linearForm abc) + ((abc.1 * s + abc.2.1 * t : ℤ) : 𝔽) := by
  simp only [shiftFrac_algebraMap, shift_linearForm, map_add, map_intCast]

/-- The cocycle identity for the factorial ratio of an affine form `ℓ = a n + b k + c`:
`(ℓ + a (s + s') + b (t + t'))! / ℓ! = [(ℓ + a s' + b t')! / ℓ!](n + s, k + t) ·
(ℓ + a s + b t)! / ℓ!`. -/
theorem factorialRatio_linearForm_add [CharZero K] (abc : ℤ × ℤ × K) (s t s' t' : ℕ) :
    factorialRatio (algebraMap _ 𝔽 (linearForm abc))
        (abc.1 * ((s + s' : ℕ) : ℤ) + abc.2.1 * ((t + t' : ℕ) : ℤ)) =
      shiftFrac s t (factorialRatio (algebraMap _ 𝔽 (linearForm abc))
        (abc.1 * s' + abc.2.1 * t')) *
      factorialRatio (algebraMap _ 𝔽 (linearForm abc)) (abc.1 * s + abc.2.1 * t) := by
  by_cases hab : abc.1 = 0 ∧ abc.2.1 = 0
  · simp [hab]
  rw [map_factorialRatio, shiftFrac_linearForm]
  conv_rhs => rw [mul_comm]
  rw [← factorialRatio_add _ (algebraMap_linearForm_add_intCast_ne_zero abc hab)]
  congr 1
  push_cast
  ring

/-- The cocycle identity for a product of factorial ratios of affine forms. -/
theorem prod_factorialRatio_linearForm_add [CharZero K] (l : List (ℤ × ℤ × K))
    (s t s' t' : ℕ) :
    (l.map fun abc ↦ factorialRatio (algebraMap _ 𝔽 (linearForm abc))
        (abc.1 * ((s + s' : ℕ) : ℤ) + abc.2.1 * ((t + t' : ℕ) : ℤ))).prod =
      shiftFrac s t (l.map fun abc ↦ factorialRatio (algebraMap _ 𝔽 (linearForm abc))
        (abc.1 * s' + abc.2.1 * t')).prod *
      (l.map fun abc ↦ factorialRatio (algebraMap _ 𝔽 (linearForm abc))
        (abc.1 * s + abc.2.1 * t)).prod := by
  rw [map_list_prod, List.map_map, ← List.prod_map_mul]
  exact congrArg List.prod (List.map_congr_left fun abc _ ↦
    factorialRatio_linearForm_add abc s t s' t')

/-- A product of factorial ratios of affine forms does not vanish. -/
theorem prod_factorialRatio_linearForm_ne_zero [CharZero K] (l : List (ℤ × ℤ × K)) (s t : ℕ) :
    (l.map fun abc ↦ factorialRatio (algebraMap _ 𝔽 (linearForm abc))
        (abc.1 * s + abc.2.1 * t)).prod ≠ 0 := by
  refine List.prod_ne_zero fun h ↦ ?_
  obtain ⟨abc, -, habc⟩ := List.mem_map.1 h
  by_cases hab : abc.1 = 0 ∧ abc.2.1 = 0
  · simp [hab] at habc
  exact factorialRatio_ne_zero _ (algebraMap_linearForm_add_intCast_ne_zero abc hab) _ habc

/-- The **cocycle identity** for shift ratios:
`F(n + s + s', k + t + t') / F(n, k) = [F(n + s', k + t') / F(n, k)](n + s, k + t) ·
F(n + s, k + t) / F(n, k)`. -/
theorem shiftRatio_add [CharZero K] (F : ProperHypergeometricTerm K) (s t s' t' : ℕ) :
    F.shiftRatio (s + s') (t + t') = shiftFrac s t (F.shiftRatio s' t') * F.shiftRatio s t := by
  by_cases hF : F.poly = 0
  · simp [shiftRatio_of_poly_eq_zero F hF]
  have h1 : algebraMap _ 𝔽 (shift s t F.poly) ≠ 0 := by
    rw [Ne, (IsFractionRing.injective _ 𝔽).eq_iff' (map_zero _)]
    exact fun h ↦ hF (shift_injective s t (h.trans (map_zero _).symm))
  have h0 : algebraMap _ 𝔽 F.poly ≠ 0 := by
    rwa [Ne, (IsFractionRing.injective _ 𝔽).eq_iff' (map_zero _)]
  rw [shiftRatio_def, shiftRatio_def, shiftRatio_def, prod_factorialRatio_linearForm_add,
    prod_factorialRatio_linearForm_add, ← shift_comp_shift, AlgHom.comp_apply]
  simp only [map_mul, map_div₀, map_pow, AlgHom.commutes, shiftFrac_algebraMap]
  field_simp
  ring

/-- The shift ratios of a proper hypergeometric term with nonzero polynomial factor do not vanish,
except for `t > 0` when the base `z` is zero. -/
theorem shiftRatio_ne_zero [CharZero K] (F : ProperHypergeometricTerm K) (hF : F.poly ≠ 0)
    (s t : ℕ) (hz : F.base ≠ 0 ∨ t = 0) : F.shiftRatio s t ≠ 0 := by
  have h1 : algebraMap _ 𝔽 (shift s t F.poly) ≠ 0 := by
    rw [Ne, (IsFractionRing.injective _ 𝔽).eq_iff' (map_zero _)]
    exact fun h ↦ hF (shift_injective s t (h.trans (map_zero _).symm))
  have h0 : algebraMap _ 𝔽 F.poly ≠ 0 := by
    rwa [Ne, (IsFractionRing.injective _ 𝔽).eq_iff' (map_zero _)]
  have hz' : algebraMap K 𝔽 F.base ^ t ≠ 0 := by
    rcases hz with hz | rfl
    · exact pow_ne_zero _ ((map_ne_zero _).2 hz)
    · simp
  rw [shiftRatio_def]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (div_ne_zero h1 h0)
    (prod_factorialRatio_linearForm_ne_zero _ _ _))
    (prod_factorialRatio_linearForm_ne_zero _ _ _)) hz'

end ProperHypergeometricTerm

end COMB
