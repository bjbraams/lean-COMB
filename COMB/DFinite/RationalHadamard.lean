/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.DFinite.Rational
import COMB.DFinite.Algebraic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Hadamard products of rational and algebraic series

Let `K` be a field of characteristic zero. This file proves that the Hadamard product of a
rational power series and an algebraic power series over `K` is algebraic (synopsis item 2.5).

The proof passes to an algebraic closure `L` of `K`. Over `L`, partial fractions write a rational
series as a polynomial plus a linear combination of the series
`(1 - α X)⁻ᵐ⁻¹ = ∑ₙ C(m + n, m) αⁿ Xⁿ`, and the Hadamard product of this series with `g` is
`(1 / m!) (d / dX)ᵐ (Xᵐ g(α X))`, which is algebraic when `g` is, because algebraic series are
closed under rescaling, sums, products and differentiation. Finally a series over `K` that is
algebraic over `L[X]` is algebraic over `K[X]`, since `L[X]` is integral over `K[X]`.

## Main results

* `COMB.PowerSeries.isAlgebraic_hadamard_of_isAlgClosed`: the theorem over an algebraically
  closed field of characteristic zero.
* `COMB.PowerSeries.isAlgebraic_of_isAlgebraic_map`: algebraicity descends along an algebraic
  field extension.
* `COMB.PowerSeries.IsRational.isAlgebraic_hadamard`: the Hadamard product of a rational and an
  algebraic series is algebraic, in characteristic zero.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, 2nd ed., Proposition 6.1.11, p. 182.
-/

public section

open scoped Polynomial PowerSeries

namespace COMB

namespace PowerSeries

open _root_.PowerSeries

section Field

variable {L : Type*} [Field L]

/-- Polynomials are algebraic power series. -/
theorem isAlgebraic_coe (p : L[X]) : IsAlgebraic L[X] (p : L⟦X⟧) := by
  simpa [algebraMap_polynomial_apply] using isAlgebraic_algebraMap (A := L⟦X⟧) p

/-- Constant power series are algebraic. -/
theorem isAlgebraic_C (c : L) : IsAlgebraic L[X] (C c : L⟦X⟧) := by
  simpa using isAlgebraic_coe (Polynomial.C c)

/-- The Hadamard product of a polynomial with any series is the polynomial obtained by
truncation. -/
theorem hadamard_coe_eq (p : L[X]) (g : L⟦X⟧) :
    hadamard (p : L⟦X⟧) g = (trunc (p.natDegree + 1) (hadamard (p : L⟦X⟧) g) : L⟦X⟧) := by
  ext n
  rw [Polynomial.coeff_coe, coeff_trunc]
  split_ifs with hn
  · rfl
  · rw [coeff_hadamard, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- The Hadamard product of a polynomial with any series is algebraic. -/
theorem isAlgebraic_hadamard_coe (p : L[X]) (g : L⟦X⟧) :
    IsAlgebraic L[X] (hadamard (p : L⟦X⟧) g) := by
  rw [hadamard_coe_eq]
  exact isAlgebraic_coe _

/-- Rescaling a polynomial `p(X)` to `p(a X)` commutes with the coercion to power series. -/
theorem rescale_coe (a : L) (p : L[X]) :
    rescale a (p : L⟦X⟧) = (p.comp (Polynomial.C a * Polynomial.X) : L⟦X⟧) := by
  have h : (rescale a).comp (Polynomial.coeToPowerSeries.ringHom (R := L)) =
      (Polynomial.coeToPowerSeries.ringHom (R := L)).comp
        (Polynomial.compRingHom (Polynomial.C a * Polynomial.X)) := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
    · ext (_ | n) <;> simp [coeff_rescale, coeff_C]
    · simp [rescale_X]
  exact RingHom.congr_fun h p

/-- If `g(X)` is algebraic, so is `g(a X)` for `a ≠ 0`. -/
theorem isAlgebraic_rescale {g : L⟦X⟧} (hg : IsAlgebraic L[X] g) {a : L} (ha : a ≠ 0) :
    IsAlgebraic L[X] (rescale a g) := by
  refine hg.ringHom_of_comp_eq (Polynomial.compRingHom (Polynomial.C a * Polynomial.X))
    (rescale a) (fun p q hpq ↦ ?_) ?_
  · have h := congrArg (fun r ↦ r.comp (Polynomial.C a⁻¹ * Polynomial.X)) hpq
    simpa [Polynomial.comp_assoc, ← mul_assoc, ← Polynomial.C_mul, ha] using h
  · refine RingHom.ext fun p ↦ ?_
    simp [algebraMap_polynomial_apply, rescale_coe]

/-- Over a field of characteristic zero, the derivative of an algebraic series is algebraic. -/
theorem isAlgebraic_derivative [CharZero L] {g : L⟦X⟧} (hg : IsAlgebraic L[X] g) :
    IsAlgebraic L[X] (d⁄dX g) := by
  obtain ⟨r, hr, hmem⟩ := exists_smul_derivative_mem_adjoin hg
  have hA : Algebra.adjoin L[X] {g} ≤ Subalgebra.algebraicClosure L[X] L⟦X⟧ :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ((Subalgebra.mem_algebraicClosure _ _).2 hg))
  exact ((Subalgebra.mem_algebraicClosure _ _).1 (hA hmem)).of_smul
    (mem_nonZeroDivisors_of_ne_zero hr)

/-- Over a field of characteristic zero, the iterated derivatives of an algebraic series are
algebraic. -/
theorem isAlgebraic_iterate_derivative [CharZero L] {g : L⟦X⟧} (hg : IsAlgebraic L[X] g)
    (m : ℕ) : IsAlgebraic L[X] ((d⁄dX)^[m] g) := by
  induction m with
  | zero => exact hg
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact isAlgebraic_derivative ih

/-- The Hadamard product of `∑ₙ C(m + n, m) aⁿ Xⁿ` with `g` is `(1 / m!) (d / dX)ᵐ (Xᵐ g(a X))`. -/
theorem hadamard_mk_choose_eq [CharZero L] (m : ℕ) (a : L) (g : L⟦X⟧) :
    hadamard (mk fun n ↦ ((m + n).choose m : L) * a ^ n) g =
      C (m.factorial : L)⁻¹ * (d⁄dX)^[m] (rescale a g * X ^ m) := by
  ext n
  have hfac : (m.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hd : ((n + m).descFactorial m : L) = m.factorial * ((m + n).choose m : L) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, add_comm n m]
    push_cast
    ring
  rw [coeff_hadamard, coeff_mk, coeff_C_mul, coeff_iterate_derivative_eq_descFactorial,
    coeff_mul_X_pow, coeff_rescale, hd]
  field_simp

/-- Over a field of characteristic zero, the Hadamard product of `∑ₙ C(m + n, m) aⁿ Xⁿ` with an
algebraic series is algebraic. -/
theorem isAlgebraic_hadamard_mk_choose [CharZero L] (m : ℕ) {a : L} (ha : a ≠ 0) {g : L⟦X⟧}
    (hg : IsAlgebraic L[X] g) :
    IsAlgebraic L[X] (hadamard (mk fun n ↦ ((m + n).choose m : L) * a ^ n) g) := by
  rw [hadamard_mk_choose_eq]
  have hX : IsAlgebraic L[X] (X ^ m : L⟦X⟧) := by
    simpa using isAlgebraic_coe (Polynomial.X ^ m : L[X])
  exact (isAlgebraic_C _).mul
    (isAlgebraic_iterate_derivative ((isAlgebraic_rescale hg ha).mul hX) m)

/-- For `β ≠ 0`, the series `∑ₙ C(m + n, m) β⁻ⁿ Xⁿ` times `(X - β)ᵐ⁺¹` is the constant
`(-β)ᵐ⁺¹`. -/
theorem coe_X_sub_C_pow_mul_mk_choose {β : L} (hβ : β ≠ 0) (m : ℕ) :
    (((Polynomial.X - Polynomial.C β) ^ (m + 1) : L[X]) : L⟦X⟧) *
      mk (fun n ↦ ((m + n).choose m : L) * β⁻¹ ^ n) = C ((-β) ^ (m + 1)) := by
  have h := congrArg (rescale β⁻¹) (mk_add_choose_mul_one_sub_pow_eq_one L (d := m))
  have e1 : rescale β⁻¹ (mk fun n ↦ ((m + n).choose m : L)) =
      mk fun n ↦ ((m + n).choose m : L) * β⁻¹ ^ n := by
    ext n
    simp [coeff_rescale, mul_comm]
  rw [map_mul, map_pow, map_sub, map_one, rescale_X, e1] at h
  have e2 : (((Polynomial.X - Polynomial.C β) ^ (m + 1) : L[X]) : L⟦X⟧) =
      C ((-β) ^ (m + 1)) * (1 - C β⁻¹ * X) ^ (m + 1) := by
    have e3 : (X : L⟦X⟧) - C β = C (-β) * (1 - C β⁻¹ * X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, mul_inv_cancel₀ hβ]
      simp only [map_neg, map_one]
      ring
    rw [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, e3, mul_pow,
      ← map_pow]
  rw [e2]
  linear_combination (C ((-β) ^ (m + 1)) : L⟦X⟧) * h

/-- Over a field of characteristic zero, if `(X - β)ᵐ⁺¹ f` is a constant with `β ≠ 0`, then the
Hadamard product of `f` with an algebraic series is algebraic. -/
theorem isAlgebraic_hadamard_of_X_sub_C_pow_mul_eq_C [CharZero L] {β : L} (hβ : β ≠ 0) {m : ℕ}
    {c : L} {f : L⟦X⟧}
    (hf : (((Polynomial.X - Polynomial.C β) ^ (m + 1) : L[X]) : L⟦X⟧) * f = C c) {g : L⟦X⟧}
    (hg : IsAlgebraic L[X] g) : IsAlgebraic L[X] (hadamard f g) := by
  set E : L⟦X⟧ := mk fun n ↦ ((m + n).choose m : L) * β⁻¹ ^ n
  have hβm : (-β) ^ (m + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 hβ)
  have hA : (((Polynomial.X - Polynomial.C β) ^ (m + 1) : L[X]) : L⟦X⟧) ≠ 0 := by
    rw [Ne, Polynomial.coe_eq_zero_iff]
    exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero β)
  have hfE : f = C (c / (-β) ^ (m + 1)) * E := by
    refine mul_left_cancel₀ hA ?_
    rw [hf, mul_left_comm, coe_X_sub_C_pow_mul_mk_choose hβ, ← map_mul, div_mul_cancel₀ _ hβm]
  have e : hadamard f g = C (c / (-β) ^ (m + 1)) * hadamard E g := by
    rw [hfE]
    ext n
    simp [mul_assoc]
  rw [e]
  exact (isAlgebraic_C _).mul (isAlgebraic_hadamard_mk_choose m (inv_ne_zero hβ) hg)

/-- Over a field of characteristic zero, if `(X - β)ᵐ f` is a polynomial with `β ≠ 0`, then the
Hadamard product of `f` with an algebraic series is algebraic. -/
theorem isAlgebraic_hadamard_of_X_sub_C_pow_mul_eq [CharZero L] {β : L} (hβ : β ≠ 0) (m : ℕ) :
    ∀ {p : L[X]} {f : L⟦X⟧},
      (((Polynomial.X - Polynomial.C β) ^ m : L[X]) : L⟦X⟧) * f = p →
      ∀ {g : L⟦X⟧}, IsAlgebraic L[X] g → IsAlgebraic L[X] (hadamard f g) := by
  induction m with
  | zero =>
    intro p f hf g _
    rw [pow_zero, Polynomial.coe_one, one_mul] at hf
    rw [hf]
    exact isAlgebraic_hadamard_coe p g
  | succ m ih =>
    intro p f hf g hg
    set A : L⟦X⟧ := (((Polynomial.X - Polynomial.C β) ^ m : L[X]) : L⟦X⟧)
    have hA0 : constantCoeff A ≠ 0 := by
      simp [A, hβ]
    set p₁ := p /ₘ (Polynomial.X - Polynomial.C β)
    set f₁ : L⟦X⟧ := (p₁ : L⟦X⟧) * A⁻¹
    have hf₁ : A * f₁ = p₁ := by
      rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hA0, mul_one]
    have hp : p = Polynomial.C (p.eval β) + (Polynomial.X - Polynomial.C β) * p₁ := by
      rw [← Polynomial.modByMonic_X_sub_C_eq_C_eval]
      exact (Polynomial.modByMonic_add_div p _).symm
    have e : (((Polynomial.X - Polynomial.C β) ^ (m + 1) : L[X]) : L⟦X⟧) =
        ((Polynomial.X - Polynomial.C β : L[X]) : L⟦X⟧) * A := by
      rw [pow_succ', Polynomial.coe_mul]
    have hf₂ : (((Polynomial.X - Polynomial.C β) ^ (m + 1) : L[X]) : L⟦X⟧) * (f - f₁) =
        C (p.eval β) := by
      have hp' := congrArg (fun r : L[X] ↦ (r : L⟦X⟧)) hp
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C] at hp'
      rw [e] at hf ⊢
      linear_combination hf - ((Polynomial.X - Polynomial.C β : L[X]) : L⟦X⟧) * hf₁ + hp'
    have h := (ih hf₁ hg).add (isAlgebraic_hadamard_of_X_sub_C_pow_mul_eq_C hβ hf₂ hg)
    rwa [← add_hadamard, add_sub_cancel] at h

/-- **Rational ⊙ algebraic over an algebraically closed field.** Over an algebraically closed
field of characteristic zero, if `q f = p` for polynomials `p`, `q` with `q ≠ 0` of degree `n`,
then the Hadamard product of `f` with an algebraic series is algebraic. -/
theorem isAlgebraic_hadamard_of_isAlgClosed [IsAlgClosed L] [CharZero L] (n : ℕ) :
    ∀ {q p : L[X]} {f : L⟦X⟧}, q.natDegree = n → q ≠ 0 → (q : L⟦X⟧) * f = p →
      ∀ {g : L⟦X⟧}, IsAlgebraic L[X] g → IsAlgebraic L[X] (hadamard f g) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q p f hqn hq hf g hg
  by_cases hX : Polynomial.X ∣ q
  · -- Cancel a factor `X` from `q` and `p`.
    obtain ⟨q₁, rfl⟩ := hX
    have hq₁ : q₁ ≠ 0 := right_ne_zero_of_mul hq
    have hp0 : p.coeff 0 = 0 := by
      have h := congrArg (coeff 0) hf
      simp only [Polynomial.coe_mul, Polynomial.coe_X, mul_assoc, coeff_zero_X_mul,
        Polynomial.coeff_coe] at h
      exact h.symm
    obtain ⟨p₁, rfl⟩ := Polynomial.X_dvd_iff.2 hp0
    have hf₁ : (q₁ : L⟦X⟧) * f = p₁ := by
      refine mul_left_cancel₀ (X_ne_zero (R := L)) ?_
      simpa only [Polynomial.coe_mul, Polynomial.coe_X, mul_assoc] using hf
    exact ih q₁.natDegree (by rw [← hqn, Polynomial.natDegree_X_mul hq₁]; omega) rfl hq₁ hf₁ hg
  have hq0 : q.coeff 0 ≠ 0 := fun h ↦ hX (Polynomial.X_dvd_iff.2 h)
  have hqcoe : (q : L⟦X⟧) ≠ 0 := by rwa [Ne, Polynomial.coe_eq_zero_iff]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- A constant denominator: `f` is a polynomial.
    set c := q.coeff 0
    have hqC : q = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero (hqn.trans hn)
    have hfp : f = ((Polynomial.C c⁻¹ * p : L[X]) : L⟦X⟧) := by
      refine mul_left_cancel₀ hqcoe ?_
      rw [hf, ← Polynomial.coe_mul, ← mul_assoc, hqC, ← Polynomial.C_mul, mul_inv_cancel₀ hq0,
        Polynomial.C_1, one_mul]
    rw [hfp]
    exact isAlgebraic_hadamard_coe _ g
  -- Split off the full power of `X - β` for a root `β` of `q`.
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root q (by
    rw [Polynomial.degree_eq_natDegree hq, hqn]
    exact_mod_cast hn.ne')
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact hq0 (by rwa [Polynomial.coeff_zero_eq_eval_zero])
  set m := q.rootMultiplicity β
  set q₂ := q /ₘ (Polynomial.X - Polynomial.C β) ^ m
  have hq₂ : (Polynomial.X - Polynomial.C β) ^ m * q₂ = q :=
    Polynomial.pow_mul_divByMonic_rootMultiplicity_eq q β
  have hq₂β : q₂.eval β ≠ 0 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero β hq
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq).2 hβ
  have hA : (Polynomial.X - Polynomial.C β) ^ m ≠ 0 := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero β)
  have hq₂0 : q₂ ≠ 0 := right_ne_zero_of_mul (hq₂ ▸ hq)
  have hAdeg : ((Polynomial.X - Polynomial.C β) ^ m).natDegree = m := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hdeg : n = m + q₂.natDegree := by
    rw [← hqn, ← hq₂, Polynomial.natDegree_mul hA hq₂0, hAdeg]
  rw [← hq₂, Polynomial.coe_mul] at hf
  rcases Nat.eq_zero_or_pos q₂.natDegree with h2 | h2
  · -- `q = c (X - β)ᵐ`.
    have hq₂C := Polynomial.eq_C_of_natDegree_eq_zero h2
    set c := q₂.coeff 0
    have hc : c ≠ 0 := fun h ↦ hq₂0 (by rw [hq₂C, h, map_zero])
    refine isAlgebraic_hadamard_of_X_sub_C_pow_mul_eq hβ0 m (p := Polynomial.C c⁻¹ * p) ?_ hg
    rw [hq₂C, Polynomial.coe_C] at hf
    have key : (C c⁻¹ : L⟦X⟧) * C c = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    rw [Polynomial.coe_mul, Polynomial.coe_C]
    linear_combination (C c⁻¹ : L⟦X⟧) * hf -
      ((((Polynomial.X - Polynomial.C β) ^ m : L[X]) : L⟦X⟧) * f) * key
  · -- Partial fractions: `1 = u (X - β)ᵐ + v q₂`.
    have hcop : IsCoprime ((Polynomial.X - Polynomial.C β) ^ m) q₂ := by
      refine IsCoprime.pow_left ?_
      rw [(Polynomial.irreducible_X_sub_C β).coprime_iff_not_dvd, Polynomial.dvd_iff_isRoot]
      exact hq₂β
    obtain ⟨u, v, huv⟩ := hcop
    set A := (Polynomial.X - Polynomial.C β) ^ m
    have hA0 : constantCoeff (A : L⟦X⟧) ≠ 0 := by
      simp [A, hβ0]
    have hAcoe : (A : L⟦X⟧) ≠ 0 := by rwa [Ne, Polynomial.coe_eq_zero_iff]
    set f₁ : L⟦X⟧ := ((p * v : L[X]) : L⟦X⟧) * (A : L⟦X⟧)⁻¹
    have hf₁ : (A : L⟦X⟧) * f₁ = (p * v : L[X]) := by
      rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hA0, mul_one]
    have hf₂ : (q₂ : L⟦X⟧) * (f - f₁) = (p * u : L[X]) := by
      refine mul_left_cancel₀ hAcoe ?_
      have huv' := congrArg (fun r : L[X] ↦ (r : L⟦X⟧)) huv
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_one] at huv' hf₁ ⊢
      linear_combination hf - (q₂ : L⟦X⟧) * hf₁ - (p : L⟦X⟧) * huv'
    have h1 := ih m (by omega) hAdeg hA hf₁ hg
    have h2 := ih q₂.natDegree (by omega) rfl hq₂0 hf₂ hg
    have h := h1.add h2
    rwa [← add_hadamard, add_sub_cancel] at h

end Field

section BaseChange

variable {K L : Type*} [Field K] [Field L]

/-- The image of a rational series under a field homomorphism is rational. -/
theorem IsRational.map (φ : K →+* L) {f : K⟦X⟧} (hf : IsRational f) :
    IsRational (_root_.PowerSeries.map φ f) := by
  obtain ⟨p, q, hq, h⟩ := isRational_iff.1 hf
  refine isRational_iff.2 ⟨p.map φ, q.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 hq, ?_⟩
  rw [Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe, ← map_mul, h]

/-- Hadamard products commute with coefficientwise ring homomorphisms. -/
theorem map_hadamard (φ : K →+* L) (f g : K⟦X⟧) :
    _root_.PowerSeries.map φ (hadamard f g) =
      hadamard (_root_.PowerSeries.map φ f) (_root_.PowerSeries.map φ g) := by
  ext n
  simp

variable [Algebra K L]

/-- The image of an algebraic series under a field extension is algebraic. -/
theorem isAlgebraic_map {g : K⟦X⟧} (hg : IsAlgebraic K[X] g) :
    IsAlgebraic L[X] (_root_.PowerSeries.map (algebraMap K L) g) := by
  refine hg.ringHom_of_comp_eq (Polynomial.mapRingHom (algebraMap K L))
    (_root_.PowerSeries.map (algebraMap K L))
    (Polynomial.map_injective _ (algebraMap K L).injective) ?_
  refine RingHom.ext fun p ↦ ?_
  simp [algebraMap_polynomial_apply]

/-- **Descent of algebraicity.** If `L / K` is an algebraic field extension and the image in
`L⟦X⟧` of a series `h ∈ K⟦X⟧` is algebraic over `L[X]`, then `h` is algebraic over `K[X]`. -/
theorem isAlgebraic_of_isAlgebraic_map [Algebra.IsAlgebraic K L] {h : K⟦X⟧}
    (hh : IsAlgebraic L[X] (_root_.PowerSeries.map (algebraMap K L) h)) :
    IsAlgebraic K[X] h := by
  let _ : Algebra K[X] L[X] := Polynomial.algebra K L
  have _ : IsScalarTower K[X] L[X] L⟦X⟧ := .of_algebraMap_eq fun p ↦ by
    simp [Polynomial.algebraMap_def, algebraMap_polynomial_apply, algebraMap_apply']
  have h1 : IsAlgebraic K[X] (_root_.PowerSeries.map (algebraMap K L) h) :=
    hh.restrictScalars_of_isIntegral K[X]
  let φ : K⟦X⟧ →ₐ[K[X]] L⟦X⟧ :=
    { _root_.PowerSeries.map (algebraMap K L) with
      commutes' := fun p ↦ by simp [algebraMap_polynomial_apply, algebraMap_apply'] }
  exact (isAlgebraic_algHom_iff φ
    (_root_.PowerSeries.map_injective _ (algebraMap K L).injective)).1 h1

end BaseChange

variable {K : Type*} [Field K]

/-- **Hadamard product of a rational and an algebraic series.** Over a field of characteristic
zero, the Hadamard product of a rational power series and an algebraic power series is
algebraic. -/
theorem IsRational.isAlgebraic_hadamard [CharZero K] {f g : K⟦X⟧} (hf : IsRational f)
    (hg : IsAlgebraic K[X] g) : IsAlgebraic K[X] (PowerSeries.hadamard f g) := by
  have : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  obtain ⟨p, q, hq, h⟩ := isRational_iff.1 (hf.map (algebraMap K (AlgebraicClosure K)))
  refine isAlgebraic_of_isAlgebraic_map (L := AlgebraicClosure K) ?_
  rw [map_hadamard]
  exact isAlgebraic_hadamard_of_isAlgClosed _ rfl hq h (isAlgebraic_map hg)

end PowerSeries

end COMB
