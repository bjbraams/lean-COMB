/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.DFinite.Hadamard
import COMB.DFinite.Algebraic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Bilinear
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Rational and algebraic power series

Let `K` be a field. A power series `f ∈ K⟦X⟧` is **rational** if `q f = p` for polynomials `p`,
`q` with `q ≠ 0`, that is, if `f` lies in `K⟦X⟧ ∩ K(X)`; it is **algebraic** if `P(X, f) = 0` for
a nonzero polynomial `P ∈ K[X][Y]`, which is Mathlib's `IsAlgebraic K[X] f` for the algebra
structure `PowerSeries.algebraPolynomial`. The algebraic series form the subalgebra
`Subalgebra.algebraicClosure K[X] K⟦X⟧`. This file proves that rational series are algebraic and
states the closure theorems for Hadamard products and diagonals of synopsis item 2.5:

* the Hadamard product of two rational series is rational;
* over a field of characteristic zero, the Hadamard product of a rational and an algebraic series
  is algebraic;
* the diagonal of a rational power series in two variables is algebraic.

## Main definitions

* `COMB.PowerSeries.IsRational f`: `f` is a rational power series.
* `COMB.MvPowerSeries.IsRational F`: `F` is a rational multivariate power series.

## Main results

* `COMB.PowerSeries.IsRational.isAlgebraic`: rational series are algebraic.
* `COMB.PowerSeries.isRational_iff_finiteDimensional`: `f` is rational if and only if its
  iterated backward shifts `(f - f(0)) / X, …` span a finite-dimensional space.
* `COMB.PowerSeries.IsRational.hadamard`: Hadamard products of rational series are rational.
* `COMB.PowerSeries.IsRational.isAlgebraic_hadamard`: the Hadamard product of a rational and an
  algebraic series is algebraic, in characteristic zero.
* `COMB.MvPowerSeries.IsRational.isAlgebraic_diagonal`: the diagonal of a rational series in two
  variables is algebraic.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Proposition 4.2.5, p. 471.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, 2nd ed., Definition 6.1.1, p. 174,
  Proposition 6.1.11, p. 182, and Theorem 6.3.3, p. 195.
* S. K. Lando, *Lectures on Generating Functions*, Theorem 2.4, p. 24, and Theorem 4.15, p. 57.
-/

public section

open scoped Polynomial PowerSeries

namespace COMB

namespace PowerSeries

open _root_.PowerSeries

variable {K : Type*} [Field K]

/-- A power series `f` over a field is rational if `q f = p` for polynomials `p` and `q` with
`q ≠ 0`, that is, if it is the expansion of a rational function. -/
def IsRational (f : K⟦X⟧) : Prop :=
  ∃ p q : K[X], q ≠ 0 ∧ (q : K⟦X⟧) * f = p

theorem isRational_iff {f : K⟦X⟧} : IsRational f ↔ ∃ p q : K[X], q ≠ 0 ∧ (q : K⟦X⟧) * f = p :=
  Iff.rfl

/-- Polynomials are rational power series. -/
theorem isRational_coe (p : K[X]) : IsRational (p : K⟦X⟧) :=
  ⟨p, 1, one_ne_zero, by simp⟩

/-- **Rational series are algebraic.** A rational power series `f` with `q f = p` satisfies the
polynomial equation `q Y - p = 0` over `K[X]`. -/
theorem IsRational.isAlgebraic {f : K⟦X⟧} (hf : IsRational f) : IsAlgebraic K[X] f := by
  obtain ⟨p, q, hq, h⟩ := hf
  refine ⟨Polynomial.C q * Polynomial.X - Polynomial.C p, fun h0 ↦ hq ?_, ?_⟩
  · simpa using congrArg (·.coeff 1) h0
  · simp [algebraMap_polynomial_apply, h]

/-- The span of the iterated backward shifts `divX^[k] f`, `k ≥ 0`, of a power series. -/
noncomputable abbrev shiftSpan (f : K⟦X⟧) : Submodule K K⟦X⟧ :=
  Submodule.span K (Set.range fun k ↦ divX^[k] f)

/-- A power series whose iterated backward shifts span a finite-dimensional space is rational:
a linear relation `∑ gᵢ divX^[i] f = 0` gives `q f ∈ K[X]` for `q = ∑ gᵢ X^(D - i)`. -/
theorem isRational_of_finiteDimensional {f : K⟦X⟧} [FiniteDimensional K (shiftSpan f)] :
    IsRational f := by
  have hli : ¬ LinearIndependent K fun k ↦ divX^[k] f := fun hli ↦ by
    have := (linearIndependent_span hli).finite_of_isNoetherian
    exact not_finite ℕ
  obtain ⟨s, g, hs, i₀, hi₀, hg⟩ := not_linearIndependent_iff.1 hli
  set D := s.sup id
  have hD : ∀ i ∈ s, i ≤ D := fun i hi ↦ Finset.le_sup (f := id) hi
  set q : K[X] := ∑ i ∈ s, Polynomial.C (g i) * Polynomial.X ^ (D - i)
  have hq : (q : K⟦X⟧) = ∑ i ∈ s, C (g i) * X ^ (D - i) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    simp [q, map_sum, Polynomial.coe_C, Polynomial.coe_X]
  have hcoeff (n : ℕ) : coeff n (q * f : K⟦X⟧) =
      ∑ i ∈ s, if D - i ≤ n then g i * coeff (n - (D - i)) f else 0 := by
    simp [hq, Finset.sum_mul, map_sum, mul_assoc, coeff_X_pow_mul']
  refine ⟨trunc D ((q : K⟦X⟧) * f), q, fun hq0 ↦ hg ?_, ?_⟩
  · have := congrArg (coeff (D - i₀)) (congrArg (fun p : K[X] ↦ (p : K⟦X⟧)) hq0)
    simp only [hq, map_sum, coeff_C_mul_X_pow, Polynomial.coe_zero, map_zero] at this
    rwa [Finset.sum_eq_single i₀ (fun i hi hne ↦ ite_eq_right (by
      have := hD i hi; have := hD i₀ hi₀; omega)) (fun h ↦ absurd hi₀ h), ite_eq_left rfl] at this
  · ext m
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hm
    · rfl
    · have h0 := congrArg (coeff (m - D)) hs
      simp only [map_sum, map_smul, coeff_iterate_divX, map_zero, smul_eq_mul] at h0
      rw [hcoeff, ← h0]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have := hD i hi
      rw [ite_eq_left (by omega), Nat.sub_sub_right _ this, Nat.sub_add_comm (by omega)]

/-- The iterated backward shifts of a rational power series span a finite-dimensional space: if
`q f = p`, they lie in the space of series `g` with `q g` a polynomial of degree less than `N`,
for `N` large, which embeds into `K^N`. -/
theorem IsRational.finiteDimensional {f : K⟦X⟧} (hf : IsRational f) :
    FiniteDimensional K (shiftSpan f) := by
  obtain ⟨p, q, hq, h⟩ := hf
  set N := max (p.natDegree + 1) q.natDegree
  let W : Submodule K K⟦X⟧ :=
    { carrier := {g | ∀ m, N ≤ m → coeff m ((q : K⟦X⟧) * g) = 0}
      add_mem' := fun ha hb m hm ↦ by simp [mul_add, ha m hm, hb m hm]
      zero_mem' := by simp
      smul_mem' := fun c g hg m hm ↦ by simp [hg m hm] }
  have hfW : f ∈ W := fun m hm ↦ by
    rw [h, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hdivX {g : K⟦X⟧} (hg : g ∈ W) : divX g ∈ W := fun m hm ↦ by
    have h1 := congrArg (fun u ↦ coeff (m + 1) ((q : K⟦X⟧) * u)) (X_mul_divX_add_C g)
    rw [mul_add, mul_left_comm, map_add, coeff_succ_X_mul, coeff_mul_C, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, add_zero] at h1
    rw [h1, hg (m + 1) (by omega)]
  have hle : shiftSpan f ≤ W := Submodule.span_le.2 <| by
    rintro _ ⟨k, rfl⟩
    induction k with
    | zero => exact hfW
    | succ k ih => simpa only [Function.iterate_succ_apply', SetLike.mem_coe] using hdivX ih
  let φ : W →ₗ[K] Fin N → K :=
    { toFun g i := coeff i ((q : K⟦X⟧) * g)
      map_add' a b := by ext; simp [mul_add]
      map_smul' c a := by ext; simp }
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun g hg ↦ ?_
    have hq' : (q : K⟦X⟧) ≠ 0 := by simpa using hq
    refine Subtype.ext ((mul_eq_zero.1 ?_).resolve_left hq')
    ext m
    rcases lt_or_ge m N with hm | hm
    · simpa [φ] using congrFun hg ⟨m, hm⟩
    · simpa using g.2 m hm
  have : FiniteDimensional K W := Module.Finite.of_injective φ hφ
  exact Submodule.finiteDimensional_of_le hle

/-- A power series over a field is rational if and only if its iterated backward shifts span a
finite-dimensional space. -/
theorem isRational_iff_finiteDimensional {f : K⟦X⟧} :
    IsRational f ↔ FiniteDimensional K (shiftSpan f) :=
  ⟨IsRational.finiteDimensional, fun _ ↦ isRational_of_finiteDimensional⟩

/-- **Hadamard products of rational series.** The Hadamard product of two rational power series
over a field is rational. -/
theorem IsRational.hadamard {f g : K⟦X⟧} (hf : IsRational f) (hg : IsRational g) :
    IsRational (hadamard f g) := by
  have := hf.finiteDimensional
  have := hg.finiteDimensional
  have hfg := (Module.Finite.iff_fg.1 (inferInstance : FiniteDimensional K (shiftSpan f))).map₂
    hadamardBilin (Module.Finite.iff_fg.1 (inferInstance : FiniteDimensional K (shiftSpan g)))
  have : FiniteDimensional K (Submodule.map₂ hadamardBilin (shiftSpan f) (shiftSpan g)) :=
    Module.Finite.iff_fg.2 hfg
  have hle : shiftSpan (PowerSeries.hadamard f g) ≤
      Submodule.map₂ hadamardBilin (shiftSpan f) (shiftSpan g) := Submodule.span_le.2 <| by
    rintro _ ⟨k, rfl⟩
    have := Submodule.apply_mem_map₂ hadamardBilin
      (Submodule.subset_span ⟨k, rfl⟩ : divX^[k] f ∈ shiftSpan f)
      (Submodule.subset_span ⟨k, rfl⟩ : divX^[k] g ∈ shiftSpan g)
    rwa [hadamardBilin_apply, ← iterate_divX_hadamard] at this
  have := Submodule.finiteDimensional_of_le hle
  exact isRational_of_finiteDimensional

/-- **Hadamard product of a rational and an algebraic series.** Over a field of characteristic
zero, the Hadamard product of a rational power series and an algebraic power series is
algebraic. -/
theorem IsRational.isAlgebraic_hadamard [CharZero K] {f g : K⟦X⟧} (hf : IsRational f)
    (hg : IsAlgebraic K[X] g) : IsAlgebraic K[X] (PowerSeries.hadamard f g) := by
  sorry

end PowerSeries

namespace MvPowerSeries

open _root_.MvPowerSeries

variable {σ K : Type*} [Field K]

/-- A multivariate power series `F` over a field is rational if `Q F = P` for polynomials `P`
and `Q` with `Q ≠ 0`, that is, if it is the expansion of a rational function. -/
def IsRational (F : MvPowerSeries σ K) : Prop :=
  ∃ P Q : MvPolynomial σ K, Q ≠ 0 ∧ (Q : MvPowerSeries σ K) * F = P

theorem isRational_iff {F : MvPowerSeries σ K} :
    IsRational F ↔ ∃ P Q : MvPolynomial σ K, Q ≠ 0 ∧ (Q : MvPowerSeries σ K) * F = P :=
  Iff.rfl

/-- **Diagonals of rational series.** Over any field, the diagonal `∑ₙ aₙₙ Xⁿ` of a rational
power series `∑ aₘₙ Xᵐ Yⁿ` in two variables is algebraic. -/
theorem IsRational.isAlgebraic_diagonal {F : MvPowerSeries (Fin 2) K} (hF : IsRational F) :
    IsAlgebraic K[X] (diagonal F) := by
  sorry

end MvPowerSeries

end COMB
