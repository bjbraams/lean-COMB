/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# Low-degree coefficients of substitutions into multivariate power series

Let `H` be a power series in finitely many variables `σ` over a commutative ring, and let
`a, b : σ → R⟦X⟧` be families of one-variable power series with zero constant coefficients that
agree in all degrees below `n`. Then in every degree `k ≤ n` the coefficients of `H(a)` and `H(b)`
differ by the linear term `∑ᵢ (∂H/∂Xᵢ)(0) ([Xᵏ] aᵢ - [Xᵏ] bᵢ)`. In particular `H(a)` and `H(b)`
agree in degrees below `n`. This is the degree-by-degree step behind the formal implicit function
theorem and the existence theorem for formal differential equations.

The statement specializes TauCeti's `MvPowerSeries.coeff_subst_sub_subst_of_degree_le` (in
`TauCeti.RingTheory.MvPowerSeries.Order`) to one-variable series.

## Main results

* `COMB.PowerSeries.coeff_subst_sub_coeff_subst`: the linear term in degrees at most `n`.
* `COMB.PowerSeries.coeff_subst_eq_coeff_subst`: agreement in degrees below `n`.
* `COMB.PowerSeries.exists_coeff_eq_of_coeff_succ_eq`,
  `COMB.PowerSeries.eq_of_coeff_eq_of_forall_lt`: construction and uniqueness of series degree
  by degree.
* `COMB.PowerSeries.constantCoeff_pair`: the pair `(X, f)` may be substituted when `f(0) = 0`.
-/

public section

open scoped PowerSeries

namespace COMB

namespace PowerSeries

open _root_.PowerSeries

/-- **Limits of coherent sequences.** If each `g (n + 1)` agrees with `g n` outside degree
`n + 1`, then some series agrees with `g n` in all degrees at most `n`, for every `n`. -/
theorem exists_coeff_eq_of_coeff_succ_eq {S : Type*} [Semiring S] (g : ℕ → S⟦X⟧)
    (hg : ∀ n k, k ≠ n + 1 → coeff k (g (n + 1)) = coeff k (g n)) :
    ∃ y : S⟦X⟧, ∀ n k, k ≤ n → coeff k y = coeff k (g n) := by
  refine ⟨mk fun k ↦ coeff k (g k), fun n k hkn ↦ ?_⟩
  rw [coeff_mk]
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih => rw [hg n k (by omega), ih]

/-- Two power series are equal if each coefficient agrees as soon as all lower coefficients
agree. -/
theorem eq_of_coeff_eq_of_forall_lt {S : Type*} [Semiring S] {f f' : S⟦X⟧}
    (h : ∀ n, (∀ k < n, coeff k f = coeff k f') → coeff n f = coeff n f') : f = f' := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih => exact h n ih

variable {σ R : Type*} [Fintype σ] [CommRing R]

/-- The pair `(X, f)` has zero constant coefficients when `f` has. -/
theorem constantCoeff_pair {f : R⟦X⟧} (hf : constantCoeff f = 0) (i : Fin 2) :
    constantCoeff (![X, f] i) = 0 := by
  fin_cases i <;> simp [hf]


/-- Let `a` and `b` be families of power series with zero constant coefficients whose
coefficients agree in all degrees below `n`. Then for `k ≤ n` the `k`-th coefficients of the
substitutions `H(a)` and `H(b)` differ by `∑ᵢ hᵢ ([Xᵏ] aᵢ - [Xᵏ] bᵢ)`, where `hᵢ` is the coefficient
of `Xᵢ` in `H`. -/
theorem coeff_subst_sub_coeff_subst (H : MvPowerSeries σ R) {a b : σ → R⟦X⟧}
    (ha₀ : ∀ i, constantCoeff (a i) = 0) (hb₀ : ∀ i, constantCoeff (b i) = 0) {n : ℕ}
    (hab : ∀ i, ∀ k < n, coeff k (a i) = coeff k (b i)) {k : ℕ} (hk : k ≤ n) :
    coeff k (H.subst a) - coeff k (H.subst b) =
      ∑ i, MvPowerSeries.coeff (Finsupp.single i 1) H * (coeff k (a i) - coeff k (b i)) := by
  have hord (i : σ) : (n : ℕ∞) ≤ MvPowerSeries.order (a i - b i) := by
    rw [← order_eq_order]
    exact nat_le_order _ _ fun j hj ↦ by rw [map_sub, hab i j hj, sub_self]
  have h := MvPowerSeries.coeff_subst_sub_subst_of_degree_le H ha₀ hb₀ hord
    (e := Finsupp.single () k) (by simpa using hk)
  simp_rw [← map_sub]
  simpa [coeff] using h

/-- Let `a` and `b` be families of power series with zero constant coefficients whose
coefficients agree in all degrees below `n`. Then the substitutions `H(a)` and `H(b)` agree in all
degrees below `n`. -/
theorem coeff_subst_eq_coeff_subst (H : MvPowerSeries σ R) {a b : σ → R⟦X⟧}
    (ha₀ : ∀ i, constantCoeff (a i) = 0) (hb₀ : ∀ i, constantCoeff (b i) = 0) {n : ℕ}
    (hab : ∀ i, ∀ k < n, coeff k (a i) = coeff k (b i)) {k : ℕ} (hk : k < n) :
    coeff k (H.subst a) = coeff k (H.subst b) := by
  rw [← sub_eq_zero, coeff_subst_sub_coeff_subst H ha₀ hb₀ hab hk.le]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hab i k hk, sub_self, mul_zero]

end PowerSeries

end COMB
