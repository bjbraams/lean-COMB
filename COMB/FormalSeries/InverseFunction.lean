/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# The formal inverse function theorem

Let `R` be a commutative ring and `σ` a finite set of variables. For a family
`g = (gᵢ)` of power series in `R⟦Xⱼ : j ∈ σ⟧` with zero constant terms, substitution of `g` for the
variables is an endomorphism of `R⟦Xⱼ : j ∈ σ⟧`. This file states the **formal inverse function
theorem**: the substitution has a compositional inverse if and only if the Jacobian matrix
`(∂gᵢ/∂Xⱼ)(0)` is invertible over `R` (synopsis item 1.9).

Multivariate substitution is Mathlib's `MvPowerSeries.subst`; `(g i).subst h` is the series
`gᵢ(h₁, …, hₘ)`.

## Main definitions

* `COMB.MvPowerSeries.jacobianAtZero g`: the matrix of linear coefficients of the family `g`.

## Main results

* `COMB.MvPowerSeries.exists_subst_inverse_iff`: the formal inverse function theorem.

## References

* B. Sambale, *An invitation to formal power series*, Jahresber. Dtsch. Math.-Ver. 125 (2023),
  §8, p. 49, and Theorem 9.7, p. 60.
-/

public section

open MvPowerSeries

namespace COMB

namespace MvPowerSeries

variable {σ R : Type*} [CommRing R]

/-- The Jacobian matrix at the origin of a family `g` of multivariate power series: its
`(i, j)` entry is the coefficient of `Xⱼ` in `gᵢ`, that is `(∂gᵢ/∂Xⱼ)(0)`. -/
@[expose] noncomputable def jacobianAtZero (g : σ → MvPowerSeries σ R) : Matrix σ σ R :=
  Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (g i)

/-- The `(i, j)` entry of the Jacobian matrix at the origin is the coefficient of `Xⱼ` in
`gᵢ`. -/
@[simp]
theorem jacobianAtZero_apply (g : σ → MvPowerSeries σ R) (i j : σ) :
    jacobianAtZero g i j = coeff (Finsupp.single j 1) (g i) := rfl

/-- The Jacobian matrix of the identity substitution is the identity matrix. -/
@[simp]
theorem jacobianAtZero_X [DecidableEq σ] : jacobianAtZero (X : σ → MvPowerSeries σ R) = 1 := by
  ext i j
  simp [coeff_X, Matrix.one_apply, Finsupp.single_left_inj one_ne_zero, eq_comm]

variable [Fintype σ]

/-- **Linear coefficients of a substitution.** If the series `hₖ` have zero constant
coefficients, the coefficient of `Xⱼ` in `G(h)` is `∑ₖ (∂G/∂Xₖ)(0) (∂hₖ/∂Xⱼ)(0)`. -/
theorem coeff_single_subst {τ : Type*} (G : MvPowerSeries σ R) {h : σ → MvPowerSeries τ R}
    (h₀ : ∀ i, constantCoeff (h i) = 0) (j : τ) :
    coeff (Finsupp.single j 1) (G.subst h) =
      ∑ k, coeff (Finsupp.single k 1) G * coeff (Finsupp.single j 1) (h k) := by
  have hord (i : σ) : ((1 : ℕ) : ℕ∞) ≤ (h i - (0 : σ → MvPowerSeries τ R) i).order := by
    rw [Pi.zero_apply, sub_zero, Nat.cast_one, one_le_order_iff_constCoeff_eq_zero]
    exact h₀ i
  have h' := coeff_subst_sub_subst_of_degree_le G h₀ (fun _ ↦ by simp) hord
    (e := Finsupp.single j 1) (by simp)
  rw [subst_zero_eq_C_constantCoeff, map_sub, coeff_map, coeff_C_of_ne_zero (by simp),
    map_zero, sub_zero] at h'
  simpa using h'

/-- **Chain rule at the origin.** The Jacobian matrix of `g(h)` is the product of the Jacobian
matrices of `g` and `h`, when the series `hₖ` have zero constant coefficients. -/
theorem jacobianAtZero_subst (g : σ → MvPowerSeries σ R) {h : σ → MvPowerSeries σ R}
    (h₀ : ∀ i, constantCoeff (h i) = 0) :
    jacobianAtZero (fun i ↦ (g i).subst h) = jacobianAtZero g * jacobianAtZero h := by
  ext i j
  simp [Matrix.mul_apply, coeff_single_subst _ h₀]

variable [DecidableEq σ]

/-- If `g` has a two-sided compositional inverse, its Jacobian matrix at the origin is
invertible. -/
theorem isUnit_jacobianAtZero_of_subst {g h : σ → MvPowerSeries σ R}
    (hg : ∀ i, constantCoeff (g i) = 0) (h₀ : ∀ i, constantCoeff (h i) = 0)
    (hgh : ∀ i, (g i).subst h = X i) (hhg : ∀ i, (h i).subst g = X i) :
    IsUnit (jacobianAtZero g) := by
  have h₁ : jacobianAtZero g * jacobianAtZero h = 1 := by
    simpa [hgh] using (jacobianAtZero_subst g h₀).symm
  have h₂ : jacobianAtZero h * jacobianAtZero g = 1 := by
    simpa [hhg] using (jacobianAtZero_subst h hg).symm
  exact ⟨⟨_, _, h₁, h₂⟩, rfl⟩

/-- **The correction step.** Let `J M = 1` for the Jacobian matrix `J` of `g` at the origin, and
let `b` have zero constant coefficients with `g(b) - X` vanishing in total degrees at most `n`.
Subtracting from `b` the degree-`(n + 1)` part of `M (g(b) - X)` makes `g(b) - X` vanish in total
degrees at most `n + 1`. -/
theorem coeff_subst_correction_sub_X {g : σ → MvPowerSeries σ R}
    {M : Matrix σ σ R} (hJM : jacobianAtZero g * M = 1) {b : σ → MvPowerSeries σ R}
    (hb₀ : ∀ i, constantCoeff (b i) = 0) {n : ℕ}
    (hb : ∀ k (e : σ →₀ ℕ), e.degree ≤ n → coeff e ((g k).subst b - X k) = 0) (k : σ)
    {e : σ →₀ ℕ} (he : e.degree ≤ n + 1) :
    coeff e ((g k).subst (fun i ↦ b i - ∑ l, M i l • homogeneousComponent (n + 1)
      ((g l).subst b - X l)) - X k) = 0 := by
  set a : σ → MvPowerSeries σ R := fun i ↦ b i - ∑ l, M i l • homogeneousComponent (n + 1)
    ((g l).subst b - X l)
  have hdiff (i : σ) (e : σ →₀ ℕ) : coeff e (a i - b i) = if e.degree = n + 1 then
      -∑ l, M i l * coeff e ((g l).subst b - X l) else 0 := by
    simp only [a, sub_sub_cancel_left, map_neg, map_sum, map_smul, coeff_homogeneousComponent,
      smul_eq_mul]
    split_ifs <;> simp
  have ha₀ (i : σ) : constantCoeff (a i) = 0 := by
    have h := hdiff i 0
    rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hb₀,
      sub_zero, ite_eq_right (by simp)] at h
    exact h
  have hord (i : σ) : ((n + 1 : ℕ) : ℕ∞) ≤ (a i - b i).order :=
    le_order fun d hd ↦ by
      rw [hdiff, ite_eq_right (by exact_mod_cast hd.ne)]
  have h := coeff_subst_sub_subst_of_degree_le (g k) ha₀ hb₀ hord he
  rw [map_sub, sub_eq_iff_eq_add] at h
  rw [map_sub, h, add_sub_assoc, ← map_sub]
  simp_rw [hdiff]
  rcases Nat.lt_or_eq_of_le he with he | he
  · simp [he.ne, hb k e (by omega)]
  · simp only [he, ite_true, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    have hsum (l : σ) : ∑ i, coeff (Finsupp.single i 1) (g k) * M i l =
        if k = l then 1 else 0 := by
      rw [← Matrix.one_apply, ← hJM, Matrix.mul_apply]
      rfl
    simp_rw [← mul_assoc, ← Finset.sum_mul, hsum, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, neg_add_cancel]

/-- If the Jacobian matrix of `g` at the origin is invertible, then `g` has a right
compositional inverse: there are series `hᵢ` with zero constant coefficients and `gᵢ(h) = Xᵢ`.
The series `h` is constructed degree by degree with `coeff_subst_correction_sub_X`. -/
theorem exists_subst_eq_X_of_isUnit {g : σ → MvPowerSeries σ R}
    (hg : ∀ i, constantCoeff (g i) = 0) (hJ : IsUnit (jacobianAtZero g)) :
    ∃ h : σ → MvPowerSeries σ R, (∀ i, constantCoeff (h i) = 0) ∧ ∀ i, (g i).subst h = X i := by
  obtain ⟨M, hJM⟩ : ∃ M, jacobianAtZero g * M = 1 := ⟨_, hJ.unit.mul_inv⟩
  let step (n : ℕ) (b : σ → MvPowerSeries σ R) : σ → MvPowerSeries σ R :=
    fun i ↦ b i - ∑ l, M i l • homogeneousComponent (n + 1) ((g l).subst b - X l)
  let seq : ℕ → σ → MvPowerSeries σ R := fun n ↦ Nat.rec 0 step n
  have hseq (n : ℕ) : seq (n + 1) = step n (seq n) := rfl
  have hcoeff (n : ℕ) (i : σ) (e : σ →₀ ℕ) (he : e.degree ≠ n + 1) :
      coeff e (seq (n + 1) i) = coeff e (seq n i) := by
    simp [hseq, step, coeff_homogeneousComponent, he]
  have h₀ (n : ℕ) (i : σ) : constantCoeff (seq n i) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← coeff_zero_eq_constantCoeff_apply, hcoeff n i 0 (by simp),
        coeff_zero_eq_constantCoeff_apply, ih]
  have hzero (n : ℕ) : ∀ k (e : σ →₀ ℕ), e.degree ≤ n →
      coeff e ((g k).subst (seq n) - X k) = 0 := by
    induction n with
    | zero =>
      intro k e he
      obtain rfl : e = 0 := (Finsupp.degree_eq_zero_iff e).1 (by omega)
      have hs : seq 0 = 0 := rfl
      simp [hs, hg]
    | succ n ih => exact fun k e he ↦ coeff_subst_correction_sub_X hJM (h₀ n) ih k he
  have hstab (e : σ →₀ ℕ) (i : σ) (n : ℕ) (hn : e.degree ≤ n) :
      coeff e (seq n i) = coeff e (seq e.degree i) := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hcoeff n i e (by omega), ih]
  let h : σ → MvPowerSeries σ R := fun i e ↦ coeff e (seq e.degree i)
  have hh (i : σ) (e : σ →₀ ℕ) : coeff e (h i) = coeff e (seq e.degree i) := rfl
  have hh₀ (i : σ) : constantCoeff (h i) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hh]
    simpa using h₀ 0 i
  refine ⟨h, hh₀, fun k ↦ ?_⟩
  ext e
  have hord (i : σ) : ((e.degree + 1 : ℕ) : ℕ∞) ≤ (h i - seq e.degree i).order :=
    le_order fun d hd ↦ by
      rw [map_sub, hh, hstab d i e.degree (by have := hd; norm_cast at this; omega),
        sub_self]
  have h' := coeff_subst_sub_subst_of_degree_le (g k) hh₀ (h₀ _) hord (e := e) (by omega)
  have h'' := hzero e.degree k e le_rfl
  simp only [map_sub, hh, sub_self, mul_zero, Finset.sum_const_zero, sub_eq_zero] at h' h''
  rw [h', h'']

/-- **Formal inverse function theorem.** Let `σ` be finite and let `g = (gᵢ)` be power series in
the variables `σ` with zero constant terms. Then there are power series `h = (hᵢ)` with zero
constant terms such that `gᵢ(h) = Xᵢ` and `hᵢ(g) = Xᵢ` for all `i` if and only if the Jacobian
matrix of `g` at the origin is invertible over `R`. -/
theorem exists_subst_inverse_iff {g : σ → MvPowerSeries σ R}
    (hg : ∀ i, constantCoeff (g i) = 0) :
    (∃ h : σ → MvPowerSeries σ R, (∀ i, constantCoeff (h i) = 0) ∧
      (∀ i, (g i).subst h = X i) ∧ (∀ i, (h i).subst g = X i)) ↔
      IsUnit (jacobianAtZero g) := by
  refine ⟨fun ⟨h, h₀, hgh, hhg⟩ ↦ isUnit_jacobianAtZero_of_subst hg h₀ hgh hhg, fun hJ ↦ ?_⟩
  obtain ⟨h, h₀, hgh⟩ := exists_subst_eq_X_of_isUnit hg hJ
  -- The right inverse `h` has invertible Jacobian matrix, hence a right inverse `k`.
  have hJh : jacobianAtZero g * jacobianAtZero h = 1 := by
    simpa [hgh] using (jacobianAtZero_subst g h₀).symm
  obtain ⟨k, k₀, hhk⟩ := exists_subst_eq_X_of_isUnit h₀
    ⟨⟨_, _, mul_eq_one_comm.1 hJh, hJh⟩, rfl⟩
  -- Then `g = g(h(k)) = k`, so `h` is also a left inverse.
  have hgk : g = k := funext fun i ↦ by
    have := subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h₀)
      (hasSubst_of_constantCoeff_zero k₀) (g i)
    rw [hgh, subst_X (hasSubst_of_constantCoeff_zero k₀), funext hhk, subst_self] at this
    exact this.symm
  exact ⟨h, h₀, hgh, hgk ▸ hhk⟩

end MvPowerSeries

end COMB
