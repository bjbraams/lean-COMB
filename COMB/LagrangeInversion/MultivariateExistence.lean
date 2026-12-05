/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# The solution of `fᵢ = Xᵢ φᵢ(f)` in several variables

Let `R` be a commutative ring, `σ` a finite index set and `φᵢ ∈ R⟦Xⱼ : j ∈ σ⟧` arbitrary power
series. There is a unique family `f = (fᵢ)` of power series with zero constant coefficients such
that `fᵢ = Xᵢ φᵢ(f)` for every `i`. The map `f ↦ (Xᵢ φᵢ(f))ᵢ` raises the order of differences by
one, so its iterates starting from `0` converge in the `X`-adic sense, and the limit is the unique
fixed point. This is the family whose coefficients the Lagrange–Good formula computes.

The order estimate for substitutions is TauCeti's `MvPowerSeries.coeff_subst_sub_subst_of_degree_le`
(in `TauCeti.RingTheory.MvPowerSeries.Order`).

## Main definitions

* `COMB.MvPowerSeries.lagrangeSolution φ`: the solution of `fᵢ = Xᵢ φᵢ(f)`.

## Main results

* `COMB.MvPowerSeries.lagrangeSolution_eq`: existence.
* `COMB.MvPowerSeries.eq_of_eq_X_mul_subst`: uniqueness.
* `COMB.MvPowerSeries.existsUnique_eq_X_mul_subst`: existence and uniqueness.

## References

* I. P. Goulden and D. M. Jackson, *Combinatorial Enumeration*, Theorem 1.2.9, p. 21.
* I. J. Good, *Generalizations to several variables of Lagrange's expansion, with applications
  to stochastic processes*, Proc. Cambridge Philos. Soc. 56 (1960), Theorem 9, p. 373.
-/

public section

namespace COMB

namespace MvPowerSeries

open _root_.MvPowerSeries

variable {σ R : Type*} [CommRing R]

section Existence

/-- If the series `a i` and `b i` have zero constant coefficients and `a i - b i` has order at
least `n` for every `i`, then `H(a) - H(b)` has order at least `n`. -/
theorem le_order_subst_sub_subst' [Fintype σ] (H : MvPowerSeries σ R) {a b : σ → MvPowerSeries σ R}
    (ha₀ : ∀ i, constantCoeff (a i) = 0) (hb₀ : ∀ i, constantCoeff (b i) = 0) {n : ℕ}
    (hab : ∀ i, (n : ℕ∞) ≤ (a i - b i).order) :
    (n : ℕ∞) ≤ (H.subst a - H.subst b).order := by
  refine nat_le_order fun d hd ↦ ?_
  rw [coeff_subst_sub_subst_of_degree_le H ha₀ hb₀ hab (by exact_mod_cast hd.le)]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [coeff_of_lt_order ((hab i).trans_lt' (by exact_mod_cast hd)), mul_zero]

/-- The map `f ↦ (Xᵢ φᵢ(f))ᵢ` raises the order of differences: if `a i - b i` has order at least
`n` for every `i`, then `Xᵢ φᵢ(a) - Xᵢ φᵢ(b)` has order at least `n + 1`. -/
theorem le_order_X_mul_subst_sub [Fintype σ] (φ : σ → MvPowerSeries σ R)
    {a b : σ → MvPowerSeries σ R}
    (ha₀ : ∀ i, constantCoeff (a i) = 0) (hb₀ : ∀ i, constantCoeff (b i) = 0) {n : ℕ}
    (hab : ∀ i, (n : ℕ∞) ≤ (a i - b i).order) (i : σ) :
    ((n + 1 : ℕ) : ℕ∞) ≤ (X i * (φ i).subst a - X i * (φ i).subst b).order := by
  rw [← mul_sub]
  refine le_order_mul.trans' ?_
  rw [Nat.cast_add, Nat.cast_one, add_comm]
  exact add_le_add (one_le_order_iff_constCoeff_eq_zero.2 (by simp))
    (le_order_subst_sub_subst' _ ha₀ hb₀ hab)

/-- The iterates `0, (Xᵢ φᵢ(0))ᵢ, …` approximating the solution of `fᵢ = Xᵢ φᵢ(f)`. -/
noncomputable def lagrangeIterate (φ : σ → MvPowerSeries σ R) :
    ℕ → σ → MvPowerSeries σ R
  | 0 => 0
  | k + 1 => fun i ↦ X i * (φ i).subst (lagrangeIterate φ k)

/-- Each iterate has zero constant coefficients. -/
theorem constantCoeff_lagrangeIterate (φ : σ → MvPowerSeries σ R) (k : ℕ) (i : σ) :
    constantCoeff (lagrangeIterate φ k i) = 0 := by
  cases k <;> simp [lagrangeIterate]

/-- The iterates from the `n`-th on agree in total degrees below `n`. -/
theorem le_order_lagrangeIterate_sub [Fintype σ] (φ : σ → MvPowerSeries σ R) (n t : ℕ) (i : σ) :
    (n : ℕ∞) ≤ (lagrangeIterate φ (n + t) i - lagrangeIterate φ n i).order := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + t = n + t + 1 by omega]
    exact le_order_X_mul_subst_sub φ (constantCoeff_lagrangeIterate φ _)
      (constantCoeff_lagrangeIterate φ _) ih i

/-- The solution of `fᵢ = Xᵢ φᵢ(f)`: its coefficient of total degree `m` is that of the
`(m + 1)`-st iterate. -/
noncomputable def lagrangeSolution (φ : σ → MvPowerSeries σ R) (i : σ) : MvPowerSeries σ R :=
  fun e ↦ coeff e (lagrangeIterate φ (e.degree + 1) i)

/-- The coefficients of `lagrangeSolution φ`. -/
theorem coeff_lagrangeSolution (φ : σ → MvPowerSeries σ R) (i : σ) (e : σ →₀ ℕ) :
    coeff e (lagrangeSolution φ i) = coeff e (lagrangeIterate φ (e.degree + 1) i) := by
  rw [coeff_apply, lagrangeSolution]

/-- The solution agrees with the `n`-th iterate in total degrees below `n`. -/
theorem le_order_lagrangeSolution_sub [Fintype σ] (φ : σ → MvPowerSeries σ R) (n : ℕ) (i : σ) :
    (n : ℕ∞) ≤ (lagrangeSolution φ i - lagrangeIterate φ n i).order := by
  refine nat_le_order fun e he ↦ ?_
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt he
  rw [map_sub, coeff_lagrangeSolution, show e.degree + t + 1 = e.degree + 1 + t by omega,
    ← map_sub, ← neg_sub, map_neg, neg_eq_zero]
  exact coeff_of_lt_order ((le_order_lagrangeIterate_sub φ (e.degree + 1) t i).trans_lt'
    (by exact_mod_cast Nat.lt_add_one _))

/-- The solution has zero constant coefficients. -/
@[simp]
theorem constantCoeff_lagrangeSolution (φ : σ → MvPowerSeries σ R) (i : σ) :
    constantCoeff (lagrangeSolution φ i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lagrangeSolution,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_lagrangeIterate]

/-- A series whose order is at least every natural number vanishes. -/
theorem eq_zero_of_forall_le_order {f : MvPowerSeries σ R} (h : ∀ n : ℕ, (n : ℕ∞) ≤ f.order) :
    f = 0 := by
  ext e
  rw [coeff_of_lt_order ((h (e.degree + 1)).trans_lt' (by exact_mod_cast Nat.lt_add_one _)),
    map_zero]

/-- **Existence.** The family `f = lagrangeSolution φ` satisfies `fᵢ = Xᵢ φᵢ(f)`. -/
theorem lagrangeSolution_eq [Fintype σ] (φ : σ → MvPowerSeries σ R) (i : σ) :
    lagrangeSolution φ i = X i * (φ i).subst (lagrangeSolution φ) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_le_order fun n ↦ ?_
  have h₁ := le_order_lagrangeSolution_sub φ (n + 1) i
  have h₂ := le_order_X_mul_subst_sub φ (constantCoeff_lagrangeIterate φ n)
    (constantCoeff_lagrangeSolution φ) (fun j ↦ by
      rw [← neg_sub, order_neg]; exact le_order_lagrangeSolution_sub φ n j) i
  have h := le_order_add h₁ h₂
  rw [lagrangeIterate, sub_add_sub_cancel] at h
  exact h.trans' (by exact_mod_cast Nat.le_succ n)

/-- **Uniqueness.** Two solutions of `fᵢ = Xᵢ φᵢ(f)` with zero constant coefficients agree. -/
theorem eq_of_eq_X_mul_subst [Fintype σ] (φ : σ → MvPowerSeries σ R) {f g : σ → MvPowerSeries σ R}
    (hf : ∀ i, constantCoeff (f i) = 0) (hg : ∀ i, constantCoeff (g i) = 0)
    (hfφ : ∀ i, f i = X i * (φ i).subst f) (hgφ : ∀ i, g i = X i * (φ i).subst g) : f = g := by
  have h (n : ℕ) : ∀ i, (n : ℕ∞) ≤ (f i - g i).order := by
    induction n with
    | zero => simp
    | succ n ih => exact fun i ↦ hfφ i ▸ hgφ i ▸ le_order_X_mul_subst_sub φ hf hg ih i
  exact funext fun i ↦ sub_eq_zero.1 (eq_zero_of_forall_le_order fun n ↦ h n i)

end Existence

/-- The equations `fᵢ = xᵢ φᵢ(f)` have a unique solution `f` with zero constant coefficients,
for any family of power series `φᵢ` over a commutative ring. -/
theorem existsUnique_eq_X_mul_subst [Finite σ] (φ : σ → MvPowerSeries σ R) :
    ∃! f : σ → MvPowerSeries σ R,
      (∀ i, constantCoeff (f i) = 0) ∧ ∀ i, f i = X i * (φ i).subst f := by
  have := Fintype.ofFinite σ
  exact ⟨lagrangeSolution φ, ⟨constantCoeff_lagrangeSolution φ, lagrangeSolution_eq φ⟩,
    fun g hg ↦ eq_of_eq_X_mul_subst φ hg.1 (constantCoeff_lagrangeSolution φ) hg.2
      (lagrangeSolution_eq φ)⟩

end MvPowerSeries

end COMB
