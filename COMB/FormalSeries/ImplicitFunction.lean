/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Basic
import COMB.FormalSeries.SubstCoeff
import Mathlib.Tactic.LinearCombination

/-!
# The formal implicit function theorem

Let `R` be a commutative ring and let `a(X, Y)` be a power series in two variables over `R` with
`a(0, 0) = 0` and with `∂a/∂Y (0, 0)`, the coefficient of `Y`, a unit of `R`. Then there is a
unique power series `f` with `f(0) = 0` and `a(X, f) = 0` (synopsis item 1.10).

The proof constructs `f` degree by degree: if `a(X, g)` vanishes in degrees at most `n`, then
correcting `g` by `-u⁻¹ c Xⁿ⁺¹`, with `c` the coefficient of `Xⁿ⁺¹` in `a(X, g)` and `u` the
coefficient of `Y` in `a`, makes `a(X, g)` vanish in degree `n + 1` as well, without changing the
lower coefficients (`COMB.PowerSeries.coeff_subst_sub_coeff_subst`). The same computation gives
uniqueness.

## Main results

* `COMB.PowerSeries.existsUnique_subst_eq_zero`: the formal implicit function theorem, with
  existence `COMB.PowerSeries.exists_subst_eq_zero` and uniqueness
  `COMB.PowerSeries.eq_of_subst_eq_zero`.

## References

* M. Kauers and P. Paule, *The Concrete Tetrahedron*, Theorem 2.9, p. 33.
-/

public section

open scoped PowerSeries

namespace COMB

namespace PowerSeries

open _root_.PowerSeries

variable {R : Type*} [CommRing R]

/-- If `f` and `g` have zero constant coefficient and agree in degrees below `n`, then for
`k ≤ n` the `k`-th coefficients of `a(X, f)` and `a(X, g)` differ by `u ([Xᵏ] f - [Xᵏ] g)`, where
`u` is the coefficient of `Y` in `a`. -/
theorem coeff_subst_pair_sub (a : MvPowerSeries (Fin 2) R) {f g : R⟦X⟧}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) {n : ℕ}
    (hfg : ∀ k < n, coeff k f = coeff k g) {k : ℕ} (hk : k ≤ n) :
    coeff k (a.subst ![X, f]) - coeff k (a.subst ![X, g]) =
      MvPowerSeries.coeff (Finsupp.single 1 1) a * (coeff k f - coeff k g) := by
  rw [coeff_subst_sub_coeff_subst a (constantCoeff_pair hf) (constantCoeff_pair hg) _ hk]
  · simp
  · intro i j hj
    fin_cases i
    · rfl
    · exact hfg j hj

/-- Uniqueness in the formal implicit function theorem: if the coefficient of `Y` in `a(X, Y)`
is a unit, there is at most one series `f` with `f(0) = 0` and `a(X, f) = 0`. -/
theorem eq_of_subst_eq_zero {a : MvPowerSeries (Fin 2) R}
    (ha₁ : IsUnit (MvPowerSeries.coeff (Finsupp.single 1 1) a)) {f f' : R⟦X⟧}
    (hf₀ : constantCoeff f = 0) (hf : a.subst ![(X : R⟦X⟧), f] = 0)
    (hf'₀ : constantCoeff f' = 0) (hf' : a.subst ![(X : R⟦X⟧), f'] = 0) : f' = f := by
  obtain ⟨v, hv⟩ : ∃ v, v * MvPowerSeries.coeff (Finsupp.single 1 1) a = 1 :=
    ⟨_, ha₁.unit.inv_mul⟩
  refine eq_of_coeff_eq_of_forall_lt fun n ih ↦ ?_
  have h := coeff_subst_pair_sub a hf'₀ hf₀ ih le_rfl
  rw [hf', hf, map_zero, sub_self] at h
  linear_combination (-v) * h + (coeff n f - coeff n f') * hv

/-- Existence in the formal implicit function theorem. -/
theorem exists_subst_eq_zero {a : MvPowerSeries (Fin 2) R}
    (ha : MvPowerSeries.constantCoeff a = 0)
    (ha₁ : IsUnit (MvPowerSeries.coeff (Finsupp.single 1 1) a)) :
    ∃ f : R⟦X⟧, constantCoeff f = 0 ∧ a.subst ![(X : R⟦X⟧), f] = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, v * MvPowerSeries.coeff (Finsupp.single 1 1) a = 1 :=
    ⟨_, ha₁.unit.inv_mul⟩
  -- The degree-by-degree approximations.
  let g : ℕ → R⟦X⟧ := fun n ↦ Nat.rec 0
    (fun n gn ↦ gn - C (v * coeff (n + 1) (a.subst ![X, gn])) * X ^ (n + 1)) n
  have hg_succ (n : ℕ) : g (n + 1) = g n - C (v * coeff (n + 1) (a.subst ![X, g n])) *
      X ^ (n + 1) := rfl
  have hg₀ (n : ℕ) : constantCoeff (g n) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [hg_succ, ih]
  have hcoeff_succ (n k : ℕ) (hk : k ≠ n + 1) : coeff k (g (n + 1)) = coeff k (g n) := by
    rw [hg_succ, map_sub, coeff_C_mul_X_pow, ite_eq_right hk, sub_zero]
  have hzero (n : ℕ) : ∀ k ≤ n, coeff k (a.subst ![X, g n]) = 0 := by
    induction n with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := by omega
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff,
        MvPowerSeries.constantCoeff_subst_eq_zero
          (MvPowerSeries.hasSubst_of_constantCoeff_zero (constantCoeff_pair (hg₀ 0)))
          (constantCoeff_pair (hg₀ 0)) ha]
    | succ n ih =>
      intro k hk
      have h := coeff_subst_pair_sub a (hg₀ (n + 1)) (hg₀ n)
        (fun j hj ↦ hcoeff_succ n j (by omega)) hk
      rcases (Nat.lt_or_eq_of_le hk) with hk | rfl
      · rwa [ih k (by omega), hcoeff_succ n k (by omega), sub_self, mul_zero, sub_zero] at h
      · rw [sub_eq_iff_eq_add] at h
        rw [h, hg_succ, map_sub, coeff_C_mul_X_pow, ite_eq_left rfl, sub_sub_cancel_left]
        linear_combination (-coeff (n + 1) (a.subst ![X, g n])) * hv
  -- The approximations stabilize; their limit is the solution.
  obtain ⟨f, hf⟩ := exists_coeff_eq_of_coeff_succ_eq g hcoeff_succ
  have hf₀ : constantCoeff f = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hf 0 0 le_rfl, coeff_zero_eq_constantCoeff_apply,
      hg₀]
  refine ⟨f, hf₀, ?_⟩
  ext n
  rw [map_zero, ← hzero n n le_rfl]
  exact coeff_subst_eq_coeff_subst a (constantCoeff_pair hf₀) (constantCoeff_pair (hg₀ n))
    (n := n + 1) (fun i k hk ↦ by fin_cases i <;> simp [hf n k (by omega)]) (by omega)

/-- **Formal implicit function theorem.** Let `a(X, Y)` be a power series in two variables over a
commutative ring with `a(0, 0) = 0` and with `∂a/∂Y (0, 0)`, the coefficient of `Y`, a unit.
Then there is a unique power series `f` with `f(0) = 0` and `a(X, f) = 0`. -/
theorem existsUnique_subst_eq_zero {a : MvPowerSeries (Fin 2) R}
    (ha : MvPowerSeries.constantCoeff a = 0)
    (ha₁ : IsUnit (MvPowerSeries.coeff (Finsupp.single 1 1) a)) :
    ∃! f : R⟦X⟧, constantCoeff f = 0 ∧ a.subst ![(X : R⟦X⟧), f] = 0 :=
  let ⟨f, hf₀, hf⟩ := exists_subst_eq_zero ha ha₁
  ⟨f, ⟨hf₀, hf⟩, fun _ ⟨hf'₀, hf'⟩ ↦ eq_of_subst_eq_zero ha₁ hf₀ hf hf'₀ hf'⟩

end PowerSeries

end COMB
