/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The solution of `f = X φ(f)`

Let `R` be a commutative ring and `φ` a power series over `R`. There is a unique power series
`f` with zero constant coefficient such that `f = X φ(f)`. No hypothesis on `φ` is needed: the
coefficient of `Xⁿ⁺¹` in `X φ(f)` depends only on the coefficients of `f` up to `Xⁿ`, so the
coefficients of `f` are determined recursively. This is the series whose coefficients the
Lagrange inversion formula computes.

## Main definitions

* `COMB.PowerSeries.lagrangeSolution φ`: the unique `f` with `f(0) = 0` and `f = X φ(f)`.

## Main results

* `COMB.PowerSeries.lagrangeSolution_eq`: `f = X φ(f)` for `f = lagrangeSolution φ`.
* `COMB.PowerSeries.eq_lagrangeSolution`: uniqueness.
* `COMB.PowerSeries.map_lagrangeSolution`: compatibility with ring homomorphisms.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Theorem 5.4.2, p. 39.
* I. M. Gessel, *Lagrange inversion*, J. Combin. Theory Ser. A 144 (2016), Theorem 2.1.1,
  p. 214.
-/

public section

open PowerSeries

namespace COMB

namespace PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

/-- If two power series agree below degree `m`, so do all their powers. -/
theorem trunc_pow_eq_of_trunc_eq {a b : R⟦X⟧} {m : ℕ} (h : trunc m a = trunc m b) (d : ℕ) :
    trunc m (a ^ d) = trunc m (b ^ d) := by
  rw [← trunc_trunc_pow, h, trunc_trunc_pow]

/-- If two power series with zero constant coefficient agree below degree `m`, then so do
their substitutions into any power series. -/
theorem trunc_subst_eq_of_trunc_eq (φ : R⟦X⟧) {a b : R⟦X⟧} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) {m : ℕ} (h : trunc m a = trunc m b) :
    trunc m (φ.subst a) = trunc m (φ.subst b) := by
  ext i
  simp only [coeff_trunc]
  split_ifs with hi
  · rw [coeff_subst' (HasSubst.of_constantCoeff_zero' ha),
      coeff_subst' (HasSubst.of_constantCoeff_zero' hb)]
    refine finsum_congr fun d ↦ ?_
    have hd := congrArg (fun p : Polynomial R ↦ p.coeff i) (trunc_pow_eq_of_trunc_eq h d)
    simp only [coeff_trunc, hi, ↓reduceIte] at hd
    rw [hd]
  · rfl

/-- If two power series agree below degree `m`, their products with `X` agree below
degree `m + 1`. -/
theorem trunc_succ_X_mul_eq_of_trunc_eq {a b : R⟦X⟧} {m : ℕ} (h : trunc m a = trunc m b) :
    trunc (m + 1) (X * a) = trunc (m + 1) (X * b) := by
  ext i
  simp only [coeff_trunc]
  split_ifs with hi
  · rcases i with _ | i
    · simp
    · have hi' := congrArg (fun p : Polynomial R ↦ p.coeff i) h
      simp only [coeff_trunc, Nat.lt_of_succ_lt_succ hi, ↓reduceIte] at hi'
      rw [coeff_succ_X_mul, coeff_succ_X_mul, hi']
  · rfl

/-- The iterates `0, X φ(0), X φ(X φ(0)), …` approximating the solution of `f = X φ(f)`. -/
noncomputable def lagrangeIterate (φ : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 0
  | k + 1 => X * φ.subst (lagrangeIterate φ k)

/-- Each iterate has zero constant coefficient. -/
theorem constantCoeff_lagrangeIterate (φ : R⟦X⟧) (k : ℕ) :
    constantCoeff (lagrangeIterate φ k) = 0 := by
  cases k <;> simp [lagrangeIterate]

/-- The `m`-th iterate is correct below degree `m`. -/
theorem trunc_lagrangeIterate (φ : R⟦X⟧) (m t : ℕ) :
    trunc m (lagrangeIterate φ m) = trunc m (lagrangeIterate φ (m + t)) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + t = (m + t) + 1 by omega, lagrangeIterate, lagrangeIterate]
    exact trunc_succ_X_mul_eq_of_trunc_eq (trunc_subst_eq_of_trunc_eq φ
      (constantCoeff_lagrangeIterate φ m) (constantCoeff_lagrangeIterate φ _) (ih t))

/-- The unique power series `f` with zero constant coefficient such that `f = X φ(f)`. Its
`n`-th coefficient is that of the `(n + 1)`-st iterate of `f ↦ X φ(f)` starting from `0`. -/
noncomputable def lagrangeSolution (φ : R⟦X⟧) : R⟦X⟧ :=
  mk fun n ↦ coeff n (lagrangeIterate φ (n + 1))

/-- The coefficients of `lagrangeSolution φ`. -/
theorem coeff_lagrangeSolution (φ : R⟦X⟧) (n : ℕ) :
    coeff n (lagrangeSolution φ) = coeff n (lagrangeIterate φ (n + 1)) :=
  coeff_mk _ _

/-- The solution agrees with the `m`-th iterate below degree `m`. -/
theorem trunc_lagrangeSolution (φ : R⟦X⟧) (m : ℕ) :
    trunc m (lagrangeSolution φ) = trunc m (lagrangeIterate φ m) := by
  ext i
  simp only [coeff_trunc]
  split_ifs with hi
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hi
    have h := congrArg (fun p : Polynomial R ↦ p.coeff i) (trunc_lagrangeIterate φ (i + 1) t)
    simp only [coeff_trunc, Nat.lt_add_one, ↓reduceIte] at h
    rw [coeff_lagrangeSolution, h, show i + 1 + t = i + t + 1 by omega]
  · rfl

/-- The solution of `f = X φ(f)` has zero constant coefficient. -/
@[simp]
theorem constantCoeff_lagrangeSolution (φ : R⟦X⟧) :
    constantCoeff (lagrangeSolution φ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lagrangeSolution,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_lagrangeIterate]

/-- **Existence.** The series `f = lagrangeSolution φ` satisfies `f = X φ(f)`. -/
theorem lagrangeSolution_eq (φ : R⟦X⟧) :
    lagrangeSolution φ = X * φ.subst (lagrangeSolution φ) := by
  ext n
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_lagrangeSolution, lagrangeIterate, coeff_succ_X_mul]
    have h := congrArg (fun p : Polynomial R ↦ p.coeff n) (trunc_subst_eq_of_trunc_eq φ
      (constantCoeff_lagrangeSolution φ) (constantCoeff_lagrangeIterate φ (n + 1))
      (trunc_lagrangeSolution φ (n + 1)))
    simp only [coeff_trunc, Nat.lt_add_one, ↓reduceIte] at h
    exact h.symm

/-- Two solutions of `f = X φ(f)` with zero constant coefficients agree below every degree. -/
theorem trunc_eq_of_eq_X_mul_subst {φ f g : R⟦X⟧} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) (hfφ : f = X * φ.subst f) (hgφ : g = X * φ.subst g) (m : ℕ) :
    trunc m f = trunc m g := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [hfφ, hgφ]
    exact trunc_succ_X_mul_eq_of_trunc_eq (trunc_subst_eq_of_trunc_eq φ hf hg ih)

/-- **Uniqueness.** A power series `f` with zero constant coefficient such that `f = X φ(f)` is
`lagrangeSolution φ`. -/
theorem eq_lagrangeSolution {φ f : R⟦X⟧} (hf : constantCoeff f = 0)
    (hfφ : f = X * φ.subst f) : f = lagrangeSolution φ := by
  ext n
  have h := congrArg (fun p : Polynomial R ↦ p.coeff n) (trunc_eq_of_eq_X_mul_subst hf
    (constantCoeff_lagrangeSolution φ) hfφ (lagrangeSolution_eq φ) (n + 1))
  simpa only [coeff_trunc, Nat.lt_add_one, ↓reduceIte] using h

/-- For every power series `φ` over a commutative ring there is a unique power series `f` with
zero constant coefficient such that `f = X φ(f)`. -/
theorem existsUnique_eq_X_mul_subst (φ : R⟦X⟧) :
    ∃! f : R⟦X⟧, constantCoeff f = 0 ∧ f = X * φ.subst f :=
  ⟨lagrangeSolution φ, ⟨constantCoeff_lagrangeSolution φ, lagrangeSolution_eq φ⟩,
    fun _ hf ↦ eq_lagrangeSolution hf.1 hf.2⟩

/-- Substitution of one power series into another commutes with ring homomorphisms applied to
coefficients. This is `PowerSeries.map_subst` written with `PowerSeries.map` on both sides. -/
theorem map_subst_powerSeries (h : R →+* S) {a : R⟦X⟧} (ha : HasSubst a) (f : R⟦X⟧) :
    map h (f.subst a) = (map h f).subst (map h a) :=
  map_subst ha f

/-- The solution of `f = X φ(f)` is compatible with ring homomorphisms applied to
coefficients. -/
theorem map_lagrangeSolution (h : R →+* S) (φ : R⟦X⟧) :
    map h (lagrangeSolution φ) = lagrangeSolution (map h φ) := by
  refine eq_lagrangeSolution (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_lagrangeSolution, map_zero]) ?_
  conv_lhs => rw [lagrangeSolution_eq φ]
  rw [map_mul, map_X, map_subst_powerSeries h (HasSubst.of_constantCoeff_zero'
    (constantCoeff_lagrangeSolution φ))]

/-- The formal derivative commutes with ring homomorphisms applied to coefficients. -/
theorem derivative_map (h : R →+* S) (f : R⟦X⟧) :
    d⁄dX (map h f) = map h (d⁄dX f) := by
  ext n
  simp [coeff_derivative]

end PowerSeries

end COMB
