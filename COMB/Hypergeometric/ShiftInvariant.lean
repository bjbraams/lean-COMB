/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Hypergeometric.ShiftRatio

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots

/-!
# Rational functions invariant under the shift in `k`

Over a field `K` of characteristic zero, a rational function `r(n, k)` with `r(n, k + 1) = r(n, k)`
does not depend on `k`: it is a quotient `p(n) / q(n)` of polynomials in `n`. Writing `r = f / g`,
the invariance gives `f(n, k + i) g(n, k) = f(n, k) g(n, k + i)` for all `i ∈ ℕ`; choosing `m ∈ ℕ`
with `g(n, m) ≠ 0`, the polynomial `f(n, k) g(n, m) - f(n, m) g(n, k)` vanishes for
`k = m, m + 1, …` and hence identically, so that `r = f(n, m) / g(n, m)`.

## Main results

* `COMB.ProperHypergeometricTerm.exists_eq_polyInN_div_of_shiftFrac_eq`: a rational function
  invariant under `k ↦ k + 1` is a quotient of polynomials in `n`.
-/

public section

open MvPolynomial

namespace COMB

namespace ProperHypergeometricTerm

variable {K : Type*} [Field K]

set_option hygiene false in
/-- The field of rational functions in `n = X 0` and `k = X 1`. -/
local notation "𝔽" => FractionRing (MvPolynomial (Fin 2) K)

/-- Evaluation of a shifted polynomial: `P(n + s, k + t)` at `(x₀, x₁)` is `P(x₀ + s, x₁ + t)`. -/
theorem eval_shift (x : Fin 2 → K) (s t : ℕ) (p : MvPolynomial (Fin 2) K) :
    eval x (shift s t p) = eval ![x 0 + s, x 1 + t] p := by
  rw [← MvPolynomial.aeval_eq_eval, shift_def, comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  refine congrArg (fun v ↦ MvPolynomial.eval v _) ?_
  funext i
  fin_cases i <;> simp

/-- Evaluation of a polynomial in `n` at `(x₀, x₁)`. -/
theorem eval_aeval_X_zero (x : Fin 2 → K) (p : Polynomial K) :
    eval x (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) p) = p.eval (x 0) := by
  rw [← MvPolynomial.aeval_eq_eval, ← Polynomial.aeval_algHom_apply, aeval_X,
    Polynomial.coe_aeval_eq_eval]

/-- The specialization `n = x₀` of a bivariate polynomial, as a polynomial in `k`. -/
theorem eval_aeval_C_X (x₀ y : K) (p : MvPolynomial (Fin 2) K) :
    (MvPolynomial.aeval ![Polynomial.C x₀, Polynomial.X] p).eval y = eval ![x₀, y] p := by
  rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  refine congrArg (fun v ↦ MvPolynomial.eval v _) ?_
  funext i
  fin_cases i <;> simp

/-- The specialization `k = y₁` of a bivariate polynomial, as a polynomial in `n`. -/
theorem eval_aeval_X_C (y y₁ : K) (p : MvPolynomial (Fin 2) K) :
    (MvPolynomial.aeval ![Polynomial.X, Polynomial.C y₁] p).eval y = eval ![y, y₁] p := by
  rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  refine congrArg (fun v ↦ MvPolynomial.eval v _) ?_
  funext i
  fin_cases i <;> simp

/-- The shift by `(0, 0)` of rational functions is the identity. -/
@[simp]
theorem shiftFrac_zero_zero (x : 𝔽) : shiftFrac 0 0 x = x := by
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) K) x
  simp

/-- A rational function invariant under `k ↦ k + 1` is invariant under `k ↦ k + i`, `i ∈ ℕ`. -/
theorem shiftFrac_zero_eq_self {r : 𝔽} (hr : shiftFrac 0 1 r = r) (i : ℕ) :
    shiftFrac 0 i r = r := by
  induction i with
  | zero => exact shiftFrac_zero_zero r
  | succ i ih =>
    have h := shiftFrac_shiftFrac 0 1 0 i r
    rw [ih, hr, add_zero, add_comm] at h
    exact h.symm

/-- A univariate polynomial over a field of characteristic zero that vanishes at `m + i` for all
`i ∈ ℕ` is zero. -/
theorem _root_.COMB.Polynomial.eq_zero_of_forall_eval_add_natCast_eq_zero [CharZero K]
    {U : Polynomial K} (c : K) (h : ∀ i : ℕ, U.eval (c + i) = 0) : U = 0 :=
  Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem
    (f := fun i : ℕ ↦ c + i) (fun _ _ hij ↦ Nat.cast_injective (add_left_cancel hij)) h)

/-- A rational function of `n, k` over a field of characteristic zero that is invariant under
`k ↦ k + 1` is a quotient `p(n) / q(n)` of polynomials in `n`. -/
theorem exists_eq_polyInN_div_of_shiftFrac_eq [CharZero K] {r : 𝔽}
    (hr : shiftFrac 0 1 r = r) :
    ∃ p q : Polynomial K, q ≠ 0 ∧ r = polyInN p / polyInN q := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) K) r
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K) 𝔽
  have hg' : algebraMap _ 𝔽 g ≠ 0 := by
    rwa [Ne, hinj.eq_iff' (map_zero _)]
  have hcross (i : ℕ) (x : Fin 2 → K) :
      eval ![x 0, x 1 + i] f * eval x g = eval x f * eval ![x 0, x 1 + i] g := by
    have h := shiftFrac_zero_eq_self hr i
    rw [shiftFrac_div] at h
    have hsg : algebraMap _ 𝔽 (shift 0 i g) ≠ 0 := by
      rw [Ne, hinj.eq_iff' (map_zero _)]
      exact fun h0 ↦ hg0 (shift_injective 0 i (h0.trans (map_zero _).symm))
    rw [div_eq_div_iff hsg hg', ← map_mul, ← map_mul] at h
    simpa [eval_shift] using congrArg (eval x) (hinj h)
  have hfin (x : Fin 2 → K) : x = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨x, hx⟩ : ∃ x, eval x g ≠ 0 := by
    by_contra h
    push Not at h
    exact hg0 (MvPolynomial.funext fun x ↦ by simpa using h x)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, eval ![x 0, (m : K)] g ≠ 0 := by
    by_contra h
    push Not at h
    have h0 := Polynomial.eq_zero_of_forall_eval_add_natCast_eq_zero
      (U := MvPolynomial.aeval ![Polynomial.C (x 0), Polynomial.X] g) 0
      fun i ↦ by rw [eval_aeval_C_X, zero_add, h i]
    apply hx
    rw [hfin x, ← eval_aeval_C_X, h0, Polynomial.eval_zero]
  set p := MvPolynomial.aeval ![Polynomial.X, Polynomial.C (m : K)] f
  set q := MvPolynomial.aeval ![Polynomial.X, Polynomial.C (m : K)] g
  have hq : q ≠ 0 := by
    intro h0
    have h1 : q.eval (x 0) = 0 := by rw [h0, Polynomial.eval_zero]
    exact hm (by simpa only [q, eval_aeval_X_C] using h1)
  refine ⟨p, q, hq, ?_⟩
  have key : f * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) q =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) p * g := by
    refine MvPolynomial.funext fun y ↦ ?_
    simp only [map_mul, eval_aeval_X_zero, p, q, eval_aeval_X_C]
    set U := MvPolynomial.aeval ![Polynomial.C (y 0), Polynomial.X] f *
        Polynomial.C (eval ![y 0, (m : K)] g) -
      Polynomial.C (eval ![y 0, (m : K)] f) *
        MvPolynomial.aeval ![Polynomial.C (y 0), Polynomial.X] g
    have hU : U = 0 := Polynomial.eq_zero_of_forall_eval_add_natCast_eq_zero (m : K) fun i ↦ by
      have := hcross i ![y 0, (m : K)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      simp [U, eval_aeval_C_X, this]
    have := congrArg (Polynomial.eval (y 1)) hU
    simp only [U, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_aeval_C_X,
      Polynomial.eval_zero, ← hfin y] at this
    rw [sub_eq_zero] at this
    rw [this]
  rw [div_eq_div_iff hg' ((polyInN_eq_zero_iff q).not.2 hq), polyInN_def, polyInN_def,
    ← map_mul, ← map_mul, key]

end ProperHypergeometricTerm

end COMB
