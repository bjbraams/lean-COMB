/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.UmbralCalculus.Sheffer
public import Mathlib.RingTheory.PowerSeries.Derivative
import COMB.FormalSeries.Inverse
import COMB.LagrangeInversion.General

/-!
# The expansion theorem and the transfer formulas

Let `K` be a field of characteristic `0` and `Q` a delta operator on `K[X]` with basic sequence
`(pₙ)`.

* **Expansion theorem** (synopsis item 11.4). Every shift-invariant operator `T` is
  `T = ∑ₖ (T pₖ)(0) / k! · Qᵏ`. On a polynomial `r` only the terms `k ≤ deg r` contribute, so the
  statement is `T r = ∑_{k ≤ deg r} (T pₖ)(0) / k! · Qᵏ r`.
* **Transfer formulas** (synopsis item 11.5). If `Q = D P` with `P` an invertible shift-invariant
  operator, then the basic sequence of `Q` is `p₀ = 1` and, for `n ≥ 1`,
  `pₙ = x P⁻ⁿ xⁿ⁻¹ = Q' P⁻ⁿ⁻¹ xⁿ`, where `T' = T x - x T` is the *Pincherle derivative*.
  Moreover `pₙ₊₁ = x (Q')⁻¹ pₙ` for all `n`.

The Pincherle derivative of `f(D)` is `f'(D)` (`COMB.pincherle_evalDeriv`). The first transfer
formula is a coefficient identity equivalent to the Lagrange inversion formula
`n [tⁿ] f̄ᵏ = k [tⁿ⁻ᵏ] (t / f)ⁿ`; the second follows from the first by the Leibniz rule
`(x T) = T x - T'`.

## Main definitions

* `COMB.pincherle T`: the Pincherle derivative `T' = T x - x T`.

## Main results

* `COMB.evalDeriv_subst_eq_sum`: `σ(f)(D) r = ∑_{k < N} σₖ f(D)ᵏ r` for `deg r < N`.
* `COMB.IsDeltaOperator.expansion`: the expansion theorem.
* `COMB.pincherle_evalDeriv`: `f(D)' = f'(D)`.
* `COMB.IsBasicSequence.eq_X_mul_inv_pow`: `pₙ = x P⁻ⁿ xⁿ⁻¹`.
* `COMB.IsBasicSequence.eq_pincherle_mul_inv_pow`: `pₙ = Q' P⁻ⁿ⁻¹ xⁿ`.
* `COMB.IsBasicSequence.succ_eq_X_mul_pincherle_inv`: `pₙ₊₁ = x (Q')⁻¹ pₙ`.

## References

* G.-C. Rota, D. Kahaner, A. Odlyzko, *On the foundations of combinatorial theory. VIII.
  Finite operator calculus*, J. Math. Anal. Appl. 42 (1973), Theorem 2 (First Expansion
  Theorem), p. 691, Proposition 4 and Theorem 4 (Closed forms), p. 695.
* S. Roman, *The Umbral Calculus*, Academic Press, 1984, Theorem 2.4.1, p. 25, and
  Theorem 3.8.1 and Corollary 3.7.2, p. 50.
* J. P. S. Kung, G.-C. Rota, C. H. Yan, *Combinatorics: The Rota Way*, Cambridge, 2009, 4.3.4,
  p. 193, Lemma 4.3.8, p. 195, and Proposition 4.3.10, p. 196.
-/

public section

open Polynomial Finset Nat
open PowerSeries (coeff constantCoeff mk exp rescale)
open scoped PowerSeries

namespace COMB

open _root_.COMB.PowerSeries

section CommRing

variable {R : Type*} [CommRing R]

/-- `f(D)` applied to `1` is the constant `f(0)`. -/
theorem evalDeriv_apply_one (f : R⟦X⟧) : evalDeriv f 1 = C (constantCoeff f) := by
  rw [evalDeriv_eq_sum f (N := 1) (by simp), sum_range_one]
  simp [smul_eq_C_mul]

/-- `(c f)(D) = c f(D)`. -/
theorem evalDeriv_C_mul (c : R) (f : R⟦X⟧) :
    evalDeriv (PowerSeries.C c * f) = c • evalDeriv f := by
  rw [evalDeriv_mul, evalDeriv_C]
  rfl

/-- `(f^k)(D) = f(D)^k`. -/
theorem evalDeriv_pow (f : R⟦X⟧) (k : ℕ) : evalDeriv (f ^ k) = evalDeriv f ^ k := by
  rw [← evalDerivAlgHom_apply, map_pow, evalDerivAlgHom_apply]

/-- **Truncated substitution.** If `f(0) = 0` and `deg r < N`, then
`σ(f)(D) r = ∑_{k < N} σₖ f(D)ᵏ r`. -/
theorem evalDeriv_subst_eq_sum (σ : R⟦X⟧) {f : R⟦X⟧} (hf : constantCoeff f = 0) {r : R[X]}
    {N : ℕ} (hN : r.natDegree < N) :
    evalDeriv (σ.subst f) r = ∑ k ∈ range N, coeff k σ • (evalDeriv f ^ k) r := by
  rw [evalDeriv_eq_sum _ hN, sum_congr rfl fun j hj ↦ by
    rw [coeff_subst_eq_sum hf σ (mem_range.mp hj)]]
  simp_rw [← evalDeriv_pow, evalDeriv_eq_sum _ hN, sum_smul, smul_sum, mul_smul]
  exact sum_comm

/-- The Leibniz rule for the derivatives: `Dᵏ⁺¹ (x q) = x Dᵏ⁺¹ q + (k + 1) Dᵏ q`. -/
theorem iterate_derivative_X_mul_succ (q : R[X]) (k : ℕ) :
    derivative^[k + 1] (X * q) =
      X * derivative^[k + 1] q + ((k + 1 : ℕ) : R[X]) * derivative^[k] q := by
  induction k with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, derivative_mul,
      derivative_X, one_mul, Nat.cast_one]
    ring
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_add, derivative_mul, derivative_mul,
      derivative_X, derivative_natCast, ← Function.iterate_succ_apply' derivative,
      ← Function.iterate_succ_apply' derivative]
    push_cast
    ring

/-- `f(D) (x q) = x f(D) q + f'(D) q`. -/
theorem evalDeriv_X_mul_apply (f : R⟦X⟧) (q : R[X]) :
    evalDeriv f (X * q) = X * evalDeriv f q + evalDeriv (d⁄dX f) q := by
  set N := q.natDegree + 1
  have hq : q.natDegree < N + 1 := by omega
  have hXq : (X * q).natDegree < N + 1 := by
    have h1 := natDegree_mul_le (p := (X : R[X])) (q := q)
    have h2 := natDegree_X_le (R := R)
    omega
  have h1 (c : R) (k : ℕ) (p : R[X]) :
      c • (((k + 1 : ℕ) : R[X]) * p) = (c * (k + 1)) • p := by
    rw [smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, C_mul, ← C_eq_natCast, Nat.cast_succ]
  rw [evalDeriv_eq_sum f hXq, evalDeriv_eq_sum f hq, evalDeriv_eq_sum _ (N := N) (lt_add_one _),
    sum_range_succ', sum_range_succ' (fun k ↦ coeff k f • derivative^[k] q), mul_add, mul_sum]
  simp only [iterate_derivative_X_mul_succ, PowerSeries.coeff_derivative, Function.iterate_zero,
    id_eq, smul_add, sum_add_distrib, mul_smul_comm, h1]
  abel

/-- The **Pincherle derivative** `T' = T x - x T` of a linear operator `T` on `R[X]`.
Rota–Kahaner–Odlyzko, p. 695; Kung–Rota–Yan, Lemma 4.3.8, p. 195. -/
noncomputable def pincherle (T : Module.End R R[X]) : Module.End R R[X] :=
  T * LinearMap.mulLeft R X - LinearMap.mulLeft R X * T

/-- `T' q = T (x q) - x T q`. Rota–Kahaner–Odlyzko, p. 695. -/
theorem pincherle_apply (T : Module.End R R[X]) (q : R[X]) :
    pincherle T q = T (X * q) - X * T q := by
  simp [pincherle]

/-- The Pincherle derivative of `f(D)` is `f'(D)`. Rota–Kahaner–Odlyzko, p. 695;
Roman, Corollary 3.7.2, p. 50. -/
theorem pincherle_evalDeriv (f : R⟦X⟧) : pincherle (evalDeriv f) = evalDeriv (d⁄dX f) := by
  refine LinearMap.ext fun q ↦ ?_
  rw [pincherle_apply, evalDeriv_X_mul_apply, add_sub_cancel_left]

end CommRing

variable {K : Type*} [Field K] [CharZero K]

/-- **Expansion theorem.** Let `Q` be a delta operator with basic sequence `(pₖ)` and `T` a
shift-invariant operator. Then `T = ∑ₖ (T pₖ)(0) / k! · Qᵏ`; on a polynomial `r`,
`T r = ∑_{k ≤ deg r} (T pₖ)(0) / k! · Qᵏ r`. Rota–Kahaner–Odlyzko, Theorem 2, p. 691;
Kung–Rota–Yan, 4.3.4, p. 193. -/
theorem IsDeltaOperator.expansion {Q : Module.End K K[X]} (hQ : IsDeltaOperator Q)
    {p : ℕ → K[X]} (hp : IsBasicSequence Q p) {T : Module.End K K[X]}
    (hT : T ∈ shiftInvariant K) (r : K[X]) :
    T r = ∑ k ∈ range (r.natDegree + 1), ((T (p k)).eval 0 / k !) • (Q ^ k) r := by
  have hf := hQ.constantCoeff_indicator
  have hf₁ := hQ.coeff_one_indicator_ne_zero
  set f := indicator Q
  set ψ := f.substInvOfIsUnit hf₁.isUnit
  have hφ : constantCoeff ψ = 0 := PowerSeries.constantCoeff_substInvOfIsUnit f _
  obtain ⟨σ, hσ⟩ : ∃ σ : K⟦X⟧, σ = (indicator T).subst ψ := ⟨_, rfl⟩
  have hτ : σ.subst f = indicator T := by
    rw [hσ, PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hφ)
      (PowerSeries.HasSubst.of_constantCoeff_zero' hf),
      PowerSeries.subst_substInvOfIsUnit_left f hf, PowerSeries.X_subst]
  rw [← hQ.evalDeriv_indicator] at hp ⊢
  rw [hp.eq_shefferPoly hf hf₁]
  have hc : ∀ k, (T (shefferPoly 1 ψ k)).eval 0 / k ! = coeff k σ := fun k ↦ by
    rw [← COMB.evalDeriv_indicator hT, evalDeriv_shefferPoly _ _ hφ, one_mul, eval_zero_shefferPoly,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (factorial_ne_zero k)), hσ]
  have hT' : T r = evalDeriv (σ.subst f) r := by rw [hτ, COMB.evalDeriv_indicator hT]
  rw [hT', evalDeriv_subst_eq_sum σ hf (lt_add_one _)]
  exact sum_congr rfl fun k _ ↦ congrArg (· • _) (hc k).symm

/-! ### The transfer formulas -/

omit [CharZero K] in
/-- If `f = t π` with `π(0) ≠ 0` and `ψ` is the compositional inverse of `f`, then
`ψ = t π⁻¹(ψ)`. -/
theorem eq_X_mul_subst_inv {π ψ : K⟦X⟧} (hπ : constantCoeff π ≠ 0)
    (hφ : constantCoeff ψ = 0) (hfφ : (PowerSeries.X * π).subst ψ = PowerSeries.X) :
    ψ = PowerSeries.X * π⁻¹.subst ψ := by
  have hsψ := PowerSeries.HasSubst.of_constantCoeff_zero' hφ
  rw [PowerSeries.subst_mul hsψ, PowerSeries.subst_X hsψ] at hfφ
  have hu : constantCoeff (π.subst ψ) ≠ 0 := by rwa [PowerSeries.constantCoeff_subst_eq hφ]
  rw [PowerSeries.subst_inv hπ hφ, ← hfφ, mul_assoc, PowerSeries.mul_inv_cancel _ hu, mul_one]

/-- **First transfer formula, series form.** If `π(0) ≠ 0` and `ψ` is the compositional inverse
of `t π(t)`, then the Sheffer polynomials of `(1, ψ)` (the basic sequence of `(t π)(D)`) are
`pₙ = x (π⁻ⁿ)(D) xⁿ⁻¹` for `n ≥ 1`. -/
theorem shefferPoly_eq_X_mul_evalDeriv {π ψ : K⟦X⟧} (hπ : constantCoeff π ≠ 0)
    (hφ : constantCoeff ψ = 0) (hfφ : (PowerSeries.X * π).subst ψ = PowerSeries.X) {n : ℕ}
    (hn : n ≠ 0) :
    shefferPoly 1 ψ n = X * evalDeriv (π⁻¹ ^ n) (X ^ (n - 1)) := by
  have hψeq := eq_X_mul_subst_inv hπ hφ hfφ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  ext k
  rw [coeff_shefferPoly]
  rcases k with _ | k
  · rw [coeff_X_mul_zero, ite_eq_left (Nat.zero_le _), expRiordanArray_def, pow_zero, mul_one,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), mul_zero]
  · rw [coeff_X_mul, ← shefferPoly_X, coeff_shefferPoly, Nat.succ_sub_one]
    by_cases hk : k ≤ m
    · rw [ite_eq_left (by omega), ite_eq_left hk, expRiordanArray_def, expRiordanArray_def,
        one_mul, PowerSeries.coeff_mul_X_pow', ite_eq_left hk]
      have hL := COMB.PowerSeries.natCast_mul_coeff_pow_of_eq_X_mul_subst hφ hψeq
        (Nat.le_add_left 1 k) (by omega : k + 1 ≤ m + 1)
      rw [Nat.add_sub_add_right] at hL
      rw [map_div₀, map_div₀, map_natCast, map_natCast, map_natCast, map_natCast,
        factorial_succ, factorial_succ, Nat.cast_mul, Nat.cast_mul]
      have hm : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (factorial_ne_zero m)
      have hk' : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (factorial_ne_zero k)
      rw [Nat.succ_eq_add_one] at *
      push_cast at hL ⊢
      field_simp
      linear_combination hL
    · rw [ite_eq_right (by omega), ite_eq_right hk]

/-- **Second transfer formula, series form.** Under the hypotheses of
`COMB.shefferPoly_eq_X_mul_evalDeriv`, `pₙ = ((t π)' π⁻ⁿ⁻¹)(D) xⁿ` for all `n`. -/
theorem shefferPoly_eq_evalDeriv_derivative {π ψ : K⟦X⟧} (hπ : constantCoeff π ≠ 0)
    (hφ : constantCoeff ψ = 0) (hfφ : (PowerSeries.X * π).subst ψ = PowerSeries.X) (n : ℕ) :
    shefferPoly 1 ψ n = evalDeriv (d⁄dX (PowerSeries.X * π) * π⁻¹ ^ (n + 1)) (X ^ n) := by
  have hρ : π * π⁻¹ = 1 := PowerSeries.mul_inv_cancel π hπ
  have hd : d⁄dX (PowerSeries.X * π) = π + PowerSeries.X * d⁄dX π := by
    rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul]
    ring
  rcases n with _ | m
  · rw [shefferPoly_zero, pow_zero, zero_add, pow_one, evalDeriv_apply_one, hd]
    simp [hπ]
  rw [shefferPoly_eq_X_mul_evalDeriv hπ hφ hfφ (n := m + 1) (by omega), Nat.add_sub_cancel]
  have hX := evalDeriv_X_mul_apply (π⁻¹ ^ (m + 1)) (X ^ m)
  rw [← pow_succ' (X : K[X]) m] at hX
  have hdρ : d⁄dX (π⁻¹ ^ (m + 1)) =
      PowerSeries.C (-(m + 1 : K)) * (d⁄dX π * π⁻¹ ^ (m + 2)) := by
    rw [PowerSeries.derivative_pow, PowerSeries.derivative_inv', Nat.add_sub_cancel, map_neg,
      map_add, map_natCast, map_one]
    push_cast
    ring
  have hsplit : d⁄dX (PowerSeries.X * π) * π⁻¹ ^ (m + 1 + 1) =
      π⁻¹ ^ (m + 1) + PowerSeries.X * (d⁄dX π * π⁻¹ ^ (m + 2)) := by
    rw [hd]
    linear_combination π⁻¹ ^ (m + 1) * hρ
  rw [eq_sub_of_add_eq hX.symm, hdρ, hsplit, evalDeriv_add, LinearMap.add_apply, evalDeriv_C_mul,
    mul_comm PowerSeries.X, evalDeriv_mul (d⁄dX π * π⁻¹ ^ (m + 2)) PowerSeries.X, evalDeriv_X,
    LinearMap.comp_apply, derivative_X_pow,
    Nat.add_sub_cancel, ← smul_eq_C_mul, map_smul, LinearMap.smul_apply, neg_smul,
    sub_neg_eq_add]
  push_cast
  rfl

/-- If `T` is an invertible shift-invariant operator, its indicator has nonzero constant term. -/
theorem constantCoeff_indicator_ne_zero {T : Module.End K K[X]} (hT : T ∈ shiftInvariant K)
    (hTu : IsUnit T) : constantCoeff (indicator T) ≠ 0 := by
  intro h
  have h1 : T 1 = 0 := by rw [← COMB.evalDeriv_indicator hT, evalDeriv_apply_one, h, C_0]
  exact one_ne_zero (((Module.End.isUnit_iff T).mp hTu).injective (h1.trans (map_zero T).symm))

/-- `D P = (t π)(D)` for a shift-invariant `P` with indicator `π`. -/
theorem derivative_mul_eq_evalDeriv {P : Module.End K K[X]} (hP : P ∈ shiftInvariant K) :
    derivative * P = evalDeriv (PowerSeries.X * indicator P) := by
  rw [evalDeriv_mul, evalDeriv_X, COMB.evalDeriv_indicator hP, Module.End.mul_eq_comp]

/-- `Q = D P` is a delta operator for every invertible shift-invariant `P`.
Rota–Kahaner–Odlyzko, Proposition 4, p. 695. -/
theorem isDeltaOperator_derivative_mul {P : Module.End K K[X]} (hP : P ∈ shiftInvariant K)
    (hPu : IsUnit P) : IsDeltaOperator (derivative * P) := by
  rw [derivative_mul_eq_evalDeriv hP, isDeltaOperator_evalDeriv_iff,
    PowerSeries.coeff_one_X_mul]
  exact ⟨by simp, constantCoeff_indicator_ne_zero hP hPu⟩

/-- The inverse of an invertible shift-invariant operator `π(D)` is `π⁻¹(D)`. -/
theorem val_inv_unit_eq_evalDeriv {P : Module.End K K[X]} (hP : P ∈ shiftInvariant K)
    (hPu : IsUnit P) : (↑hPu.unit⁻¹ : Module.End K K[X]) = evalDeriv (indicator P)⁻¹ := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  have h1 : evalDeriv (indicator P) * evalDeriv (indicator P)⁻¹ = 1 := by
    rw [Module.End.mul_eq_comp, ← evalDeriv_mul,
      PowerSeries.mul_inv_cancel _ (constantCoeff_indicator_ne_zero hP hPu), evalDeriv_one]
  rwa [COMB.evalDeriv_indicator hP] at h1

omit [CharZero K] in
/-- `(t π)'(0) = π(0)`. Rota–Kahaner–Odlyzko, Proposition 4, p. 695. -/
theorem constantCoeff_derivative_X_mul (π : K⟦X⟧) :
    constantCoeff (d⁄dX (PowerSeries.X * π)) = constantCoeff π := by
  simp [Derivation.leibniz]

/-- The Pincherle derivative `Q'` of `Q = D P` is invertible for every invertible shift-invariant
operator `P`. -/
theorem isUnit_pincherle_derivative_mul {P : Module.End K K[X]} (hP : P ∈ shiftInvariant K)
    (hPu : IsUnit P) : IsUnit (pincherle (derivative * P)) := by
  have hg : constantCoeff (d⁄dX (PowerSeries.X * indicator P)) ≠ 0 := by
    rw [constantCoeff_derivative_X_mul]
    exact constantCoeff_indicator_ne_zero hP hPu
  rw [derivative_mul_eq_evalDeriv hP, pincherle_evalDeriv]
  refine ⟨⟨_, evalDeriv (d⁄dX (PowerSeries.X * indicator P))⁻¹, ?_, ?_⟩, rfl⟩ <;>
    rw [Module.End.mul_eq_comp, ← evalDeriv_mul]
  · rw [PowerSeries.mul_inv_cancel _ hg, evalDeriv_one]
  · rw [PowerSeries.inv_mul_cancel _ hg, evalDeriv_one]

/-- **First transfer formula.** Let `P` be an invertible shift-invariant operator and `(pₙ)` the
basic sequence of `Q = D P`. Then `pₙ = x P⁻ⁿ xⁿ⁻¹` for `n ≥ 1`. Rota–Kahaner–Odlyzko,
Theorem 4, formula (3), p. 695; Roman, Theorem 3.8.1(ii), p. 50; Kung–Rota–Yan,
Proposition 4.3.10(c), p. 196. -/
theorem IsBasicSequence.eq_X_mul_inv_pow {P : Module.End K K[X]} (hP : P ∈ shiftInvariant K)
    (hPu : IsUnit P) {p : ℕ → K[X]} (hp : IsBasicSequence (derivative * P) p) {n : ℕ}
    (hn : n ≠ 0) : p n = X * ((↑hPu.unit⁻¹ : Module.End K K[X]) ^ n) (X ^ (n - 1)) := by
  have hπ := constantCoeff_indicator_ne_zero hP hPu
  have hf : constantCoeff (PowerSeries.X * indicator P) = 0 := by simp
  have hf₁ : coeff 1 (PowerSeries.X * indicator P) ≠ 0 := by rwa [PowerSeries.coeff_one_X_mul]
  rw [derivative_mul_eq_evalDeriv hP] at hp
  rw [val_inv_unit_eq_evalDeriv hP hPu, ← evalDeriv_pow, hp.eq_shefferPoly hf hf₁]
  exact shefferPoly_eq_X_mul_evalDeriv hπ (PowerSeries.constantCoeff_substInvOfIsUnit _ _)
    (PowerSeries.subst_substInvOfIsUnit_right _ hf _) hn

/-- **Second transfer formula.** Let `P` be an invertible shift-invariant operator and `(pₙ)` the
basic sequence of `Q = D P`. Then `pₙ = Q' P⁻ⁿ⁻¹ xⁿ`, where `Q'` is the Pincherle derivative.
Rota–Kahaner–Odlyzko, Theorem 4, p. 695; Roman, Theorem 3.8.1(i), p. 50; Kung–Rota–Yan,
Proposition 4.3.10, p. 196. -/
theorem IsBasicSequence.eq_pincherle_mul_inv_pow {P : Module.End K K[X]}
    (hP : P ∈ shiftInvariant K) (hPu : IsUnit P) {p : ℕ → K[X]}
    (hp : IsBasicSequence (derivative * P) p) (n : ℕ) :
    p n = pincherle (derivative * P) (((↑hPu.unit⁻¹ : Module.End K K[X]) ^ (n + 1)) (X ^ n)) := by
  have hπ := constantCoeff_indicator_ne_zero hP hPu
  have hf : constantCoeff (PowerSeries.X * indicator P) = 0 := by simp
  have hf₁ : coeff 1 (PowerSeries.X * indicator P) ≠ 0 := by rwa [PowerSeries.coeff_one_X_mul]
  rw [derivative_mul_eq_evalDeriv hP] at hp ⊢
  rw [pincherle_evalDeriv, val_inv_unit_eq_evalDeriv hP hPu, ← evalDeriv_pow,
    ← LinearMap.comp_apply, ← evalDeriv_mul, hp.eq_shefferPoly hf hf₁]
  exact shefferPoly_eq_evalDeriv_derivative hπ (PowerSeries.constantCoeff_substInvOfIsUnit _ _)
    (PowerSeries.subst_substInvOfIsUnit_right _ hf _) n

/-- **Recurrence for the basic sequence.** Let `P` be an invertible shift-invariant operator and
`(pₙ)` the basic sequence of `Q = D P`. Then `pₙ₊₁ = x (Q')⁻¹ pₙ`. Rota–Kahaner–Odlyzko,
Theorem 4, p. 695; Roman, Corollary 3.7.2, p. 50; Kung–Rota–Yan, Proposition 4.3.10, p. 196. -/
theorem IsBasicSequence.succ_eq_X_mul_pincherle_inv {P : Module.End K K[X]}
    (hP : P ∈ shiftInvariant K) (hPu : IsUnit P) {p : ℕ → K[X]}
    (hp : IsBasicSequence (derivative * P) p) (n : ℕ) :
    p (n + 1) = X * (↑(isUnit_pincherle_derivative_mul hP hPu).unit⁻¹ : Module.End K K[X])
      (p n) := by
  have hπ := constantCoeff_indicator_ne_zero hP hPu
  have hg : constantCoeff (d⁄dX (PowerSeries.X * indicator P)) ≠ 0 := by
    rwa [constantCoeff_derivative_X_mul]
  have hinv : (↑(isUnit_pincherle_derivative_mul hP hPu).unit⁻¹ : Module.End K K[X]) =
      evalDeriv (d⁄dX (PowerSeries.X * indicator P))⁻¹ := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [IsUnit.unit_spec, derivative_mul_eq_evalDeriv hP, pincherle_evalDeriv,
      Module.End.mul_eq_comp, ← evalDeriv_mul, PowerSeries.mul_inv_cancel _ hg, evalDeriv_one]
  rw [hinv, hp.eq_X_mul_inv_pow hP hPu (Nat.succ_ne_zero n), hp.eq_pincherle_mul_inv_pow hP hPu,
    derivative_mul_eq_evalDeriv hP, pincherle_evalDeriv, val_inv_unit_eq_evalDeriv hP hPu,
    ← evalDeriv_pow, ← LinearMap.comp_apply, ← evalDeriv_mul, ← LinearMap.comp_apply,
    ← evalDeriv_mul, PowerSeries.inv_mul_cancel _ hg, one_mul, Nat.succ_eq_add_one,
    Nat.add_sub_cancel]

end COMB
