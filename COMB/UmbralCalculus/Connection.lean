/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.UmbralCalculus.BinomialType

/-!
# Connection constants

Let `K` be a field of characteristic `0` and `(pₙ)`, `(qₙ)` the basic sequences (equivalently,
the sequences of binomial type) of the delta operators `f(D)` and `h(D)`. Then
`pₙ = ∑ₖ cₙₖ qₖ` with `∑_{n ≥ k} cₙₖ tⁿ/n! = h(f̄(t))ᵏ / k!`, that is,
`cₙₖ = n!/k! [tⁿ] h(f̄(t))ᵏ` (synopsis item 11.8). The connection matrix `(cₙₖ)` is the
exponential Riordan array `[1, h(f̄)]`, and the statement is the umbral composition
`pₙ = cₙ(𝐪)`, where `cₙ` is the `n`-th row polynomial. The Stirling numbers of both kinds arise
from the pair `xⁿ`, `x⁽ⁿ⁾` (the Lah numbers, from the rising and falling factorials, appear as
the entries of the exponential Riordan array `[1, t/(1 - t)]`,
`COMB.expRiordanArray_one_X_mul_mk_one_eq_lahNumber`).

## Main results

* `COMB.IsBasicSequence.eq_sum_connection`: the connection-constant formula.
* `COMB.shefferPoly_eq_umbralComp`: the same identity as an umbral composition.
* `COMB.X_pow_eq_sum_stirlingSecond_smul_descPochhammer`,
  `COMB.descPochhammer_eq_sum_stirlingFirst_smul_X_pow`: the Stirling numbers of both kinds as
  connection constants between `xⁿ` and the falling factorials.

## References

* S. Roman, *The Umbral Calculus*, Academic Press, 1984, Chapter 5, §1, pp. 131–132.
* G.-C. Rota, D. Kahaner, A. Odlyzko, *On the foundations of combinatorial theory. VIII.
  Finite operator calculus*, J. Math. Anal. Appl. 42 (1973), Theorem 7, Corollary 4, p. 710.
* J. P. S. Kung, G.-C. Rota, C. H. Yan, *Combinatorics: The Rota Way*, Cambridge, 2009,
  Corollary 4.5.3, pp. 213–214.
-/

public section

open Polynomial Finset Nat
open PowerSeries (coeff constantCoeff mk exp rescale)
open scoped PowerSeries

namespace COMB

open _root_.COMB.PowerSeries

variable {K : Type*} [Field K] [CharZero K]

/-- The basic sequence of `f(D)` is the umbral composition of the row polynomials of the
connection array `[1, h(f̄)]` with the basic sequence of `h(D)`. -/
theorem shefferPoly_eq_umbralComp {φ h : K⟦X⟧} (hφ : constantCoeff φ = 0)
    (hh : constantCoeff h = 0) (hh₁ : coeff 1 h ≠ 0) :
    shefferPoly 1 φ =
      umbralComp (shefferPoly 1 (h.subst φ)) (shefferPoly 1 (h.substInvOfIsUnit hh₁.isUnit)) := by
  have hψ := PowerSeries.constantCoeff_substInvOfIsUnit h hh₁.isUnit
  have hc : constantCoeff (h.subst φ) = 0 := by rw [PowerSeries.constantCoeff_subst_eq hφ, hh]
  have h1 : ((1 : K⟦X⟧).subst (h.subst φ) : K⟦X⟧) = 1 := by
    rw [← map_one (PowerSeries.C : K →+* K⟦X⟧), PowerSeries.subst_C]
    rfl
  rw [umbralComp_shefferPoly 1 1 _ hc hψ, h1, one_mul,
    ← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hh)
      (PowerSeries.HasSubst.of_constantCoeff_zero' hφ),
    PowerSeries.subst_substInvOfIsUnit_left h hh hh₁.isUnit,
    PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' hφ)]

/-- **Connection constants.** Let `(pₙ)` and `(qₙ)` be the basic sequences of the delta operators
`f(D)` and `h(D)`. Then `pₙ = ∑ₖ cₙₖ qₖ` with `cₙₖ = n!/k! [tⁿ] h(f̄(t))ᵏ`, that is,
`∑_{n ≥ k} cₙₖ tⁿ/n! = h(f̄(t))ᵏ / k!`. Roman, Chapter 5, §1, pp. 131–132;
Rota–Kahaner–Odlyzko, Theorem 7, Corollary 4, p. 710. -/
theorem IsBasicSequence.eq_sum_connection {f h : K⟦X⟧} (hf : constantCoeff f = 0)
    (hf₁ : coeff 1 f ≠ 0) (hh : constantCoeff h = 0) (hh₁ : coeff 1 h ≠ 0) {p q : ℕ → K[X]}
    (hp : IsBasicSequence (evalDeriv f) p) (hq : IsBasicSequence (evalDeriv h) q) (n : ℕ) :
    p n = ∑ k ∈ range (n + 1),
      ((n ! : K) / k ! * coeff n ((h.subst (f.substInvOfIsUnit hf₁.isUnit)) ^ k)) • q k := by
  have hφ := PowerSeries.constantCoeff_substInvOfIsUnit f hf₁.isUnit
  rw [hp.eq_shefferPoly hf hf₁, hq.eq_shefferPoly hh hh₁, shefferPoly_eq_umbralComp hφ hh hh₁,
    umbralComp_eq_sum _ _ (N := n + 1) (Nat.lt_succ_of_le (by
      rw [shefferPoly_def]
      exact natDegree_rowPolynomial_le _ n))]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [coeff_shefferPoly, ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hk)), expRiordanArray_def,
    one_mul, map_div₀, map_natCast, map_natCast]

omit [CharZero K] in
/-- `t` is its own compositional inverse. -/
theorem substInvOfIsUnit_X (h : IsUnit (coeff 1 (PowerSeries.X : K⟦X⟧))) :
    (PowerSeries.X : K⟦X⟧).substInvOfIsUnit h = PowerSeries.X :=
  (PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X _ PowerSeries.constantCoeff_X h
    (PowerSeries.HasSubst.of_constantCoeff_zero' PowerSeries.constantCoeff_X)
    (PowerSeries.X_subst _)).symm

/-- The compositional inverse of `eᵗ - 1` is `log(1 + t)`. -/
theorem substInvOfIsUnit_exp_sub_one (h : IsUnit (coeff 1 (exp K - 1))) :
    (exp K - 1).substInvOfIsUnit h = PowerSeries.log K := by
  have hlog : (exp K - 1).subst (PowerSeries.log K) = PowerSeries.X :=
    PowerSeries.subst_eq_X_of_subst_eq_X _ PowerSeries.constantCoeff_log
      (by rw [PowerSeries.coeff_one_log]; exact isUnit_one)
      (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp))
      (PowerSeries.subst_log_exp_sub_one K)
  exact (PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X _ (by simp) h
    (PowerSeries.HasSubst.of_constantCoeff_zero' PowerSeries.constantCoeff_log) hlog).symm

omit [CharZero K] in
/-- The powers `xⁿ` are the basic sequence of `D = t(D)`. -/
theorem isBasicSequence_evalDeriv_X :
    IsBasicSequence (evalDeriv (PowerSeries.X : K⟦X⟧)) fun n ↦ (X ^ n : K[X]) := by
  rw [evalDeriv_X]
  exact isBasicSequence_X_pow

/-- The falling factorials are the basic sequence of `Δ = (eᵗ - 1)(D)`. -/
theorem isBasicSequence_evalDeriv_exp_sub_one :
    IsBasicSequence (evalDeriv (exp K - 1)) fun n ↦ descPochhammer K n := by
  rw [← taylor_one_sub_one_eq_evalDeriv]
  exact isBasicSequence_descPochhammer

/-- **Stirling numbers of the second kind as connection constants**:
`xⁿ = ∑ₖ S(n, k) x⁽ᵏ⁾` with `x⁽ᵏ⁾` the falling factorial, the connection constants of `D` and
`Δ`. Kung–Rota–Yan, p. 214; Rota–Kahaner–Odlyzko, pp. 747–749. -/
theorem X_pow_eq_sum_stirlingSecond_smul_descPochhammer (n : ℕ) :
    (X : K[X]) ^ n = ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : K) • descPochhammer K k := by
  have hX : coeff 1 (PowerSeries.X : K⟦X⟧) ≠ 0 := by simp
  have he : coeff 1 (exp K - 1) ≠ 0 := by simp
  rw [isBasicSequence_evalDeriv_X.eq_sum_connection PowerSeries.constantCoeff_X hX (by simp) he
    isBasicSequence_evalDeriv_exp_sub_one n]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [substInvOfIsUnit_X, PowerSeries.X_subst, ← expRiordanArray_one_exp_sub_one,
    expRiordanArray_def, one_mul, map_div₀, map_natCast, map_natCast]

/-- **Stirling numbers of the first kind as connection constants**:
`x⁽ⁿ⁾ = ∑ₖ (-1)ⁿ⁻ᵏ c(n, k) xᵏ`, with `c(n, k)` the unsigned Stirling numbers of the first kind,
the connection constants of `Δ` and `D`. Kung–Rota–Yan, p. 214; Rota–Kahaner–Odlyzko,
pp. 747–749. -/
theorem descPochhammer_eq_sum_stirlingFirst_smul_X_pow (n : ℕ) :
    descPochhammer K n =
      ∑ k ∈ range (n + 1), ((-1) ^ (n - k) * (Nat.stirlingFirst n k : K)) • (X : K[X]) ^ k := by
  have hX : coeff 1 (PowerSeries.X : K⟦X⟧) ≠ 0 := by simp
  have he : coeff 1 (exp K - 1) ≠ 0 := by simp
  rw [isBasicSequence_evalDeriv_exp_sub_one.eq_sum_connection (by simp) he
    PowerSeries.constantCoeff_X hX isBasicSequence_evalDeriv_X n]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hs := expRiordanArray_one_neg_rescale_log (R := K) n k
  rw [expRiordanArray_def, one_mul, map_div₀, map_natCast, map_natCast] at hs
  set L : K⟦X⟧ := -rescale (-1 : K) (PowerSeries.log K)
  have hL : PowerSeries.log K = -rescale (-1 : K) L := by
    rw [map_neg, neg_neg, PowerSeries.rescale_rescale]
    norm_num
  have hc : coeff n (PowerSeries.log K ^ k) = (-1) ^ (n + k) * coeff n (L ^ k) := by
    rw [hL, neg_pow, ← map_one (PowerSeries.C : K →+* K⟦X⟧), ← map_neg, ← map_pow,
      PowerSeries.coeff_C_mul, ← map_pow, PowerSeries.coeff_rescale, pow_add]
    ring
  have hsign : ((-1 : K) ^ (n + k)) = (-1) ^ (n - k) := by
    rw [← Nat.sub_add_cancel hkn, add_assoc, pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
      mul_one, Nat.add_sub_cancel]
  rw [substInvOfIsUnit_exp_sub_one, PowerSeries.subst_X
    (PowerSeries.HasSubst.of_constantCoeff_zero' PowerSeries.constantCoeff_log), hc, ← hs, hsign]
  rw [mul_left_comm]

end COMB
