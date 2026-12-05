/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.UmbralCalculus.RowPolynomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Delta operators and basic sequences

Let `K` be a field of characteristic `0`. A *delta operator* is a shift-invariant operator `Q` on
`K[X]` such that `Q x` is a nonzero constant; equivalently `Q = f(D)` with `f(0) = 0` and
`f'(0) ≠ 0`. Every delta operator has a unique *basic sequence*: a polynomial sequence `(pₙ)`
with `deg pₙ = n`, `p₀ = 1`, `pₙ(0) = 0` for `n ≥ 1` and `Q pₙ = n pₙ₋₁`. If `Q = f(D)`, the
basic sequence is the sequence of Sheffer polynomials of `(1, f̄)`, where `f̄` is the
compositional inverse of `f`, so that `∑ pₙ(x) tⁿ / n! = e^{x f̄(t)}`. This is synopsis item 11.2
together with the generating function of item 11.3.

The examples are `D ↔ xⁿ`, `Δ = E¹ - I ↔ x^{\underline n}` (falling factorials),
`∇ = I - E⁻¹ ↔ x^{\overline n}` (rising factorials) and `log (I + D) ↔ Tₙ(x) = ∑ₖ S(n, k) xᵏ`
(Touchard polynomials). The Abel pair `D E^a ↔ x (x - a n)ⁿ⁻¹` is in
`COMB.UmbralCalculus.Abel`.

## Main definitions

* `COMB.IsDeltaOperator Q`: `Q` is shift-invariant and `Q x` is a nonzero constant.
* `COMB.IsBasicSequence Q p`: `(pₙ)` is the basic sequence of `Q`.

## Main results

* `COMB.isDeltaOperator_evalDeriv_iff`: `f(D)` is a delta operator iff `f(0) = 0`,
  `f'(0) ≠ 0`.
* `COMB.IsDeltaOperator.eq_C_of_apply_eq_zero`: the kernel of a delta operator consists of the
  constants.
* `COMB.isBasicSequence_shefferPoly`: the Sheffer polynomials of `(1, f̄)` are a basic sequence
  of `f(D)`.
* `COMB.IsDeltaOperator.existsUnique_isBasicSequence`: existence and uniqueness of basic
  sequences.
* `COMB.IsBasicSequence.egf_eq`: `∑ pₙ(x) tⁿ / n! = e^{x f̄(t)}`.
* `COMB.isBasicSequence_X_pow`, `COMB.isBasicSequence_descPochhammer`,
  `COMB.isBasicSequence_ascPochhammer`, `COMB.isBasicSequence_touchard`: the examples.

## References

* G.-C. Rota, D. Kahaner, A. Odlyzko, *On the foundations of combinatorial theory. VIII.
  Finite operator calculus*, J. Math. Anal. Appl. 42 (1973): p. 687, Propositions 1–3,
  pp. 687–689, Theorem 3, Corollaries 2 and 3, p. 693, and Section 13, pp. 742, 744, 747.
* S. Roman, *The Umbral Calculus*, Academic Press, 1984: Theorem 2.4.3 and Theorem 2.4.5,
  p. 25, Examples 2–3, p. 29, §4.1.3, pp. 63–64, and p. 100.
* J. P. S. Kung, G.-C. Rota, C. H. Yan, *Combinatorics: The Rota Way*, Cambridge, 2009,
  Lemma 4.3.2, p. 190, and Theorem 4.3.3, pp. 190–191.
-/

public section

open Polynomial Finset Nat
open PowerSeries (coeff constantCoeff mk exp rescale)
open scoped PowerSeries

namespace COMB

open _root_.COMB.PowerSeries

variable {K : Type*} [Field K] [CharZero K]

/-- A **delta operator**: a shift-invariant operator `Q` on `K[X]` with `Q x` a nonzero constant.
Rota–Kahaner–Odlyzko, p. 687. -/
def IsDeltaOperator (Q : Module.End K K[X]) : Prop :=
  Q ∈ shiftInvariant K ∧ ∃ c : K, c ≠ 0 ∧ Q X = C c

omit [CharZero K] in
/-- Unfolding lemma for `COMB.IsDeltaOperator`. Rota–Kahaner–Odlyzko, p. 687. -/
theorem isDeltaOperator_def (Q : Module.End K K[X]) :
    IsDeltaOperator Q ↔ Q ∈ shiftInvariant K ∧ ∃ c : K, c ≠ 0 ∧ Q X = C c :=
  Iff.rfl

omit [CharZero K] in
/-- A shift-invariant operator `Q` with `Q x = c` a nonzero constant is a delta operator. -/
theorem IsDeltaOperator.intro {Q : Module.End K K[X]} (hQ : Q ∈ shiftInvariant K) {c : K}
    (hc : c ≠ 0) (hX : Q X = C c) : IsDeltaOperator Q :=
  ⟨hQ, c, hc, hX⟩

omit [CharZero K] in
/-- `f(D)` applied to a constant. -/
theorem evalDeriv_C_apply (σ : K⟦X⟧) (c : K) : evalDeriv σ (C c) = C (constantCoeff σ * c) := by
  rw [evalDeriv_eq_sum σ (N := 1) (by simp), sum_range_one]
  simp [smul_eq_C_mul]

omit [CharZero K] in
/-- `f(D) x = f₁ + f₀ x`. -/
theorem evalDeriv_X_apply (σ : K⟦X⟧) :
    evalDeriv σ X = C (coeff 1 σ) + C (constantCoeff σ) * X := by
  rw [evalDeriv_eq_sum σ (N := 2) (by simp), sum_range_succ, sum_range_one]
  simp [smul_eq_C_mul, add_comm]

omit [CharZero K] in
/-- `f(D)` is a delta operator if and only if `f(0) = 0` and `f'(0) ≠ 0`. Rota–Kahaner–Odlyzko,
Theorem 3, Corollary 2, p. 693. -/
theorem isDeltaOperator_evalDeriv_iff (f : K⟦X⟧) :
    IsDeltaOperator (evalDeriv f) ↔ constantCoeff f = 0 ∧ coeff 1 f ≠ 0 := by
  rw [IsDeltaOperator, and_iff_right (evalDeriv_mem_shiftInvariant f), evalDeriv_X_apply]
  constructor
  · rintro ⟨c, hc, h⟩
    have h0 := congrArg (fun p : K[X] ↦ p.coeff 1) h
    have h1 := congrArg (fun p : K[X] ↦ p.coeff 0) h
    simp only [coeff_add, coeff_C, coeff_C_mul_X] at h0 h1
    simp at h0 h1
    exact ⟨h0, h1 ▸ hc⟩
  · rintro ⟨h0, h1⟩
    exact ⟨_, h1, by rw [h0, C_0, zero_mul, add_zero]⟩

/-- A delta operator is `f(D)` for its indicator `f`, with `f(0) = 0` and `f'(0) ≠ 0`. -/
theorem IsDeltaOperator.evalDeriv_indicator {Q : Module.End K K[X]} (hQ : IsDeltaOperator Q) :
    evalDeriv (indicator Q) = Q :=
  COMB.evalDeriv_indicator hQ.1

/-- The indicator `f` of a delta operator has `f(0) = 0`. Rota–Kahaner–Odlyzko, Theorem 3,
Corollary 2, p. 693. -/
theorem IsDeltaOperator.constantCoeff_indicator {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator Q) : constantCoeff (indicator Q) = 0 :=
  ((isDeltaOperator_evalDeriv_iff _).mp (hQ.evalDeriv_indicator.symm ▸ hQ)).1

/-- The indicator `f` of a delta operator has `f'(0) ≠ 0`. Rota–Kahaner–Odlyzko, Theorem 3,
Corollary 2, p. 693. -/
theorem IsDeltaOperator.coeff_one_indicator_ne_zero {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator Q) : coeff 1 (indicator Q) ≠ 0 :=
  ((isDeltaOperator_evalDeriv_iff _).mp (hQ.evalDeriv_indicator.symm ▸ hQ)).2

/-- The kernel of a delta operator consists of the constants: `Q r = 0` implies `r = r(0)`. -/
theorem IsDeltaOperator.eq_C_of_apply_eq_zero {Q : Module.End K K[X]} (hQ : IsDeltaOperator Q)
    {r : K[X]} (hr : Q r = 0) : r = C (r.eval 0) := by
  rw [← hQ.evalDeriv_indicator] at hr
  obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.mpr hQ.constantCoeff_indicator
  have hu0 : constantCoeff u ≠ 0 := by
    have := hQ.coeff_one_indicator_ne_zero
    rwa [hu, PowerSeries.coeff_one_X_mul] at this
  rw [hu, evalDeriv_mul, evalDeriv_X, LinearMap.comp_apply] at hr
  have hc := eq_C_of_derivative_eq_zero hr
  have hr' : r = evalDeriv u⁻¹ (evalDeriv u r) := by
    rw [← LinearMap.comp_apply, ← evalDeriv_mul, PowerSeries.inv_mul_cancel _ hu0, evalDeriv_one,
      one_apply_eq_self]
  rw [hr', hc, evalDeriv_C_apply, eval_C]

/-- The **basic sequence** of an operator `Q`: a polynomial sequence `(pₙ)` with `deg pₙ = n`,
`p₀ = 1`, `pₙ(0) = 0` for `n ≥ 1`, and `Q pₙ₊₁ = (n + 1) pₙ`. Rota–Kahaner–Odlyzko, p. 687. -/
structure IsBasicSequence (Q : Module.End K K[X]) (p : ℕ → K[X]) : Prop where
  degree_eq : ∀ n, (p n).degree = n
  zero : p 0 = 1
  eval_zero : ∀ n, n ≠ 0 → (p n).eval 0 = 0
  apply_succ : ∀ n, Q (p (n + 1)) = ((n + 1 : ℕ) : K) • p n

/-- **Existence of basic sequences.** If `f(0) = 0` and `f'(0) ≠ 0`, the Sheffer polynomials of
`(1, f̄)`, with `f̄` the compositional inverse of `f`, form the basic sequence of `f(D)`.
Rota–Kahaner–Odlyzko, Theorem 3, Corollary 3, p. 693. -/
theorem isBasicSequence_shefferPoly {f : K⟦X⟧} (hf : constantCoeff f = 0)
    (hf₁ : coeff 1 f ≠ 0) :
    IsBasicSequence (evalDeriv f) (shefferPoly 1 (f.substInvOfIsUnit hf₁.isUnit)) := by
  set φ := f.substInvOfIsUnit hf₁.isUnit
  have hφ : constantCoeff φ = 0 := PowerSeries.constantCoeff_substInvOfIsUnit f _
  have hφ₁ : coeff 1 φ ≠ 0 := by
    rw [PowerSeries.coeff_one_substInvOfIsUnit]
    exact Units.ne_zero _
  refine ⟨fun n ↦ degree_shefferPoly (by simp) hφ hφ₁ n, by simp, fun n hn ↦ ?_, fun n ↦ ?_⟩
  · rw [eval_zero_shefferPoly, PowerSeries.coeff_one, ite_eq_right hn, mul_zero]
  · rw [evalDeriv_shefferPoly _ _ hφ, PowerSeries.subst_substInvOfIsUnit_right f hf,
      one_mul, ← mul_one PowerSeries.X, shefferPoly_X_mul_succ _ hφ]

/-- **Uniqueness of basic sequences.** A delta operator has at most one basic sequence.
Rota–Kahaner–Odlyzko, Proposition 2, p. 688. -/
theorem IsDeltaOperator.isBasicSequence_unique {Q : Module.End K K[X]} (hQ : IsDeltaOperator Q)
    {p q : ℕ → K[X]} (hp : IsBasicSequence Q p) (hq : IsBasicSequence Q q) : p = q := by
  funext n
  induction n with
  | zero => rw [hp.zero, hq.zero]
  | succ n ih =>
    have h : Q (p (n + 1) - q (n + 1)) = 0 := by
      rw [map_sub, hp.apply_succ, hq.apply_succ, ih, sub_self]
    have := hQ.eq_C_of_apply_eq_zero h
    rw [eval_sub, hp.eval_zero _ n.succ_ne_zero, hq.eval_zero _ n.succ_ne_zero, sub_zero, C_0,
      sub_eq_zero] at this
    exact this

/-- **Existence and uniqueness of basic sequences.** Every delta operator has a unique basic
sequence. Rota–Kahaner–Odlyzko, Propositions 1–3, pp. 687–689. -/
theorem IsDeltaOperator.existsUnique_isBasicSequence {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator Q) : ∃! p : ℕ → K[X], IsBasicSequence Q p := by
  have h := isBasicSequence_shefferPoly hQ.constantCoeff_indicator
    hQ.coeff_one_indicator_ne_zero
  rw [hQ.evalDeriv_indicator] at h
  exact ⟨_, h, fun q hq ↦ hQ.isBasicSequence_unique hq h⟩

/-- The basic sequence of `f(D)` is the sequence of Sheffer polynomials of `(1, f̄)`. -/
theorem IsBasicSequence.eq_shefferPoly {f : K⟦X⟧} (hf : constantCoeff f = 0)
    (hf₁ : coeff 1 f ≠ 0) {p : ℕ → K[X]} (hp : IsBasicSequence (evalDeriv f) p) :
    p = shefferPoly 1 (f.substInvOfIsUnit hf₁.isUnit) :=
  ((isDeltaOperator_evalDeriv_iff f).mpr ⟨hf, hf₁⟩).isBasicSequence_unique hp
    (isBasicSequence_shefferPoly hf hf₁)

/-- **Generating function of a basic sequence.** If `(pₙ)` is the basic sequence of `f(D)`, with
`f(0) = 0` and `f'(0) ≠ 0`, then `∑ pₙ(x) tⁿ / n! = e^{x f̄(t)}` for every `x`, where `f̄` is the
compositional inverse of `f`. Rota–Kahaner–Odlyzko, Theorem 3, Corollary 3, p. 693;
Kung–Rota–Yan, Theorem 4.3.3, pp. 190–191. -/
theorem IsBasicSequence.egf_eq {f : K⟦X⟧} (hf : constantCoeff f = 0) (hf₁ : coeff 1 f ≠ 0)
    {p : ℕ → K[X]} (hp : IsBasicSequence (evalDeriv f) p) (x : K) :
    egf p x = (rescale x (exp K)).subst (f.substInvOfIsUnit hf₁.isUnit) := by
  rw [hp.eq_shefferPoly hf hf₁, egf_shefferPoly _ (PowerSeries.constantCoeff_substInvOfIsUnit f _),
    one_mul]

/-! ### Examples -/

omit [CharZero K] in
/-- The derivative `D` is a delta operator, with basic sequence `xⁿ`. -/
theorem isBasicSequence_X_pow : IsBasicSequence derivative fun n ↦ (X ^ n : K[X]) where
  degree_eq n := degree_X_pow n
  zero := pow_zero _
  eval_zero n hn := by simp [hn]
  apply_succ n := by simp [smul_eq_C_mul]

/-- The forward difference `Δ = E¹ - I` has the falling factorials `x^{\underline n}` as basic
sequence. Rota–Kahaner–Odlyzko, Section 13; Roman, Example 2, p. 29. -/
theorem isBasicSequence_descPochhammer :
    IsBasicSequence ((taylor 1 : Module.End K K[X]) - 1) fun n ↦ descPochhammer K n where
  degree_eq n := by
    rw [degree_eq_natDegree (monic_descPochhammer K n).ne_zero, descPochhammer_natDegree]
  zero := descPochhammer_zero K
  eval_zero n hn := descPochhammer_ne_zero_eval_zero K hn
  apply_succ n := by
    have : Infinite K := Infinite.of_injective _ Nat.cast_injective
    refine Polynomial.funext fun x ↦ ?_
    rw [LinearMap.sub_apply, one_apply_eq_self, eval_sub, eval_smul, smul_eq_mul, taylor_eval,
      TauCeti.descPochhammer_succ_eval_add_one,
      descPochhammer_succ_eval]
    push_cast
    ring

/-- The backward difference `∇ = I - E⁻¹` has the rising factorials `x^{\overline n}` as basic
sequence. Rota–Kahaner–Odlyzko, Section 13, p. 742; Roman, p. 100. -/
theorem isBasicSequence_ascPochhammer :
    IsBasicSequence (1 - (taylor (-1) : Module.End K K[X])) fun n ↦ ascPochhammer K n where
  degree_eq n := by
    rw [degree_eq_natDegree (monic_ascPochhammer K n).ne_zero, ascPochhammer_natDegree]
  zero := ascPochhammer_zero K
  eval_zero n hn := ascPochhammer_ne_zero_eval_zero K hn
  apply_succ n := by
    have : Infinite K := Infinite.of_injective _ Nat.cast_injective
    refine Polynomial.funext fun x ↦ ?_
    rw [LinearMap.sub_apply, one_apply_eq_self, eval_sub, eval_smul, smul_eq_mul, taylor_eval]
    have h1 := congrArg (eval x) (ascPochhammer_succ_right K n)
    have h2 := congrArg (eval (x + -1)) (ascPochhammer_succ_left K n)
    simp only [eval_mul, eval_add, eval_X, eval_natCast, eval_comp, eval_one] at h1 h2
    rw [h1, h2, neg_add_cancel_right]
    push_cast
    ring

/-- The operator `log (I + D)` has the **Touchard polynomials** `Tₙ(x) = ∑ₖ S(n, k) xᵏ` as basic
sequence, where `S(n, k)` are the Stirling numbers of the second kind. Rota–Kahaner–Odlyzko,
Section 13, p. 747; Roman, §4.1.3, pp. 63–64. -/
theorem isBasicSequence_touchard :
    IsBasicSequence (evalDeriv (PowerSeries.log K))
      fun n ↦ ∑ k ∈ range (n + 1), C (Nat.stirlingSecond n k : K) * X ^ k := by
  have hf : constantCoeff (PowerSeries.log K) = 0 := PowerSeries.constantCoeff_log
  have hf₁ : coeff 1 (PowerSeries.log K) ≠ 0 := by simp
  have hinv : (PowerSeries.log K).substInvOfIsUnit hf₁.isUnit = exp K - 1 :=
    (PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X _ hf hf₁.isUnit
      (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp))
      (PowerSeries.subst_log_exp_sub_one K)).symm
  have h := isBasicSequence_shefferPoly hf hf₁
  rw [hinv] at h
  convert h using 2 with n
  rw [shefferPoly_def, rowPolynomial_def]
  simp_rw [expRiordanArray_one_exp_sub_one]

end COMB
