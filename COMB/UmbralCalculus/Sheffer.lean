/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.UmbralCalculus.BinomialType
public import COMB.Euler.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Sheffer and Appell sequences

Let `K` be a field of characteristic `0` and `Q = f(D)` a delta operator on `K[X]` with basic
sequence `(pₙ)`, and let `f̄` be the compositional inverse of `f`. A polynomial sequence `(sₙ)`
is a *Sheffer sequence* for `Q` if `∑ sₙ(x) tⁿ / n! = A(t) e^{x f̄(t)}` for some `A ∈ K⟦X⟧` with
`A(0) ≠ 0` (synopsis item 11.6). Equivalently `sₙ = S⁻¹ pₙ` for an invertible shift-invariant
operator `S = σ(D)`, and then `A = 1/σ(f̄)`. Every polynomial sequence with `Q sₙ = n sₙ₋₁` is a
Sheffer sequence for `Q`, and Sheffer sequences satisfy the Sheffer identity
`sₙ(x + y) = ∑ₖ C(n, k) sₖ(x) pₙ₋ₖ(y)`.

The Sheffer sequences for `D` are the *Appell sequences*, the polynomial sequences with
`sₙ' = n sₙ₋₁` (synopsis item 11.7). Equivalently `∑ sₙ(x) tⁿ / n! = A(t) e^{xt}` with
`A(0) ≠ 0`, or `sₙ(x) = ∑ₖ C(n, k) sₖ(0) xⁿ⁻ᵏ`. The Bernoulli polynomials, the Euler
polynomials and the probabilists' Hermite polynomials are Appell sequences, with
`A(t) = t/(eᵗ - 1)`, `A(t) = 2/(eᵗ + 1)` and `A(t) = e^{-t²/2}`. The
group of Appell sequences under umbral composition is in `COMB.UmbralCalculus.Composition`.

## Main definitions

* `COMB.IsShefferSequence Q s`: `(sₙ)` is a Sheffer sequence for `Q`.
* `COMB.IsAppell s`: `(sₙ)` is an Appell sequence.

## Main results

* `COMB.IsShefferSequence.eq_shefferPoly`: a Sheffer sequence for `f(D)` is the sequence of
  Sheffer polynomials of `(A, f̄)`.
* `COMB.isShefferSequence_iff_exists_evalDeriv`: `sₙ = σ(D)⁻¹ pₙ` with `σ(0) ≠ 0`.
* `COMB.egf_evalDeriv_inv`: the generating function of `σ(D)⁻¹ pₙ` is `σ(f̄)⁻¹ e^{x f̄}`.
* `COMB.isShefferSequence_of_apply_succ`: `Q sₙ = n sₙ₋₁` implies Sheffer.
* `COMB.IsShefferSequence.eval_add`: the Sheffer identity.
* `COMB.isAppell_iff_isShefferSequence`, `COMB.isAppell_iff_egf`, `COMB.isAppell_iff_eval`: the
  three characterizations of Appell sequences.
* `COMB.isAppell_bernoulli`, `COMB.egf_bernoulli`: the Bernoulli polynomials.
* `COMB.isAppell_euler`, `COMB.egf_euler`: the Euler polynomials.
* `COMB.isAppell_hermite`, `COMB.egf_hermite`: the Hermite polynomials.

## References

* G.-C. Rota, D. Kahaner, A. Odlyzko, *On the foundations of combinatorial theory. VIII.
  Finite operator calculus*, J. Math. Anal. Appl. 42 (1973), Section 5: p. 698, Proposition 1,
  pp. 698–699, Proposition 2, pp. 700–701, Proposition 5, p. 702, and p. 709.
* S. Roman, *The Umbral Calculus*, Academic Press, 1984: Theorems 2.3.4, p. 18, 2.3.7 and 2.3.9,
  pp. 20–21, Section 2.5, pp. 26–27, Examples 4–5, p. 30, and §§4.2.1–4.2.2, pp. 87, 93.
* J. P. S. Kung, G.-C. Rota, C. H. Yan, *Combinatorics: The Rota Way*, Cambridge, 2009,
  Theorem 4.4.1, p. 205, and p. 209.
-/

public section

open Polynomial Finset Nat
open PowerSeries (coeff constantCoeff mk exp rescale)
open scoped PowerSeries

namespace COMB

open _root_.COMB.PowerSeries

variable {K : Type*} [Field K] [CharZero K]

/-- A **Sheffer sequence** for an operator `Q`: a polynomial sequence `(sₙ)`, `deg sₙ = n`, with
`∑ sₙ(x) tⁿ / n! = A(t) e^{x ψ(t)}` for every `x`, for some `A` with `A(0) ≠ 0` and the series
`ψ` with `ψ(0) = 0` and `f(ψ) = t`, where `f` is the indicator of `Q`. For a delta operator `Q`,
`ψ = f̄` is the compositional inverse of `f`. Rota–Kahaner–Odlyzko, p. 698;
Kung–Rota–Yan, Theorem 4.4.1, p. 205. -/
def IsShefferSequence (Q : Module.End K K[X]) (s : ℕ → K[X]) : Prop :=
  (∀ n, (s n).degree = n) ∧ ∃ A ψ : K⟦X⟧, constantCoeff A ≠ 0 ∧ constantCoeff ψ = 0 ∧
    (indicator Q).subst ψ = PowerSeries.X ∧ ∀ x, egf s x = A * (rescale x (exp K)).subst ψ

/-- A Sheffer sequence has `deg sₙ = n`. Rota–Kahaner–Odlyzko, p. 698. -/
theorem IsShefferSequence.degree_eq {Q : Module.End K K[X]} {s : ℕ → K[X]}
    (hs : IsShefferSequence Q s) (n : ℕ) : (s n).degree = n :=
  hs.1 n

/-- For a delta operator `Q = f(D)`, `(sₙ)` is a Sheffer sequence for `Q` if and only if
`deg sₙ = n` and `∑ sₙ(x) tⁿ / n! = A(t) e^{x f̄(t)}` with `A(0) ≠ 0`. -/
theorem isShefferSequence_iff {Q : Module.End K K[X]} (hQ : IsDeltaOperator Q)
    {s : ℕ → K[X]} : IsShefferSequence Q s ↔ (∀ n, (s n).degree = n) ∧ ∃ A : K⟦X⟧,
      constantCoeff A ≠ 0 ∧ ∀ x, egf s x =
        A * (rescale x (exp K)).subst
          ((indicator Q).substInvOfIsUnit hQ.coeff_one_indicator_ne_zero.isUnit) := by
  refine and_congr_right fun _ ↦ ⟨fun ⟨A, ψ, hA, hφ, hfφ, h⟩ ↦ ⟨A, hA, ?_⟩,
    fun ⟨A, hA, h⟩ ↦ ⟨A, _, hA, PowerSeries.constantCoeff_substInvOfIsUnit _ _,
      PowerSeries.subst_substInvOfIsUnit_right _ hQ.constantCoeff_indicator _, h⟩⟩
  rwa [← PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X _ hQ.constantCoeff_indicator
    hQ.coeff_one_indicator_ne_zero.isUnit (PowerSeries.HasSubst.of_constantCoeff_zero' hφ) hfφ]

/-- A Sheffer sequence for `f(D)` is the sequence of Sheffer polynomials of `(A, f̄)`. -/
theorem IsShefferSequence.eq_shefferPoly {Q : Module.End K K[X]} (hQ : IsDeltaOperator Q)
    {s : ℕ → K[X]} (hs : IsShefferSequence Q s) :
    ∃ A : K⟦X⟧, constantCoeff A ≠ 0 ∧ s = shefferPoly A
      ((indicator Q).substInvOfIsUnit hQ.coeff_one_indicator_ne_zero.isUnit) := by
  obtain ⟨-, A, hA, h⟩ := (isShefferSequence_iff hQ).mp hs
  exact ⟨A, hA, eq_shefferPoly_of_egf (PowerSeries.constantCoeff_substInvOfIsUnit _ _) h⟩

/-- The Sheffer polynomials of `(A, f̄)` with `A(0) ≠ 0` form a Sheffer sequence for `f(D)`. -/
theorem isShefferSequence_shefferPoly {Q : Module.End K K[X]} (hQ : IsDeltaOperator Q)
    {A : K⟦X⟧} (hA : constantCoeff A ≠ 0) :
    IsShefferSequence Q (shefferPoly A
      ((indicator Q).substInvOfIsUnit hQ.coeff_one_indicator_ne_zero.isUnit)) := by
  have hφ := PowerSeries.constantCoeff_substInvOfIsUnit (indicator Q)
    hQ.coeff_one_indicator_ne_zero.isUnit
  refine (isShefferSequence_iff hQ).mpr ⟨fun n ↦ degree_shefferPoly hA hφ ?_ n,
    A, hA, egf_shefferPoly A hφ⟩
  rw [PowerSeries.coeff_one_substInvOfIsUnit]
  exact Units.ne_zero _

omit [CharZero K] in
/-- `(σ⁻¹)⁻¹ = σ` for a power series with `σ(0) ≠ 0`. -/
theorem PowerSeries.inv_inv {σ : K⟦X⟧} (hσ : constantCoeff σ ≠ 0) : σ⁻¹⁻¹ = σ := by
  rw [_root_.PowerSeries.inv_eq_iff_mul_eq_one (by
      rw [PowerSeries.constantCoeff_inv]; exact inv_ne_zero hσ),
    _root_.PowerSeries.mul_inv_cancel σ hσ]

omit [CharZero K] in
/-- `σ⁻¹(ψ) = σ(ψ)⁻¹` for `σ(0) ≠ 0` and `ψ(0) = 0`. -/
theorem PowerSeries.subst_inv {σ ψ : K⟦X⟧} (hσ : constantCoeff σ ≠ 0) (hφ : constantCoeff ψ = 0) :
    σ⁻¹.subst ψ = (σ.subst ψ)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by rwa [PowerSeries.constantCoeff_subst_eq hφ]),
    mul_comm, PowerSeries.subst_mul_subst_eq_one hφ (PowerSeries.mul_inv_cancel σ hσ)]

/-- **Generating function of `S⁻¹ pₙ`.** Let `(pₙ)` be the basic sequence of the delta operator
`f(D)` and `σ(0) ≠ 0`. Then `sₙ = σ(D)⁻¹ pₙ` has generating function
`∑ sₙ(x) tⁿ / n! = σ(f̄(t))⁻¹ e^{x f̄(t)}`. Rota–Kahaner–Odlyzko, Proposition 5, p. 702;
Roman, Theorem 2.3.4, p. 18. -/
theorem egf_evalDeriv_inv {f : K⟦X⟧} (hf : constantCoeff f = 0) (hf₁ : coeff 1 f ≠ 0)
    {p : ℕ → K[X]} (hp : IsBasicSequence (evalDeriv f) p) {σ : K⟦X⟧}
    (hσ : constantCoeff σ ≠ 0) (x : K) :
    egf (fun n ↦ evalDeriv σ⁻¹ (p n)) x =
      (σ.subst (f.substInvOfIsUnit hf₁.isUnit))⁻¹ *
        (rescale x (exp K)).subst (f.substInvOfIsUnit hf₁.isUnit) := by
  have hφ := PowerSeries.constantCoeff_substInvOfIsUnit f hf₁.isUnit
  rw [hp.eq_shefferPoly hf hf₁]
  simp_rw [evalDeriv_shefferPoly _ _ hφ, one_mul]
  rw [egf_shefferPoly _ hφ, PowerSeries.subst_inv hσ hφ]

/-- **Sheffer sequences as images of the basic sequence.** Let `(pₙ)` be the basic sequence of
the delta operator `Q`. A polynomial sequence `(sₙ)` is a Sheffer sequence for `Q` if and only
if `sₙ = σ(D)⁻¹ pₙ` for some `σ` with `σ(0) ≠ 0`, that is, for the invertible shift-invariant
operator `S = σ(D)`. Rota–Kahaner–Odlyzko, Proposition 1, pp. 698–699. -/
theorem isShefferSequence_iff_exists_evalDeriv {Q : Module.End K K[X]} (hQ : IsDeltaOperator Q)
    {p : ℕ → K[X]} (hp : IsBasicSequence Q p) {s : ℕ → K[X]} :
    IsShefferSequence Q s ↔
      ∃ σ : K⟦X⟧, constantCoeff σ ≠ 0 ∧ ∀ n, s n = evalDeriv σ⁻¹ (p n) := by
  have hf := hQ.constantCoeff_indicator
  have hf₁ := hQ.coeff_one_indicator_ne_zero
  set f := indicator Q
  set ψ := f.substInvOfIsUnit hf₁.isUnit
  have hφ : constantCoeff ψ = 0 := PowerSeries.constantCoeff_substInvOfIsUnit f _
  rw [← hQ.evalDeriv_indicator] at hp
  constructor
  · intro hs
    obtain ⟨A, hA, rfl⟩ := hs.eq_shefferPoly hQ
    have hAf : constantCoeff (A.subst f) ≠ 0 := by rwa [PowerSeries.constantCoeff_subst_eq hf]
    refine ⟨(A.subst f)⁻¹, by
      rw [PowerSeries.constantCoeff_inv]; exact inv_ne_zero hAf, fun n ↦ ?_⟩
    rw [PowerSeries.inv_inv hAf, hp.eq_shefferPoly hf hf₁, evalDeriv_shefferPoly _ _ hφ, one_mul,
      PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hf)
        (PowerSeries.HasSubst.of_constantCoeff_zero' hφ),
      PowerSeries.subst_substInvOfIsUnit_right f hf, PowerSeries.X_subst]
  · rintro ⟨σ, hσ, hs⟩
    have hs' : s = shefferPoly (σ.subst ψ)⁻¹ ψ := by
      funext n
      rw [hs, hp.eq_shefferPoly hf hf₁, evalDeriv_shefferPoly _ _ hφ, one_mul,
        PowerSeries.subst_inv hσ hφ]
    rw [hs']
    refine isShefferSequence_shefferPoly hQ ?_
    rw [PowerSeries.constantCoeff_inv, PowerSeries.constantCoeff_subst_eq hφ]
    exact inv_ne_zero hσ

/-- **Sheffer sequences from the lowering relation.** A polynomial sequence `(sₙ)` with
`deg sₙ = n` and `Q sₙ₊₁ = (n + 1) sₙ` for all `n`, for a delta operator `Q`, is a Sheffer
sequence for `Q`. Roman, Theorem 2.3.7, p. 20. -/
theorem isShefferSequence_of_apply_succ {Q : Module.End K K[X]} (hQ : IsDeltaOperator Q)
    {s : ℕ → K[X]} (hdeg : ∀ n, (s n).degree = n)
    (hs : ∀ n, Q (s (n + 1)) = ((n + 1 : ℕ) : K) • s n) : IsShefferSequence Q s := by
  have hf := hQ.constantCoeff_indicator
  have hf₁ := hQ.coeff_one_indicator_ne_zero
  set f := indicator Q
  set ψ := f.substInvOfIsUnit hf₁.isUnit
  have hφ : constantCoeff ψ = 0 := PowerSeries.constantCoeff_substInvOfIsUnit f _
  set A := egf s 0
  have hs0 := eq_C_of_degree_eq_zero (hdeg 0)
  have hA : constantCoeff A ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_egf, ← coeff_zero_eq_eval_zero]
    simp only [factorial_zero, Nat.cast_one, inv_one, one_mul]
    intro h
    have := hdeg 0
    rw [hs0, h, C_0, degree_zero] at this
    exact WithBot.bot_ne_coe this
  -- `s` agrees with the Sheffer polynomials `s'` of `(A, f̄)`.
  set s' := shefferPoly A ψ with hs'_def
  have hs' : ∀ n, Q (s' (n + 1)) = ((n + 1 : ℕ) : K) • s' n := fun n ↦ by
    rw [← hQ.evalDeriv_indicator, evalDeriv_shefferPoly _ _ hφ,
      PowerSeries.subst_substInvOfIsUnit_right f hf, mul_comm, shefferPoly_X_mul_succ _ hφ]
  have heval : ∀ n, (s' n).eval 0 = (s n).eval 0 := fun n ↦ by
    rw [eval_zero_shefferPoly, coeff_egf, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (factorial_ne_zero n)), one_mul]
  have hss' : s = s' := by
    funext n
    induction n with
    | zero =>
      rw [hs'_def, shefferPoly_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_egf,
        factorial_zero, Nat.cast_one, inv_one, one_mul, ← coeff_zero_eq_eval_zero]
      exact hs0
    | succ n ih =>
      have h : Q (s (n + 1) - s' (n + 1)) = 0 := by rw [map_sub, hs, hs', ih, sub_self]
      have := hQ.eq_C_of_apply_eq_zero h
      rwa [eval_sub, heval, sub_self, C_0, sub_eq_zero] at this
  rw [hss']
  exact isShefferSequence_shefferPoly hQ hA

/-- **Sheffer identity.** If `(sₙ)` is a Sheffer sequence for the delta operator `Q` with basic
sequence `(pₙ)`, then `sₙ(x + y) = ∑ₖ C(n, k) sₖ(x) pₙ₋ₖ(y)`. Rota–Kahaner–Odlyzko,
Proposition 2, pp. 700–701; Roman, Theorem 2.3.9, p. 21. -/
theorem IsShefferSequence.eval_add {Q : Module.End K K[X]} (hQ : IsDeltaOperator Q)
    {s p : ℕ → K[X]} (hs : IsShefferSequence Q s) (hp : IsBasicSequence Q p) (n : ℕ)
    (x y : K) :
    (s n).eval (x + y) =
      ∑ k ∈ range (n + 1), (n.choose k : K) * (s k).eval x * (p (n - k)).eval y := by
  obtain ⟨A, -, rfl⟩ := hs.eq_shefferPoly hQ
  have hp' := hp
  rw [← hQ.evalDeriv_indicator] at hp'
  rw [hp'.eq_shefferPoly hQ.constantCoeff_indicator hQ.coeff_one_indicator_ne_zero]
  exact eval_add_shefferPoly A (PowerSeries.constantCoeff_substInvOfIsUnit _ _) n x y

/-- A Sheffer sequence for the delta operator `Q` satisfies `Q sₙ₊₁ = (n + 1) sₙ`.
Roman, Theorem 2.3.7, p. 20. -/
theorem IsShefferSequence.apply_succ {Q : Module.End K K[X]} (hQ : IsDeltaOperator Q)
    {s : ℕ → K[X]} (hs : IsShefferSequence Q s) (n : ℕ) :
    Q (s (n + 1)) = ((n + 1 : ℕ) : K) • s n := by
  obtain ⟨A, -, rfl⟩ := hs.eq_shefferPoly hQ
  have hφ := PowerSeries.constantCoeff_substInvOfIsUnit (indicator Q)
    hQ.coeff_one_indicator_ne_zero.isUnit
  rw [← LinearMap.congr_fun hQ.evalDeriv_indicator, evalDeriv_shefferPoly _ _ hφ,
    PowerSeries.subst_substInvOfIsUnit_right _ hQ.constantCoeff_indicator, mul_comm,
    shefferPoly_X_mul_succ _ hφ]

/-! ### Appell sequences -/

/-- An **Appell sequence**: a polynomial sequence `(sₙ)`, `deg sₙ = n`, with `sₙ₊₁' = (n + 1) sₙ`
for all `n`. Roman, Section 2.5, pp. 26–27. -/
def IsAppell (s : ℕ → K[X]) : Prop :=
  (∀ n, (s n).degree = n) ∧ ∀ n, derivative (s (n + 1)) = ((n + 1 : ℕ) : K) • s n

omit [CharZero K] in
/-- An Appell sequence has `deg sₙ = n`. Roman, Section 2.5, p. 26. -/
theorem IsAppell.degree_eq {s : ℕ → K[X]} (hs : IsAppell s) (n : ℕ) : (s n).degree = n :=
  hs.1 n

omit [CharZero K] in
/-- An Appell sequence satisfies `sₙ₊₁' = (n + 1) sₙ`. Roman, Theorem 2.5.6, p. 27. -/
theorem IsAppell.derivative_succ {s : ℕ → K[X]} (hs : IsAppell s) (n : ℕ) :
    derivative (s (n + 1)) = ((n + 1 : ℕ) : K) • s n :=
  hs.2 n

omit [CharZero K] in
/-- Constructor for `COMB.IsAppell`. Roman, Theorem 2.5.6, p. 27. -/
theorem IsAppell.intro {s : ℕ → K[X]} (hdeg : ∀ n, (s n).degree = n)
    (hs : ∀ n, derivative (s (n + 1)) = ((n + 1 : ℕ) : K) • s n) : IsAppell s :=
  ⟨hdeg, hs⟩

/-- The derivative `D` is a delta operator with indicator `t`. -/
theorem isDeltaOperator_derivative : IsDeltaOperator (derivative : Module.End K K[X]) := by
  rw [← evalDeriv_X, isDeltaOperator_evalDeriv_iff]
  simp

/-- The indicator of `D` is `t`. Rota–Kahaner–Odlyzko, p. 694. -/
theorem indicator_derivative : indicator (derivative : Module.End K K[X]) = PowerSeries.X := by
  rw [← evalDeriv_X, indicator_evalDeriv]

/-- **Appell sequences are the Sheffer sequences for `D`.** Rota–Kahaner–Odlyzko, p. 709. -/
theorem isAppell_iff_isShefferSequence {s : ℕ → K[X]} :
    IsAppell s ↔ IsShefferSequence derivative s := by
  constructor
  · rintro ⟨hdeg, hs⟩
    exact isShefferSequence_of_apply_succ isDeltaOperator_derivative hdeg hs
  · intro hs
    refine ⟨hs.1, fun n ↦ ?_⟩
    exact hs.apply_succ isDeltaOperator_derivative n

/-- **Generating function of Appell sequences.** A polynomial sequence is an Appell sequence if
and only if `∑ sₙ(x) tⁿ / n! = A(t) e^{xt}` for some `A` with `A(0) ≠ 0`. Roman,
Theorem 2.5.3, p. 26. -/
theorem isAppell_iff_egf {s : ℕ → K[X]} :
    IsAppell s ↔ ∃ A : K⟦X⟧, constantCoeff A ≠ 0 ∧ ∀ x, egf s x = A * rescale x (exp K) := by
  rw [isAppell_iff_isShefferSequence]
  constructor
  · rintro ⟨-, A, ψ, hA, hψ, hfψ, h⟩
    rw [indicator_derivative,
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' hψ)] at hfψ
    subst hfψ
    exact ⟨A, hA, fun x ↦ by rw [h, PowerSeries.X_subst]⟩
  · rintro ⟨A, hA, h⟩
    have h' : ∀ x, egf s x = A * (rescale x (exp K)).subst (PowerSeries.X : K⟦X⟧) := fun x ↦ by
      rw [h, PowerSeries.X_subst]
    have hs := eq_shefferPoly_of_egf PowerSeries.constantCoeff_X h'
    refine ⟨fun n ↦ ?_, A, PowerSeries.X, hA, PowerSeries.constantCoeff_X, ?_, h'⟩
    · rw [hs]
      exact degree_shefferPoly hA PowerSeries.constantCoeff_X (by simp) n
    · rw [indicator_derivative, PowerSeries.X_subst]

/-- The generating function of the monomials: `∑ xⁿ tⁿ / n! = e^{xt}`. -/
theorem egf_X_pow (x : K) : egf (fun n ↦ (X : K[X]) ^ n) x = rescale x (exp K) := by
  ext n
  rw [coeff_egf, eval_pow, eval_X, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀,
    map_one, map_natCast, one_div, mul_comm]

/-- `e^{0 t} = 1`. -/
theorem rescale_zero_exp : rescale (0 : K) (exp K) = 1 := by
  rw [PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one]

omit [CharZero K] in
/-- The constant term of `∑ sₙ(x) tⁿ / n!` is `s₀(x)`. -/
theorem constantCoeff_egf (s : ℕ → K[X]) (x : K) : constantCoeff (egf s x) = (s 0).eval x := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_egf, factorial_zero, Nat.cast_one,
    inv_one, one_mul]

omit [CharZero K] in
/-- If `deg s₀ = 0`, then `∑ sₙ(x) tⁿ/n!` has nonzero constant term. Roman, Theorem 2.3.4,
p. 18. -/
theorem constantCoeff_egf_ne_zero {s : ℕ → K[X]} (hs : (s 0).degree = 0) (x : K) :
    constantCoeff (egf s x) ≠ 0 := by
  rw [constantCoeff_egf, eq_C_of_degree_eq_zero hs, eval_C]
  exact coeff_ne_zero_of_eq_degree hs

/-- **Binomial form of Appell sequences.** A polynomial sequence is an Appell sequence if and only
if `sₙ(x) = ∑ₖ C(n, k) sₖ(0) xⁿ⁻ᵏ` for all `n` and `x`. Kung–Rota–Yan, p. 209. -/
theorem isAppell_iff_eval {s : ℕ → K[X]} :
    IsAppell s ↔ (∀ n, (s n).degree = n) ∧ ∀ n (x : K),
      (s n).eval x = ∑ k ∈ range (n + 1), (n.choose k : K) * (s k).eval 0 * x ^ (n - k) := by
  constructor
  · intro hs
    obtain ⟨A, -, h⟩ := isAppell_iff_egf.mp hs
    have hA : A = egf s 0 := by rw [h 0, rescale_zero_exp, mul_one]
    refine ⟨hs.1, fun n x ↦ ?_⟩
    have := egf_eq_mul_iff.mp (by rw [h x, hA, egf_X_pow] : egf s x = egf s 0 *
      egf (fun n ↦ (X : K[X]) ^ n) x) n
    simpa only [eval_pow, eval_X] using this
  · rintro ⟨hdeg, h⟩
    refine isAppell_iff_egf.mpr ⟨egf s 0, constantCoeff_egf_ne_zero (hdeg 0) 0, fun x ↦ ?_⟩
    rw [← egf_X_pow]
    refine egf_eq_mul_iff.mpr fun n ↦ ?_
    simp only [h n x, eval_pow, eval_X]

/-- **Generating function of the Bernoulli polynomials**: `∑ Bₙ(x) tⁿ / n! = A(t) e^{xt}` with
`A = ∑ Bₙ tⁿ / n!` Mathlib's `bernoulliPowerSeries`, the series with `A(t) (eᵗ - 1) = t`
(`bernoulliPowerSeries_mul_exp_sub_one`), that is, `A(t) = t/(eᵗ - 1)`. Roman, §4.2.2,
p. 93. -/
theorem egf_bernoulli (x : K) :
    egf (fun n ↦ (Polynomial.bernoulli n).map (algebraMap ℚ K)) x =
      bernoulliPowerSeries K * rescale x (exp K) := by
  have hne : (exp K - 1 : K⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (coeff 1) h
    simp at this
  refine mul_right_cancel₀ hne ?_
  rw [mul_right_comm, bernoulliPowerSeries_mul_exp_sub_one, ← bernoulli_generating_function x]
  congr 1
  ext n
  rw [coeff_egf, PowerSeries.coeff_mk, map_smul, Algebra.smul_def, eval_map, ← aeval_def,
    map_div₀, map_one, map_natCast, one_div]

/-- The **Bernoulli polynomials** form an Appell sequence. Roman, Example 5, p. 30, and §4.2.2,
p. 93. -/
theorem isAppell_bernoulli :
    IsAppell fun n ↦ (Polynomial.bernoulli n).map (algebraMap ℚ K) :=
  isAppell_iff_egf.mpr ⟨_, by
    rw [bernoulliPowerSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp, egf_bernoulli⟩

/-- **Generating function of the Euler polynomials**:
`∑ Eₙ(x) tⁿ / n! = A(t) e^{xt}` with `A(t) = 2/(eᵗ + 1)`. Roman, §4.2.3, p. 100. -/
theorem egf_euler (x : K) :
    egf (fun n ↦ (COMB.Polynomial.euler n).map (algebraMap ℚ K)) x =
      2 * (exp K + 1)⁻¹ * rescale x (exp K) := by
  have hcc : PowerSeries.constantCoeff (exp K + 1 : K⟦X⟧) ≠ 0 := by
    rw [map_add, PowerSeries.constantCoeff_exp, map_one]
    norm_num
  rw [mul_right_comm, PowerSeries.eq_mul_inv_iff_mul_eq hcc,
    ← COMB.Polynomial.euler_generating_function x]
  congr 1
  ext n
  rw [coeff_egf, PowerSeries.coeff_mk, map_smul, Algebra.smul_def, eval_map, ← aeval_def,
    map_div₀, map_one, map_natCast, one_div]

/-- The **Euler polynomials** form an Appell sequence. Roman, §4.2.3, p. 100. -/
theorem isAppell_euler :
    IsAppell fun n ↦ (COMB.Polynomial.euler n).map (algebraMap ℚ K) := by
  refine isAppell_iff_egf.mpr ⟨_, ?_, egf_euler⟩
  rw [map_mul, map_ofNat, PowerSeries.constantCoeff_inv, map_add, PowerSeries.constantCoeff_exp,
    map_one]
  norm_num

/-- The probabilists' **Hermite polynomials** `Heₙ` form an Appell sequence. Roman, Example 4,
p. 30, and §4.2.1, p. 87. -/
theorem isAppell_hermite :
    IsAppell fun n ↦ (Polynomial.hermite n).map (Int.castRingHom K) := by
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [degree_map_eq_of_leadingCoeff_ne_zero _ (by simp [leadingCoeff_hermite]),
      degree_hermite]
  · rw [derivative_map, derivative_hermite_succ, nsmul_eq_mul, Polynomial.map_mul,
      Polynomial.map_natCast, ← C_eq_natCast, ← smul_eq_C_mul]

/-- **Formal generating function of the Hermite polynomials**:
`∑ Heₙ(x) tⁿ / n! = e^{-t²/2} e^{xt}`, where `e^{-t²/2}` is written as the substitution of `t²`
into `e^{-t/2}`. Roman, §4.2.1, p. 87. -/
theorem egf_hermite (x : K) :
    egf (fun n ↦ (Polynomial.hermite n).map (Int.castRingHom K)) x =
      (rescale (-(2 : K)⁻¹) (exp K)).subst (PowerSeries.X ^ 2 : K⟦X⟧) * rescale x (exp K) := by
  obtain ⟨A, -, h⟩ := isAppell_iff_egf.mp (isAppell_hermite (K := K))
  have hA : A = egf (fun n ↦ (hermite n).map (Int.castRingHom K)) 0 := by
    rw [h 0, rescale_zero_exp, mul_one]
  rw [h x, hA]
  congr 1
  have key : ∀ m : ℕ, (2 * m)! = 2 ^ m * m ! * (2 * m - 1)‼ := by
    rintro (_ | k)
    · rfl
    · have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
      have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
      have e2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [← Nat.doubleFactorial_two_mul, e2, e, h1]
  ext n
  rw [coeff_egf, PowerSeries.coeff_subst_X_pow two_ne_zero, ← coeff_zero_eq_eval_zero, coeff_map]
  split_ifs with h2
  · obtain ⟨m, rfl⟩ := h2
    have hc := coeff_hermite_explicit m 0
    rw [add_zero] at hc
    rw [hc, Nat.mul_div_cancel_left m two_pos, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_self_apply, key]
    have hm : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (factorial_ne_zero m)
    have hd : ((2 * m - 1)‼ : K) ≠ 0 := Nat.cast_ne_zero.mpr (doubleFactorial_pos _).ne'
    simp only [choose_zero_right, Nat.cast_one, mul_one, eq_intCast, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      map_div₀, map_one, map_natCast]
    field_simp
    rw [← mul_pow]
    norm_num
  · rw [coeff_hermite_of_odd_add (by rw [add_zero, Nat.odd_iff]; omega)]
    simp

end COMB
