/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Coefficient asymptotics of implicitly defined tree functions

Let `φ(u) = ∑ φₖ uᵏ` have nonnegative coefficients, `φ₀ ≠ 0`, and not be affine, and suppose the
characteristic equation `τ φ'(τ) = φ(τ)` has a solution `τ` with `0 < τ` strictly inside the disc
of convergence of `φ`. If `φ` is aperiodic, the formal power series `y` with `y(0) = 0` and
`y = z φ(y)` satisfies

`[zⁿ] y ∼ √(φ(τ) / (2 φ''(τ))) ρ⁻ⁿ / (√π n^{3/2})` with `ρ = τ / φ(τ)`.

The examples are the Catalan numbers, `Cₙ ∼ 4ⁿ / (√π n^{3/2})` (`φ = (1 + u)²`), and the
labelled rooted trees, `nⁿ⁻¹ / n! ∼ eⁿ / (√(2π) n^{3/2})` (`φ = eᵘ`).

Here `φ` is given by its coefficient sequence `c`, its value and derivatives at `τ` by the
corresponding series, and its radius of convergence is Mathlib's radius of
`FormalMultilinearSeries.ofScalars ℝ c`. Aperiodicity means that no `d ≥ 2` divides every `k`
with `φₖ ≠ 0`.

## Main results

* `COMB.isEquivalent_coeff_of_eq_X_mul_subst`: the singular inversion theorem.
* `COMB.isEquivalent_catalan`: `Cₙ ∼ 4ⁿ / (√π n^{3/2})`.
* `COMB.isEquivalent_pow_sub_one_div_factorial`: `nⁿ⁻¹ / n! ∼ eⁿ / (√(2π) n^{3/2})`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Theorem VI.6, pp. 404–405, with
  conditions (H1) and (H2), equations (35)–(36), pp. 402–403, and Figure VI.10, p. 406.
-/

public section

open Filter Asymptotics Real
open scoped PowerSeries

namespace COMB

/-- **Singular inversion.** Let `c : ℕ → ℝ` be the coefficients of `φ(u) = ∑ cₖ uᵏ`, with all
`cₖ ≥ 0`, `c₀ ≠ 0`, some `cₖ ≠ 0` with `k ≥ 2` (`φ` is not affine) and `φ` aperiodic (no `d ≥ 2`
divides every `k` with `cₖ ≠ 0`). Let `0 < τ` lie strictly inside the disc of convergence of `φ`
with `τ φ'(τ) = φ(τ)`, and put `ρ = τ / φ(τ)`. If the formal power series `y` satisfies
`y(0) = 0` and `y = z φ(y)`, then `[zⁿ] y ∼ √(φ(τ) / (2 φ''(τ))) ρ⁻ⁿ / (√π n^{3/2})`. -/
theorem isEquivalent_coeff_of_eq_X_mul_subst {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) (hc₀ : c 0 ≠ 0)
    (hc₂ : ∃ k, 2 ≤ k ∧ c k ≠ 0) (hper : ∀ d, 2 ≤ d → ∃ k, c k ≠ 0 ∧ ¬ d ∣ k)
    {τ : ℝ} (hτ : 0 < τ) (hτR : (ENNReal.ofReal τ) < (FormalMultilinearSeries.ofScalars ℝ c).radius)
    (hchar : τ * ∑' k, (k + 1) * c (k + 1) * τ ^ k = ∑' k, c k * τ ^ k)
    {y : ℝ⟦X⟧} (hy₀ : PowerSeries.constantCoeff y = 0)
    (hy : y = PowerSeries.X * (PowerSeries.mk c).subst y) :
    (fun n : ℕ => PowerSeries.coeff n y) ~[atTop] fun n : ℕ =>
      √((∑' k, c k * τ ^ k) / (2 * ∑' k, (k + 2) * (k + 1) * c (k + 2) * τ ^ k)) *
        (τ / ∑' k, c k * τ ^ k)⁻¹ ^ n / (√π * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  sorry

/-- For `x ≥ 0`, `x ^ (3 / 2) = x √x`. -/
theorem rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
  rcases hx.eq_or_lt with rfl | hx
  · rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), zero_mul]
  · rw [Real.rpow_add hx, Real.rpow_one]

/-- **Asymptotics of the Catalan numbers.** `Cₙ ∼ 4ⁿ / (√π n^{3/2})`. -/
theorem isEquivalent_catalan :
    (fun n : ℕ => (catalan n : ℝ)) ~[atTop] fun n : ℕ => 4 ^ n / (√π * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hcat : ∀ n : ℕ, (catalan n : ℝ) = (2 * n).factorial / (n.factorial ^ 2 * (n + 1)) := by
    intro n
    have h1 := succ_mul_catalan_eq_centralBinom n
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n two_pos)
    rw [two_mul, Nat.add_sub_cancel] at h2
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul] at h1
    rw [two_mul, ← h2, ← h1]
    have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    push_cast
    field_simp
  have h2n : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_id.const_mul_atTop' two_pos
  have hA := Stirling.factorial_isEquivalent_stirling.comp_tendsto h2n
  have hB := (Stirling.factorial_isEquivalent_stirling.pow 2).mul
    (IsEquivalent.refl (u := fun n : ℕ => ((n : ℝ) + 1)))
  have hC : (fun n : ℕ => ((n : ℝ) + 1)) ~[atTop] fun n : ℕ => (n : ℝ) := by
    refine isEquivalent_of_tendsto_one ?_
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [Pi.div_apply]
    field_simp
  have hB' := hB.trans ((IsEquivalent.refl (u := fun n : ℕ =>
    (√(2 * n * π) * (n / exp 1) ^ n) ^ 2)).mul hC)
  refine ((hA.div hB').congr_left (Eventually.of_forall fun n => (hcat n).symm)).congr_right ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt hn'.le
  have hp : (√π) ^ 2 = π := Real.sq_sqrt pi_pos.le
  have h4 : √(2 * ((2 * n : ℕ) : ℝ) * π) = 2 * √(n : ℝ) * √π := by
    rw [show 2 * ((2 * n : ℕ) : ℝ) * π = 2 ^ 2 * (n * π) by push_cast; ring, Real.sqrt_mul
      (by positivity), Real.sqrt_sq zero_le_two, Real.sqrt_mul hn'.le, mul_assoc]
  have h5 : (√(2 * n * π)) ^ 2 = 2 * n * π := Real.sq_sqrt (by positivity)
  have h6 : (((2 * n : ℕ) : ℝ) / exp 1) ^ (2 * n) = 4 ^ n * ((n / exp 1) ^ n) ^ 2 := by
    rw [pow_mul, ← pow_mul (_ / exp 1) n 2, mul_comm n 2, pow_mul (_ / exp 1) 2 n, ← mul_pow]
    congr 1
    push_cast
    ring
  have h1 : (0 : ℝ) < √n := Real.sqrt_pos.2 hn'
  have h2 : (0 : ℝ) < √π := Real.sqrt_pos.2 pi_pos
  have h3 : (0 : ℝ) < (n / exp 1) ^ n := pow_pos (div_pos hn' (exp_pos 1)) _
  simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
  rw [h4, h6, mul_pow, h5, rpow_three_halves_eq_mul_sqrt hn'.le]
  field_simp
  rw [hs, hp]

/-- **Labelled rooted trees.** The number `nⁿ⁻¹` of rooted labelled trees on `n` vertices
satisfies `nⁿ⁻¹ / n! ∼ eⁿ / (√(2π) n^{3/2})`; this follows from Stirling's formula. -/
theorem isEquivalent_pow_sub_one_div_factorial :
    (fun n : ℕ => (n : ℝ) ^ (n - 1) / n.factorial) ~[atTop]
      fun n : ℕ => exp 1 ^ n / (√(2 * π) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  refine ((IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) ^ (n - 1))).div
    Stirling.factorial_isEquivalent_stirling).congr_right ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hpow : (n : ℝ) ^ (n - 1) * n = (n : ℝ) ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
  have hs : √(2 * n * π) = √(2 * π) * √(n : ℝ) := by
    rw [show 2 * (n : ℝ) * π = 2 * π * n by ring, Real.sqrt_mul (by positivity)]
  have h1 : (0 : ℝ) < √n := Real.sqrt_pos.2 hn'
  have h2 : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have h3 : (0 : ℝ) < (n : ℝ) ^ (n - 1) := pow_pos hn' _
  simp only [Pi.div_apply]
  rw [hs, rpow_three_halves_eq_mul_sqrt hn'.le, div_pow, ← hpow]
  field_simp

end COMB
