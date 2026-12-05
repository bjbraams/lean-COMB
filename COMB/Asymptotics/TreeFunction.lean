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
import COMB.Asymptotics.LocalLimit
import COMB.LagrangeInversion.General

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

The proof combines Lagrange inversion, `n [zⁿ] y = [uⁿ⁻¹] φ(u)ⁿ`, with the local limit theorem
`COMB.tendsto_sqrt_mul_coeff_pow` for the distribution `pₖ = φₖ τᵏ / φ(τ)`. The characteristic
equation says that this distribution has mean `1`, its variance is `τ² φ''(τ) / φ(τ)`, and
`[uⁿ⁻¹] φ(u)ⁿ = φ(τ)ⁿ τ^{-(n-1)} [uⁿ⁻¹] P(u)ⁿ` with `P(u) = ∑ pₖ uᵏ`.

## Main results

* `COMB.isEquivalent_coeff_of_eq_X_mul_subst`: the singular inversion theorem.
* `COMB.isEquivalent_catalan`: `Cₙ ∼ 4ⁿ / (√π n^{3/2})`.
* `COMB.isEquivalent_pow_sub_one_div_factorial`: `nⁿ⁻¹ / n! ∼ eⁿ / (√(2π) n^{3/2})`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Theorem VI.6, pp. 404–405, with
  conditions (H1) and (H2), equations (35)–(36), pp. 402–403, and Figure VI.10, p. 406.
-/

public section

open Filter Asymptotics Real Topology
open scoped PowerSeries

namespace COMB

/-- For `x ≥ 0`, `x ^ (3 / 2) = x √x`. -/
theorem rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
  rcases hx.eq_or_lt with rfl | hx
  · rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), zero_mul]
  · rw [Real.rpow_add hx, Real.rpow_one]

/-- **Singular inversion.** Let `c : ℕ → ℝ` be the coefficients of `φ(u) = ∑ cₖ uᵏ`, with all
`cₖ ≥ 0`, `c₀ ≠ 0` and `φ` aperiodic (no `d ≥ 2` divides every `k` with `cₖ ≠ 0`). Let `0 < τ`
lie strictly inside the disc of convergence of `φ` with `τ φ'(τ) = φ(τ)`, and put
`ρ = τ / φ(τ)`. If the formal power series `y` satisfies `y(0) = 0` and `y = z φ(y)`, then `[zⁿ] y ∼ √(φ(τ) / (2 φ''(τ))) ρ⁻ⁿ / (√π n^{3/2})`. The
hypotheses force `φ` to be non-affine: for `φ = c₀ + c₁ u` the characteristic equation gives
`c₀ = 0`. -/
theorem isEquivalent_coeff_of_eq_X_mul_subst {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) (hc₀ : c 0 ≠ 0)
    (hper : ∀ d, 2 ≤ d → ∃ k, c k ≠ 0 ∧ ¬ d ∣ k)
    {τ : ℝ} (hτ : 0 < τ) (hτR : (ENNReal.ofReal τ) < (FormalMultilinearSeries.ofScalars ℝ c).radius)
    (hchar : τ * ∑' k, (k + 1) * c (k + 1) * τ ^ k = ∑' k, c k * τ ^ k)
    {y : ℝ⟦X⟧} (hy₀ : PowerSeries.constantCoeff y = 0)
    (hy : y = PowerSeries.X * (PowerSeries.mk c).subst y) :
    (fun n : ℕ => PowerSeries.coeff n y) ~[atTop] fun n : ℕ =>
      √((∑' k, c k * τ ^ k) / (2 * ∑' k, (k + 2) * (k + 1) * c (k + 2) * τ ^ k)) *
        (τ / ∑' k, c k * τ ^ k)⁻¹ ^ n / (√π * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  set A := ∑' k, c k * τ ^ k with hA
  set B := ∑' k, (k + 2) * (k + 1) * c (k + 2) * τ ^ k with hB
  set e : ℕ → ℝ := fun k => c k * τ ^ k with he
  have he0 : ∀ k, 0 ≤ e k := fun k => mul_nonneg (hc k) (pow_nonneg hτ.le k)
  -- moments of `e` from the radius of convergence
  obtain ⟨a, ha, C, -, hbound⟩ :=
    (FormalMultilinearSeries.ofScalars ℝ c).norm_mul_pow_le_mul_pow_of_lt_radius
      (r := τ.toNNReal) hτR
  have hbound' : ∀ k, e k ≤ C * a ^ k := fun k => by
    have := hbound k
    rwa [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ hτ.le,
      Real.norm_of_nonneg (hc k)] at this
  have hmom : ∀ j : ℕ, Summable fun k : ℕ => (k : ℝ) ^ j * e k := fun j =>
    ((summable_pow_mul_geometric_of_norm_lt_one j
      (by rw [Real.norm_of_nonneg ha.1.le]; exact ha.2)).mul_left C).of_nonneg_of_le
      (fun k => mul_nonneg (by positivity) (he0 k)) fun k =>
        (mul_le_mul_of_nonneg_left (hbound' k) (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ j)).trans_eq
          (by ring)
  have hes : Summable e := by simpa using hmom 0
  have hA0 : 0 < A := by
    have h1 := le_hasSum hes.hasSum 0 fun k _ => he0 k
    have h2 : 0 < c 0 := (hc 0).lt_of_ne' hc₀
    simp only [he, pow_zero, mul_one] at h1
    exact h2.trans_le h1
  have hk1 : ∑' k : ℕ, (k : ℝ) ^ 1 * e k = A := by
    rw [(hmom 1).tsum_eq_zero_add, ← hchar, ← tsum_mul_left]
    simp only [CharP.cast_eq_zero, pow_one, zero_mul, zero_add, he]
    refine tsum_congr fun k => ?_
    push_cast
    ring
  have hs2 : Summable fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * e k :=
    ((hmom 2).sub (hmom 1)).congr fun k => by ring
  have hk2 : ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * e k = τ ^ 2 * B := by
    rw [← hs2.sum_add_tsum_nat_add 2, ← tsum_mul_left]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, he]
    push_cast
    simp only [zero_mul, sub_self, mul_zero, zero_add]
    refine tsum_congr fun k => ?_
    ring
  -- the normalized weights
  set p : ℕ → ℝ := fun k => e k / A with hpdef
  have hp : ∀ k, 0 ≤ p k := fun k => div_nonneg (he0 k) hA0.le
  have hsum : HasSum p 1 := by
    have := hes.hasSum.div_const A
    rwa [show ∑' k, e k = A from rfl, div_self hA0.ne'] at this
  have hmean : HasSum (fun k : ℕ => (k : ℝ) * p k) 1 := by
    have := (hmom 1).hasSum.div_const A
    rw [hk1, div_self hA0.ne'] at this
    convert this using 1
    ext k
    simp only [hpdef, pow_one]
    ring
  have h3 : Summable fun k : ℕ => (k : ℝ) ^ 3 * p k :=
    ((hmom 3).div_const A).congr fun k => by
      simp only [hpdef]
      ring
  have hpne : ∀ k, p k ≠ 0 ↔ c k ≠ 0 := fun k => by
    simp only [hpdef, he, ne_eq, div_eq_zero_iff, hA0.ne', or_false, mul_eq_zero,
      pow_eq_zero_iff', hτ.ne', false_and, or_false]
  have hp0 : p 0 ≠ 0 := (hpne 0).2 hc₀
  have hper' : ∀ d, 2 ≤ d → ∃ k, p k ≠ 0 ∧ ¬ d ∣ k := fun d hd => by
    obtain ⟨k, hk, hdk⟩ := hper d hd
    exact ⟨k, (hpne k).2 hk, hdk⟩
  have hL := tendsto_sqrt_mul_coeff_pow hp hsum hmean h3 hp0 hper' 1
  -- the variance
  have hV : ∑' k : ℕ, ((k : ℝ) - 1) ^ 2 * p k = τ ^ 2 * B / A := by
    have h1 : ∀ k : ℕ, ((k : ℝ) - 1) ^ 2 * p k =
        ((k : ℝ) * ((k : ℝ) - 1) * e k - (k : ℝ) ^ 1 * e k + e k) / A := fun k => by
      simp only [hpdef]
      ring
    simp_rw [h1]
    rw [tsum_div_const, (hs2.sub (hmom 1)).tsum_add hes, hs2.tsum_sub (hmom 1), hk2, hk1, ← hA]
    ring
  rw [hV] at hL
  have hV0 : 0 < τ ^ 2 * B / A := by
    rw [← hV]
    have hs : Summable fun k : ℕ => ((k : ℝ) - 1) ^ 2 * p k :=
      (((hmom 2).sub ((hmom 1).mul_left 2)).add hes |>.div_const A).congr fun k => by
        simp only [hpdef]
        ring
    have := le_hasSum hs.hasSum 0 fun k _ => mul_nonneg (by positivity) (hp k)
    have hp0' : 0 < p 0 := (hp 0).lt_of_ne' hp0
    simp only [CharP.cast_eq_zero, zero_sub, even_two, Even.neg_pow, one_pow, one_mul] at this
    linarith
  have hB0 : 0 < B := by
    have := div_pos (mul_pos hV0 hA0) (pow_pos hτ 2)
    rwa [div_mul_cancel₀ _ hA0.ne', mul_div_cancel_left₀ _ (pow_pos hτ 2).ne'] at this
  -- coefficients through Lagrange inversion
  have hcoeff : ∀ m : ℕ, PowerSeries.coeff (m + 1) y =
      ((m : ℝ) + 1)⁻¹ * A ^ (m + 1) * (τ ^ m)⁻¹ *
        PowerSeries.coeff (m + 1 - 1) (PowerSeries.mk p ^ (m + 1)) := by
    intro m
    have hlag :=
      PowerSeries.coeff_pow_of_eq_X_mul_subst hy₀ hy (n := m + 1) (k := 1) le_rfl (by omega)
    rw [pow_one] at hlag
    have hmk : PowerSeries.mk p =
        PowerSeries.C A⁻¹ * PowerSeries.rescale τ (PowerSeries.mk c) := by
      ext k
      simp only [hpdef, he, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_rescale]
      ring
    rw [hmk, mul_pow, ← map_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      hlag, Rat.smul_def]
    simp only [Nat.add_sub_cancel]
    push_cast
    have hτm : τ ^ m ≠ 0 := pow_ne_zero _ hτ.ne'
    have hA' : A ≠ 0 := hA0.ne'
    field_simp
    rw [one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hA'), mul_one]
  -- the ratio
  set s := √(A / (2 * B))
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hlim : Tendsto (fun n : ℕ => τ * √π / s *
      (√(n : ℝ) * PowerSeries.coeff (n - 1) (PowerSeries.mk p ^ n))) atTop (𝓝 1) := by
    have hprod : s * √(2 * π * (τ ^ 2 * B / A)) = τ * √π := by
      rw [← Real.sqrt_mul (by positivity),
        show A / (2 * B) * (2 * π * (τ ^ 2 * B / A)) = τ ^ 2 * π by field_simp,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hτ.le]
    have hval : τ * √π / s * (√(2 * π * (τ ^ 2 * B / A)))⁻¹ = 1 := by
      have h0 : 0 < √(2 * π * (τ ^ 2 * B / A)) := Real.sqrt_pos.2 (by positivity)
      rw [← hprod]
      field_simp
    have := hL.const_mul (τ * √π / s)
    rwa [hval] at this
  refine isEquivalent_of_tendsto_one (hlim.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Pi.div_apply, hcoeff m, rpow_three_halves_eq_mul_sqrt (by positivity)]
  have hn0 : 0 < √((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hτm : τ ^ m ≠ 0 := pow_ne_zero _ hτ.ne'
  have hτ0 : τ ≠ 0 := hτ.ne'
  have h1 : τ * τ ^ m * τ⁻¹ * τ⁻¹ ^ m = 1 := by
    rw [inv_pow]
    field_simp
  push_cast
  field_simp
  linear_combination (PowerSeries.coeff m (PowerSeries.mk p ^ (m + 1)) * A * A ^ m) * h1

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
