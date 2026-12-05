/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Asymptotics.HardyRamanujan.Split
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Hardy–Ramanujan asymptotic formula

The number `p(n)` of partitions of `n` satisfies `p(n) ∼ exp (π √(2n/3)) / (4 n √3)`.

The proof is the saddle-point method. With `t = π / √(6 n)` and `ε = 1 / √(n t)`,
the coefficient formula `p(n) = (2π)⁻¹ ∫_{-π}^{π} F(t + iθ) e^{n (t + iθ)} dθ` for the partition
generating function `F = E⁻¹` splits into a major arc `|θ| ≤ t` and two minor arcs. On the major
arc the modular transformation of the Dedekind eta function turns the integrand into
`√(t / 2π) e^{2 n t} G(t, ε, u)` with `θ = t ε u`, and `∫ G du → √π` by dominated convergence.
On the minor arcs `‖F(t + iθ)‖ ≤ ‖F(t)‖ e^{1 - 1 / (11 t)}`, which is exponentially small
compared with the main term. Since `2 n t = π √(2n/3)` and
`(2π)⁻¹ · 4 n √3 · t ε √(t / 2π) = 1 / √π`, the formula follows.

The ingredients are in the files of `COMB/Asymptotics/HardyRamanujan/`:

* `GenFun`: `∑ p(n) xⁿ = (∏ (1 - x^{n+1}))⁻¹` for `‖x‖ < 1`;
* `EulerProduct`: the modular transformation of the Euler product, from
  `ModularForm.eta_comp_eq_csqrt_I_inv`;
* `Coefficient`: the coefficient formula;
* `MinorArc`: the minor-arc and real-axis bounds;
* `MajorArc`: the major-arc integrand and its limit;
* `Split`: the decomposition of the coefficient integral.

## Main results

* `COMB.isEquivalent_card_partition`: the Hardy–Ramanujan formula.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Proposition VIII.6, equation (72), p. 578.
* NIST *Handbook of Mathematical Functions*, DLMF 27.14.8, p. 646.
-/

public section

open Filter Asymptotics Real Topology

namespace COMB

/-- `(2π)⁻¹ · 4 n √3 · t ε √(t / 2π) = 1 / √π` when `n t² = π² / 6` and `n t ε² = 1`. -/
lemma hardyRamanujan_constant {n t ε : ℝ} (hn : 0 < n) (ht : 0 < t) (hε0 : 0 < ε)
    (hnt : n * t ^ 2 = π ^ 2 / 6) (hε : n * t * ε ^ 2 = 1) :
    4 * n * √3 * (t * ε) * √(t / (2 * π)) / (2 * π) = 1 / √π := by
  have hsq : (4 * n * √3 * (t * ε) * √(t / (2 * π)) / (2 * π)) ^ 2 = (1 / √π) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by positivity), div_pow, one_pow, Real.sq_sqrt Real.pi_pos.le]
    field_simp
    linear_combination (48 * n * t ^ 2) * hε + 48 * hnt
  exact (sq_eq_sq₀ (by positivity) (by positivity)).1 hsq

/-- **Hardy–Ramanujan.** The number `p(n)` of partitions of `n` satisfies
`p(n) ∼ exp (π √(2n/3)) / (4 n √3)`. -/
theorem isEquivalent_card_partition :
    (fun n : ℕ => (Fintype.card (Nat.Partition n) : ℝ)) ~[atTop]
      fun n : ℕ => exp (π * √(2 * n / 3)) / (4 * n * √3) := by
  -- the saddle point `t` and the scale `ε`
  set t : ℕ → ℝ := fun n ↦ π / √(6 * n) with ht_def
  set ε : ℕ → ℝ := fun n ↦ 1 / √(n * t n) with hε_def
  have ht0 {n : ℕ} (hn : 1 ≤ n) : 0 < t n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [ht_def]
    positivity
  have hnt {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * t n ^ 2 = π ^ 2 / 6 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [ht_def]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hε0 {n : ℕ} (hn : 1 ≤ n) : 0 < ε n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have := ht0 hn
    simp only [hε_def]
    positivity
  have hε {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * t n * ε n ^ 2 = 1 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have := ht0 hn
    simp only [hε_def]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hμ {n : ℕ} (hn : 1 ≤ n) : π * √(2 * n / 3) = 2 * n * t n := by
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := ht0 hn
    have h2 := hnt hn
    have hsq : (π * √(2 * n / 3)) ^ 2 = (2 * n * t n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linear_combination (-4 * n) * h2
    exact (sq_eq_sq₀ (by positivity) (by positivity)).1 hsq
  -- limits of `t` and `ε`
  have htlim : Tendsto t atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hs : Tendsto (fun n : ℕ ↦ √(6 * (n : ℝ))) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 6))
      exact tendsto_const_nhds.div_atTop hs
    · filter_upwards [eventually_ge_atTop 1] with n hn using ht0 hn
  have hinvt : Tendsto (fun n ↦ (t n)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp htlim
  have hεlim : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hnt' : Tendsto (fun n : ℕ ↦ (n : ℝ) * t n) atTop atTop := by
        refine (hinvt.const_mul_atTop (by positivity : (0 : ℝ) < π ^ 2 / 6)).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have := ht0 hn
        rw [← hnt hn]
        field_simp
      exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hnt')
    · filter_upwards [eventually_ge_atTop 1] with n hn using hε0 hn
  -- the normalized error term tends to zero
  set C : ℝ := 4 * √3 * (1 + 2 * Real.exp 2) * Real.exp 1 with hC
  have herr : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) * √(t n / (2 * π)) *
      Real.exp (-(1 / (11 * t n))))) atTop (𝓝 0) := by
    have hx : Tendsto (fun n ↦ 1 / (11 * t n)) atTop atTop := by
      refine (hinvt.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 11)).congr' ?_
      filter_upwards with n
      field_simp
    have hf := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hx).const_mul
      (121 * (π ^ 2 / 6))).const_mul C
    rw [mul_zero, mul_zero] at hf
    refine squeeze_zero' ?_ ?_ hf
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have := ht0 hn
      positivity
    · filter_upwards [eventually_ge_atTop 1, htlim.mono_right nhdsWithin_le_nhds
        (Iio_mem_nhds (by positivity : (0 : ℝ) < 2 * π))] with n hn htn
      have h1 := ht0 hn
      have hsq : √(t n / (2 * π)) ≤ 1 := by
        rw [Real.sqrt_le_one]
        rw [div_le_one (by positivity)]
        exact htn.le
      have hn' : (n : ℝ) = 121 * (π ^ 2 / 6) * (1 / (11 * t n)) ^ 2 := by
        rw [← hnt hn]
        field_simp
        norm_num
      simp only [Function.comp_apply]
      gcongr C * ?_
      calc (n : ℝ) * √(t n / (2 * π)) * Real.exp (-(1 / (11 * t n)))
          ≤ n * 1 * Real.exp (-(1 / (11 * t n))) := by gcongr
        _ = _ := by rw [hn']; ring
  -- the normalized coefficient
  set R : ℕ → ℂ := fun n ↦
    ((4 * n * √3 * Real.exp (-(2 * n * t n)) : ℝ) : ℂ) * (Fintype.card n.Partition : ℂ) with hR
  have hRlim : Tendsto R atTop (𝓝 1) := by
    have hmain := (tendsto_integral_majorArcIntegrand htlim hεlim).const_mul
      ((1 / √π : ℝ) : ℂ)
    have hπ : ((1 / √π : ℝ) : ℂ) * (√π : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, one_div, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
    rw [hπ] at hmain
    -- the error term
    set m : ℕ → ℂ := fun n ↦
      (∫ θ in -π..-t n, (eulerProd (t n + θ * Complex.I))⁻¹ *
          Complex.exp (n * (t n + θ * Complex.I))) +
        ∫ θ in t n..π, (eulerProd (t n + θ * Complex.I))⁻¹ *
          Complex.exp (n * (t n + θ * Complex.I)) with hm
    set c : ℕ → ℝ := fun n ↦ 4 * n * √3 * Real.exp (-(2 * n * t n)) with hc
    have hE : Tendsto (fun n ↦ ((c n / (2 * π) : ℝ) : ℂ) * m n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr
      filter_upwards [eventually_ge_atTop 1, htlim.mono_right nhdsWithin_le_nhds
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))] with n hn htn
      have h1 := ht0 hn
      have hb := norm_minorArcs_le h1 htn (hnt hn)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by simp only [hc]; positivity)]
      calc c n / (2 * π) * ‖m n‖
          ≤ c n / (2 * π) * (2 * π * ((1 + 2 * Real.exp 2) * √(t n / (2 * π)) *
              Real.exp (2 * n * t n) * Real.exp (1 - 1 / (11 * t n)))) := by
            gcongr
        _ = C * ((n : ℝ) * √(t n / (2 * π)) * Real.exp (-(1 / (11 * t n)))) := by
            simp only [hc, hC]
            rw [show (1 : ℝ) - 1 / (11 * t n) = 1 + -(1 / (11 * t n)) by ring, Real.exp_add,
              Real.exp_neg (2 * n * t n)]
            field_simp
    have hsum := hmain.add hE
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 := ht0 hn
    have h2 := hε0 hn
    have hdec := card_partition_eq_major_add_minor h1 h2 (hnt hn) (hε hn)
    simp only [hR, hm]
    rw [hdec]
    have hK := hardyRamanujan_constant (by exact_mod_cast hn) h1 h2 (hnt hn) (hε hn)
    have hKr : c n * (2 * π)⁻¹ * (t n * ε n) * √(t n / (2 * π)) * Real.exp (2 * n * t n) =
        1 / √π := by
      rw [← hK]
      simp only [hc]
      rw [Real.exp_neg]
      field_simp
    have hKc : ((c n : ℝ) : ℂ) * (2 * (π : ℂ))⁻¹ * ((t n * ε n : ℝ) : ℂ) *
        ((√(t n / (2 * π)) : ℝ) : ℂ) * ((Real.exp (2 * n * t n) : ℝ) : ℂ) =
        ((1 / √π : ℝ) : ℂ) := by
      rw [← hKr]
      push_cast
      ring
    have hexp : Complex.exp (2 * n * t n) = ((Real.exp (2 * n * t n) : ℝ) : ℂ) := by
      push_cast
      rfl
    have hc' : ((4 * n * √3 * Real.exp (-(2 * n * t n)) : ℝ) : ℂ) = ((c n : ℝ) : ℂ) := rfl
    rw [hc', hexp, show ((c n / (2 * π) : ℝ) : ℂ) = ((c n : ℝ) : ℂ) / (2 * π) by push_cast; ring]
    linear_combination (-∫ u in -(ε n)⁻¹..(ε n)⁻¹, majorArcIntegrand (t n) (ε n) u) * hKc
  -- conclusion
  refine isEquivalent_of_tendsto_one ?_
  have hre := (Complex.continuous_re.tendsto _).comp hRlim
  rw [Complex.one_re] at hre
  refine hre.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply, hR, Pi.div_apply, hμ hn]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, Real.exp_neg]
  field_simp

end COMB
