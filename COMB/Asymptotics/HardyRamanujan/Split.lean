/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Asymptotics.HardyRamanujan.Coefficient
public import COMB.Asymptotics.HardyRamanujan.MajorArc

/-!
# Splitting the coefficient integral into major and minor arcs

Let `g(θ) = F(t + iθ) e^{n (t + iθ)}` with `F = E⁻¹` the partition generating function, so that
`p(n) = (2π)⁻¹ ∫_{-π}^{π} g`. If `n t² = π² / 6` and `n t ε² = 1`, the substitution
`θ = t ε u` and the exact major-arc formula give

`p(n) = (2π)⁻¹ (t ε √(t / 2π) e^{2 n t} ∫_{-1/ε}^{1/ε} G(t, ε, u) du +
  ∫_{-π}^{-t} g + ∫_{t}^{π} g)`,

and for `t ≤ 1/20` the two minor-arc integrals are together at most
`2π (1 + 2 e²) √(t / 2π) e^{2 n t} e^{1 - 1 / (11 t)}` in norm.

## Main results

* `COMB.card_partition_eq_major_add_minor`: the decomposition displayed above.
* `COMB.norm_minorArcs_le`: the bound on the minor arcs.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Proposition VIII.6, pp. 578–579.
-/

public section

open Complex MeasureTheory intervalIntegral
open scoped Real

namespace COMB

/-- The integrand `θ ↦ F(t + iθ) e^{n (t + iθ)}` is continuous for `t > 0`. -/
lemma continuous_inv_eulerProd_mul_cexp {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Continuous fun θ : ℝ ↦ (eulerProd (t + θ * I))⁻¹ * cexp (n * (t + θ * I)) := by
  refine continuous_iff_continuousAt.2 fun θ ↦ ContinuousAt.mul ?_ (by fun_prop)
  exact (continuousAt_inv_eulerProd (by simpa using ht)).comp
    (f := fun θ : ℝ ↦ (t + θ * I : ℂ)) (by fun_prop)

/-- **Major/minor decomposition of `p(n)`.** If `t > 0`, `ε > 0`, `n t² = π² / 6` and
`n t ε² = 1`, then `p(n) = (2π)⁻¹ (t ε √(t / 2π) e^{2 n t} ∫_{-1/ε}^{1/ε} G(t, ε, u) du +
∫_{-π}^{-t} g + ∫_{t}^{π} g)` with `g(θ) = F(t + iθ) e^{n (t + iθ)}`. -/
theorem card_partition_eq_major_add_minor {n : ℕ} {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε)
    (hnt : (n : ℝ) * t ^ 2 = π ^ 2 / 6) (hε : (n : ℝ) * t * ε ^ 2 = 1) :
    (Fintype.card n.Partition : ℂ) = (2 * (π : ℂ))⁻¹ *
      ((((t * ε : ℝ) : ℂ) * ((√(t / (2 * π)) : ℝ) : ℂ) * cexp (2 * n * t) *
          ∫ u in -ε⁻¹..ε⁻¹, majorArcIntegrand t ε u) +
        (∫ θ in -π..-t, (eulerProd (t + θ * I))⁻¹ * cexp (n * (t + θ * I))) +
        ∫ θ in t..π, (eulerProd (t + θ * I))⁻¹ * cexp (n * (t + θ * I))) := by
  set g : ℝ → ℂ := fun θ ↦ (eulerProd (t + θ * I))⁻¹ * cexp (n * (t + θ * I)) with hg
  have hgc : Continuous g := continuous_inv_eulerProd_mul_cexp ht n
  have hii (a b : ℝ) : IntervalIntegrable g volume a b := hgc.intervalIntegrable a b
  have hsplit : ∫ θ in -π..π, g θ = (∫ θ in -π..-t, g θ) + (∫ θ in -t..t, g θ) +
      ∫ θ in t..π, g θ := by
    rw [integral_add_adjacent_intervals (hii _ _) (hii _ _),
      integral_add_adjacent_intervals (hii _ _) (hii _ _)]
  have hc : t * ε ≠ 0 := (mul_pos ht hε0).ne'
  have hmajor : ∫ θ in -t..t, g θ = ((t * ε : ℝ) : ℂ) * ((√(t / (2 * π)) : ℝ) : ℂ) *
      cexp (2 * n * t) * ∫ u in -ε⁻¹..ε⁻¹, majorArcIntegrand t ε u := by
    have h1 := integral_comp_mul_left (a := -ε⁻¹) (b := ε⁻¹) g hc
    have hta : t * ε * -ε⁻¹ = -t := by field_simp
    have htb : t * ε * ε⁻¹ = t := by field_simp
    rw [hta, htb] at h1
    have h2 (u : ℝ) : g (t * ε * u) =
        ((√(t / (2 * π)) : ℝ) : ℂ) * cexp (2 * n * t) * majorArcIntegrand t ε u := by
      rw [hg, ← inv_eulerProd_mul_cexp_eq ht hnt hε u]
      push_cast
      ring_nf
    simp_rw [h2, intervalIntegral.integral_const_mul] at h1
    rw [show ∫ θ in -t..t, g θ = (t * ε) • ((t * ε)⁻¹ • ∫ θ in -t..t, g θ) by
      rw [smul_smul, mul_inv_cancel₀ hc, one_smul], ← h1, Complex.real_smul]
    push_cast
    ring
  rw [card_partition_eq_integral ht n, ← hg, hsplit, hmajor]
  ring

/-- **Minor-arc bound.** If `0 < t ≤ 1/20` and `n t² = π² / 6`, the two minor-arc integrals of
`g(θ) = F(t + iθ) e^{n (t + iθ)}` together have norm at most
`2π (1 + 2 e²) √(t / 2π) e^{2 n t} e^{1 - 1 / (11 t)}`. -/
theorem norm_minorArcs_le {n : ℕ} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 20)
    (hnt : (n : ℝ) * t ^ 2 = π ^ 2 / 6) :
    ‖(∫ θ in -π..-t, (eulerProd (t + θ * I))⁻¹ * cexp (n * (t + θ * I))) +
        ∫ θ in t..π, (eulerProd (t + θ * I))⁻¹ * cexp (n * (t + θ * I))‖ ≤
      2 * π * ((1 + 2 * Real.exp 2) * √(t / (2 * π)) * Real.exp (2 * n * t) *
        Real.exp (1 - 1 / (11 * t))) := by
  set M := (1 + 2 * Real.exp 2) * √(t / (2 * π)) * Real.exp (2 * n * t) *
    Real.exp (1 - 1 / (11 * t)) with hM
  have htπ : t < π := by linarith [Real.pi_gt_three]
  have hpt : π ^ 2 / (6 * t) = n * t := by
    field_simp
    linarith
  have hpt' : π ^ 2 / (6 * t) + n * t = 2 * n * t := by rw [hpt]; ring
  have hpoint (θ : ℝ) (h1 : t ≤ |θ|) (h2 : |θ| ≤ π) :
      ‖(eulerProd (t + θ * I))⁻¹ * cexp (n * (t + θ * I))‖ ≤ M := by
    rw [norm_mul, Complex.norm_exp]
    have hre : (n * (t + θ * I) : ℂ).re = n * t := by simp
    rw [hre]
    have hA := norm_inv_eulerProd_le_of_le_abs ht ht1 h1 h2
    have hB := norm_inv_eulerProd_ofReal_le ht (by linarith)
    calc ‖(eulerProd (t + θ * I))⁻¹‖ * Real.exp (n * t)
        ≤ (1 + 2 * Real.exp 2) * √(t / (2 * π)) * Real.exp (π ^ 2 / (6 * t)) *
            Real.exp (1 - 1 / (11 * t)) * Real.exp (n * t) := by
          gcongr
          exact hA.trans (by gcongr)
      _ = M := by
          rw [hM, ← hpt', Real.exp_add]
          ring
  have hleft : ‖∫ θ in -π..-t, (eulerProd (t + θ * I))⁻¹ * cexp (n * (t + θ * I))‖ ≤ M * π := by
    refine (norm_integral_le_of_norm_le_const (C := M) fun θ hθ ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le (by linarith)] at hθ
      exact hpoint θ (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2])
        (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.1])
    · have hM0 : 0 ≤ M := by positivity
      rw [abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) hM0
  have hright : ‖∫ θ in t..π, (eulerProd (t + θ * I))⁻¹ * cexp (n * (t + θ * I))‖ ≤ M * π := by
    refine (norm_integral_le_of_norm_le_const (C := M) fun θ hθ ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le htπ.le] at hθ
      exact hpoint θ (by rw [abs_of_pos (by linarith [hθ.1])]; exact hθ.1.le)
        (by rw [abs_of_pos (by linarith [hθ.1])]; exact hθ.2)
    · have hM0 : 0 ≤ M := by positivity
      rw [abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) hM0
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ M * π + M * π := add_le_add hleft hright
    _ = 2 * π * M := by ring

end COMB
