/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import COMB.Asymptotics.HardyRamanujan.GenFun

/-!
# The modular transformation of the Euler product

For `Re z > 0` let `E(z) = ∏_{n ≥ 1} (1 - e^{-n z})` be Euler's product evaluated at `q = e^{-z}`;
its reciprocal is the partition generating function `∑ p(n) e^{-n z}`. The transformation
`η(-1/τ) = √(τ / i) η(τ)` of the Dedekind eta function, proved in Mathlib as
`ModularForm.eta_comp_eq_csqrt_I_inv`, becomes, under `τ = i z / (2π)`,

`E(4π² / z) = √(z / 2π) · exp (π² / (6 z) - z / 24) · E(z)`.

This is the modular input of the Hardy–Ramanujan asymptotic formula.

## Main results

* `COMB.eulerProd`: the Euler product `∏_{n ≥ 0} (1 - (e^{-z})^{n+1})`.
* `COMB.eulerProd_modular`: the modular transformation displayed above.
* `COMB.eulerProd_ne_zero`, `COMB.differentiableAt_eulerProd`: `E` is non-vanishing and
  holomorphic on `Re z > 0`.
* `COMB.hasSum_card_partition_mul_cexp`: `∑ p(n) e^{-n z} = E(z)⁻¹`.
* `COMB.inv_eulerProd_modular`: the modular transformation of `E(z)⁻¹`.
* `COMB.norm_inv_eulerProd_sub_one_le`: `‖E(z)⁻¹ - 1‖ ≤ 2 e² e^{-Re z}` for `Re z ≥ log 2`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Proposition VIII.6, equation (72), p. 578.
* F. Diamond, J. Shurman, *A First Course in Modular Forms*, Section 1.2 (the source cited by
  Mathlib's `Mathlib.NumberTheory.ModularForms.DedekindEta`).
-/

public section

open Complex ModularForm Filter Topology
open scoped Real

namespace COMB

/-- The Euler product `E(z) = ∏_{n ≥ 0} (1 - (e^{-z})^{n+1})`, the reciprocal of the partition
generating function evaluated at `q = e^{-z}`. -/
@[expose] noncomputable def eulerProd (z : ℂ) : ℂ := ∏' n : ℕ, (1 - cexp (-z) ^ (n + 1))

/-- The defining formula `E(z) = ∏_{n ≥ 0} (1 - (e^{-z})^{n+1})`. -/
lemma eulerProd_def (z : ℂ) : eulerProd z = ∏' n : ℕ, (1 - cexp (-z) ^ (n + 1)) := rfl

/-- The Dedekind eta function at `τ = i z / (2π)` is `e^{-z/24} E(z)`. -/
lemma eta_I_mul_div_two_pi (z : ℂ) :
    η (I * z / (2 * π)) = cexp (-z / 24) * eulerProd z := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : Function.Periodic.qParam 1 (I * z / (2 * π)) = cexp (-z) := by
    rw [Function.Periodic.qParam]
    congr 1
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [ModularForm.eta, eulerProd]
  congr 1
  · rw [Function.Periodic.qParam]
    congr 1
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  · simp_rw [eta_q, h1]

/-- For `Re w > 0`, `(√i)⁻¹ √(i w) = √w` with principal square roots. -/
lemma inv_sqrt_I_mul_sqrt_I_mul {w : ℂ} (hw : 0 < w.re) :
    (Complex.sqrt I)⁻¹ * Complex.sqrt (I * w) = Complex.sqrt w := by
  have harg : |w.arg| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
  have hI : Complex.sqrt I ≠ 0 := by
    simp [Complex.sqrt]
  rw [Complex.sqrt, Complex.sqrt, mul_cpow, ← Complex.sqrt, inv_mul_cancel_left₀ hI]
  · rw [Complex.sqrt]
  rw [arg_I]
  constructor <;> linarith [abs_lt.1 harg, Real.pi_pos]

/-- **Modular transformation of the Euler product.** For `Re z > 0`,
`E(4π² / z) = √(z / 2π) · exp (π² / (6 z) - z / 24) · E(z)`, where `E(z) = ∏ (1 - e^{-(n+1) z})`
and `√` is the principal square root. -/
theorem eulerProd_modular {z : ℂ} (hz : 0 < z.re) :
    eulerProd (4 * π ^ 2 / z) =
      Complex.sqrt (z / (2 * π)) * cexp (π ^ 2 / (6 * z) - z / 24) * eulerProd z := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  set τ : ℂ := I * z / (2 * π) with hτ
  have hτim : 0 < τ.im := by
    have : τ.im = z.re / (2 * π) := by
      rw [hτ, div_eq_mul_inv, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_inv]
      simp [div_eq_mul_inv, mul_comm]
    rw [this]
    positivity
  have key := eta_comp_eq_csqrt_I_inv (show τ ∈ UpperHalfPlane.upperHalfPlaneSet from hτim)
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at key
  have hS : -1 / τ = I * (4 * π ^ 2 / z) / (2 * π) := by
    rw [hτ]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [hS, eta_I_mul_div_two_pi, hτ, eta_I_mul_div_two_pi, ← mul_assoc,
    show I * z / (2 * π) = I * (z / (2 * π)) by ring,
    inv_sqrt_I_mul_sqrt_I_mul (by
      rw [div_eq_mul_inv, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_inv]
      simp only [re_mul_ofReal]
      positivity)] at key
  have hE : cexp (-(4 * π ^ 2 / z) / 24) ≠ 0 := exp_ne_zero _
  apply mul_left_cancel₀ hE
  rw [show (π : ℂ) ^ 2 / (6 * z) - z / 24 = π ^ 2 / (6 * z) + -z / 24 by ring, Complex.exp_add]
  have : cexp (-(4 * π ^ 2 / z) / 24) * cexp (π ^ 2 / (6 * z)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    field_simp
    ring
  linear_combination key - (Complex.sqrt (z / (2 * π)) * cexp (-z / 24) * eulerProd z) * this

/-- For `Re z > 0` the Euler product `E(z)` does not vanish. -/
theorem eulerProd_ne_zero {z : ℂ} (hz : 0 < z.re) : eulerProd z ≠ 0 := by
  have hτ : 0 < (I * z / (2 * π)).im := by
    rw [div_eq_mul_inv, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_inv]
    simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, ofReal_re, ofReal_im, mul_zero]
    positivity
  have h := eta_ne_zero (show I * z / (2 * π) ∈ UpperHalfPlane.upperHalfPlaneSet from hτ)
  rw [eta_I_mul_div_two_pi] at h
  exact right_ne_zero_of_mul h

/-- The norm of `e^{-z}` is `e^{-Re z}`. -/
lemma norm_cexp_neg (z : ℂ) : ‖cexp (-z)‖ = Real.exp (-z.re) := by
  rw [Complex.norm_exp, neg_re]

/-- **Partition generating function.** For `Re z > 0`,
`∑_{n ≥ 0} p(n) e^{-n z} = E(z)⁻¹`. -/
theorem hasSum_card_partition_mul_cexp {z : ℂ} (hz : 0 < z.re) :
    HasSum (fun n ↦ (Fintype.card n.Partition : ℂ) * cexp (-z) ^ n) (eulerProd z)⁻¹ := by
  refine hasSum_card_partition_mul_pow ?_
  rw [norm_cexp_neg]
  exact (Real.exp_lt_exp.2 (by linarith : -z.re < 0)).trans_eq Real.exp_zero

/-- **Modular transformation of the partition generating function.** For `Re z > 0`,
`E(z)⁻¹ = √(z / 2π) · exp (π² / (6 z) - z / 24) · E(4π² / z)⁻¹`. -/
theorem inv_eulerProd_modular {z : ℂ} (hz : 0 < z.re) :
    (eulerProd z)⁻¹ =
      Complex.sqrt (z / (2 * π)) * cexp (π ^ 2 / (6 * z) - z / 24) *
        (eulerProd (4 * π ^ 2 / z))⁻¹ := by
  have hE := eulerProd_ne_zero hz
  have hE' : eulerProd (4 * π ^ 2 / z) ≠ 0 := by
    refine eulerProd_ne_zero ?_
    rw [div_re]
    have hz0 : 0 < Complex.normSq z := Complex.normSq_pos.2 fun h ↦ by simp [h] at hz
    have : (4 * (π : ℂ) ^ 2).re = 4 * π ^ 2 := by
      rw [← ofReal_pow, ← ofReal_ofNat, ← ofReal_mul, ofReal_re]
    have : (4 * (π : ℂ) ^ 2).im = 0 := by
      rw [← ofReal_pow, ← ofReal_ofNat, ← ofReal_mul, ofReal_im]
    simp only [*, zero_mul, zero_div, add_zero]
    positivity
  rw [eulerProd_modular hz] at hE' ⊢
  have hs := left_ne_zero_of_mul (left_ne_zero_of_mul hE')
  field_simp

/-- For `Re z ≥ log 2`, `‖E(z)⁻¹ - 1‖ ≤ 2 e² e^{-Re z}`. -/
theorem norm_inv_eulerProd_sub_one_le {z : ℂ} (hz : Real.log 2 ≤ z.re) :
    ‖(eulerProd z)⁻¹ - 1‖ ≤ 2 * Real.exp 2 * Real.exp (-z.re) := by
  rw [← norm_cexp_neg]
  refine norm_inv_tprod_one_sub_pow_sub_one_le ?_
  rw [norm_cexp_neg]
  calc Real.exp (-z.re) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 (by linarith)
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-- The Euler product is complex differentiable on the right half-plane `Re z > 0`. -/
theorem differentiableAt_eulerProd {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ eulerProd z := by
  have heq : eulerProd = fun w ↦ cexp (w / 24) * η (I * w / (2 * π)) := by
    funext w
    rw [eta_I_mul_div_two_pi, ← mul_assoc, ← Complex.exp_add,
      show w / 24 + -w / 24 = 0 by ring, Complex.exp_zero, one_mul]
  have hτ : 0 < (I * z / (2 * π)).im := by
    rw [div_eq_mul_inv, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_inv]
    simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, ofReal_re, ofReal_im, mul_zero]
    positivity
  rw [heq]
  refine (Complex.differentiable_exp.differentiableAt.comp z (by fun_prop)).mul ?_
  exact (differentiableAt_eta_of_mem_upperHalfPlaneSet hτ).comp
    (f := fun w : ℂ ↦ I * w / (2 * π)) z (by fun_prop)

/-- The partition generating function `E(z)⁻¹` is continuous on `Re z > 0`. -/
theorem continuousAt_inv_eulerProd {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt (fun w ↦ (eulerProd w)⁻¹) z :=
  (differentiableAt_eulerProd hz).continuousAt.inv₀ (eulerProd_ne_zero hz)

end COMB
