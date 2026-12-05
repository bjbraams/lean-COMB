/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.LagrangeInversion.GoodMatrix
public import COMB.LagrangeInversion.MultivariateExistence
import Mathlib.Data.Finsupp.Interval
import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# Multivariate Lagrange inversion (Good)

Let `R` be a commutative ring, `σ` a finite index set, and `φᵢ ∈ R⟦xⱼ : j ∈ σ⟧` power series with
unit constant coefficients. There is a unique family `f = (fᵢ)` of power series with zero
constant coefficients such that `fᵢ = xᵢ φᵢ(f)` for every `i`
(`COMB.MvPowerSeries.existsUnique_eq_X_mul_subst`), and for every power series `H`
and every multi-index `n`,
`[xⁿ] H(f) = [xⁿ] H(x) φ(x)ⁿ det (δᵢⱼ - (xⱼ / φᵢ(x)) ∂φᵢ(x)/∂xⱼ)`, where `φⁿ = ∏ᵢ φᵢ^{nᵢ}`.

The proof is a change of variables. The family `gᵢ = xᵢ / φᵢ` is the compositional inverse of
`f`, so `H = F(g)` with `F = H(f)`. For a monomial `F = xᵐ` the right side is
`[xⁿ⁻ᵐ] φⁿ⁻ᵐ det(…)`, which is `δ_{m, n}` by the constant term identity
`COMB.MvPowerSeries.coeff_prod_pow_mul_det_lagrangeGoodMatrix`; by linearity the right side is
`[xⁿ] F` for every `F`.

## Main results

* `COMB.MvPowerSeries.coeff_subst_X_mul_inv_mul`: `[xⁿ] F(g) φⁿ det(…) = [xⁿ] F`.
* `COMB.MvPowerSeries.coeff_subst_eq_coeff_mul_det`: the Lagrange–Good formula.

## References

* I. P. Goulden and D. M. Jackson, *Combinatorial Enumeration*, Theorem 1.2.9(1), p. 21.
* I. J. Good, *Generalizations to several variables of Lagrange's expansion, with applications
  to stochastic processes*, Proc. Cambridge Philos. Soc. 56 (1960), Theorem 9, p. 373, and
  Theorem 10, p. 374.
-/

public section

open Finset

namespace COMB

namespace MvPowerSeries

open _root_.MvPowerSeries

variable {σ R : Type*} [CommRing R]

/-- A product of powers of the variables is a monomial: `∏ᵢ Xᵢ^{dᵢ} = Xᵈ`. -/
theorem prod_X_pow_eq_monomial [Fintype σ] (d : σ →₀ ℕ) :
    ∏ i, (X i : MvPowerSeries σ R) ^ d i = monomial d 1 := by
  classical
  have h (s : Finset σ) :
      ∏ i ∈ s, (X i : MvPowerSeries σ R) ^ d i = monomial (∑ i ∈ s, Finsupp.single i (d i)) 1 := by
    induction s using Finset.induction_on with
    | empty => simp [monomial_zero_eq_C]
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, ih, X_pow_eq, monomial_mul_monomial, mul_one]
  rw [h, Finsupp.univ_sum_single]

variable [Fintype σ]

/-- Uniqueness for the equations `aᵢ = Xᵢ cᵢ φᵢ(a)`: two solutions with zero constant coefficients
agree. -/
theorem eq_of_eq_X_mul_mul_subst (c φ : σ → MvPowerSeries σ R) {a b : σ → MvPowerSeries σ R}
    (ha₀ : ∀ i, constantCoeff (a i) = 0) (hb₀ : ∀ i, constantCoeff (b i) = 0)
    (ha : ∀ i, a i = X i * c i * (φ i).subst a) (hb : ∀ i, b i = X i * c i * (φ i).subst b) :
    a = b := by
  have h (n : ℕ) : ∀ i, (n : ℕ∞) ≤ (a i - b i).order := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i
      rw [ha i, hb i, ← mul_sub]
      refine le_order_mul.trans' ?_
      rw [Nat.cast_add, Nat.cast_one, add_comm]
      exact add_le_add (one_le_order_iff_constCoeff_eq_zero.2 (by simp))
        (le_order_subst_sub_subst' _ ha₀ hb₀ ih)
  exact funext fun i ↦ sub_eq_zero.1 (eq_zero_of_forall_le_order fun n ↦ h n i)

variable [DecidableEq σ]

/-- **Change of variables.** Let `gᵢ = Xᵢ / φᵢ`. For every power series `F` and every multi-index
`n`, `[Xⁿ] F(g) φⁿ det (δᵢⱼ - (Xⱼ / φᵢ) ∂φᵢ/∂Xⱼ) = [Xⁿ] F`. -/
theorem coeff_subst_X_mul_inv_mul (φ : σ → MvPowerSeries σ R)
    (hφ : ∀ i, IsUnit (constantCoeff (φ i))) (F : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (F.subst (fun i ↦ X i * (φ i).invOfUnit (hφ i).unit) *
      ((∏ i, φ i ^ n i) * (lagrangeGoodMatrix φ hφ).det)) = coeff n F := by
  have hψ := mul_invOfUnit_unit φ hφ
  set ψ : σ → MvPowerSeries σ R := fun i ↦ (φ i).invOfUnit (hφ i).unit
  set g : σ → MvPowerSeries σ R := fun i ↦ X i * ψ i
  set W := (∏ i, φ i ^ n i) * (lagrangeGoodMatrix φ hφ).det
  have hg₀ (i : σ) : constantCoeff (g i) = 0 := by simp [g]
  have hgs := hasSubst_of_constantCoeff_zero hg₀
  have hgd (d : σ →₀ ℕ) : (d.prod fun s e ↦ g s ^ e) = monomial d 1 * ∏ i, ψ i ^ d i := by
    rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    simp only [g, mul_pow, prod_mul_distrib, prod_X_pow_eq_monomial]
  have hsupp (d e : σ →₀ ℕ) (h : coeff e (d.prod fun s e ↦ g s ^ e) ≠ 0) : d ≤ e := by
    rw [hgd, coeff_monomial_mul] at h
    by_contra h'
    exact h (ite_eq_right h')
  have hcoeff (d : σ →₀ ℕ) (hd : d ≤ n) :
      coeff n ((d.prod fun s e ↦ g s ^ e) * W) = if d = n then 1 else 0 := by
    have hprod : (∏ i, ψ i ^ d i) * ∏ i, φ i ^ n i = ∏ i, φ i ^ (n - d) i := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      have e : φ i ^ n i = φ i ^ (n i - d i) * φ i ^ d i := by
        rw [← pow_add, Nat.sub_add_cancel (hd i)]
      rw [Finsupp.tsub_apply, e, mul_left_comm, ← mul_pow, mul_comm (ψ i), hψ, one_pow, mul_one]
    rw [hgd, mul_assoc, coeff_monomial_mul, ite_eq_left hd, one_mul, ← mul_assoc, hprod,
      coeff_prod_pow_mul_det_lagrangeGoodMatrix]
    exact if_congr ⟨fun h ↦ le_antisymm hd (tsub_eq_zero_iff_le.1 h), fun h ↦ by
      rw [h, tsub_self]⟩ rfl rfl
  have hx (x : (σ →₀ ℕ) × (σ →₀ ℕ)) (hx : x ∈ antidiagonal n) : coeff x.1 (F.subst g) =
      ∑ d ∈ Iic n, coeff d F * coeff x.1 (d.prod fun s e ↦ g s ^ e) := by
    rw [coeff_subst hgs, finsum_eq_sum_of_support_subset (s := Iic n)]
    · simp_rw [smul_eq_mul]
    · intro d hd
      rw [Function.mem_support, smul_eq_mul] at hd
      rw [coe_Iic, Set.mem_Iic]
      exact (hsupp d x.1 (right_ne_zero_of_mul hd)).trans
        (le_self_add.trans_eq (mem_antidiagonal.1 hx))
  rw [coeff_mul, sum_congr rfl fun x hx' ↦ by rw [hx x hx']]
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, ← coeff_mul]
  rw [sum_congr rfl fun d hd ↦ by rw [hcoeff d (mem_Iic.1 hd)]]
  simp

/-- **Multivariate Lagrange inversion (Good)** (Goulden–Jackson, Theorem 1.2.9(1), p. 21).
Let `φᵢ` be power series in the variables `xⱼ`, `j ∈ σ`, with unit constant coefficients, and
let `f` be the family of power series with zero constant coefficients such that
`fᵢ = xᵢ φᵢ(f)`. Then for every power series `H` and every multi-index `n`,
`[xⁿ] H(f) = [xⁿ] H ∏ᵢ φᵢ^{nᵢ} det (δᵢⱼ - (xⱼ / φᵢ) ∂φᵢ/∂xⱼ)`. -/
theorem coeff_subst_eq_coeff_mul_det (φ : σ → MvPowerSeries σ R)
    (hφ : ∀ i, IsUnit (constantCoeff (φ i))) {f : σ → MvPowerSeries σ R}
    (hf : ∀ i, constantCoeff (f i) = 0) (hfφ : ∀ i, f i = X i * (φ i).subst f)
    (H : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (H.subst f) =
      coeff n (H * (∏ i, φ i ^ n i) * (lagrangeGoodMatrix φ hφ).det) := by
  have hψ := mul_invOfUnit_unit φ hφ
  set ψ : σ → MvPowerSeries σ R := fun i ↦ (φ i).invOfUnit (hφ i).unit
  set g : σ → MvPowerSeries σ R := fun i ↦ X i * ψ i
  have hg₀ (i : σ) : constantCoeff (g i) = 0 := by simp [g]
  have hgs := hasSubst_of_constantCoeff_zero hg₀
  have hfs := hasSubst_of_constantCoeff_zero hf
  -- The family `g` is a left inverse of `f` for substitution.
  have hfg : (fun i ↦ (f i).subst g) = X := by
    refine eq_of_eq_X_mul_mul_subst ψ φ (fun i ↦ constantCoeff_subst_eq_zero hgs hg₀ (hf i))
      (fun i ↦ constantCoeff_X i) (fun i ↦ ?_) fun i ↦ ?_
    · conv_lhs => rw [hfφ i]
      rw [subst_mul hgs, subst_X hgs, subst_comp_subst_apply hfs hgs]
    · rw [subst_self, id, mul_assoc, mul_comm (ψ i), hψ, mul_one]
  have hH : H = (H.subst f).subst g := by
    rw [subst_comp_subst_apply hfs hgs, hfg, subst_self, id]
  conv_rhs => rw [hH]
  rw [mul_assoc, coeff_subst_X_mul_inv_mul]

end MvPowerSeries

end COMB
