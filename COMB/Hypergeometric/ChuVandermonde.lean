/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The Chu–Vandermonde identity and Gauss's summation theorem

For `n ∈ ℕ` and `(c)ₙ ≠ 0`, the terminating Gaussian hypergeometric series at `1` is
`₂F₁(-n, b; c; 1) = (c - b)ₙ / (c)ₙ` (Chu–Vandermonde). This is the terminating case of Gauss's
summation theorem `₂F₁(a, b; c; 1) = Γ(c) Γ(c - a - b) / (Γ(c - a) Γ(c - b))`, valid for complex
`a, b, c` with `Re (c - a - b) > 0` and `c ∉ {0, -1, -2, …}` (synopsis item 6.1).

Here `₂F₁` is Mathlib's `ordinaryHypergeometric` and `(x)ₙ` is the rising factorial
`(ascPochhammer 𝕂 n).eval x`. The terminating identity is derived from TauCeti's Chu–Vandermonde
identity with denominators cleared, `TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer`.

Gauss's theorem is proved without integrals. Writing `(x)ₙ₊₁ = n^x n! / GammaSeq x n` with
Euler's sequence `GammaSeq x n → Γ(x)` gives `(n + 1) tₙ₊₁ = O(n^Re(a + b - c))` for the
coefficients `tₙ = (a)ₙ (b)ₙ / ((c)ₙ n!)`, hence convergence at `z = 1` when
`Re (c - a - b) > 0`. A telescoping identity for the `tₙ` yields the contiguous relation
`c (c - a - b) ₂F₁(a, b; c; 1) = (c - a) (c - b) ₂F₁(a, b; c + 1; 1)`; iterating it `m` times
and letting `m → ∞`, with `₂F₁(a, b; c + m; 1) → 1` by dominated convergence, identifies the
limit of the Pochhammer quotient `(c - a)ₘ (c - b)ₘ / ((c)ₘ (c - a - b)ₘ)` as the Gamma quotient.
The coefficient recurrence `TauCeti.ordinaryHypergeometricCoefficient_add_one` is used
throughout.

## Main results

* `COMB.sum_ascPochhammer_neg_natCast_mul_div`: the terminating sum
  `∑_{k ≤ n} (-n)ₖ (b)ₖ / ((c)ₖ k!) = (c - b)ₙ / (c)ₙ` over a field of characteristic zero.
* `COMB.ordinaryHypergeometric_neg_natCast_one`: `₂F₁(-n, b; c; 1) = (c - b)ₙ / (c)ₙ`.
* `COMB.Complex.summable_norm_ordinaryHypergeometricCoefficient`: absolute convergence of
  `₂F₁(a, b; c; 1)` for `Re (c - a - b) > 0`.
* `COMB.Complex.ordinaryHypergeometric_one_contiguous`: the contiguous relation at `z = 1`.
* `COMB.Complex.tendsto_ordinaryHypergeometric_add_natCast_one`: `₂F₁(a, b; c + m; 1) → 1`.
* `COMB.Complex.ordinaryHypergeometric_one`: Gauss's summation theorem.

## References

* NIST Handbook of Mathematical Functions (DLMF), 15.4.20 and 15.4.24, p. 387.
* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., (5.92) and (5.93),
  p. 212.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, p. 97.
-/

public section

open Finset Polynomial

namespace COMB

variable {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]

/-- **Chu–Vandermonde identity**, terminating sum form. Over a field of characteristic zero, for
`n ∈ ℕ` and `(c)ₙ ≠ 0`, `∑_{k ≤ n} (-n)ₖ (b)ₖ / ((c)ₖ k!) = (c - b)ₙ / (c)ₙ`, where `(x)ₖ` is the
rising factorial. See DLMF 15.4.24, p. 387, and Graham–Knuth–Patashnik, (5.93), p. 212. -/
theorem sum_ascPochhammer_neg_natCast_mul_div (n : ℕ) (b c : 𝕂)
    (hc : (ascPochhammer 𝕂 n).eval c ≠ 0) :
    ∑ k ∈ range (n + 1), (k.factorial : 𝕂)⁻¹ * (ascPochhammer 𝕂 k).eval (-(n : 𝕂)) *
        (ascPochhammer 𝕂 k).eval b * ((ascPochhammer 𝕂 k).eval c)⁻¹ =
      (ascPochhammer 𝕂 n).eval (c - b) / (ascPochhammer 𝕂 n).eval c := by
  rw [eq_div_iff hc, Finset.sum_mul, ← TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k + (n - k) = n := by have := Finset.mem_range.1 hk; omega
  have hsplit := TauCeti.ascPochhammer_add_eval c k (n - k)
  rw [hkn] at hsplit
  have hck : (ascPochhammer 𝕂 k).eval c ≠ 0 := by
    intro h0
    exact hc (by rw [hsplit, h0, zero_mul])
  have hfac : (k.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [hsplit, TauCeti.ascPochhammer_eval_neg_natCast]
  field_simp

variable {𝔸 : Type*} [Ring 𝔸] [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]

/-- **Chu–Vandermonde identity.** Over a field `𝕂` of characteristic zero, for `n ∈ ℕ` and
`(c)ₙ ≠ 0`, the terminating Gaussian hypergeometric series satisfies
`₂F₁(-n, b; c; 1) = (c - b)ₙ / (c)ₙ`, evaluated in any topological `𝕂`-algebra.
See DLMF 15.4.24, p. 387, and Graham–Knuth–Patashnik, (5.93), p. 212. -/
theorem ordinaryHypergeometric_neg_natCast_one (n : ℕ) (b c : 𝕂)
    (hc : (ascPochhammer 𝕂 n).eval c ≠ 0) :
    ordinaryHypergeometric (-(n : 𝕂)) b c (1 : 𝔸) =
      algebraMap 𝕂 𝔸 ((ascPochhammer 𝕂 n).eval (c - b) / (ascPochhammer 𝕂 n).eval c) := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := range (n + 1))]
  · simp_rw [one_pow]
    rw [← Finset.sum_smul, sum_ascPochhammer_neg_natCast_mul_div n b c hc,
      Algebra.algebraMap_eq_smul_one]
  intro k hk
  rw [TauCeti.ascPochhammer_eval_neg_natCast, Nat.choose_eq_zero_of_lt
    (by simpa using hk), Nat.cast_zero]
  simp

namespace Complex

open _root_.Complex Filter Topology Asymptotics Nat

/-- The rising factorial as a product: `(x)ₙ = x (x + 1) ⋯ (x + n - 1)`. -/
theorem ascPochhammer_eval_eq_prod_range (n : ℕ) (x : ℂ) :
    (ascPochhammer ℂ n).eval x = ∏ j ∈ range n, (x + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

/-- For `n ≠ 0`, the rising factorial `(x)ₙ₊₁` in terms of Euler's sequence
`GammaSeq x n = n^x n! / (x)ₙ₊₁`: `(x)ₙ₊₁ = n^x n! / GammaSeq x n`. With the convention
`y / 0 = 0` this holds for all `x`, including the nonpositive integers. -/
theorem ascPochhammer_eval_succ_eq_div_GammaSeq (x : ℂ) {n : ℕ} (hn : n ≠ 0) :
    (ascPochhammer ℂ (n + 1)).eval x = (n : ℂ) ^ x * n ! / GammaSeq x n := by
  have h : (n : ℂ) ^ x * n ! ≠ 0 :=
    mul_ne_zero (by simp [cpow_eq_zero_iff, hn]) (by exact_mod_cast n.factorial_ne_zero)
  rw [GammaSeq, ← ascPochhammer_eval_eq_prod_range, div_div_cancel₀ h]

/-- The reciprocals of Euler's sequence converge to `1 / Γ(s)` for every complex `s`, including
the poles of `Γ`, where both sides vanish (eventually, for the sequence). -/
theorem tendsto_inv_GammaSeq (s : ℂ) :
    Tendsto (fun n ↦ (GammaSeq s n)⁻¹) atTop (𝓝 (Gamma s)⁻¹) := by
  by_cases h : Gamma s = 0
  · obtain ⟨m, rfl⟩ := (Gamma_eq_zero_iff s).1 h
    rw [h, inv_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [GammaSeq, Finset.prod_eq_zero (i := m) (by simp; omega) (by simp), div_zero, inv_zero]
  · exact (GammaSeq_tendsto_Gamma s).inv₀ h

/-- The Gamma-sequence form of the hypergeometric coefficients
`tₙ = (a)ₙ (b)ₙ / ((c)ₙ n!)`: for `n ≠ 0`,
`(n + 1) tₙ₊₁ = n^(a + b - c) GammaSeq c n / (GammaSeq a n GammaSeq b n)`. -/
theorem natCast_add_one_mul_ordinaryHypergeometricCoefficient_add_one (a b c : ℂ) {n : ℕ}
    (hn : n ≠ 0) :
    ((n : ℂ) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      (n : ℂ) ^ (a + b - c) *
        (GammaSeq c n * (GammaSeq a n)⁻¹ * (GammaSeq b n)⁻¹) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hc : (n : ℂ) ^ c ≠ 0 := by simp [cpow_eq_zero_iff, hn]
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_succ_eq_div_GammaSeq _ hn,
    cpow_sub _ _ hn', cpow_add _ _ hn', factorial_succ, Nat.cast_mul, Nat.cast_succ, div_eq_mul_inv,
    mul_inv, inv_inv]
  field_simp

/-- Coefficient asymptotics of `₂F₁`: `(n + 1) tₙ₊₁ = O(n^Re(a + b - c))`, where
`tₙ = (a)ₙ (b)ₙ / ((c)ₙ n!)`. -/
theorem isBigO_ordinaryHypergeometricCoefficient (a b c : ℂ) :
    (fun n : ℕ ↦ ((n : ℂ) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (a + b - c).re := by
  have hq := (((GammaSeq_tendsto_Gamma c).mul (tendsto_inv_GammaSeq a)).mul
    (tendsto_inv_GammaSeq b)).isBigO_one ℝ
  have hp : (fun n : ℕ ↦ (n : ℂ) ^ (a + b - c)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (a + b - c).re := by
    refine isBigO_iff.2 ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [norm_natCast_cpow_of_pos hn, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _), one_mul]
  refine (hp.mul hq).congr' ?_ (EventuallyEq.of_eq (funext fun n ↦ mul_one _))
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [natCast_add_one_mul_ordinaryHypergeometricCoefficient_add_one a b c hn]

/-- The hypergeometric series `∑ₙ (a)ₙ (b)ₙ / ((c)ₙ n!)` converges absolutely when
`Re (c - a - b) > 0`. -/
theorem summable_norm_ordinaryHypergeometricCoefficient {a b c : ℂ} (habc : 0 < (c - a - b).re) :
    Summable fun n ↦ ‖ordinaryHypergeometricCoefficient a b c n‖ := by
  refine (summable_nat_add_iff 1).1 ?_
  have hinv : (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ) := by
    refine isBigO_iff.2 ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_neg_one, norm_inv, Real.norm_eq_abs, abs_inv, abs_of_pos hn', one_mul]
    refine inv_anti₀ hn' ?_
    rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have h : (fun n ↦ ordinaryHypergeometricCoefficient a b c (n + 1)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((a + b - c).re - 1) := by
    refine (hinv.mul (isBigO_ordinaryHypergeometricCoefficient a b c)).congr'
      (EventuallyEq.of_eq (funext fun n ↦ ?_)) ?_
    · rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast n.succ_ne_zero), one_mul]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [← Real.rpow_add (by exact_mod_cast hn)]
      ring_nf
  refine summable_of_isBigO_nat (Real.summable_nat_rpow.2 ?_) h.norm_left
  have : (a + b - c).re = -(c - a - b).re := by simp only [sub_re, add_re]; ring
  linarith

/-- If `Re (c - a - b) > 0`, then `n (a)ₙ (b)ₙ / ((c)ₙ n!) → 0`. -/
theorem tendsto_natCast_mul_ordinaryHypergeometricCoefficient {a b c : ℂ}
    (habc : 0 < (c - a - b).re) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) * ordinaryHypergeometricCoefficient a b c n) atTop (𝓝 0) := by
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  have : (a + b - c).re = -(c - a - b).re := by simp only [sub_re, add_re]; ring
  have h := (tendsto_rpow_neg_atTop habc).comp tendsto_natCast_atTop_atTop
  rw [← this] at h
  simpa only [Nat.cast_succ] using (isBigO_ordinaryHypergeometricCoefficient a b c).trans_tendsto h

/-- If `Re (c - a - b) > 0`, the series `∑ₙ (a)ₙ (b)ₙ / ((c)ₙ n!)` sums to `₂F₁(a, b; c; 1)`. -/
theorem hasSum_ordinaryHypergeometricCoefficient {a b c : ℂ} (habc : 0 < (c - a - b).re) :
    HasSum (ordinaryHypergeometricCoefficient a b c) (ordinaryHypergeometric a b c (1 : ℂ)) := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  simp only [one_pow, smul_eq_mul, mul_one]
  exact (summable_norm_ordinaryHypergeometricCoefficient habc).of_norm.hasSum

/-- If `c` is not a nonpositive integer, then `(c)ₙ ≠ 0`. -/
theorem ascPochhammer_eval_ne_zero {c : ℂ} (hc : ∀ m : ℕ, c ≠ -m) (n : ℕ) :
    (ascPochhammer ℂ n).eval c ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, -, hk⟩
  exact hc k (by rw [hk, neg_neg])

/-- The termwise form of the contiguous relation at `z = 1`: with `tₙ(c)` the coefficients of
`₂F₁(a, b; c; ·)` and `c` not a nonpositive integer,
`c (c - a - b) tₙ(c) - (c - a) (c - b) tₙ(c + 1) = c (n tₙ(c) - (n + 1) tₙ₊₁(c))`. -/
theorem ordinaryHypergeometricCoefficient_contiguous (a b c : ℂ) (hc : ∀ m : ℕ, c ≠ -m) (n : ℕ) :
    c * (c - a - b) * ordinaryHypergeometricCoefficient a b c n -
        (c - a) * (c - b) * ordinaryHypergeometricCoefficient a b (c + 1) n =
      c * ((n : ℂ) * ordinaryHypergeometricCoefficient a b c n -
        ((n + 1 : ℕ) : ℂ) * ordinaryHypergeometricCoefficient a b c (n + 1)) := by
  have hP := ascPochhammer_eval_ne_zero hc n
  have hcn : c + n ≠ 0 := fun h ↦ hc n (eq_neg_of_add_eq_zero_left h)
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hrel : c * (ascPochhammer ℂ n).eval (c + 1) = (ascPochhammer ℂ n).eval c * (c + n) := by
    rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left]
    simp [Polynomial.eval_comp]
  have hP' : (ascPochhammer ℂ n).eval (c + 1) = (ascPochhammer ℂ n).eval c * (c + n) / c := by
    rw [eq_div_iff hc0, mul_comm, hrel]
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [TauCeti.ordinaryHypergeometricCoefficient_add_one]
  simp only [ordinaryHypergeometricCoefficient, hP', Nat.cast_succ]
  field_simp
  ring

/-- **Contiguous relation at `z = 1`.** If `Re (c - a - b) > 0` and `c` is not a nonpositive
integer, then `c (c - a - b) ₂F₁(a, b; c; 1) = (c - a) (c - b) ₂F₁(a, b; c + 1; 1)`. -/
theorem ordinaryHypergeometric_one_contiguous {a b c : ℂ} (habc : 0 < (c - a - b).re)
    (hc : ∀ m : ℕ, c ≠ -m) :
    c * (c - a - b) * ordinaryHypergeometric a b c (1 : ℂ) =
      (c - a) * (c - b) * ordinaryHypergeometric a b (c + 1) (1 : ℂ) := by
  have h1 := hasSum_ordinaryHypergeometricCoefficient habc
  have h2 := hasSum_ordinaryHypergeometricCoefficient (a := a) (b := b) (c := c + 1)
    (by simp only [sub_re, add_re, one_re] at habc ⊢; linarith)
  have hL := ((h1.mul_left (c * (c - a - b))).sub (h2.mul_left ((c - a) * (c - b)))).tendsto_sum_nat
  have hR := ((tendsto_natCast_mul_ordinaryHypergeometricCoefficient habc).const_mul c).neg
  rw [mul_zero, neg_zero] at hR
  refine sub_eq_zero.1 (tendsto_nhds_unique hL (hR.congr fun N ↦ ?_))
  simp_rw [ordinaryHypergeometricCoefficient_contiguous a b c hc, ← mul_sum]
  rw [sum_range_sub' (fun n : ℕ ↦ (n : ℂ) * ordinaryHypergeometricCoefficient a b c n)]
  simp

/-- The iterated contiguous relation: if `Re (c - a - b) > 0` and `c` is not a nonpositive
integer, then `₂F₁(a, b; c; 1) (c)ₘ (c - a - b)ₘ = (c - a)ₘ (c - b)ₘ ₂F₁(a, b; c + m; 1)`. -/
theorem ordinaryHypergeometric_one_mul_ascPochhammer {a b c : ℂ} (habc : 0 < (c - a - b).re)
    (hc : ∀ m : ℕ, c ≠ -m) (m : ℕ) :
    ordinaryHypergeometric a b c (1 : ℂ) *
        ((ascPochhammer ℂ m).eval c * (ascPochhammer ℂ m).eval (c - a - b)) =
      (ascPochhammer ℂ m).eval (c - a) * (ascPochhammer ℂ m).eval (c - b) *
        ordinaryHypergeometric a b (c + m) (1 : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := ordinaryHypergeometric_one_contiguous (a := a) (b := b) (c := c + m)
      (by simp only [sub_re, add_re, natCast_re] at habc ⊢; linarith [m.cast_nonneg (α := ℝ)])
      (fun k h ↦ hc (k + m) (by push_cast; linear_combination h))
    simp only [ascPochhammer_succ_eval, Nat.cast_succ, ← add_assoc]
    linear_combination (c + m) * (c - a - b + m) * ih +
      (ascPochhammer ℂ m).eval (c - a) * (ascPochhammer ℂ m).eval (c - b) * hm

/-- The norm form of the coefficient recurrence of `₂F₁`:
`‖tₙ₊₁‖ = ‖a + n‖ ‖b + n‖ / ((n + 1) ‖c + n‖) ‖tₙ‖`. -/
theorem norm_ordinaryHypergeometricCoefficient_add_one (a b c : ℂ) (n : ℕ) :
    ‖ordinaryHypergeometricCoefficient a b c (n + 1)‖ =
      ‖a + n‖ * ‖b + n‖ / ((n + 1) * ‖c + n‖) * ‖ordinaryHypergeometricCoefficient a b c n‖ := by
  rw [TauCeti.ordinaryHypergeometricCoefficient_add_one, norm_mul, norm_div, norm_mul, norm_mul]
  congr
  exact_mod_cast Complex.norm_natCast (n + 1)

/-- `₂F₁(a, b; c + m; 1) → 1` as `m → ∞` through the natural numbers, for all complex `a, b, c`. -/
theorem tendsto_ordinaryHypergeometric_add_natCast_one (a b c : ℂ) :
    Tendsto (fun m : ℕ ↦ ordinaryHypergeometric a b (c + m) (1 : ℂ)) atTop (𝓝 1) := by
  set M : ℕ := ⌈‖a‖ + ‖b‖ - c.re⌉₊ + 1
  set r : ℝ := c.re + M
  have hr : ‖a‖ + ‖b‖ < r := by
    have := Nat.le_ceil (‖a‖ + ‖b‖ - c.re)
    simp only [r, M, Nat.cast_add, Nat.cast_one]
    linarith
  have hr0 : 0 < r := by linarith [norm_nonneg a, norm_nonneg b]
  set G : ℕ → ℝ := fun n ↦
    ‖ordinaryHypergeometricCoefficient (‖a‖ : ℂ) (‖b‖ : ℂ) (r : ℂ) n‖
  have hG : Summable G := summable_norm_ordinaryHypergeometricCoefficient (by simp; linarith)
  have hnorm : ∀ (x : ℝ), 0 ≤ x → ∀ k : ℕ, ‖(x : ℂ) + k‖ = x + k := fun x hx k ↦ by
    rw [← ofReal_natCast, ← ofReal_add, norm_real, Real.norm_of_nonneg (by positivity)]
  have key : ∀ m : ℕ, M ≤ m → ∀ n : ℕ,
      ‖ordinaryHypergeometricCoefficient a b (c + m) (n + 1)‖ ≤ r / (c.re + m) * G (n + 1) := by
    intro m hm n
    have hm' : r ≤ c.re + m := by simp only [r]; gcongr
    have hcm : ∀ k : ℕ, r + k ≤ ‖c + m + k‖ := fun k ↦ by
      refine le_trans ?_ (re_le_norm _)
      simp only [add_re, natCast_re]
      linarith
    have hab : ∀ (x : ℂ) (k : ℕ), ‖x + k‖ ≤ ‖x‖ + k := fun x k ↦ by
      simpa using norm_add_le x k
    induction n with
    | zero =>
      simp only [G, norm_ordinaryHypergeometricCoefficient_add_one, CharP.cast_eq_zero, add_zero,
        zero_add, one_mul]
      simp only [ordinaryHypergeometricCoefficient, ascPochhammer_zero, Polynomial.eval_one,
        factorial_zero, Nat.cast_one, inv_one, mul_one, norm_one, norm_real,
        Real.norm_of_nonneg hr0.le, norm_norm]
      have h1 : c.re + m ≤ ‖c + m‖ := by simpa using re_le_norm (c + m)
      rw [show r / (c.re + m) * (‖a‖ * ‖b‖ / r) = ‖a‖ * ‖b‖ / (c.re + m) by field_simp]
      gcongr
      linarith
    | succ n ih =>
      rw [norm_ordinaryHypergeometricCoefficient_add_one a b (c + m) (n + 1)]
      simp only [G]
      rw [norm_ordinaryHypergeometricCoefficient_add_one (‖a‖ : ℂ) _ _ (n + 1),
        hnorm _ (norm_nonneg a),
        hnorm _ (norm_nonneg b), hnorm _ hr0.le, mul_left_comm]
      have := hcm (n + 1)
      gcongr
      · exact hab a _
      · exact hab b _
  have hF : ∀ m : ℕ, ordinaryHypergeometric a b (c + m) (1 : ℂ) =
      ∑' n, ordinaryHypergeometricCoefficient a b (c + m) n := fun m ↦ by
    rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
    simp only [one_pow, smul_eq_mul, mul_one]
  simp_rw [hF]
  have hlim : Tendsto (fun m : ℕ ↦ r / (c.re + m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (m : ℕ) n ↦ ordinaryHypergeometricCoefficient a b (c + m) n)
    (g := fun n ↦ if n = 0 then (1 : ℂ) else 0) hG ?_ ?_
  · rwa [tsum_ite_eq] at h
  · intro n
    cases n with
    | zero => simp [ordinaryHypergeometricCoefficient]
    | succ n =>
      simp only [succ_ne_zero, ite_false]
      refine squeeze_zero_norm' ?_ (by simpa using hlim.mul_const (G (n + 1)))
      filter_upwards [eventually_ge_atTop M] with m hm using key m hm n
  · filter_upwards [eventually_ge_atTop M] with m hm
    intro n
    cases n with
    | zero => simp [G, ordinaryHypergeometricCoefficient]
    | succ n =>
      refine (key m hm n).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
      have hm' : r ≤ c.re + m := by simp only [r]; gcongr
      exact div_le_one_of_le₀ hm' (by linarith)

/-- **Gauss's summation theorem.** For complex `a, b, c` with `Re (c - a - b) > 0` and `c` not a
nonpositive integer, `₂F₁(a, b; c; 1) = Γ(c) Γ(c - a - b) / (Γ(c - a) Γ(c - b))`. When `c - a` or
`c - b` is a nonpositive integer, both sides vanish (Mathlib's `Γ` takes the value `0` at its
poles). See DLMF 15.4.20, p. 387, and Graham–Knuth–Patashnik, (5.92), p. 212. -/
theorem ordinaryHypergeometric_one {a b c : ℂ} (habc : 0 < (c - a - b).re)
    (hc : ∀ m : ℕ, c ≠ -m) :
    ordinaryHypergeometric a b c (1 : ℂ) =
      Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) := by
  have hfac := ((((GammaSeq_tendsto_Gamma c).mul (GammaSeq_tendsto_Gamma (c - a - b))).mul
    (tendsto_inv_GammaSeq (c - a))).mul (tendsto_inv_GammaSeq (c - b))).mul
    ((tendsto_add_atTop_iff_nat 1).2 (tendsto_ordinaryHypergeometric_add_natCast_one a b c))
  rw [mul_one, mul_assoc _ (Gamma (c - a))⁻¹, ← mul_inv, ← div_eq_mul_inv] at hfac
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hfac
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hs : ∀ k : ℕ, c - a - b ≠ -k := fun k h ↦ by
    have := congrArg re h
    simp only [neg_re, natCast_re] at this
    linarith [k.cast_nonneg (α := ℝ)]
  have h := ordinaryHypergeometric_one_mul_ascPochhammer habc hc (m + 1)
  have hPc := ascPochhammer_eval_ne_zero hc (m + 1)
  have hPs := ascPochhammer_eval_ne_zero hs (m + 1)
  simp only [ascPochhammer_eval_succ_eq_div_GammaSeq _ hm] at h hPc hPs
  have hGc := (div_ne_zero_iff.1 hPc).2
  have hGs := (div_ne_zero_iff.1 hPs).2
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hX : ∀ x : ℂ, (m : ℂ) ^ x * m ! ≠ 0 := fun x ↦
    mul_ne_zero (by simp [cpow_eq_zero_iff, hm]) (by exact_mod_cast m.factorial_ne_zero)
  have hpow : (m : ℂ) ^ c * (m : ℂ) ^ (c - a - b) = (m : ℂ) ^ (c - a) * (m : ℂ) ^ (c - b) := by
    rw [← cpow_add _ _ hm', ← cpow_add _ _ hm']
    ring_nf
  have hXX : (m : ℂ) ^ c * m ! * ((m : ℂ) ^ (c - a - b) * m !) =
      (m : ℂ) ^ (c - a) * m ! * ((m : ℂ) ^ (c - b) * m !) := by
    linear_combination (m ! : ℂ) ^ 2 * hpow
  have hab0 := mul_ne_zero (hX (c - a)) (hX (c - b))
  generalize (m : ℂ) ^ c * m ! = Xc at *
  generalize (m : ℂ) ^ (c - a - b) * m ! = Xs at *
  generalize (m : ℂ) ^ (c - a) * m ! = Xa at *
  generalize (m : ℂ) ^ (c - b) * m ! = Xb at *
  have hXc := (div_ne_zero_iff.1 hPc).1
  have hXs := (div_ne_zero_iff.1 hPs).1
  calc ordinaryHypergeometric a b c (1 : ℂ)
      = ordinaryHypergeometric a b c (1 : ℂ) * (Xc / GammaSeq c m * (Xs / GammaSeq (c - a - b) m)) *
          (GammaSeq c m * GammaSeq (c - a - b) m / (Xc * Xs)) := by
        field_simp
    _ = Xa * Xb * (Xa * Xb)⁻¹ * (GammaSeq c m * GammaSeq (c - a - b) m *
          (GammaSeq (c - a) m)⁻¹ * (GammaSeq (c - b) m)⁻¹ *
          ordinaryHypergeometric a b (c + ↑(m + 1)) (1 : ℂ)) := by
        rw [h, hXX]
        ring
    _ = _ := by rw [mul_inv_cancel₀ hab0, one_mul]

end Complex

end COMB
