/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Bell.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.PowerSeries.Log
import COMB.FormalSeries.Order
import COMB.Stirling.GeneratingFunction

/-!
# The Faà di Bruno formula and moments and cumulants

Over a `ℚ`-algebra `A`, write a power series as an exponential generating function
`f = ∑ₙ fₙ tⁿ/n!`, so that `fₙ = n! [tⁿ] f`. This file proves the formal Faà di Bruno formula
for the composite `h = f ∘ g` of power series with `g(0) = 0`, in terms of the partial Bell
polynomials, the multiplicativity of the Bell matrices `B(f ∘ g) = B(g) B(f)`, and the relations
between moments and cumulants through complete and partial Bell polynomials (synopsis items 8.5
and the second part of 8.6).

## Main results

* `COMB.PowerSeries.mk_aeval_partialBell`: `∑ₙ B_{n,k}(x₁, x₂, …) tⁿ/n! = (∑_{m ≥ 1} xₘ tᵐ/m!)ᵏ/k!`
  for every sequence `x` in `A`.
* `COMB.PowerSeries.aeval_partialBell_eq_of_mk_eq`: a sequence with exponential generating
  function `(∑_{m ≥ 1} xₘ tᵐ/m!)ᵏ/k!` is `B_{n,k}(x₁, x₂, …)`.
* `COMB.PowerSeries.factorial_mul_coeff_subst`: `hₙ = ∑ₖ fₖ B_{n,k}(g₁, g₂, …)`.
* `COMB.PowerSeries.aeval_partialBell_subst`:
  `B_{n,k}(h₁, h₂, …) = ∑ⱼ B_{n,j}(g₁, g₂, …) B_{j,k}(f₁, f₂, …)`.
* `COMB.PowerSeries.bellMatrix_subst`: `B(f ∘ g) = B(g) B(f)` for the truncated Bell matrices.
* `COMB.PowerSeries.moment_eq_aeval_completeBell`: `μₙ = Yₙ(κ₁, …, κₙ)` if `∑ μₙ tⁿ/n! = exp K`.
* `COMB.PowerSeries.cumulant_eq_sum_partialBell`:
  `κₙ = ∑ₖ (-1)^(k-1) (k-1)! B_{n,k}(μ₁, μ₂, …)` for `n ≥ 1`.

## References

* L. Comtet, *Advanced Combinatorics*, §3.4, Theorem 3.4A, [4c], p. 137, §3.7, Theorem 3.7A,
  [7e], p. 145, and Chapter III, Exercise 11(2), p. 160.
* Ch. A. Charalambides, *Enumerative Combinatorics*, Theorem 11.4, p. 420, and Example 11.4,
  p. 426.
* J. Pitman, *Combinatorial Stochastic Processes*, Exercise 1.2.4, p. 19, and Exercise 1.3.1,
  equation (1.30), p. 21.
-/

public section

open Finset _root_.PowerSeries

namespace COMB

namespace PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The exponential generating function `∑_{m ≥ 1} xₘ tᵐ/m!` of a sequence `x`, with the term
`x₀` omitted. -/
noncomputable def egfFromOne (x : ℕ → A) : A⟦X⟧ :=
  mk fun m ↦ (m.factorial : ℚ)⁻¹ • if m = 0 then 0 else x m

/-- The coefficient of `tᵐ` in `∑_{m ≥ 1} xₘ tᵐ/m!` is `xₘ/m!` for `m ≥ 1` and zero for
`m = 0`. -/
theorem coeff_egfFromOne (x : ℕ → A) (m : ℕ) :
    coeff m (egfFromOne x) = (m.factorial : ℚ)⁻¹ • if m = 0 then 0 else x m := by
  rw [egfFromOne, coeff_mk]

/-- The series `∑_{m ≥ 1} xₘ tᵐ/m!` has constant term zero. -/
@[simp]
theorem constantCoeff_egfFromOne (x : ℕ → A) : constantCoeff (egfFromOne x) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, coeff_egfFromOne]

/-- Every power series `f` is `f(0)` plus the exponential generating function of its sequence
`fₘ = m! [tᵐ] f` with the term `f₀` omitted. -/
theorem egfFromOne_factorial_mul_coeff_sub (f : A⟦X⟧) :
    egfFromOne (fun m ↦ (m.factorial : A) * coeff m f) = f - C (constantCoeff f) := by
  ext m
  rw [coeff_egfFromOne, map_sub, coeff_C]
  split_ifs with h
  · rw [h, smul_zero, coeff_zero_eq_constantCoeff_apply, sub_self]
  · rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul, sub_zero]

/-- A series without constant term is the exponential generating function of its sequence
`gₘ = m! [tᵐ] g`. -/
theorem egfFromOne_factorial_mul_coeff {g : A⟦X⟧} (hg : constantCoeff g = 0) :
    egfFromOne (fun m ↦ (m.factorial : A) * coeff m g) = g := by
  rw [egfFromOne_factorial_mul_coeff_sub, hg, map_zero, sub_zero]

/-- **Exponential generating function of evaluated partial Bell polynomials.** Over a
`ℚ`-algebra, for every sequence `x` and `k ≥ 0`,
`∑_{n ≥ k} B_{n,k}(x₁, x₂, …) tⁿ/n! = (∑_{m ≥ 1} xₘ tᵐ/m!)ᵏ/k!`. (Comtet, Theorem 3.3A, [3d],
p. 134.) -/
theorem mk_aeval_partialBell (x : ℕ → A) (k : ℕ) :
    mk (fun n ↦ (n.factorial : ℚ)⁻¹ • MvPolynomial.aeval x (MvPolynomial.partialBell A n k)) =
      (k.factorial : ℚ)⁻¹ • egfFromOne x ^ k := by
  set φ := (MvPolynomial.aeval x : MvPolynomial ℕ A →ₐ[A] A).toRingHom with hφ
  have hb : map φ (MvPolynomial.bellSeries A) = egfFromOne x := by
    ext m
    rw [coeff_map, MvPolynomial.coeff_bellSeries, coeff_egfFromOne, map_rat_smul]
    split_ifs <;> simp [hφ]
  ext n
  rw [coeff_mk, coeff_smul, ← hb, ← map_pow, coeff_map]
  have := congrArg (fun F ↦ φ (coeff n F)) (MvPolynomial.mk_partialBell A k)
  simp only [coeff_mk, map_rat_smul] at this
  exact this

/-- **Identifying evaluated partial Bell polynomials.** Over a `ℚ`-algebra, if a sequence `(aₙ)`
has the exponential generating function `(∑_{m ≥ 1} xₘ tᵐ/m!)ᵏ/k!`, then
`aₙ = B_{n,k}(x₁, x₂, …)` for every `n`. -/
theorem aeval_partialBell_eq_of_mk_eq {x a : ℕ → A} {k : ℕ}
    (h : mk (fun n ↦ (n.factorial : ℚ)⁻¹ • a n) = (k.factorial : ℚ)⁻¹ • egfFromOne x ^ k)
    (n : ℕ) : MvPolynomial.aeval x (MvPolynomial.partialBell A n k) = a n := by
  have h2 := congrArg (coeff n) ((mk_aeval_partialBell x k).trans h.symm)
  rw [coeff_mk, coeff_mk] at h2
  have h3 := congrArg ((n.factorial : ℚ) • ·) h2
  simp only [smul_inv_smul₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℚ) ≠ 0)]
    at h3
  exact h3

/-- The coefficient `[tⁿ] gᵏ` of a power of a series `g` without constant term is
`(k!/n!) B_{n,k}(g₁, g₂, …)`, where `gₘ = m! [tᵐ] g`. -/
theorem coeff_pow_eq_partialBell {g : A⟦X⟧} (hg : constantCoeff g = 0) (n k : ℕ) :
    coeff n (g ^ k) = ((k.factorial : ℚ) / n.factorial) •
      MvPolynomial.aeval (fun m ↦ (m.factorial : A) * coeff m g)
        (MvPolynomial.partialBell A n k) := by
  have h := congrArg (coeff n) (mk_aeval_partialBell (fun m ↦ (m.factorial : A) * coeff m g) k)
  rw [egfFromOne_factorial_mul_coeff hg, coeff_mk, coeff_smul,
    eq_inv_smul_iff₀ (by positivity)] at h
  rw [← h, smul_smul, div_eq_mul_inv]

/-- **Faà di Bruno formula.** Over a `ℚ`-algebra, let `f = ∑ₙ fₙ tⁿ/n!` be a power series and
`g = ∑_{m ≥ 1} gₘ tᵐ/m!` a power series without constant term. Then `h = f ∘ g` has the
coefficients `hₙ = ∑_{k=0}^n fₖ B_{n,k}(g₁, g₂, …)`, where `hₙ = n! [tⁿ] h`.
(Comtet, Theorem 3.4A, [4c], p. 137; Charalambides 2002, Theorem 11.4, p. 420.) -/
theorem factorial_mul_coeff_subst (f : A⟦X⟧) {g : A⟦X⟧} (hg : constantCoeff g = 0) (n : ℕ) :
    (n.factorial : A) * coeff n (f.subst g) =
      ∑ k ∈ range (n + 1), ((k.factorial : A) * coeff k f) *
        MvPolynomial.aeval (fun m ↦ (m.factorial : A) * coeff m g)
          (MvPolynomial.partialBell A n k) := by
  have hn : (n.factorial : A) * algebraMap ℚ A (n.factorial : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul, mul_inv_cancel₀ (by positivity), map_one]
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg),
    finsum_eq_sum_of_support_subset (s := range (n + 1)), mul_sum]
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [coeff_pow_eq_partialBell hg, smul_eq_mul, Algebra.smul_def, div_eq_mul_inv, map_mul,
      map_natCast]
    linear_combination (coeff k f * (k.factorial : A) *
      MvPolynomial.aeval (fun m ↦ (m.factorial : A) * coeff m g)
        (MvPolynomial.partialBell A n k)) * hn
  · intro d hd
    rw [Function.mem_support] at hd
    rw [coe_range, Set.mem_Iio, Nat.lt_succ_iff]
    by_contra hnd
    exact hd (by rw [coeff_pow_eq_zero_of_lt hg (by omega), smul_zero])

/-- **Composition of Bell polynomials.** Over a `ℚ`-algebra, let `f` be a power series and `g`
a power series without constant term, and write `hₘ`, `fₘ`, `gₘ` for `m!` times the `m`-th
coefficients of `h = f ∘ g`, `f` and `g`. Then for all `n, k ≥ 0`,
`B_{n,k}(h₁, h₂, …) = ∑ⱼ B_{n,j}(g₁, g₂, …) B_{j,k}(f₁, f₂, …)`. (Comtet, Theorem 3.7A, [7e],
p. 145; Pitman, Exercise 1.2.4, p. 19.) -/
theorem aeval_partialBell_subst (f : A⟦X⟧) {g : A⟦X⟧} (hg : constantCoeff g = 0) (n k : ℕ) :
    MvPolynomial.aeval (fun m ↦ (m.factorial : A) * coeff m (f.subst g))
        (MvPolynomial.partialBell A n k) =
      ∑ j ∈ range (n + 1),
        MvPolynomial.aeval (fun m ↦ (m.factorial : A) * coeff m g)
            (MvPolynomial.partialBell A n j) *
          MvPolynomial.aeval (fun m ↦ (m.factorial : A) * coeff m f)
            (MvPolynomial.partialBell A j k) := by
  have hgs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  set f₀ := egfFromOne (fun m ↦ (m.factorial : A) * coeff m f) with hf₀
  have hc : constantCoeff (f₀.subst g) = 0 :=
    constantCoeff_subst_eq_zero hg _ (constantCoeff_egfFromOne _)
  have hh : egfFromOne (fun m ↦ (m.factorial : A) * coeff m (f.subst g)) = f₀.subst g := by
    conv_rhs => rw [← egfFromOne_factorial_mul_coeff hc]
    ext m
    rw [coeff_egfFromOne, coeff_egfFromOne]
    split_ifs with hm
    · rfl
    · have hff : f = f₀ + C (constantCoeff f) := by
        rw [hf₀, egfFromOne_factorial_mul_coeff_sub, sub_add_cancel]
      conv_lhs => rw [hff]
      rw [subst_add hgs, map_add, subst_C,
        show (MvPowerSeries.C (constantCoeff f) : A⟦X⟧) = C (constantCoeff f) from rfl, coeff_C,
        ite_eq_right hm, add_zero]
  have h1 := congrArg (coeff n)
    (mk_aeval_partialBell (fun m ↦ (m.factorial : A) * coeff m (f.subst g)) k)
  rw [hh, ← subst_pow hgs, ← subst_smul hgs, hf₀, ← mk_aeval_partialBell, coeff_mk,
    coeff_subst' hgs, finsum_eq_sum_of_support_subset (s := range (n + 1))] at h1
  · have hn : (n.factorial : ℚ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    refine smul_right_injective A hn (h1.trans ?_)
    simp only [smul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [coeff_mk, coeff_pow_eq_partialBell hg, smul_eq_mul, smul_mul_smul_comm, mul_comm
      (MvPolynomial.aeval _ (MvPolynomial.partialBell A j k))]
    congr 1
    have : (j.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · intro d hd
    rw [Function.mem_support] at hd
    rw [coe_range, Set.mem_Iio, Nat.lt_succ_iff]
    by_contra hnd
    exact hd (by rw [coeff_pow_eq_zero_of_lt hg (by omega), smul_zero])

/-- The `N × N` Bell matrix `B(g) = [B_{n,k}(g₁, g₂, …)]_{1 ≤ n, k ≤ N}` of a power series `g`,
with `gₘ = m! [tᵐ] g`; the entry `(i, j)` is `B_{i+1,j+1}`. -/
noncomputable def bellMatrix (g : A⟦X⟧) (N : ℕ) : Matrix (Fin N) (Fin N) A :=
  Matrix.of fun i j ↦ MvPolynomial.aeval (fun m ↦ (m.factorial : A) * coeff m g)
    (MvPolynomial.partialBell A (i + 1) (j + 1))

/-- **Bell matrices turn composition into matrix multiplication.** Over a `ℚ`-algebra, for a
power series `f` and a power series `g` without constant term, `B(f ∘ g) = B(g) B(f)` for the
`N × N` Bell matrices. (Comtet, Theorem 3.7A, [7e], p. 145.) -/
theorem bellMatrix_subst (f : A⟦X⟧) {g : A⟦X⟧} (hg : constantCoeff g = 0) (N : ℕ) :
    bellMatrix (f.subst g) N = bellMatrix g N * bellMatrix f N := by
  ext i j
  simp only [bellMatrix, Matrix.mul_apply, Matrix.of_apply]
  rw [aeval_partialBell_subst f hg, sum_range_succ', MvPolynomial.partialBell_succ_zero,
    map_zero, zero_mul, add_zero, Fin.sum_univ_eq_sum_range
      (fun l ↦ MvPolynomial.aeval (fun m ↦ (m.factorial : A) * coeff m g)
          (MvPolynomial.partialBell A (i + 1) (l + 1)) *
        MvPolynomial.aeval (fun m ↦ (m.factorial : A) * coeff m f)
          (MvPolynomial.partialBell A (l + 1) (j + 1))) N]
  refine sum_subset (range_subset_range.mpr i.2) fun l _ hl ↦ ?_
  simp only [mem_range, not_lt] at hl
  rw [MvPolynomial.partialBell_eq_zero_of_lt A (by omega), map_zero, zero_mul]

/-- **Moments from cumulants.** Over a `ℚ`-algebra, if a sequence `(μₙ)` has exponential
generating function `exp K` for a power series `K = ∑_{m ≥ 1} κₘ tᵐ/m!` without constant term
(so that `μ₀ = 1`), then `μₙ = Yₙ(κ₁, …, κₙ)` for every `n ≥ 0`, with `κₘ = m! [tᵐ] K`.
(Comtet, Chapter III, Exercise 11(2), p. 160; Pitman, equation (1.26), p. 20.) -/
theorem moment_eq_aeval_completeBell {μ : ℕ → A} {K : A⟦X⟧} (hK : constantCoeff K = 0)
    (h : mk (fun n ↦ (n.factorial : ℚ)⁻¹ • μ n) = (exp A).subst K) (n : ℕ) :
    μ n = MvPolynomial.aeval (fun m ↦ (m.factorial : A) * coeff m K)
      (MvPolynomial.completeBell A n) := by
  have h2 := COMB.PowerSeries.mk_sum_mul_pow_eq_subst_exp
    (a := fun n k ↦ MvPolynomial.aeval (fun m ↦ (m.factorial : A) * coeff m K)
      (MvPolynomial.partialBell A n k)) (constantCoeff_egfFromOne _)
    (fun n k hnk ↦ by simp [MvPolynomial.partialBell_eq_zero_of_lt A hnk])
    (mk_aeval_partialBell _) 1
  rw [egfFromOne_factorial_mul_coeff hK, one_smul, ← h] at h2
  have h3 := congrArg (coeff n) h2
  simp only [one_pow, mul_one, coeff_mk] at h3
  rw [MvPolynomial.completeBell_def, map_sum]
  exact (smul_right_injective A (inv_ne_zero (by positivity : (n.factorial : ℚ) ≠ 0)) h3).symm

/-- **Cumulants from moments.** Over a `ℚ`-algebra, if a sequence `(μₙ)` has exponential
generating function `exp K` for a power series `K` without constant term, then for every `n` the
cumulant `κₙ = n! [tⁿ] K` is `∑_{k=1}^n (-1)^(k-1) (k-1)! B_{n,k}(μ₁, μ₂, …)`; for `n = 0` both
sides vanish.
(Pitman, Exercise 1.3.1, equation (1.30), p. 21; Charalambides 2002, Example 11.4, p. 426.) -/
theorem cumulant_eq_sum_partialBell {μ : ℕ → A} {K : A⟦X⟧} (hK : constantCoeff K = 0)
    (h : mk (fun n ↦ (n.factorial : ℚ)⁻¹ • μ n) = (exp A).subst K) (n : ℕ) :
    (n.factorial : A) * coeff n K =
      ∑ k ∈ Icc 1 n, (-1) ^ (k - 1) * ((k - 1).factorial : A) *
        MvPolynomial.aeval μ (MvPolynomial.partialBell A n k) := by
  have hKs : HasSubst K := HasSubst.of_constantCoeff_zero' hK
  set M := mk (fun n ↦ (n.factorial : ℚ)⁻¹ • μ n) with hM
  have hM1 : M - 1 = (exp A - 1).subst K := by
    rw [h, ← coe_substAlgHom hKs, map_sub, map_one]
  have hc : constantCoeff (M - 1) = 0 := by
    rw [hM1]
    exact constantCoeff_subst_eq_zero hK _ (by simp)
  -- `K = log (1 + (M - 1))`
  have hlog : K = (log A).subst (M - 1) := by
    rw [hM1, ← subst_comp_subst_apply HasSubst.exp_sub_one hKs, subst_log_exp_sub_one,
      subst_X hKs]
  -- the sequence of `M - 1` agrees with `μ` away from `0`
  have hμ (k : ℕ) : MvPolynomial.aeval (fun m ↦ (m.factorial : A) * coeff m (M - 1))
      (MvPolynomial.partialBell A n k) = MvPolynomial.aeval μ (MvPolynomial.partialBell A n k) := by
    refine MvPolynomial.aeval_partialBell_congr A (fun m hm ↦ ?_) n k
    rw [map_sub, coeff_one, ite_eq_right hm, sub_zero, hM, coeff_mk, ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hlogs : HasSubst (M - 1) := HasSubst.of_constantCoeff_zero' hc
  conv_lhs => rw [hlog]
  rw [coeff_subst' hlogs, finsum_eq_sum_of_support_subset (s := range (n + 1)), mul_sum,
    sum_range_succ', ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_log, zero_smul, mul_zero, add_zero]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [coeff_pow_eq_partialBell hc, hμ, coeff_log, ite_eq_right (Nat.succ_ne_zero k),
      add_comm 1 k, Nat.add_sub_cancel, smul_eq_mul, Algebra.smul_def]
    have hq : (n.factorial : ℚ) * ((-1) ^ (k + 1 + 1) / (k + 1 : ℕ)) *
        ((k + 1).factorial / n.factorial) = (-1) ^ k * k.factorial := by
      rw [Nat.factorial_succ]
      have : (n.factorial : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    have hq' := congrArg (algebraMap ℚ A) hq
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one] at hq'
    linear_combination MvPolynomial.aeval μ (MvPolynomial.partialBell A n (k + 1)) * hq'
  · intro d hd
    rw [Function.mem_support] at hd
    rw [coe_range, Set.mem_Iio, Nat.lt_succ_iff]
    by_contra hnd
    exact hd (by rw [coeff_pow_eq_zero_of_lt hc (by omega), smul_zero])

end PowerSeries

end COMB
