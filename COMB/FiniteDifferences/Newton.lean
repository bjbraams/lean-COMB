/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Binomial
public import TauCeti.Algebra.Module.Rat

import TauCeti.RingTheory.Polynomial.Binomial.Basis

/-!
# Newton's interpolation formula

Let `Δ f (x) = f (x + 1) - f x` be the forward difference (Mathlib's `fwdDiff 1`, notation
`Δ_[1]`). In a binomial ring the generalized binomial coefficients satisfy
`Δ (x choose (k + 1)) = x choose k`, so that the iterated differences of `x ↦ x choose k` at `0`
are `Δʲ (x choose k) (0) = [j = k]`. Combined with the basis of binomial polynomials of `K[X]`
over a `ℚ`-algebra `K` (TauCeti), this gives Newton's interpolation formula as an identity of
polynomials: a polynomial `p` of degree at most `d` satisfies
`p = ∑_{k ≤ d} Δᵏ p (0) • (X choose k)` (synopsis item 5.4).

## Main results

* `COMB.Ring.fwdDiff_choose_succ`: `Δ (x choose (k + 1)) = x choose k` in a binomial ring.
* `COMB.Ring.fwdDiff_iter_choose_apply_zero`: `Δʲ (x choose k) (0) = [j = k]`.
* `COMB.Ring.fwdDiff_iter_sum_mul_choose_apply_zero`: the iterated differences at `0` of a
  finite combination `∑ cₖ (x choose k)` recover the coefficients `cⱼ`.
* `COMB.Polynomial.eq_sum_fwdDiff_iter_smul_choose`: Newton's formula
  `p = ∑_{k ≤ d} Δᵏ p (0) • (X choose k)` for `p ∈ K[X]` of degree at most `d`, over a
  commutative `ℚ`-algebra `K`.
* `COMB.Polynomial.eval_eq_sum_fwdDiff_iter_mul_choose`: its evaluated form
  `p (x) = ∑_{k ≤ d} Δᵏ p (0) (x choose k)` for all `x ∈ K`.

The proof uses TauCeti's binomial polynomial basis
(`TauCeti.span_binomialPolynomialBasis_image_Iic_eq_degreeLE`) and Mathlib's forward-difference
calculus (`Mathlib/Algebra/Group/ForwardDiff.lean`).

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., (2.42), p. 47,
  (5.40), p. 188, and pp. 189–190.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Proposition 1.9.2, p. 79.
-/

public section

open Finset Polynomial
open scoped fwdDiff

namespace COMB

namespace Ring

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- In a binomial ring, `Δ (x choose (k + 1)) = x choose k` (Pascal's rule). -/
theorem fwdDiff_choose_succ (k : ℕ) :
    Δ_[1] (fun x : R ↦ _root_.Ring.choose x (k + 1)) = fun x ↦ _root_.Ring.choose x k := by
  ext x
  simp [fwdDiff, _root_.Ring.choose_succ_succ]

/-- In a binomial ring, the forward difference of `x ↦ x choose 0 = 1` vanishes. -/
theorem fwdDiff_choose_zero : Δ_[1] (fun x : R ↦ _root_.Ring.choose x 0) = 0 := by
  ext x
  simp [fwdDiff]

/-- In a binomial ring, `Δʲ (x choose (j + k)) = x choose k`. -/
theorem fwdDiff_iter_choose (j k : ℕ) :
    Δ_[1]^[j] (fun x : R ↦ _root_.Ring.choose x (j + k)) = fun x ↦ _root_.Ring.choose x k := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, add_right_comm, fwdDiff_choose_succ, ih]

/-- In a binomial ring, the iterated forward differences of `x ↦ x choose k` vanish beyond
order `k`. -/
theorem fwdDiff_iter_choose_of_lt {j k : ℕ} (h : k < j) :
    Δ_[1]^[j] (fun x : R ↦ _root_.Ring.choose x k) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
  have hk := fwdDiff_iter_choose (R := R) k 0
  rw [add_zero] at hk
  rw [add_assoc, add_comm, Function.iterate_add_apply, hk, Function.iterate_succ_apply,
    fwdDiff_choose_zero]
  clear h hk
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; ext; simp [fwdDiff]

/-- In a binomial ring, `Δʲ (x choose k)` at `x = 0` is `1` if `j = k` and `0` otherwise. -/
theorem fwdDiff_iter_choose_apply_zero (j k : ℕ) :
    Δ_[1]^[j] (fun x : R ↦ _root_.Ring.choose x k) 0 = if j = k then 1 else 0 := by
  rcases lt_trichotomy j k with h | rfl | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show j + m + 1 = j + (m + 1) by ring, fwdDiff_iter_choose]
    simp
  · have hj := fwdDiff_iter_choose (R := R) j 0
    rw [add_zero] at hj
    simp [hj]
  · simp [h.ne', fwdDiff_iter_choose_of_lt h]

/-- In a binomial ring, the `j`-th forward difference at `0` of a finite combination
`x ↦ ∑_{k ∈ s} cₖ (x choose k)` is `cⱼ` if `j ∈ s` and `0` otherwise. -/
theorem fwdDiff_iter_sum_mul_choose_apply_zero (s : Finset ℕ) (c : ℕ → R) (j : ℕ) :
    Δ_[1]^[j] (fun x : R ↦ ∑ k ∈ s, c k * _root_.Ring.choose x k) 0 =
      if j ∈ s then c j else 0 := by
  have h : (fun x : R ↦ ∑ k ∈ s, c k * _root_.Ring.choose x k) =
      ∑ k ∈ s, c k • fun x : R ↦ _root_.Ring.choose x k := by
    ext x
    simp [Finset.sum_apply]
  rw [h, fwdDiff_iter_finsetSum, Finset.sum_apply]
  simp_rw [fwdDiff_iter_const_smul, Pi.smul_apply, fwdDiff_iter_choose_apply_zero, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

end Ring

namespace Polynomial

attribute [local instance] TauCeti.moduleNNRat

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- Over a `ℚ`-algebra, evaluating the binomial polynomial `X choose k` at `x` gives the
generalized binomial coefficient `x choose k`. -/
theorem eval_choose_X (x : K) (k : ℕ) :
    (_root_.Ring.choose (X : K[X]) k).eval x = _root_.Ring.choose x k := by
  simpa using _root_.Ring.map_choose (Polynomial.evalRingHom x) X k

/-- **Newton's interpolation formula.** Over a commutative `ℚ`-algebra `K`, a polynomial `p` of
degree at most `d` is the combination `p = ∑_{k ≤ d} Δᵏ p (0) • (X choose k)` of binomial
polynomials, where `Δᵏ p (0)` is the `k`-th forward difference of `x ↦ p (x)` at `0`.
See Graham–Knuth–Patashnik, pp. 189–190, and Stanley EC1, Proposition 1.9.2(b), p. 79. -/
theorem eq_sum_fwdDiff_iter_smul_choose {p : K[X]} {d : ℕ} (hp : p.natDegree ≤ d) :
    p = ∑ k ∈ range (d + 1), Δ_[1]^[k] p.eval 0 • _root_.Ring.choose (X : K[X]) k := by
  nontriviality K
  have hmem : p ∈ degreeLE K d := mem_degreeLE.2 (degree_le_of_natDegree_le hp)
  rw [← TauCeti.span_binomialPolynomialBasis_image_Iic_eq_degreeLE,
    Finsupp.mem_span_image_iff_linearCombination] at hmem
  obtain ⟨l, hl, rfl⟩ := hmem
  have hsum : Finsupp.linearCombination K (TauCeti.binomialPolynomialBasis K) l =
      ∑ k ∈ range (d + 1), l k • _root_.Ring.choose (X : K[X]) k := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset l (s := range (d + 1))
      (fun k hk ↦ by simpa [Nat.lt_succ_iff] using hl hk) _ (by simp)]
    simp
  have heval : (∑ k ∈ range (d + 1), l k • _root_.Ring.choose (X : K[X]) k).eval =
      fun x ↦ ∑ k ∈ range (d + 1), l k * _root_.Ring.choose x k := by
    ext x
    simp [Polynomial.eval_finsetSum, eval_choose_X]
  rw [hsum, heval]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp [Ring.fwdDiff_iter_sum_mul_choose_apply_zero, hk]

/-- **Newton's interpolation formula**, evaluated form. Over a commutative `ℚ`-algebra `K`, a
polynomial `p` of degree at most `d` satisfies `p (x) = ∑_{k ≤ d} Δᵏ p (0) (x choose k)` for every
`x ∈ K`. See Graham–Knuth–Patashnik, pp. 189–190, and Stanley EC1, Proposition 1.9.2(b),
p. 79. -/
theorem eval_eq_sum_fwdDiff_iter_mul_choose {p : K[X]} {d : ℕ} (hp : p.natDegree ≤ d) (x : K) :
    p.eval x = ∑ k ∈ range (d + 1), Δ_[1]^[k] p.eval 0 * _root_.Ring.choose x k := by
  conv_lhs => rw [eq_sum_fwdDiff_iter_smul_choose hp]
  simp [Polynomial.eval_finsetSum, eval_choose_X]

end Polynomial

end COMB
