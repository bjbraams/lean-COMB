/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Group.ForwardDiff
import TauCeti.Algebra.LinearRecurrence.ClosedForm
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Rational generating functions and linear recurrences

Let `Q = 1 + α₁ X + ⋯ + α_d X^d` be a polynomial of degree `d`. A sequence `f` satisfies the
linear recurrence `f (n + d) + α₁ f (n + d - 1) + ⋯ + α_d f n = 0` for all `n` exactly when its
ordinary generating function is `P / Q` with `deg P < d`. The recurrence is the linear
recurrence whose characteristic polynomial is the reversal `X^d Q(1/X)` of `Q`; when `Q` factors
as `∏ (1 - γᵢ X)^{dᵢ}` with distinct nonzero `γᵢ`, the solutions are the exponential
polynomials `∑ Pᵢ(n) γᵢⁿ` with `deg Pᵢ < dᵢ`. A polynomial sequence of degree `d` has generating
function `P / (1 - X)^{d+1}` with `deg P ≤ d` and `P(1) ≠ 0`.

## Main definitions

* `COMB.LinearRecurrence.ofDenominator Q`: the recurrence `f (n + d) = -∑ αᵢ f (n + d - i)`
  attached to a polynomial `Q` of degree `d`.

## Main results

* `COMB.PowerSeries.coeff_add_natDegree_mul_mk`: the coefficient of `X^{n+d}` in `Q ∑ f(n) Xⁿ`
  is the left side `∑ᵢ αᵢ f(n + d - i)` of the recurrence.
* `COMB.PowerSeries.exists_mul_mk_eq_iff`: `Q ∑ f(n) Xⁿ` is a polynomial of degree `< d` if and
  only if the recurrence holds.
* `COMB.PowerSeries.exists_mk_eq_mul_inv_iff`: over a field, with `Q(0) ≠ 0`, the same with
  `∑ f(n) Xⁿ = P / Q`.
* `COMB.LinearRecurrence.isSolution_ofDenominator_iff` and
  `COMB.LinearRecurrence.charPoly_ofDenominator`: the recurrence attached to `Q` and its
  characteristic polynomial `X^d Q(1/X)`.
* `COMB.PowerSeries.exists_mk_eq_mul_inv_iff_exists_eq_sum_eval_mul_pow`: the exponential
  polynomial form for `Q = ∏ (1 - γᵢ X)^{dᵢ}` over a field of characteristic zero.
* `COMB.PowerSeries.exists_mk_eval_eq_mul_inv_one_sub_X_pow`: the generating function of a
  polynomial sequence.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Theorem 4.1.1, pp. 464–465, and
  Corollary 4.3.1, p. 472.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Theorem 3.1, p. 47, Theorem 4.1, p. 69, and
  Theorem 4.3, p. 74.
-/

public section

open Finset
open scoped Polynomial PowerSeries

namespace COMB

namespace PowerSeries

open _root_.PowerSeries

variable {R : Type*} [CommRing R]

/-- The coefficient of `X^{n+d}` in `Q(X) ∑ f(m) Xᵐ`, where `d` is the degree of `Q`, is
`∑_{i=0}^{d} [Xⁱ]Q · f(n + d - i)`. -/
theorem coeff_add_natDegree_mul_mk (Q : R[X]) (f : ℕ → R) (n : ℕ) :
    coeff (n + Q.natDegree) ((Q : R⟦X⟧) * mk f) =
      ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) := by
  rw [_root_.PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe, coeff_mk]
  refine (sum_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_).symm
  rw [mem_range, not_lt] at hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- A power series is a polynomial of degree less than `d` exactly when its coefficients vanish
from `d` on. -/
theorem exists_degree_lt_eq_iff (φ : R⟦X⟧) (d : ℕ) :
    (∃ P : R[X], P.degree < d ∧ φ = P) ↔ ∀ n, coeff (n + d) φ = 0 := by
  constructor
  · rintro ⟨P, hP, rfl⟩ n
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hP (by exact_mod_cast Nat.le_add_left d n))
  · intro h
    refine ⟨trunc d φ, degree_trunc_lt φ d, ?_⟩
    ext m
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hm
    · rfl
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hm)
      rw [add_comm]
      exact h n

/-- **Rational generating functions, polynomial form.** Let `Q` be a polynomial of degree `d`
with coefficients `αᵢ = [Xⁱ]Q`. For a sequence `f`, the product `Q(X) ∑ f(n) Xⁿ` is a polynomial
`P` of degree less than `d` if and only if `∑_{i=0}^{d} αᵢ f(n + d - i) = 0` for all `n`. -/
theorem exists_mul_mk_eq_iff (Q : R[X]) (f : ℕ → R) :
    (∃ P : R[X], P.degree < Q.natDegree ∧ (Q : R⟦X⟧) * mk f = P) ↔
      ∀ n, ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) = 0 := by
  rw [exists_degree_lt_eq_iff]
  simp only [coeff_add_natDegree_mul_mk]

end PowerSeries

namespace PowerSeries

open _root_.PowerSeries

variable {K : Type*} [Field K]

/-- **Rational generating functions.** Let `K` be a field and `Q = 1 + α₁ X + ⋯ + α_d X^d` a
polynomial of degree `d` with nonzero constant term (classically `Q(0) = 1`). For a sequence
`f : ℕ → K`, `∑ f(n) Xⁿ = P / Q` for a polynomial `P` of degree less than `d` if and only if
`f (n + d) + α₁ f (n + d - 1) + ⋯ + α_d f n = 0` for all `n ≥ 0`. -/
theorem exists_mk_eq_mul_inv_iff (Q : K[X]) (hQ : Q.coeff 0 ≠ 0) (f : ℕ → K) :
    (∃ P : K[X], P.degree < Q.natDegree ∧ mk f = (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹) ↔
      ∀ n, ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) = 0 := by
  have hQ' : constantCoeff (Q : K⟦X⟧) ≠ 0 := by
    rwa [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  rw [← exists_mul_mk_eq_iff]
  refine exists_congr fun P => and_congr_right fun _ => ?_
  rw [_root_.PowerSeries.eq_mul_inv_iff_mul_eq hQ', mul_comm]

end PowerSeries

namespace LinearRecurrence

variable {R : Type*} [CommRing R]

/-- The linear recurrence `f (n + d) = -(α₁ f (n + d - 1) + ⋯ + α_d f n)` attached to a
polynomial `Q = 1 + α₁ X + ⋯ + α_d X^d` of degree `d`: its order is `d` and its coefficient of
`f (n + i)` is `-α_{d-i}`. -/
@[expose] def ofDenominator (Q : R[X]) : _root_.LinearRecurrence R :=
  ⟨Q.natDegree, fun i => -Q.coeff (Q.natDegree - i)⟩

/-- The recurrence attached to `Q` has order equal to the degree of `Q`. -/
@[simp]
theorem order_ofDenominator (Q : R[X]) : (ofDenominator Q).order = Q.natDegree := rfl

/-- In the recurrence attached to `Q` of degree `d`, the coefficient of `f(n + i)` is
`-[X^{d-i}] Q`. -/
@[simp]
theorem coeffs_ofDenominator (Q : R[X]) (i : Fin Q.natDegree) :
    (ofDenominator Q).coeffs i = -Q.coeff (Q.natDegree - i) := rfl

/-- If `Q(0) = 1`, a sequence solves the recurrence attached to `Q` if and only if
`∑_{i=0}^{d} [Xⁱ]Q · f(n + d - i) = 0` for all `n`. -/
theorem isSolution_ofDenominator_iff {Q : R[X]} (hQ : Q.coeff 0 = 1) (f : ℕ → R) :
    (ofDenominator Q).IsSolution f ↔
      ∀ n, ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) = 0 := by
  refine forall_congr' fun n => ?_
  have hsum : ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) =
      f (n + Q.natDegree) + ∑ j ∈ range Q.natDegree, Q.coeff (Q.natDegree - j) * f (n + j) := by
    rw [sum_range_succ', hQ, one_mul, Nat.sub_zero, add_comm, ← sum_range_reflect]
    refine congrArg _ (sum_congr rfl fun j hj => ?_)
    have hj' := mem_range.1 hj
    rw [show Q.natDegree - 1 - j + 1 = Q.natDegree - j by omega,
      show n + Q.natDegree - (Q.natDegree - j) = n + j by omega]
  rw [hsum, add_eq_zero_iff_eq_neg, ← sum_neg_distrib,
    ← Fin.sum_univ_eq_sum_range (fun j => -(Q.coeff (Q.natDegree - j) * f (n + j)))]
  exact Iff.of_eq (congrArg _ (sum_congr rfl fun j _ => neg_mul _ _))

/-- If `Q(0) = 1`, the characteristic polynomial of the recurrence attached to `Q` is the
reversal `X^d Q(1/X)` of `Q`. -/
theorem charPoly_ofDenominator {Q : R[X]} (hQ : Q.coeff 0 = 1) :
    (ofDenominator Q).charPoly = Q.reflect Q.natDegree := by
  ext i
  rw [_root_.LinearRecurrence.charPoly, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
    Polynomial.coeff_reflect]
  have hs : ∑ b : Fin (ofDenominator Q).order,
      (Polynomial.monomial (b : ℕ) ((ofDenominator Q).coeffs b)).coeff i =
      ∑ j ∈ range Q.natDegree, if j = i then -Q.coeff (Q.natDegree - j) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if j = i then -Q.coeff (Q.natDegree - j) else 0)]
    exact sum_congr rfl fun b _ => by rw [Polynomial.coeff_monomial, Finsupp.single_apply]; rfl
  rw [hs, sum_ite_eq', Polynomial.coeff_monomial, Finsupp.single_apply, order_ofDenominator]
  rcases lt_trichotomy i Q.natDegree with h | rfl | h
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h.ne'), ite_eq_left (mem_range.2 h),
      Polynomial.revAt_le h.le]
    ring
  · simp [Polynomial.revAt_le le_rfl, hQ]
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h.ne),
      ite_eq_right_iff.2 (fun h' => absurd (mem_range.1 h') h.not_gt)]
    have : Polynomial.revAt Q.natDegree i = i := by
      rw [← Polynomial.revAtFun_eq, Polynomial.revAtFun, ite_eq_right h.not_ge]
    rw [this, Polynomial.coeff_eq_zero_of_natDegree_lt h]
    simp

end LinearRecurrence

namespace Polynomial

open _root_.Polynomial

variable {K : Type*} [Field K]

/-- Reversal is multiplicative on finite products over a field. -/
theorem reverse_prod {ι : Type*} (s : Finset ι) (p : ι → K[X]) :
    (∏ i ∈ s, p i).reverse = ∏ i ∈ s, (p i).reverse := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reverse_C (1 : K)
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, reverse_mul_of_domain, ih]

/-- Reversal commutes with powers over a field. -/
theorem reverse_pow (p : K[X]) (n : ℕ) : (p ^ n).reverse = p.reverse ^ n := by
  simpa using reverse_prod (Finset.range n) fun _ => p

/-- The reversal of `1 - γ X` is `X - γ` for `γ ≠ 0`. -/
theorem reverse_one_sub_C_mul_X {γ : K} (hγ : γ ≠ 0) : (1 - C γ * X).reverse = X - C γ := by
  have h : (1 - C γ * X : K[X]) = C (-γ) * X + C 1 := by simp [sub_eq_neg_add]
  rw [h, reverse_add_C, reverse_mul_X, reverse_C, natDegree_C_mul_X _ (neg_ne_zero.2 hγ),
    pow_one, map_one, one_mul, map_neg, neg_add_eq_sub]

/-- The roots of `∏ᵢ (X - γᵢ)^{dᵢ}` are the `γᵢ`, each `dᵢ` times. -/
theorem roots_prod_X_sub_C_pow {r : ℕ} (γ : Fin r → K) (d : Fin r → ℕ) :
    (∏ i, (X - C (γ i)) ^ d i).roots = ∑ i, d i • {γ i} := by
  rw [roots_prod _ _ (prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp only [roots_pow, roots_X_sub_C]
  rfl

end Polynomial

namespace PowerSeries

open _root_.PowerSeries

variable {K : Type*} [Field K] [CharZero K]

/-- **Rational generating functions, exponential-polynomial form.** Let `K` be a field of
characteristic zero and `Q = ∏ᵢ (1 - γᵢ X)^{dᵢ}` with distinct nonzero `γᵢ`. For a sequence
`f : ℕ → K`, `∑ f(n) Xⁿ = P / Q` for a polynomial `P` of degree less than `deg Q` if and only if
`f(n) = ∑ᵢ Pᵢ(n) γᵢⁿ` for polynomials `Pᵢ` with `deg Pᵢ < dᵢ`. -/
theorem exists_mk_eq_mul_inv_iff_exists_eq_sum_eval_mul_pow {r : ℕ} (γ : Fin r → K)
    (hγ : Function.Injective γ) (hγ₀ : ∀ i, γ i ≠ 0) (d : Fin r → ℕ) (f : ℕ → K) :
    (∃ P : K[X], P.degree < (∏ i, (1 - Polynomial.C (γ i) * Polynomial.X) ^ d i).natDegree ∧
        mk f =
          (P : K⟦X⟧) * ((∏ i, (1 - Polynomial.C (γ i) * Polynomial.X) ^ d i : K[X]) : K⟦X⟧)⁻¹) ↔
      ∃ P : Fin r → K[X], (∀ i, (P i).degree < d i) ∧
        ∀ n : ℕ, f n = ∑ i, (P i).eval (n : K) * γ i ^ n := by
  classical
  set Q := ∏ i, (1 - Polynomial.C (γ i) * Polynomial.X) ^ d i with hQdef
  set C := ∏ i, (Polynomial.X - Polynomial.C (γ i)) ^ d i with hCdef
  have hQ0 : Q.coeff 0 = 1 := by
    simp [hQdef, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  have hchar : (LinearRecurrence.ofDenominator Q).charPoly = C := by
    rw [LinearRecurrence.charPoly_ofDenominator hQ0]
    change Q.reverse = C
    rw [hQdef, Polynomial.reverse_prod]
    exact prod_congr rfl fun i _ => by
      rw [Polynomial.reverse_pow, Polynomial.reverse_one_sub_C_mul_X (hγ₀ i)]
  have hsplit : C.Splits := Polynomial.Splits.prod fun i _ => (Polynomial.Splits.X_sub_C _).pow _
  have hC0 : C.coeff 0 ≠ 0 := by
    simp only [hCdef, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    exact prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (neg_ne_zero.2 (hγ₀ i))
  have hroots := Polynomial.roots_prod_X_sub_C_pow γ d
  have hcount : ∀ j, C.rootMultiplicity (γ j) = d j := fun j => by
    rw [← Polynomial.count_roots, hroots, Multiset.count_sum']
    simp [Multiset.count_singleton, hγ.eq_iff]
  have hmem : ∀ θ, θ ∈ C.roots ↔ ∃ i, d i ≠ 0 ∧ γ i = θ := fun θ => by
    rw [hroots, Multiset.mem_sum]
    simp [eq_comm]
  have htoFinset : C.roots.toFinset = (univ.filter fun i => d i ≠ 0).image γ := by
    ext θ
    simp [hmem]
  rw [exists_mk_eq_mul_inv_iff Q (by rw [hQ0]; exact one_ne_zero) f,
    ← LinearRecurrence.isSolution_ofDenominator_iff hQ0,
    _root_.LinearRecurrence.isSolution_iff_exists_eq_sum_eval_mul_pow
      (E := LinearRecurrence.ofDenominator Q) (by rw [hchar]; exact hsplit)
      (by rw [hchar]; exact hC0), hchar, htoFinset]
  have hsum : ∀ (P : Fin r → K[X]), (∀ i, (P i).degree < d i) → ∀ n : ℕ,
      ∑ θ ∈ (univ.filter fun i => d i ≠ 0).image γ,
        (∑ i, if γ i = θ then P i else 0).eval (n : K) * θ ^ n =
      ∑ i, (P i).eval (n : K) * γ i ^ n := fun P hP n => by
    rw [sum_image fun i _ j _ h => hγ h, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [show (∑ j, if γ j = γ i then P j else 0) = P i by simp [hγ.eq_iff]]
    · have hdi : d i = 0 := not_not.1 hi
      have : P i = 0 := by
        by_contra h'
        have h := hP i
        rw [hdi, Nat.cast_zero] at h
        exact not_lt.2 (Polynomial.zero_le_degree_iff.2 h') h
      simp [this]
  constructor
  · rintro ⟨P, hP, hf⟩
    refine ⟨fun i => if d i = 0 then 0 else P (γ i), fun i => ?_, fun n => ?_⟩
    · beta_reduce
      split_ifs with hi
      · rw [Polynomial.degree_zero, hi, Nat.cast_zero]
        exact WithBot.bot_lt_coe 0
      · rw [← hcount i]
        exact hP _ ((hmem _).2 ⟨i, hi, rfl⟩)
    · rw [hf n, sum_image fun i _ j _ h => hγ h, sum_filter]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp_all
  · rintro ⟨P, hP, hf⟩
    refine ⟨fun θ => ∑ i, if γ i = θ then P i else 0, fun θ hθ => ?_, fun n => ?_⟩
    · obtain ⟨i, -, rfl⟩ := (hmem θ).1 hθ
      beta_reduce
      rw [show (∑ j, if γ j = γ i then P j else 0) = P i by simp [hγ.eq_iff], hcount]
      exact hP i
    · rw [hf n, hsum P hP n]

open fwdDiff in
/-- The coefficient of `X^{m+N}` in `(1 - X)^N ∑ g(n) Xⁿ` is the `N`-th forward difference of `g`
at `m`. -/
theorem coeff_add_one_sub_X_pow_mul_mk {R : Type*} [CommRing R] (g : R → R) (N m : ℕ) :
    coeff (m + N) ((1 - X : R⟦X⟧) ^ N * mk fun n => g n) = (Δ_[1]^[N] g) (m : R) := by
  have hX : (1 - X : R⟦X⟧) ^ N = rescale (-1) (((1 + Polynomial.X) ^ N : R[X]) : R⟦X⟧) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, map_pow,
      map_add, map_one, rescale_X, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]
  have hc : ∀ i, coeff i ((1 - X : R⟦X⟧) ^ N) = (-1) ^ i * (N.choose i : R) := fun i => by
    rw [hX, coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, fwdDiff_iter_eq_sum_shift]
  simp only [hc, coeff_mk]
  rw [← sum_subset (range_subset_range.2 (by omega : N + 1 ≤ m + N + 1)) fun i _ hi => by
    rw [Nat.choose_eq_zero_of_lt (by simpa using hi), Nat.cast_zero, mul_zero, zero_mul],
    ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.1 hk
  rw [show N + 1 - 1 - k = N - k by omega, Nat.choose_symm (by omega),
    show m + N - (N - k) = m + k by omega, zsmul_eq_mul, nsmul_one]
  push_cast
  ring

/-- **Generating function of a polynomial sequence.** Over a field of characteristic zero, if
`p` is a polynomial of degree `d`, then `∑ p(n) Xⁿ = P / (1 - X)^{d+1}` for a polynomial `P`
with `deg P ≤ d` and `P(1) ≠ 0`. -/
theorem exists_mk_eval_eq_mul_inv_one_sub_X_pow {p : K[X]} (hp : p ≠ 0) :
    ∃ P : K[X], P.natDegree ≤ p.natDegree ∧ P.eval 1 ≠ 0 ∧
      mk (fun n => p.eval (n : K)) = (P : K⟦X⟧) * ((1 - X : K⟦X⟧) ^ (p.natDegree + 1))⁻¹ := by
  set d := p.natDegree
  set G := (1 - X : K⟦X⟧) ^ (d + 1) * mk fun n => p.eval (n : K)
  have hG : ∀ m, coeff (m + (d + 1)) G = 0 := fun m => by
    rw [coeff_add_one_sub_X_pow_mul_mk (fun x => p.eval x),
      Polynomial.fwdDiff_iter_degree_add_one_eq_zero]
    rfl
  obtain ⟨P, hPdeg, hP⟩ := (PowerSeries.exists_degree_lt_eq_iff G (d + 1)).2 (by exact_mod_cast hG)
  have hunit : constantCoeff ((1 - X : K⟦X⟧) ^ (d + 1)) ≠ 0 := by simp
  have hPd : P.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN =>
    Polynomial.coeff_eq_zero_of_degree_lt (hPdeg.trans_le (by exact_mod_cast hN))
  refine ⟨P, hPd, ?_, ?_⟩
  · -- `P(1) = ∑_{j ≤ d} [Xʲ] G = [X^d] (1 - X)^d ∑ p(n) Xⁿ = Δ^d p (0) = d! lc(p)`.
    have h1 : P.eval 1 = coeff d (mk 1 * G) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPd), coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      rw [coeff_mk, Pi.one_apply, one_mul, one_pow, mul_one, hP, Polynomial.coeff_coe,
        show d + 1 - 1 - j = d - j by omega]
    have h2 : mk 1 * G = (1 - X : K⟦X⟧) ^ d * mk fun n => p.eval (n : K) := by
      calc mk 1 * G = (mk 1 * (1 - X)) * ((1 - X : K⟦X⟧) ^ d * mk fun n => p.eval (n : K)) := by
            simp only [G]
            ring
        _ = _ := by rw [mk_one_mul_one_sub_eq_one, one_mul]
    have h3 := coeff_add_one_sub_X_pow_mul_mk (fun x => p.eval x) d 0
    rw [zero_add, Polynomial.fwdDiff_iter_degree_eq_factorial] at h3
    rw [h1, h2, h3]
    simp only [Pi.smul_apply, Pi.natCast_apply, smul_eq_mul]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hp)
      (by exact_mod_cast p.natDegree.factorial_ne_zero)
  · rw [eq_mul_inv_iff_mul_eq hunit, mul_comm, ← hP]

end PowerSeries

end COMB
