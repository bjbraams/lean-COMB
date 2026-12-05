/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Partitions.QPochhammer
public import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# The `q`-binomial theorem and Euler's identities

We work in the ring `R⟦q⟧⟦z⟧` of formal power series in `z` whose coefficients are formal power
series in `q`, written `R⟦X⟧⟦X⟧` with the inner `X` for `q` and the outer `X` for `z`; both
carry the coefficientwise (pi) topology. The infinite product
`(a z; q)_∞ = ∏_{i ≥ 0} (1 - a qⁱ z)` converges in this topology for every `a ∈ R⟦q⟧`, and we
prove

* the `q`-binomial theorem `∑ₙ (a; q)ₙ / (q; q)ₙ zⁿ = (a z; q)_∞ / (z; q)_∞`,
* Euler's first identity `∑ₙ zⁿ / (q; q)ₙ = 1 / (z; q)_∞`,
* Euler's second identity `∑ₙ q^{n(n-1)/2} zⁿ / (q; q)ₙ = (-z; q)_∞`,

the first two in the form obtained by multiplying by `(z; q)_∞`.

The proofs use the `q`-difference equation: substituting `z ↦ q z` (Mathlib's `rescale`), each
side `K` satisfies `K(z) = (1 - a z) K(q z)`, and such a `K` is determined by its constant
coefficient.

## Main results

* `COMB.PowerSeries.continuous_rescale`: `rescale c` is continuous.
* `COMB.PowerSeries.eq_of_eq_one_sub_C_mul_X_mul_rescale`: uniqueness for the `q`-difference
  equation `K(z) = (1 - a z) K(q z)`.
* `COMB.PowerSeries.tprod_eq_one_sub_C_mul_X_mul_rescale`: `(a z; q)_∞ = (1 - a z) (a q z; q)_∞`.
* `COMB.PowerSeries.multipliable_one_sub_C_mul_X`: the product `(a z; q)_∞` converges.
* `COMB.PowerSeries.mk_qPochhammer_mul_tprod`: the `q`-binomial theorem.
* `COMB.PowerSeries.mk_inverse_qPochhammer_mul_tprod`: Euler's first identity.
* `COMB.PowerSeries.hasProd_one_add_C_mul_X`: Euler's second identity.

## References

* NIST Digital Library of Mathematical Functions, 17.2.37, p. 421, and 17.5.1–17.5.4, p. 423.
* I. P. Goulden and D. M. Jackson, *Combinatorial Enumeration*, 2.6.14, p. 105.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Proposition 1.8.6, pp. 65–66,
  and the `q`-exponential identity on p. 67.
-/

public section

open Finset _root_.PowerSeries
open scoped PowerSeries.WithPiTopology

namespace COMB

namespace PowerSeries

/-- Over a topological commutative semiring, the substitution `rescale c : f(z) ↦ f(c z)` is
continuous for the coefficientwise topology. -/
theorem continuous_rescale {S : Type*} [CommSemiring S] [TopologicalSpace S] [ContinuousMul S]
    (c : S) : Continuous (rescale c : S⟦X⟧ → S⟦X⟧) := by
  refine continuous_iff_continuousAt.mpr fun f ↦ ?_
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  simp only [coeff_rescale]
  exact (continuous_const.mul (WithPiTopology.continuous_coeff S d)).tendsto f

/-- The substitution `f(z) ↦ f(c z)` fixes constants. -/
theorem rescale_C {S : Type*} [CommSemiring S] (c b : S) : rescale c (C b) = C b := by
  refine _root_.PowerSeries.ext fun n ↦ ?_
  rw [coeff_rescale, coeff_C]
  split_ifs with h <;> simp [h]

variable {R : Type*} [CommRing R]

/-- The coefficients of `(1 - b z) F(z)` in `S⟦z⟧`. -/
theorem coeff_succ_one_sub_C_mul_X_mul {S : Type*} [CommRing S] (b : S) (F : S⟦X⟧) (n : ℕ) :
    coeff (n + 1) ((1 - C b * X) * F) = coeff (n + 1) F - b * coeff n F := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul]

/-- **Uniqueness for the `q`-difference equation.** In `R⟦q⟧⟦z⟧`, a series `K` with
`K(z) = (1 - a z) K(q z)` is determined by its constant coefficient. -/
theorem eq_of_eq_one_sub_C_mul_X_mul_rescale {a : R⟦X⟧} {K L : R⟦X⟧⟦X⟧}
    (hK : K = (1 - C a * X) * rescale (X : R⟦X⟧) K)
    (hL : L = (1 - C a * X) * rescale (X : R⟦X⟧) L) (h0 : constantCoeff K = constantCoeff L) :
    K = L := by
  refine _root_.PowerSeries.ext fun n ↦ ?_
  induction n with
  | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using h0
  | succ n ih =>
    have hu : IsUnit (1 - X ^ (n + 1) : R⟦X⟧) := by
      rw [isUnit_iff_constantCoeff]
      simp
    have eK := congrArg (coeff (n + 1)) hK
    have eL := congrArg (coeff (n + 1)) hL
    rw [coeff_succ_one_sub_C_mul_X_mul, coeff_rescale, coeff_rescale] at eK eL
    refine hu.mul_left_cancel ?_
    linear_combination eK - eL - a * X ^ n * ih

/-- The constant coefficient of `(1 - a z) F(q z)`. -/
theorem constantCoeff_one_sub_C_mul_X_mul_rescale (a : R⟦X⟧) (F : R⟦X⟧⟦X⟧) :
    constantCoeff ((1 - C a * X) * rescale (X : R⟦X⟧) F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, sub_mul, one_mul,
    map_sub, mul_assoc, coeff_C_mul, coeff_zero_X_mul, mul_zero, sub_zero, coeff_rescale,
    pow_zero, one_mul]

/-- The series `F(z) = ∑ₙ (a; q)ₙ / (q; q)ₙ zⁿ` satisfies `F(z) (1 - z) = (1 - a z) F(q z)`. -/
theorem mk_qPochhammer_mul_one_sub_X (a : R⟦X⟧) :
    (mk (fun n ↦ qPochhammer a X n * Ring.inverse (qPochhammer (X : R⟦X⟧) X n)) : R⟦X⟧⟦X⟧) *
        (1 - X) =
      (1 - C a * X) * rescale (X : R⟦X⟧)
        (mk fun n ↦ qPochhammer a X n * Ring.inverse (qPochhammer (X : R⟦X⟧) X n) : R⟦X⟧⟦X⟧) := by
  refine _root_.PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_one_sub_C_mul_X_mul_rescale]
    simp
  | succ n =>
    rw [coeff_succ_one_sub_C_mul_X_mul, mul_sub, mul_one, map_sub, coeff_succ_mul_X,
      coeff_rescale, coeff_rescale, coeff_mk, coeff_mk, qPochhammer_succ]
    have h := inverse_qPochhammer_succ_mul (R := R) n
    linear_combination (qPochhammer a X n * (1 - a * X ^ n) : R⟦X⟧) * h

variable [TopologicalSpace R]

/-- For every `a ∈ R⟦q⟧` the factors `1 - a qⁱ z` of `(a z; q)_∞` form a multipliable family in
`R⟦q⟧⟦z⟧`. -/
theorem multipliable_one_sub_C_mul_X (a : R⟦X⟧) :
    Multipliable fun i : ℕ ↦ (1 - C (a * X ^ i) * X : R⟦X⟧⟦X⟧) := by
  simp_rw [sub_eq_add_neg]
  refine multipliable_one_add_of_summable_prod ?_
  have hprod (s : Finset ℕ) : ∏ i ∈ s, -(C (a * X ^ i) * X : R⟦X⟧⟦X⟧) =
      C ((-a) ^ #s * X ^ (∑ i ∈ s, i)) * X ^ #s := by
    rw [prod_neg, prod_mul_distrib, ← map_prod, prod_mul_distrib, prod_const, prod_const,
      prod_pow_eq_pow_sum, neg_pow a]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  simp_rw [hprod]
  refine (WithPiTopology.summable_iff_summable_coeff _).mpr fun m ↦
    (WithPiTopology.summable_iff_summable_coeff _).mpr fun j ↦ ?_
  refine summable_of_hasFiniteSupport <| ((range (j + 1)).powerset.finite_toSet).subset ?_
  intro s hs
  simp only [Function.mem_support, coeff_C_mul_X_pow] at hs
  rw [mem_coe, mem_powerset]
  intro i hi
  rw [mem_range]
  by_contra hij
  refine hs ?_
  split_ifs
  · have := single_le_sum (f := fun i ↦ i) (fun _ _ ↦ Nat.zero_le _) hi
    simp [coeff_mul_X_pow', show ¬ (∑ i ∈ s, i ≤ j) by omega]
  · rfl

/-- `(a z; q)_∞` has constant coefficient `1`. -/
theorem constantCoeff_tprod_one_sub_C_mul_X [T2Space R] (a : R⟦X⟧) :
    constantCoeff (∏' i : ℕ, (1 - C (a * X ^ i) * X : R⟦X⟧⟦X⟧)) = 1 := by
  rw [(multipliable_one_sub_C_mul_X a).map_tprod _ (WithPiTopology.continuous_constantCoeff _)]
  simp

/-- The `q`-difference equation `(a z; q)_∞ = (1 - a z) (a q z; q)_∞`. -/
theorem tprod_eq_one_sub_C_mul_X_mul_rescale [IsTopologicalRing R] [T2Space R] (a : R⟦X⟧) :
    ∏' i : ℕ, (1 - C (a * X ^ i) * X : R⟦X⟧⟦X⟧) =
      (1 - C a * X) * rescale (X : R⟦X⟧) (∏' i : ℕ, (1 - C (a * X ^ i) * X)) := by
  have hshift (i : ℕ) : (1 - C (a * X ^ (i + 1)) * X : R⟦X⟧⟦X⟧) =
      1 - C (a * X * X ^ i) * X := by
    rw [pow_succ', mul_assoc]
  have hm : Multipliable fun i : ℕ ↦ (1 - C (a * X ^ (i + 1)) * X : R⟦X⟧⟦X⟧) := by
    simpa only [hshift] using multipliable_one_sub_C_mul_X (a * X)
  rw [(multipliable_one_sub_C_mul_X a).map_tprod _ (continuous_rescale _),
    tprod_eq_zero_mul' (f := fun i : ℕ ↦ (1 - C (a * X ^ i) * X : R⟦X⟧⟦X⟧)) hm,
    pow_zero, mul_one]
  congr 1
  refine tprod_congr fun i ↦ ?_
  rw [map_sub, map_one, map_mul (rescale (X : R⟦X⟧)), rescale_X, rescale_C, pow_succ]
  simp only [map_mul]
  ring

variable [IsTopologicalRing R] [T2Space R]

/-- **The `q`-binomial theorem.** For every `a ∈ R⟦q⟧`, in `R⟦q⟧⟦z⟧`,
`(∑ₙ (a; q)ₙ / (q; q)ₙ zⁿ) (z; q)_∞ = (a z; q)_∞`. -/
theorem mk_qPochhammer_mul_tprod (a : R⟦X⟧) :
    mk (fun n ↦ qPochhammer a X n * Ring.inverse (qPochhammer (X : R⟦X⟧) X n)) *
        ∏' i : ℕ, (1 - C (X ^ i) * X : R⟦X⟧⟦X⟧) =
      ∏' i : ℕ, (1 - C (a * X ^ i) * X : R⟦X⟧⟦X⟧) := by
  have hE := tprod_eq_one_sub_C_mul_X_mul_rescale (R := R) 1
  simp only [one_mul, map_one] at hE
  refine eq_of_eq_one_sub_C_mul_X_mul_rescale (a := a) ?_
    (tprod_eq_one_sub_C_mul_X_mul_rescale a) ?_
  · conv_lhs => rw [hE, ← mul_assoc, mk_qPochhammer_mul_one_sub_X, mul_assoc, ← map_mul]
  · have h1 := constantCoeff_tprod_one_sub_C_mul_X (R := R) 1
    simp only [one_mul] at h1
    rw [map_mul, h1, constantCoeff_tprod_one_sub_C_mul_X, mul_one,
      ← coeff_zero_eq_constantCoeff_apply]
    simp

/-- **Euler's first identity.** In `R⟦q⟧⟦z⟧`, `(∑ₙ zⁿ / (q; q)ₙ) (z; q)_∞ = 1`. -/
theorem mk_inverse_qPochhammer_mul_tprod :
    mk (fun n ↦ Ring.inverse (qPochhammer (X : R⟦X⟧) X n)) *
        ∏' i : ℕ, (1 - C (X ^ i) * X : R⟦X⟧⟦X⟧) = 1 := by
  have h := mk_qPochhammer_mul_tprod (R := R) 0
  simpa using h

/-- **Euler's second identity.** In `R⟦q⟧⟦z⟧`, the product `(-z; q)_∞ = ∏_{i ≥ 0} (1 + qⁱ z)`
converges to `∑ₙ q^{n(n-1)/2} zⁿ / (q; q)ₙ`. -/
theorem hasProd_one_add_C_mul_X :
    HasProd (fun i : ℕ ↦ (1 + C (X ^ i) * X : R⟦X⟧⟦X⟧))
      (mk fun n ↦ X ^ (n * (n - 1) / 2) * Ring.inverse (qPochhammer (X : R⟦X⟧) X n)) := by
  have hf (i : ℕ) : (1 + C (X ^ i) * X : R⟦X⟧⟦X⟧) = 1 - C (-1 * X ^ i) * X := by
    rw [neg_one_mul, map_neg, neg_mul, sub_neg_eq_add]
  simp_rw [hf]
  convert (multipliable_one_sub_C_mul_X (R := R) (-1)).hasProd using 1
  refine (eq_of_eq_one_sub_C_mul_X_mul_rescale (a := (-1 : R⟦X⟧)) ?_
    (tprod_eq_one_sub_C_mul_X_mul_rescale (-1)) ?_)
  · refine _root_.PowerSeries.ext fun n ↦ ?_
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_one_sub_C_mul_X_mul_rescale]
    | succ n =>
      rw [coeff_succ_one_sub_C_mul_X_mul, coeff_rescale, coeff_rescale, coeff_mk, coeff_mk,
        Nat.add_sub_cancel, show (n + 1) * n / 2 = n * (n - 1) / 2 + n from Nat.triangle_succ n]
      have h := inverse_qPochhammer_succ_mul (R := R) n
      linear_combination (X : R⟦X⟧) ^ (n * (n - 1) / 2 + n) * h
  · rw [constantCoeff_tprod_one_sub_C_mul_X, ← coeff_zero_eq_constantCoeff_apply]
    simp

end PowerSeries

end COMB
