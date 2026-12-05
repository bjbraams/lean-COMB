/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.GeneratingFunctions.Necklace
public import Mathlib.Data.List.Cycle
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Rat
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Substitution
import COMB.FormalSeries.Powers
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Unlabelled combinatorial classes

A combinatorial class is a type of objects with a size function; when every size class is finite
and no object has size `0`, its ordinary generating function is `A(x) = ∑ aₙ xⁿ` with
`aₙ = #{a | |a| = n}`. The sequence, multiset, powerset (set without repetition) and cycle
constructions take finite lists, finite multisets, finite sets and nonempty cyclic lists
(lists up to rotation) of objects, with the size of a compound object the sum of the sizes of its
components. Their ordinary generating functions are

* `SEQ`: `(1 - A)⁻¹`;
* `MSET`: `∏_{n ≥ 1} (1 - xⁿ)^{-aₙ} = exp (∑_{k ≥ 1} A(xᵏ) / k)`;
* `PSET`: `∏_{n ≥ 1} (1 + xⁿ)^{aₙ} = exp (∑_{k ≥ 1} (-1)^{k-1} A(xᵏ) / k)`;
* `CYC`: `∑_{k ≥ 1} φ(k) / k · log (1 - A(xᵏ))⁻¹`, with Euler's totient `φ`.

Infinite sums and products of power series are taken in the coefficientwise topology
`PowerSeries.WithPiTopology`, and `A(xᵏ)` is the substitution of `xᵏ` into `A`.

## Main definitions

* `COMB.CombinatorialClass`: a type with a size function.
* `COMB.CombinatorialClass.count`, `COMB.CombinatorialClass.ogf`: counting sequence and ordinary
  generating function.
* `COMB.CombinatorialClass.seq`, `COMB.CombinatorialClass.mset`, `COMB.CombinatorialClass.pset`,
  `COMB.CombinatorialClass.cyc`: the constructions.

## Main results

* `COMB.CombinatorialClass.ogf_seq`: the sequence construction.
* `COMB.CombinatorialClass.hasProd_ogf_mset`, `COMB.CombinatorialClass.ogf_mset_eq_exp`: the
  multiset construction.
* `COMB.CombinatorialClass.hasProd_ogf_pset`, `COMB.CombinatorialClass.ogf_pset_eq_exp`: the
  powerset construction.
* `COMB.CombinatorialClass.ogf_cyc`: the cycle construction.

## Implementation notes

The product forms are proved coefficientwise: the coefficient of `x^d` only involves the finitely
many objects of size at most `d`, and over these the coefficient of `x^d` in
`∏_t (1 + x^{|t|})` counts subsets and in `∏_t (1 - x^{|t|})⁻¹` counts multisets of total
size `d` (through Mathlib's `PowerSeries.coeff_prod` and `Finset.finsuppAntidiag`).

The exponential forms follow from `COMB.PowerSeries.hasProd_pow_subst_X_pow`: for `f` with
constant coefficient one, the partial products of `∏_{n ≥ 1} f(xⁿ)^{aₙ}` are exponentials of
finite sums, since the formal logarithm turns products into sums and commutes with `x ↦ xⁿ`, and
these finite sums agree with `∑_{k ≥ 1} [xᵏ] log f · A(xᵏ)` below degree `d + 1`. This uses
TauCeti's formal logarithm API (`PowerSeries.logOf_mul`, `PowerSeries.logOf_prod`,
`PowerSeries.logOf_inj`, `PowerSeries.logOf_subst_exp`, `PowerSeries.subst_exp_logOf`,
`PowerSeries.logOf_one_sub_C_mul_X` in `TauCeti.RingTheory.PowerSeries.Log`).

The cycle construction is counted by Burnside's lemma for the rotation action of `ZMod n` on
sequences of length `n` (`COMB.Necklace.card_necklaces_mul_eq_sum_totient`), and the resulting
double sum over `k ∣ n` is reindexed by `n = k t` (`COMB.PowerSeries.sum_necklace_reindex`).

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Theorem I.1, p. 27.
* H. S. Wilf, *generatingfunctionology*, Theorem 3.21, equation (3.32), p. 100.
-/

public section

open Finset
open scoped PowerSeries PowerSeries.WithPiTopology

namespace COMB

universe u

/-- Multisets of total weight `d`, for a weight `w` that is positive everywhere and at most `d`
only on `T`, correspond to their weighted multiplicity functions `i ↦ w(i) · mult(i)`: the
functions `l` supported on `T` with `∑ l = d` and `w(i) ∣ l(i)`. -/
theorem natCard_multiset_weight_eq {α : Type*} [DecidableEq α] (T : Finset α) (w : α → ℕ)
    (d : ℕ) (hw : ∀ a, w a ≠ 0) (hT : ∀ a, w a ≤ d → a ∈ T) :
    Nat.card {M : Multiset α // (M.map w).sum = d} =
      #{l ∈ T.finsuppAntidiag d | ∀ i ∈ T, w i ∣ l i} := by
  have hc : ∀ (l : α →₀ ℕ) j, Multiset.count j (∑ i ∈ T, Multiset.replicate (l i / w i) i) =
      if j ∈ T then l j / w j else 0 := fun l j => by
    simp [Multiset.count_sum', Multiset.count_replicate]
  have hφ : ∀ (M : Multiset α) j,
      Multiset.toFinsupp (M.bind fun a => Multiset.replicate (w a) a) j =
        Multiset.count j M * w j := fun M j => by
    rw [Multiset.toFinsupp_apply]
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ih =>
      rw [Multiset.cons_bind, Multiset.count_add, ih]
      by_cases h : a = j
      · subst h
        simp [add_mul, add_comm]
      · simp [Multiset.count_replicate, h, Ne.symm h]
  have hsum : ∀ M : Multiset α, M.toFinset ⊆ T →
      (M.map w).sum = ∑ i ∈ T, Multiset.count i M * w i := fun M hM => by
    rw [Finset.sum_multiset_map_count]
    refine sum_subset hM fun i _ hi => ?_
    rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hi
    simp [hi]
  have hsub : ∀ M : Multiset α, (M.map w).sum = d → M.toFinset ⊆ T := fun M hM i hi => by
    refine hT i (hM ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem w ?_))
    exact Multiset.mem_toFinset.1 hi
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun M => ⟨Multiset.toFinsupp (M.1.bind fun a => Multiset.replicate (w a) a), ?_⟩
      invFun := fun l => ⟨∑ i ∈ T, Multiset.replicate (l.1 i / w i) i, ?_⟩
      left_inv := fun M => ?_
      right_inv := fun l => ?_ }
  · have hM := hsub M.1 M.2
    rw [mem_filter, mem_finsuppAntidiag]
    refine ⟨⟨?_, fun i hi => ?_⟩, fun i _ => ?_⟩
    · simp_rw [hφ]
      rw [← hsum M.1 hM, M.2]
    · rw [Finsupp.mem_support_iff, hφ] at hi
      exact hM (Multiset.mem_toFinset.2 (Multiset.count_ne_zero.1 (left_ne_zero_of_mul hi)))
    · rw [hφ]
      exact dvd_mul_left _ _
  · have hl := mem_filter.1 l.2
    rw [mem_finsuppAntidiag] at hl
    have hsub' : (∑ i ∈ T, Multiset.replicate (l.1 i / w i) i).toFinset ⊆ T := fun j hj => by
      rw [Multiset.mem_toFinset, ← Multiset.count_ne_zero, hc] at hj
      by_contra h
      exact hj (ite_eq_right h)
    rw [hsum _ hsub']
    refine Eq.trans (sum_congr rfl fun i hi => ?_) hl.1.1
    simp only [hc, hi, ↓reduceIte]
    exact Nat.div_mul_cancel (hl.2 i hi)
  · have hM := hsub M.1 M.2
    refine Subtype.ext (Multiset.ext.2 fun j => ?_)
    rw [hc]
    split_ifs with hj
    · rw [hφ, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (hw j))]
    · rw [eq_comm, Multiset.count_eq_zero]
      exact fun h => hj (hM (Multiset.mem_toFinset.2 h))
  · have hl := mem_filter.1 l.2
    rw [mem_finsuppAntidiag] at hl
    refine Subtype.ext (Finsupp.ext fun j => ?_)
    rw [hφ, hc]
    split_ifs with hj
    · exact Nat.div_mul_cancel (hl.2 j hj)
    · rw [zero_mul, eq_comm, ← Finsupp.notMem_support_iff]
      exact fun h => hj (hl.1.2 h)

namespace PowerSeries

/-- If `Q ≡ 1` modulo `x^{d+1}`, then `P Q` and `P` have the same coefficient of `x^d`. -/
theorem coeff_mul_eq_of_X_pow_dvd_sub_one {P Q : ℚ⟦X⟧} {d : ℕ}
    (hQ : PowerSeries.X ^ (d + 1) ∣ Q - 1) :
    PowerSeries.coeff d (P * Q) = PowerSeries.coeff d P := by
  obtain ⟨R, hR⟩ := hQ
  have h : P * Q = P + PowerSeries.X ^ (d + 1) * (P * R) := by
    rw [mul_left_comm, ← hR]
    ring
  rw [h, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), add_zero]

/-- A product `∏ₙ f n` with `f n ≡ 1` modulo `x^{n+1}` converges coefficientwise to `L` as soon
as the coefficient of `x^d` in `∏_{n < d} f n` is that of `L` for every `d`. -/
theorem hasProd_of_coeff {f : ℕ → ℚ⟦X⟧} {L : ℚ⟦X⟧}
    (hf : ∀ n, PowerSeries.X ^ (n + 1) ∣ f n - 1)
    (hL : ∀ d, PowerSeries.coeff d (∏ n ∈ range d, f n) = PowerSeries.coeff d L) :
    HasProd f L := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  refine fun d => tendsto_atTop_of_eventually_const (fun s (hs : s ≥ range d) => ?_)
  rw [← prod_sdiff hs, mul_comm, coeff_mul_eq_of_X_pow_dvd_sub_one, hL]
  refine prod_induction _ (fun Q => PowerSeries.X ^ (d + 1) ∣ Q - 1) (fun F G hF hG => ?_)
    (by simp) fun n hn => ?_
  · rw [show F * G - 1 = (F - 1) * G + (G - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hF G) hG
  · have : d ≤ n := by
      rw [mem_sdiff, mem_range] at hn
      omega
    exact (pow_dvd_pow _ (by omega)).trans (hf n)

/-- For `m ≥ 1`, the coefficient of `x^j` in `(1 - x^m)⁻¹` is `1` if `m ∣ j` and `0` otherwise. -/
theorem coeff_inv_one_sub_X_pow {m : ℕ} (hm : m ≠ 0) (j : ℕ) :
    PowerSeries.coeff j ((1 - PowerSeries.X ^ m : ℚ⟦X⟧)⁻¹) = if m ∣ j then 1 else 0 := by
  have hs : PowerSeries.HasSubst (PowerSeries.X ^ m : ℚ⟦X⟧) := PowerSeries.HasSubst.X_pow hm
  have hc : PowerSeries.constantCoeff (1 - PowerSeries.X ^ m : ℚ⟦X⟧) ≠ 0 := by
    simp [zero_pow hm]
  have h := congrArg (PowerSeries.substAlgHom hs) (PowerSeries.mk_one_mul_one_sub_eq_one (S := ℚ))
  rw [map_mul, map_sub, map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hs] at h
  rw [← (PowerSeries.eq_inv_iff_mul_eq_one hc).2 h, PowerSeries.coeff_subst_X_pow hm]
  simp

/-- The coefficient of `x^d` in `∏_{t ∈ T} (1 + x^{w(t)})` is the number of subsets of `T` of
total weight `d`. -/
theorem coeff_prod_one_add_X_pow {α : Type*} (T : Finset α) (w : α → ℕ) (d : ℕ) :
    PowerSeries.coeff d (∏ t ∈ T, (1 + PowerSeries.X ^ w t) : ℚ⟦X⟧) =
      #{S ∈ T.powerset | ∑ a ∈ S, w a = d} := by
  classical
  simp_rw [add_comm (1 : ℚ⟦X⟧)]
  rw [prod_add]
  simp only [prod_const_one, mul_one, prod_pow_eq_pow_sum, map_sum, PowerSeries.coeff_X_pow]
  rw [sum_boole]
  simp_rw [eq_comm]

open _root_.PowerSeries in
/-- The formal logarithm commutes with substitution of a series without constant term, for a
series with constant coefficient one. -/
theorem logOf_subst {f : ℚ⟦X⟧} (hf : constantCoeff f = 1) {b : ℚ⟦X⟧} (hb : HasSubst b) :
    logOf (f.subst b) = (logOf f).subst b := by
  have hf1 : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  rw [logOf_eq, logOf_eq, subst_comp_subst_apply hf1 hb, subst_sub hb, subst_one]

open _root_.PowerSeries in
/-- Substitution of a series without constant term commutes with inversion of a series with
invertible constant coefficient. -/
theorem subst_inv {f : ℚ⟦X⟧} (hf : constantCoeff f ≠ 0) {b : ℚ⟦X⟧} (hb : constantCoeff b = 0) :
    (f⁻¹).subst b = (f.subst b)⁻¹ := by
  have hs : HasSubst b := HasSubst.of_constantCoeff_zero' hb
  have h := congrArg (subst b) (PowerSeries.inv_mul_cancel _ hf)
  rw [subst_mul hs, subst_one] at h
  refine (eq_inv_iff_mul_eq_one ?_).2 h
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hs, finsum_eq_single _ 0]
  · simpa using hf
  · intro t ht
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, hb, zero_pow ht, smul_zero]

open _root_.PowerSeries in
/-- `log (1 - x)⁻¹ = ∑_{n ≥ 1} xⁿ / n`. -/
theorem logOf_inv_one_sub_X : logOf ((1 - X : ℚ⟦X⟧)⁻¹) = mk fun n => (n : ℚ)⁻¹ := by
  have hc : constantCoeff (1 - X : ℚ⟦X⟧) ≠ 0 := by simp
  have h := logOf_mul (by simp : constantCoeff ((1 - X : ℚ⟦X⟧)⁻¹) = 1)
    (by simp : constantCoeff (1 - X : ℚ⟦X⟧) = 1)
  have h1 := logOf_one_sub_C_mul_X (1 : ℚ)
  rw [map_one, one_mul] at h1
  rw [PowerSeries.inv_mul_cancel _ hc, logOf_one, eq_comm, ← eq_neg_iff_add_eq_zero, h1] at h
  rw [h]
  ext n
  simp

open _root_.PowerSeries in
/-- The formal logarithm commutes with the substitution `x ↦ x^m`, `m ≥ 1`, for a series with
constant coefficient one. -/
theorem logOf_subst_X_pow {f : ℚ⟦X⟧} (hf : constantCoeff f = 1) {m : ℕ} (hm : m ≠ 0) :
    logOf (f.subst (X ^ m : ℚ⟦X⟧)) = (logOf f).subst (X ^ m : ℚ⟦X⟧) :=
  logOf_subst hf (HasSubst.X_pow hm)

open _root_.PowerSeries in
/-- If `f` has constant coefficient one, then `f(x^m) ≡ 1` modulo `x^m`. -/
theorem X_pow_dvd_subst_X_pow_sub_one {f : ℚ⟦X⟧} (hf : constantCoeff f = 1) {m : ℕ}
    (hm : m ≠ 0) : X ^ m ∣ f.subst (X ^ m : ℚ⟦X⟧) - 1 := by
  have hs : HasSubst (X ^ m : ℚ⟦X⟧) := HasSubst.X_pow hm
  obtain ⟨q, hq⟩ := X_dvd_iff.2 (show constantCoeff (f - 1) = 0 by simp [hf])
  refine ⟨q.subst (X ^ m : ℚ⟦X⟧), ?_⟩
  rw [← subst_one (R := ℚ) (X ^ m : ℚ⟦X⟧), ← subst_sub hs, hq, subst_mul hs, subst_X hs]

open _root_.PowerSeries in
/-- `exp (a + b) = exp a · exp b` for power series `a`, `b` without constant term. -/
theorem subst_exp_add {a b : ℚ⟦X⟧} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    (exp ℚ).subst (a + b) = (exp ℚ).subst a * (exp ℚ).subst b := by
  rw [← logOf_inj (constantCoeff_subst_exp (by simp [ha, hb]))
    (by simp [constantCoeff_subst_exp ha, constantCoeff_subst_exp hb]),
    logOf_mul (constantCoeff_subst_exp ha) (constantCoeff_subst_exp hb), logOf_subst_exp ha,
    logOf_subst_exp hb, logOf_subst_exp (by simp [ha, hb])]

open _root_.PowerSeries in
/-- If `x^n ∣ g` with `n ≥ 1`, then `exp g ≡ 1` modulo `x^n`. -/
theorem X_pow_dvd_subst_exp_sub_one {g : ℚ⟦X⟧} {n : ℕ} (hn : n ≠ 0) (hg : X ^ n ∣ g) :
    X ^ n ∣ (exp ℚ).subst g - 1 := by
  have hg0 : constantCoeff g = 0 := by
    obtain ⟨q, rfl⟩ := hg
    simp [zero_pow hn]
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  obtain ⟨q, hq⟩ := X_dvd_iff.2 (show constantCoeff (exp ℚ - 1) = 0 by simp)
  rw [← subst_one (R := ℚ) g, ← subst_sub hs, hq, subst_mul hs, subst_X hs]
  exact dvd_mul_of_dvd_left hg _

/-- For `0 < i ≤ d`, a sum over `n < d` restricted to `n + 1 ∣ i` is the sum over the divisors
of `i`. -/
theorem sum_range_ite_dvd_eq_sum_divisors (F : ℕ → ℚ) {i d : ℕ} (hi : i ≠ 0) (hid : i ≤ d) :
    ∑ n ∈ range d, (if n + 1 ∣ i then F (n + 1) else 0) = ∑ p ∈ i.divisors, F p := by
  rw [← sum_filter, ← sum_image (g := fun n => n + 1) (fun _ _ _ _ h => by simpa using h)]
  refine sum_congr (ext fun p => ?_) fun _ _ => rfl
  simp only [mem_image, mem_filter, mem_range, Nat.mem_divisors]
  constructor
  · rintro ⟨n, ⟨-, h⟩, rfl⟩
    exact ⟨h, hi⟩
  · rintro ⟨h, -⟩
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi) h
    have := Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hi)
    exact ⟨p - 1, ⟨by omega, by rwa [Nat.sub_add_cancel this]⟩, by omega⟩


/-- The involution `p ↦ i / p` of the divisors of `i` in a Dirichlet-convolution sum. -/
theorem sum_divisors_mul_div_comm (u v : ℕ → ℚ) (i : ℕ) :
    ∑ p ∈ i.divisors, u p * v (i / p) = ∑ p ∈ i.divisors, u (i / p) * v p := by
  rw [← Nat.sum_div_divisors i]
  refine sum_congr rfl fun p hp => ?_
  rw [Nat.mem_divisors] at hp
  rw [Nat.div_div_self hp.1 hp.2]

open _root_.PowerSeries in
/-- For `a` without constant term, `∑_{k ≥ 1} g_k a(x^k)` converges coefficientwise, and its
coefficient of `x^i` is `∑_{p ∣ i} a_p g_{i/p}`. -/
theorem hasSum_smul_subst_X_pow {g a : ℚ⟦X⟧} (ha : constantCoeff a = 0) :
    HasSum (fun k : ℕ => coeff (k + 1) g • a.subst (X ^ (k + 1) : ℚ⟦X⟧))
      (mk fun i => ∑ p ∈ i.divisors, coeff p a * coeff (i / p) g) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro i
  rw [coeff_mk]
  rcases eq_or_ne i 0 with rfl | hi
  · simp [ha]
  have hsum : ∑ p ∈ i.divisors, coeff p a * coeff (i / p) g =
      ∑ k ∈ range i, coeff i (coeff (k + 1) g • a.subst (X ^ (k + 1) : ℚ⟦X⟧)) := by
    simp only [coeff_smul, coeff_subst_X_pow (Nat.succ_ne_zero _), Algebra.algebraMap_self,
      RingHom.id_apply, smul_eq_mul, mul_ite, mul_zero]
    rw [sum_range_ite_dvd_eq_sum_divisors (fun p => coeff p g * coeff (i / p) a) hi le_rfl,
      sum_divisors_mul_div_comm (fun p => coeff p g) (fun p => coeff p a)]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [hsum]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  rw [mem_range, not_lt] at hk
  rw [coeff_smul, coeff_subst_X_pow k.succ_ne_zero, ite_eq_right fun h => absurd ?_ hi, smul_zero]
  exact Nat.eq_zero_of_dvd_of_lt h (by omega)

open _root_.PowerSeries in
/-- **Exponential form of an Euler-type product.** If `f` has constant coefficient one,
`log f = ∑ gₖ xᵏ` and `eₙ` are natural numbers with `e₀ = 0`, then
`∏_{n ≥ 1} f(xⁿ)^{eₙ} = exp (∑_{k ≥ 1} gₖ E(xᵏ))` with `E = ∑ eₙ xⁿ`, the product converging
coefficientwise. -/
theorem hasProd_pow_subst_X_pow {f : ℚ⟦X⟧} (hf : constantCoeff f = 1) (e : ℕ → ℕ)
    (he : e 0 = 0) :
    HasProd (fun n : ℕ => (f.subst (X ^ (n + 1) : ℚ⟦X⟧)) ^ e (n + 1))
      ((exp ℚ).subst (∑' k : ℕ, coeff (k + 1) (logOf f) •
        (mk fun n => (e n : ℚ)).subst (X ^ (k + 1) : ℚ⟦X⟧))) := by
  set g := logOf f
  set a : ℚ⟦X⟧ := mk fun n => (e n : ℚ) with ha_def
  have hg : constantCoeff g = 0 := constantCoeff_logOf hf
  have ha : constantCoeff a = 0 := by simp [ha_def, he]
  rw [(hasSum_smul_subst_X_pow (g := g) ha).tsum_eq]
  set T : ℚ⟦X⟧ := mk fun i => ∑ p ∈ i.divisors, coeff p a * coeff (i / p) g
  have hF : ∀ n, X ^ (n + 1) ∣ f.subst (X ^ (n + 1) : ℚ⟦X⟧) - 1 := fun n =>
    X_pow_dvd_subst_X_pow_sub_one hf n.succ_ne_zero
  have hF1 : ∀ n, constantCoeff (f.subst (X ^ (n + 1) : ℚ⟦X⟧)) = 1 := fun n => by
    have := (dvd_pow_self X n.succ_ne_zero).trans (hF n)
    rwa [X_dvd_iff, map_sub, map_one, sub_eq_zero] at this
  refine PowerSeries.hasProd_of_coeff (fun n => ?_) fun d => ?_
  · have := sub_dvd_pow_sub_pow (f.subst (X ^ (n + 1) : ℚ⟦X⟧)) 1 (e (n + 1))
    rw [one_pow] at this
    exact (hF n).trans this
  · set Sd := ∑ n ∈ range d, (e (n + 1) : ℚ) • g.subst (X ^ (n + 1) : ℚ⟦X⟧)
    have hSd0 : constantCoeff Sd = 0 := by
      simp [Sd, map_sum, constantCoeff_subst_X_pow, hg]
    have hP : ∏ n ∈ range d, (f.subst (X ^ (n + 1) : ℚ⟦X⟧)) ^ e (n + 1) =
        (exp ℚ).subst Sd := by
      rw [← logOf_inj (by rw [map_prod]; exact prod_eq_one fun n _ => by rw [map_pow, hF1, one_pow])
        (constantCoeff_subst_exp hSd0), logOf_subst_exp hSd0,
        logOf_prod (fun n _ => by rw [map_pow, hF1, one_pow])]
      refine sum_congr rfl fun n _ => ?_
      rw [logOf_pow (hF1 n), logOf_subst_X_pow hf n.succ_ne_zero, Nat.cast_smul_eq_nsmul]
    have hdiv : X ^ (d + 1) ∣ T - Sd := by
      rw [X_pow_dvd_iff]
      intro i hi
      rw [map_sub, sub_eq_zero, coeff_mk, map_sum]
      simp only [coeff_smul, coeff_subst_X_pow (Nat.succ_ne_zero _), Algebra.algebraMap_self,
        RingHom.id_apply, smul_eq_mul, mul_ite, mul_zero]
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [hg]
      rw [sum_range_ite_dvd_eq_sum_divisors (fun p => (e p : ℚ) * coeff (i / p) g) hi0
        (by omega)]
      simp [ha_def]
    have hT0 : constantCoeff T = 0 := by simp [T]
    rw [hP, ← sub_add_cancel T Sd, subst_exp_add (by simp [hT0, hSd0]) hSd0, mul_comm,
      coeff_mul_eq_of_X_pow_dvd_sub_one (X_pow_dvd_subst_exp_sub_one d.succ_ne_zero hdiv)]

open _root_.PowerSeries in
/-- For `a` without constant term, the coefficient of `xᵖ` in `log (1 - a)⁻¹ = ∑_{t ≥ 1} aᵗ / t`
is `∑_{t ≤ p} [xᵖ] aᵗ / t`. -/
theorem coeff_logOf_inv_one_sub {a : ℚ⟦X⟧} (ha : constantCoeff a = 0) (p : ℕ) :
    coeff p (logOf (1 - a)⁻¹) = ∑ t ∈ range (p + 1), (t : ℚ)⁻¹ * coeff p (a ^ t) := by
  have hs : HasSubst a := HasSubst.of_constantCoeff_zero' ha
  have h : (1 - a)⁻¹ = ((1 - X : ℚ⟦X⟧)⁻¹).subst a := by
    rw [subst_inv (by simp) ha, subst_sub hs, subst_one, subst_X hs]
  obtain ⟨q, hq⟩ := X_dvd_iff.2 ha
  rw [h, logOf_subst (by simp) hs, logOf_inv_one_sub_X, coeff_subst' hs,
    finsum_eq_sum_of_support_subset _ (s := range (p + 1)) fun t ht => ?_]
  · simp [smul_eq_mul]
  · rw [Function.mem_support] at ht
    rw [mem_coe, mem_range]
    by_contra h
    refine ht ?_
    rw [hq, mul_pow, coeff_X_pow_mul', ite_eq_right_iff.2 fun h' => absurd h' (by omega),
      smul_zero]

/-- Reindexing of the double sum in the cycle construction by `n = k t`:
`∑_{n ≤ i} n⁻¹ ∑_{k ∣ n, k ∣ i} φ(k) L(n / k, i / k)` equals
`∑_{k ∣ i} ∑_{t ≤ i / k} φ(k) / k · L(t, i / k) / t`. -/
theorem sum_necklace_reindex (L : ℕ → ℕ → ℚ) (i : ℕ) :
    ∑ m ∈ range i, ((m + 1 : ℕ) : ℚ)⁻¹ * ∑ k ∈ (m + 1).divisors,
      (Nat.totient k : ℚ) * (if k ∣ i then L ((m + 1) / k) (i / k) else 0) =
    ∑ k ∈ i.divisors, ∑ t ∈ range (i / k + 1),
      (Nat.totient k : ℚ) / k * ((t : ℚ)⁻¹ * L t (i / k)) := by
  simp_rw [mul_sum]
  rw [sum_sigma', sum_sigma', eq_comm]
  have hcalc : ∀ k t : ℕ, 0 < k → 0 < t → k ∣ i →
      (Nat.totient k : ℚ) / k * ((t : ℚ)⁻¹ * L t (i / k)) =
        ((k * t - 1 + 1 : ℕ) : ℚ)⁻¹ * ((Nat.totient k : ℚ) *
          (if k ∣ i then L ((k * t - 1 + 1) / k) (i / k) else 0)) := fun k t hk ht hki => by
    have h1 : 1 ≤ k * t := Nat.one_le_iff_ne_zero.2 (mul_ne_zero hk.ne' ht.ne')
    rw [Nat.sub_add_cancel h1, Nat.mul_div_cancel_left t hk,
      ite_eq_left_iff.2 fun h => absurd hki h,
      Nat.cast_mul]
    ring
  have key : ∀ x ∈ i.divisors.sigma fun k => range (i / k + 1),
      (Nat.totient x.1 : ℚ) / x.1 * ((x.2 : ℚ)⁻¹ * L x.2 (i / x.1)) ≠ 0 →
        0 < x.1 ∧ 0 < x.2 ∧ x.1 * x.2 ≤ i ∧ x.1 ∣ i := by
    rintro ⟨k, t⟩ hx hne
    rw [mem_sigma, Nat.mem_divisors, mem_range] at hx
    dsimp only at hx hne ⊢
    have ht : t ≠ 0 := by
      rintro rfl
      simp at hne
    have hk : 0 < k := Nat.pos_of_dvd_of_pos hx.1.1 (Nat.pos_of_ne_zero hx.1.2)
    exact ⟨hk, Nat.pos_of_ne_zero ht,
      (Nat.mul_le_mul_left k (by omega : t ≤ i / k)).trans (Nat.mul_div_le i k), hx.1.1⟩
  refine sum_bij_ne_zero (fun x _ _ => ⟨x.1 * x.2 - 1, x.1⟩) (fun x hx hne => ?_)
    (fun x hx hne y hy hne' h => ?_) (fun y hy hne => ?_) fun x hx hne => ?_
  · obtain ⟨hk, ht, hkt, -⟩ := key x hx hne
    obtain ⟨k, t⟩ := x
    dsimp only at hk ht hkt ⊢
    have h1 : 1 ≤ k * t := Nat.one_le_iff_ne_zero.2 (mul_ne_zero hk.ne' ht.ne')
    rw [mem_sigma, mem_range, Nat.mem_divisors]
    dsimp only
    rw [Nat.sub_add_cancel h1]
    exact ⟨by omega, dvd_mul_right _ _, by omega⟩
  · obtain ⟨hk, ht, -, -⟩ := key x hx hne
    obtain ⟨hk', ht', -, -⟩ := key y hy hne'
    obtain ⟨k, t⟩ := x
    obtain ⟨k', t'⟩ := y
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h1, rfl⟩ := h
    dsimp only at hk ht hk' ht' ⊢
    have h1' : k * t = k * t' := by
      have := Nat.one_le_iff_ne_zero.2 (mul_ne_zero hk.ne' ht.ne')
      have := Nat.one_le_iff_ne_zero.2 (mul_ne_zero hk.ne' ht'.ne')
      omega
    rw [Nat.eq_of_mul_eq_mul_left hk h1']
  · obtain ⟨m, k⟩ := y
    rw [mem_sigma, mem_range, Nat.mem_divisors] at hy
    dsimp only at hy hne ⊢
    have hki : k ∣ i := by
      by_contra h
      simp [h] at hne
    have hk : 0 < k := Nat.pos_of_dvd_of_pos hy.2.1 m.succ_pos
    have ht : 0 < (m + 1) / k := Nat.div_pos (Nat.le_of_dvd m.succ_pos hy.2.1) hk
    have hm : k * ((m + 1) / k) - 1 = m := by rw [Nat.mul_div_cancel' hy.2.1]; omega
    refine ⟨⟨k, (m + 1) / k⟩, ?_, ?_, ?_⟩
    · rw [mem_sigma, Nat.mem_divisors, mem_range]
      exact ⟨⟨hki, by omega⟩, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
    · rw [hcalc k _ hk ht hki, hm]
      exact hne
    · simp only [hm]
  · obtain ⟨hk, ht, -, hki⟩ := key x hx hne
    exact hcalc x.1 x.2 hk ht hki

end PowerSeries

/-- A combinatorial class: a type of objects together with a size function. -/
structure CombinatorialClass : Type (u + 1) where
  /-- The objects of the class. -/
  carrier : Type u
  /-- The size of an object. -/
  size : carrier → ℕ

namespace CombinatorialClass

variable (A : CombinatorialClass.{u})

/-- The number of objects of size `n` (`Nat.card`, so `0` if there are infinitely many). -/
noncomputable def count (n : ℕ) : ℕ := Nat.card {a : A.carrier // A.size a = n}

/-- The ordinary generating function `∑ aₙ xⁿ` of a combinatorial class, over `ℚ`. -/
noncomputable def ogf : ℚ⟦X⟧ := PowerSeries.mk fun n => (A.count n : ℚ)

/-- The coefficient of `xⁿ` in the ordinary generating function is the number of objects of
size `n`. -/
@[simp]
theorem coeff_ogf (n : ℕ) : PowerSeries.coeff n A.ogf = A.count n := by
  simp [ogf]

/-- **Sequence construction.** Finite lists of objects; the size of a list is the sum of the
sizes of its entries. -/
@[expose] def seq : CombinatorialClass.{u} := ⟨List A.carrier, fun l => (l.map A.size).sum⟩

/-- **Multiset construction.** Finite multisets of objects; the size of a multiset is the sum of
the sizes of its elements, counted with multiplicity. -/
@[expose] def mset : CombinatorialClass.{u} := ⟨Multiset A.carrier, fun m => (m.map A.size).sum⟩

/-- **Powerset construction.** Finite sets of objects (multisets without repetition); the size
of a set is the sum of the sizes of its elements. -/
@[expose] def pset : CombinatorialClass.{u} := ⟨Finset A.carrier, fun s => ∑ a ∈ s, A.size a⟩

/-- **Cycle construction.** Nonempty finite lists of objects up to cyclic rotation; the size of a
cycle is the sum of the sizes of its entries. -/
@[expose] def cyc : CombinatorialClass.{u} :=
  ⟨{c : Cycle A.carrier // c ≠ Cycle.nil}, fun c => (c.1.toMultiset.map A.size).sum⟩

variable {A}

/-- The ordinary generating function as the power series of the counting sequence. -/
theorem ogf_eq_mk : A.ogf = PowerSeries.mk fun n => (A.count n : ℚ) := by
  ext n
  simp

/-- A class with no object of size `0` has `a₀ = 0`. -/
theorem count_zero (h0 : ∀ a, A.size a ≠ 0) : A.count 0 = 0 := by
  rw [count, Nat.card_eq_zero]
  exact Or.inl ⟨fun a => h0 a.1 a.2⟩

/-- Pairs `(a, b)` of total size `f a + g b = n`, split by the size of the first component: if
the sets of pairs with `f a = j` and `g b = n - j` are finite for `j ≤ n`, then the pairs of total
size `n` are finite and their number is the convolution `∑_{j ≤ n} #{f = j} #{g = n - j}`. -/
theorem finite_and_card_subtype_add_eq {α β : Type*} (f : α → ℕ) (g : β → ℕ) (n : ℕ)
    (h : ∀ j ≤ n, Finite ({a // f a = j} × {b // g b = n - j})) :
    Finite {p : α × β // f p.1 + g p.2 = n} ∧
      Nat.card {p : α × β // f p.1 + g p.2 = n} =
        ∑ j ∈ range (n + 1), Nat.card {a // f a = j} * Nat.card {b // g b = n - j} := by
  set X := {p : α × β // f p.1 + g p.2 = n}
  let F : X → Fin (n + 1) := fun p => ⟨f p.1.1, by have := p.2; omega⟩
  have e : ∀ j : Fin (n + 1), {x : X // F x = j} ≃ {a // f a = j} × {b // g b = n - j} :=
    fun j => {
      toFun := fun x => (⟨x.1.1.1, congrArg Fin.val x.2⟩,
        ⟨x.1.1.2, by have h1 := x.1.2; have h2 := congrArg Fin.val x.2; simp [F] at h2; omega⟩)
      invFun := fun y => ⟨⟨(y.1.1, y.2.1), by
          have h1 := y.1.2; have h2 := y.2.2; have := j.isLt; simp only; omega⟩,
        Fin.ext y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have eX : X ≃ Σ j : Fin (n + 1), {a // f a = j} × {b // g b = n - j} :=
    (Equiv.sigmaFiberEquiv F).symm.trans (Equiv.sigmaCongrRight e)
  have hfin : ∀ j : Fin (n + 1), Finite ({a // f a = j} × {b // g b = n - j}) :=
    fun j => h j (Nat.lt_succ_iff.1 j.isLt)
  refine ⟨Finite.of_equiv _ eX.symm, ?_⟩
  rw [Nat.card_congr eX, Nat.card_sigma]
  simp only [Nat.card_prod]
  exact Fin.sum_univ_eq_sum_range (fun j => Nat.card {a // f a = j} * Nat.card {b // g b = n - j})
    (n + 1)

/-- A list of total size `n` is either empty, with `n = 0`, or a first entry followed by a list,
of total size `n`. -/
def seqEquiv (A : CombinatorialClass.{u}) (n : ℕ) :
    {l : A.seq.carrier // A.seq.size l = n} ≃
      {_u : Unit // n = 0} ⊕ {p : A.carrier × A.seq.carrier // A.size p.1 + A.seq.size p.2 = n}
    where
  toFun l := match l with
    | ⟨[], h⟩ => Sum.inl ⟨(), by simpa [seq] using h.symm⟩
    | ⟨a :: l, h⟩ => Sum.inr ⟨(a, l), by simpa [seq] using h⟩
  invFun x := match x with
    | Sum.inl ⟨_, h⟩ => ⟨[], by simp [seq, h]⟩
    | Sum.inr ⟨(a, l), h⟩ => ⟨a :: l, by simp only [seq] at h ⊢; exact h⟩
  left_inv := by rintro ⟨_ | ⟨a, l⟩, h⟩ <;> rfl
  right_inv := by rintro (⟨⟨⟩, h⟩ | ⟨⟨a, l⟩, h⟩) <;> rfl

/-- For a class with finitely many objects of each size and no object of size `0`, there are
finitely many sequences of each size, and their numbers satisfy
`sₙ = [n = 0] + ∑_{j ≤ n} aⱼ sₙ₋ⱼ`. -/
theorem finite_and_count_seq (hA : ∀ n, Finite {a : A.carrier // A.size a = n})
    (h0 : ∀ a, A.size a ≠ 0) (n : ℕ) :
    Finite {l : A.seq.carrier // A.seq.size l = n} ∧
      A.seq.count n = (if n = 0 then 1 else 0) +
        ∑ j ∈ range (n + 1), A.count j * A.seq.count (n - j) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hprod : ∀ j ≤ n, Finite ({a : A.carrier // A.size a = j} ×
        {l : A.seq.carrier // A.seq.size l = n - j}) := fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have : IsEmpty {a : A.carrier // A.size a = 0} := ⟨fun a => h0 a.1 a.2⟩
        infer_instance
      · have := (ih (n - j) (by omega)).1
        infer_instance
    obtain ⟨hfin, hcard⟩ := finite_and_card_subtype_add_eq A.size A.seq.size n hprod
    refine ⟨Finite.of_equiv _ (seqEquiv A n).symm, ?_⟩
    rw [count, Nat.card_congr (seqEquiv A n), Nat.card_sum, hcard]
    congr 1
    split_ifs with h <;> simp [h]

/-- For a class with finitely many objects of each size and no object of size `0`, the ordinary
generating function of the sequence construction is `(1 - A)⁻¹`. -/
theorem ogf_seq (hA : ∀ n, Finite {a : A.carrier // A.size a = n}) (h0 : ∀ a, A.size a ≠ 0) :
    A.seq.ogf = (1 - A.ogf)⁻¹ := by
  have hA0 : A.count 0 = 0 := by
    rw [count, Nat.card_eq_zero]
    exact Or.inl ⟨fun a => h0 a.1 a.2⟩
  have hc : PowerSeries.constantCoeff (1 - A.ogf) ≠ 0 := by
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ogf, hA0]
    simp
  rw [PowerSeries.eq_inv_iff_mul_eq_one hc, mul_sub, mul_one, sub_eq_iff_eq_add]
  ext n
  rw [coeff_ogf, (finite_and_count_seq hA h0 n).2, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_range_reflect]
  push_cast
  refine congrArg _ (sum_congr rfl fun j hj => ?_)
  have hj' := mem_range.1 hj
  simp only [coeff_ogf, show n - (n - j) = j by omega]
  ring

/-- For a class with finitely many objects of each size, there are finitely many objects of size
at most `d`. -/
theorem finite_setOf_size_le (hA : ∀ n, Finite {a : A.carrier // A.size a = n}) (d : ℕ) :
    {a | A.size a ≤ d}.Finite := by
  have : {a | A.size a ≤ d} = ⋃ m ∈ Set.Iic d, {a | A.size a = m} := by ext; simp
  rw [this]
  exact (Set.finite_Iic d).biUnion fun m _ => Set.finite_coe_iff.1 (hA m)

/-- The objects of size `n + 1 ≤ d` counted inside the finite set of objects of size at most `d`.
-/
theorem count_eq_card_filter (hA : ∀ n, Finite {a : A.carrier // A.size a = n})
    (h0 : ∀ a, A.size a ≠ 0) {d n : ℕ} (hn : n < d) : A.count (n + 1) =
      #{t ∈ (finite_setOf_size_le hA d).toFinset | A.size t - 1 = n} := by
  rw [count, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
  rw [mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have := h0 a
  omega

/-- A product over the objects of size at most `d`, of a factor depending on the size, grouped by
size. -/
theorem prod_sizeLe_eq_prod_range (hA : ∀ n, Finite {a : A.carrier // A.size a = n})
    (h0 : ∀ a, A.size a ≠ 0) (F : ℕ → ℚ⟦X⟧) (d : ℕ) :
    ∏ t ∈ (finite_setOf_size_le hA d).toFinset, F (A.size t) =
      ∏ n ∈ range d, F (n + 1) ^ A.count (n + 1) := by
  rw [← prod_fiberwise_of_maps_to (g := fun t => A.size t - 1) (t := range d) fun t ht => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ht
    have := h0 t
    rw [mem_range]
    omega]
  refine prod_congr rfl fun n hn => ?_
  rw [count_eq_card_filter hA h0 (mem_range.1 hn), ← prod_const]
  refine prod_congr rfl fun t ht => ?_
  rw [mem_filter] at ht
  have := h0 t
  rw [show A.size t = n + 1 by omega]

/-- The sets of objects of total size `d` are the subsets of the objects of size at most `d` with
total size `d`. -/
theorem count_pset_eq_card_filter (hA : ∀ n, Finite {a : A.carrier // A.size a = n}) (d : ℕ) :
    A.pset.count d = #{S ∈ (finite_setOf_size_le hA d).toFinset.powerset |
      ∑ a ∈ S, A.size a = d} := by
  rw [count, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight (α := Finset A.carrier) fun S => ?_)
  rw [mem_filter, mem_powerset]
  refine ⟨fun h => ⟨fun a ha => ?_, h⟩, fun h => h.2⟩
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact h ▸ single_le_sum (fun _ _ => Nat.zero_le _) ha

/-- **Multiset construction, product form.** For a class with finitely many objects of each size
and no object of size `0`, the ordinary generating function of the multiset construction is
`∏_{n ≥ 1} (1 - xⁿ)^{-aₙ}`. -/
theorem hasProd_ogf_mset (hA : ∀ n, Finite {a : A.carrier // A.size a = n})
    (h0 : ∀ a, A.size a ≠ 0) :
    HasProd (fun n : ℕ => ((1 - PowerSeries.X ^ (n + 1) : ℚ⟦X⟧)⁻¹) ^ A.count (n + 1))
      A.mset.ogf := by
  classical
  refine PowerSeries.hasProd_of_coeff (fun n => ?_) fun d => ?_
  · have hc : PowerSeries.constantCoeff (1 - PowerSeries.X ^ (n + 1) : ℚ⟦X⟧) ≠ 0 := by simp
    have h1 : (1 - PowerSeries.X ^ (n + 1) : ℚ⟦X⟧)⁻¹ - 1 =
        PowerSeries.X ^ (n + 1) * (1 - PowerSeries.X ^ (n + 1) : ℚ⟦X⟧)⁻¹ := by
      have := PowerSeries.inv_mul_cancel _ hc
      linear_combination this
    have := sub_dvd_pow_sub_pow ((1 - PowerSeries.X ^ (n + 1) : ℚ⟦X⟧)⁻¹) 1 (A.count (n + 1))
    rw [one_pow, h1] at this
    exact (dvd_mul_right _ _).trans this
  · rw [← prod_sizeLe_eq_prod_range hA h0 (fun m => (1 - PowerSeries.X ^ m)⁻¹),
      PowerSeries.coeff_prod, coeff_ogf]
    simp_rw [PowerSeries.coeff_inv_one_sub_X_pow (h0 _), prod_boole, sum_boole]
    exact congrArg Nat.cast (natCard_multiset_weight_eq (finite_setOf_size_le hA d).toFinset
      A.size d h0 fun a ha => by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact ha).symm


open _root_.PowerSeries in
/-- **Multiset construction, exponential form.** For a class with finitely many objects of each
size and no object of size `0`, the ordinary generating function of the multiset construction is
`exp (∑_{k ≥ 1} A(xᵏ) / k)`. -/
theorem ogf_mset_eq_exp (hA : ∀ n, Finite {a : A.carrier // A.size a = n})
    (h0 : ∀ a, A.size a ≠ 0) :
    A.mset.ogf = (PowerSeries.exp ℚ).subst
      (∑' k : ℕ, ((k + 1 : ℚ)⁻¹) • A.ogf.subst (PowerSeries.X ^ (k + 1) : ℚ⟦X⟧)) := by
  have hf : constantCoeff ((1 - X : ℚ⟦X⟧)⁻¹) = 1 := by simp
  have hlog : ∀ k : ℕ, coeff (k + 1) (logOf (1 - X : ℚ⟦X⟧)⁻¹) = (k + 1 : ℚ)⁻¹ := fun k => by
    simp [COMB.PowerSeries.logOf_inv_one_sub_X]
  have hsub : ∀ n : ℕ, ((1 - X : ℚ⟦X⟧)⁻¹).subst (X ^ (n + 1) : ℚ⟦X⟧) =
      (1 - X ^ (n + 1) : ℚ⟦X⟧)⁻¹ := fun n => by
    have hs : HasSubst (X ^ (n + 1) : ℚ⟦X⟧) := HasSubst.X_pow n.succ_ne_zero
    rw [COMB.PowerSeries.subst_inv (by simp) (by simp), subst_sub hs, subst_one, subst_X hs]
  have := COMB.PowerSeries.hasProd_pow_subst_X_pow hf A.count (count_zero h0)
  simp_rw [hsub, hlog] at this
  rw [← ogf_eq_mk] at this
  exact (hasProd_ogf_mset hA h0).unique this

/-- **Powerset construction, product form.** For a class with finitely many objects of each size
and no object of size `0`, the ordinary generating function of the powerset construction is
`∏_{n ≥ 1} (1 + xⁿ)^{aₙ}`. -/
theorem hasProd_ogf_pset (hA : ∀ n, Finite {a : A.carrier // A.size a = n})
    (h0 : ∀ a, A.size a ≠ 0) :
    HasProd (fun n : ℕ => (1 + PowerSeries.X ^ (n + 1) : ℚ⟦X⟧) ^ A.count (n + 1))
      A.pset.ogf := by
  refine PowerSeries.hasProd_of_coeff (fun n => ?_) fun d => ?_
  · have := sub_dvd_pow_sub_pow (1 + PowerSeries.X ^ (n + 1) : ℚ⟦X⟧) 1 (A.count (n + 1))
    rwa [one_pow, add_sub_cancel_left] at this
  · rw [← prod_sizeLe_eq_prod_range hA h0 (fun m => 1 + PowerSeries.X ^ m),
      PowerSeries.coeff_prod_one_add_X_pow, coeff_ogf, count_pset_eq_card_filter hA]


open _root_.PowerSeries in
/-- **Powerset construction, exponential form.** For a class with finitely many objects of each
size and no object of size `0`, the ordinary generating function of the powerset construction is
`exp (∑_{k ≥ 1} (-1)^{k-1} A(xᵏ) / k)`. -/
theorem ogf_pset_eq_exp (hA : ∀ n, Finite {a : A.carrier // A.size a = n})
    (h0 : ∀ a, A.size a ≠ 0) :
    A.pset.ogf = (PowerSeries.exp ℚ).subst
      (∑' k : ℕ, ((-1 : ℚ) ^ k / (k + 1)) • A.ogf.subst (PowerSeries.X ^ (k + 1) : ℚ⟦X⟧)) := by
  have hf : constantCoeff (1 + X : ℚ⟦X⟧) = 1 := by simp
  have hlog : ∀ k : ℕ, coeff (k + 1) (logOf (1 + X : ℚ⟦X⟧)) = (-1 : ℚ) ^ k / (k + 1) :=
    fun k => by
      rw [logOf_one_add_X, coeff_log]
      simp [pow_succ]
  have hsub : ∀ n : ℕ, (1 + X : ℚ⟦X⟧).subst (X ^ (n + 1) : ℚ⟦X⟧) = 1 + X ^ (n + 1) :=
    fun n => by
      have hs : HasSubst (X ^ (n + 1) : ℚ⟦X⟧) := HasSubst.X_pow n.succ_ne_zero
      rw [subst_add hs, subst_one, subst_X hs]
  have := COMB.PowerSeries.hasProd_pow_subst_X_pow hf A.count (count_zero h0)
  simp_rw [hsub, hlog] at this
  rw [← ogf_eq_mk] at this
  exact (hasProd_ogf_pset hA h0).unique this

/-- For a class with finitely many objects of each size, there are finitely many sequences
`Fin t → A` of total size `s`, and their number is the coefficient of `xˢ` in `A(x)ᵗ`. -/
theorem finite_and_seqCount (hA : ∀ n, Finite {a : A.carrier // A.size a = n}) (t s : ℕ) :
    Finite {h : Fin t → A.carrier // ∑ i, A.size (h i) = s} ∧
      (Necklace.seqCount A.size t s : ℚ) = PowerSeries.coeff s (A.ogf ^ t) := by
  induction t generalizing s with
  | zero =>
    refine ⟨inferInstance, ?_⟩
    rw [Necklace.seqCount_def, pow_zero, PowerSeries.coeff_one]
    split_ifs with hs
    · subst hs
      rw [Nat.cast_eq_one, Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨isEmptyElim, by simp⟩⟩⟩
    · have : IsEmpty {h : Fin 0 → A.carrier // ∑ i, A.size (h i) = s} :=
        ⟨fun h => hs (by simpa using h.2.symm)⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
  | succ t ih =>
    have e : {h : Fin (t + 1) → A.carrier // ∑ i, A.size (h i) = s} ≃
        {p : A.carrier × (Fin t → A.carrier) // A.size p.1 + ∑ i, A.size (p.2 i) = s} :=
      (Fin.consEquiv fun _ => A.carrier).symm.subtypeEquiv fun h => by
        simp [Fin.sum_univ_succ, Fin.consEquiv, Fin.tail]
    obtain ⟨hfin, hcard⟩ := finite_and_card_subtype_add_eq A.size
      (fun g : Fin t → A.carrier => ∑ i, A.size (g i)) s fun j _ => by
        have := hA j
        have := (ih (s - j)).1
        infer_instance
    refine ⟨Finite.of_equiv _ e.symm, ?_⟩
    rw [Necklace.seqCount_def, Nat.card_congr e, hcard, pow_succ', PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [coeff_ogf, ← (ih (s - j)).2, Necklace.seqCount_def]
    rfl

/-- If no object has size `0`, the length of a cycle is at most its size. -/
theorem length_le_sum (h0 : ∀ a, A.size a ≠ 0) (c : Cycle A.carrier) :
    c.length ≤ (c.toMultiset.map A.size).sum := by
  induction c using Quotient.inductionOn with
  | h l =>
    have := List.length_le_sum_of_one_le (l.map A.size) fun i hi => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hi
      exact Nat.one_le_iff_ne_zero.2 (h0 a)
    simpa using this

/-- If no object has size `0`, the cycles of size `d` are the necklaces of length `m + 1 ≤ d`
and weight `d`. -/
theorem count_cyc_eq (hA : ∀ n, Finite {a : A.carrier // A.size a = n})
    (h0 : ∀ a, A.size a ≠ 0) (d : ℕ) :
    A.cyc.count d = ∑ m ∈ range d, Nat.card (Necklace.Necklaces A.size (m + 1) d) := by
  have hpos : ∀ c : Cycle A.carrier, c ≠ Cycle.nil → c.length ≠ 0 := fun c => by
    induction c using Quotient.inductionOn with
    | h l => simp
  let X := {c : A.cyc.carrier // A.cyc.size c = d}
  have hX : ∀ x : X, 1 ≤ x.1.1.length ∧ x.1.1.length ≤ d := fun x =>
    ⟨Nat.one_le_iff_ne_zero.2 (hpos _ x.1.2), (length_le_sum h0 x.1.1).trans_eq x.2⟩
  let f : X → Fin d := fun x => ⟨x.1.1.length - 1, by have := hX x; omega⟩
  have e : ∀ j : Fin d, {x : X // f x = j} ≃ Necklace.Necklaces A.size (j + 1) d := fun j =>
    { toFun := fun x => ⟨x.1.1.1, by
          have h1 := hX x.1
          have h2 := congrArg Fin.val x.2
          simp only [f] at h2
          omega, x.1.2⟩
      invFun := fun c => ⟨⟨⟨c.1, fun h => by simpa [h] using c.2.1⟩, c.2.2⟩,
        Fin.ext (by simp only [f, c.2.1]; omega)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := fun j : Fin d => Necklace.finite_necklaces A.size hA j d
  have : ∀ j : Fin d, Finite {x : X // f x = j} := fun j => Finite.of_equiv _ (e j).symm
  rw [count, Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
  simp_rw [Nat.card_congr (e _)]
  exact Fin.sum_univ_eq_sum_range (fun m => Nat.card (Necklace.Necklaces A.size (m + 1) d)) d

open _root_.PowerSeries in
/-- **Cycle construction.** For a class with finitely many objects of each size and no object of
size `0`, the ordinary generating function of the cycle construction is
`∑_{k ≥ 1} φ(k) / k · log (1 - A(xᵏ))⁻¹`, with Euler's totient `φ`. -/
theorem ogf_cyc (hA : ∀ n, Finite {a : A.carrier // A.size a = n}) (h0 : ∀ a, A.size a ≠ 0) :
    A.cyc.ogf = ∑' k : ℕ, ((Nat.totient (k + 1) : ℚ) / (k + 1)) •
      PowerSeries.logOf (1 - A.ogf.subst (PowerSeries.X ^ (k + 1) : ℚ⟦X⟧))⁻¹ := by
  have ha : constantCoeff A.ogf = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_ogf, count_zero h0, Nat.cast_zero]
  have hc : constantCoeff (1 - A.ogf) ≠ 0 := by simp [ha]
  set ℓ := logOf (1 - A.ogf)⁻¹
  set g : ℚ⟦X⟧ := PowerSeries.mk fun n => (Nat.totient n : ℚ) / n
  have hℓ : constantCoeff ℓ = 0 := constantCoeff_logOf (by simp [ha])
  have hterm : ∀ k : ℕ, ((Nat.totient (k + 1) : ℚ) / (k + 1)) •
      logOf (1 - A.ogf.subst (X ^ (k + 1) : ℚ⟦X⟧))⁻¹ =
        coeff (k + 1) g • ℓ.subst (X ^ (k + 1) : ℚ⟦X⟧) := fun k => by
    have hs : HasSubst (X ^ (k + 1) : ℚ⟦X⟧) := HasSubst.X_pow k.succ_ne_zero
    rw [← COMB.PowerSeries.logOf_subst_X_pow (by simp [ha]) k.succ_ne_zero,
      COMB.PowerSeries.subst_inv hc (by simp), subst_sub hs, subst_one]
    simp [g]
  simp_rw [hterm]
  rw [(COMB.PowerSeries.hasSum_smul_subst_X_pow hℓ).tsum_eq]
  ext i
  rw [coeff_ogf, PowerSeries.coeff_mk,
    COMB.PowerSeries.sum_divisors_mul_div_comm (fun p => coeff p ℓ)
    (fun q => coeff q g)]
  simp only [ℓ, COMB.PowerSeries.coeff_logOf_inv_one_sub ha, g, PowerSeries.coeff_mk]
  have hN : ∀ m, (Nat.card (Necklace.Necklaces A.size (m + 1) i) : ℚ) =
      ((m + 1 : ℕ) : ℚ)⁻¹ * ∑ k ∈ (m + 1).divisors, (Nat.totient k : ℚ) *
        (if k ∣ i then coeff (i / k) (A.ogf ^ ((m + 1) / k)) else 0) := fun m => by
    rw [eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 m.succ_ne_zero), mul_comm, ← Nat.cast_mul,
      Necklace.card_necklaces_mul_eq_sum_totient A.size hA m i, Nat.cast_sum]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [(finite_and_seqCount hA _ _).2]
  rw [count_cyc_eq hA h0, Nat.cast_sum]
  simp_rw [hN]
  rw [COMB.PowerSeries.sum_necklace_reindex (fun t s => coeff s (A.ogf ^ t)) i]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun t _ => mul_comm _ _

end CombinatorialClass

end COMB
