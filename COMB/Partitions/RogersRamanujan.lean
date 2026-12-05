/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Partitions.Bailey
public import COMB.Partitions.GapTwo
public import COMB.Partitions.ThetaProduct
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# The Rogers–Ramanujan identities

Over a commutative ring `R` with a Hausdorff topology, in `R⟦q⟧` with the coefficientwise
topology,
`∑ₙ q^{n²} / (q; q)ₙ = ∏_{n ≥ 0} 1 / ((1 - q^{5n+1})(1 - q^{5n+4}))` and
`∑ₙ q^{n²+n} / (q; q)ₙ = ∏_{n ≥ 0} 1 / ((1 - q^{5n+2})(1 - q^{5n+3}))`.
Combinatorially, the partitions of `n` whose parts differ pairwise by at least `2` are
equinumerous with the partitions of `n` into parts congruent to `±1` modulo `5`, and those of
them with every part at least `2` with the partitions of `n` into parts congruent to `±2`
modulo `5`.

We treat both identities at once, with a parameter `c ∈ {0, 1}`. Applying Bailey's lemma twice
to the unit Bailey pair relative to `qᶜ` (`COMB.sum_pow_mul_inverse_qPochhammer_mul`) and
letting `n → ∞` modulo `q^{m+1}` gives
`(q; q)_∞ ∑ₖ q^{k² + c k} / (q; q)ₖ = ∑_{r ≥ 0} (-1)ʳ q^{r(5r-1)/2 + 2cr} + ∑_{r ≥ 1} ⋯`, the theta
series of the Jacobi triple product with `x = q⁵`, `a = -q^{2+2c}`, `b = -q^{3-2c}`
(`COMB.PowerSeries.dvd_qPochhammer_mul_prod_sub_sum`). Sorting the factors of `(q; q)_{5N}` by
residue modulo `5` leaves the factors `1 - q^{5n+1+c}` and `1 - q^{5n+4-c}`. The combinatorial
forms follow from the generating function of the gap-two partitions
(`COMB.Nat.Partition.card_gapTwo_eq_coeff`) and Euler's product for partitions with restricted
parts.

## Main results

* `COMB.PowerSeries.dvd_sum_mul_prod_sub_one`: the finite form
  `(∑_{k ≤ m} q^{k² + c k} / (q; q)ₖ) ∏_{n<N} (1 - q^{5n+1+c})(1 - q^{5n+4-c}) ≡ 1` modulo
  `q^{m+1}` for `N ≥ 3m + 1`.
* `COMB.PowerSeries.hasProd_rogersRamanujan_first`,
  `COMB.PowerSeries.hasProd_rogersRamanujan_second`: the analytic (formal) identities.
* `COMB.Nat.Partition.card_gapTwo_eq_card_restricted`,
  `COMB.Nat.Partition.card_gapTwo_two_le_eq_card_restricted`: the combinatorial identities.

## References

* NIST Digital Library of Mathematical Functions, 17.2.49–17.2.50, p. 422, and
  26.10.13–26.10.14, p. 628.
* M. Aigner, *A Course in Enumeration*, "The Rogers–Ramanujan Identities", equations (1) and
  (1′), p. 506.
* I. Pak, *Partition bijections, a survey*, §7.1.1, p. 43.
-/

public section

open Finset Filter _root_.PowerSeries
open scoped PowerSeries.WithPiTopology Topology

namespace COMB

namespace PowerSeries

variable (R : Type*) [CommRing R]

/-- Sorting the factors of `(q; q)_{5N}` by residue modulo `5`: for `c ≤ 1`,
`(q; q)_{5N} = (q⁵; q⁵)_N ∏_{n<N} (1 - q^{5n+2+2c})(1 - q^{5n+3-2c})
∏_{n<N} (1 - q^{5n+1+c})(1 - q^{5n+4-c})`. -/
theorem qPochhammer_X_X_five_mul {c : ℕ} (hc : c ≤ 1) (N : ℕ) :
    qPochhammer (X : R⟦X⟧) X (5 * N) = qPochhammer (X ^ 5) (X ^ 5) N *
      (∏ n ∈ range N, ((1 + -X ^ (2 + 2 * c) * (X ^ 5) ^ n) *
        (1 + -X ^ (3 - 2 * c) * (X ^ 5) ^ n))) *
      ∏ n ∈ range N, ((1 - X ^ (5 * n + 1 + c)) * (1 - X ^ (5 * n + 4 - c))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 5 * (N + 1) = 5 * N + 1 + 1 + 1 + 1 + 1 by ring, qPochhammer_succ, qPochhammer_succ,
      qPochhammer_succ, qPochhammer_succ, qPochhammer_succ, ih, qPochhammer_succ, prod_range_succ,
      prod_range_succ]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · norm_num
      ring
    · norm_num
      ring

/-- The factors `1 - qⁱ` with `i ≤ 5N` and `i ≡ 1 + c` or `4 - c` modulo `5` are the factors
`(1 - q^{5n+1+c})(1 - q^{5n+4-c})` with `n < N`. -/
theorem prod_range_five_mul_ite {c : ℕ} (hc : c ≤ 1) (N : ℕ) :
    ∏ i ∈ range (5 * N), (if (i + 1) % 5 = 1 + c ∨ (i + 1) % 5 = 4 - c then
      (1 - X ^ (i + 1)) else 1 : R⟦X⟧) =
      ∏ n ∈ range N, ((1 - X ^ (5 * n + 1 + c)) * (1 - X ^ (5 * n + 4 - c))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 5 * (N + 1) = 5 * N + 1 + 1 + 1 + 1 + 1 by ring, prod_range_succ, prod_range_succ,
      prod_range_succ, prod_range_succ, prod_range_succ, ih, prod_range_succ]
    have h1 : (5 * N + 1) % 5 = 1 := by omega
    have h2 : (5 * N + 1 + 1) % 5 = 2 := by omega
    have h3 : (5 * N + 1 + 1 + 1) % 5 = 3 := by omega
    have h4 : (5 * N + 1 + 1 + 1 + 1) % 5 = 4 := by omega
    have h5 : (5 * N + 1 + 1 + 1 + 1 + 1) % 5 = 0 := by omega
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · simp only [h1, h2, h3, h4, h5]
      norm_num
      ring
    · simp only [h1, h2, h3, h4, h5]
      norm_num
      ring

/-- Truncating a sum modulo `X^M` whose terms vanish modulo `X^M` from index `K` on. -/
private theorem mk_sum_range_eq {M K L : ℕ} {f : ℕ → R⟦X⟧} (hKL : K ≤ L)
    (hf : ∀ k, K ≤ k → (X : R⟦X⟧) ^ M ∣ f k) :
    Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ M}) (∑ k ∈ range L, f k) =
      Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ M}) (∑ k ∈ range K, f k) := by
  have h0 : ∑ k ∈ Ico K L, Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ M}) (f k) = 0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hf k (mem_Ico.mp hk).1
  rw [← sum_range_add_sum_Ico _ hKL, map_add, map_sum (s := Ico K L), h0, add_zero]

/-- The theta side: the doubly iterated unit Bailey pair `∑_{r ≤ n} x^{2(r² + c r)} αᵣ` at
`x = q` agrees modulo `q^{m+1}` with the triple product sum for `x = q⁵`, `a = -q^{2+2c}`,
`b = -q^{3-2c}`. -/
private theorem mk_sum_unitBaileyAlpha_eq {c : ℕ} (hc : c ≤ 1) {m n N : ℕ} (hn : m + 1 ≤ n)
    (hN : m + 1 ≤ N) :
    Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ (m + 1)})
      (∑ r ∈ range (n + 1), X ^ (r ^ 2 + c * r) * (X ^ (r ^ 2 + c * r) *
        unitBaileyAlpha (X : R⟦X⟧) c r)) =
    Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ (m + 1)})
      (∑ k ∈ range (N + 1), (-X ^ (2 + 2 * c)) ^ k * (X ^ 5) ^ k.choose 2 +
        ∑ k ∈ range N, (-X ^ (3 - 2 * c)) ^ (k + 1) * (X ^ 5) ^ (k + 1).choose 2) := by
  have hA (k : ℕ) (hk : m + 1 ≤ k) :
      (X : R⟦X⟧) ^ (m + 1) ∣ (-X ^ (2 + 2 * c)) ^ k * (X ^ 5) ^ k.choose 2 := by
    rw [show (-X ^ (2 + 2 * c) : R⟦X⟧) = X * -X ^ (1 + 2 * c) by ring, mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow X hk) _) _
  have hB (k : ℕ) (hk : m + 1 ≤ k) :
      (X : R⟦X⟧) ^ (m + 1) ∣ (-X ^ (3 - 2 * c)) ^ (k + 1) * (X ^ 5) ^ (k + 1).choose 2 := by
    rw [show (-X ^ (3 - 2 * c) : R⟦X⟧) = X * -X ^ (2 - 2 * c) by
      rw [show 3 - 2 * c = 2 - 2 * c + 1 by omega]; ring, mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _) _
  simp only [unitBaileyAlpha_def, mul_add, sum_add_distrib, map_add]
  congr 1
  · have hterm (r : ℕ) : (X : R⟦X⟧) ^ (r ^ 2 + c * r) * (X ^ (r ^ 2 + c * r) *
        ((-1) ^ r * X ^ r.choose 2)) = (-X ^ (2 + 2 * c)) ^ r * (X ^ 5) ^ r.choose 2 := by
      have e := two_mul_choose_two_add r
      rw [neg_pow (X ^ (2 + 2 * c) : R⟦X⟧), ← pow_mul, ← pow_mul,
        show (-1 : R⟦X⟧) ^ r * X ^ ((2 + 2 * c) * r) *
        X ^ (5 * r.choose 2) = (-1) ^ r * X ^ ((2 + 2 * c) * r + 5 * r.choose 2) by ring,
        show (2 + 2 * c) * r + 5 * r.choose 2 = (r ^ 2 + c * r) + (r ^ 2 + c * r) + r.choose 2 by
          nlinarith]
      ring
    rw [sum_congr rfl fun r _ ↦ hterm r, mk_sum_range_eq R (K := m + 1) (by omega) hA,
      mk_sum_range_eq R (K := m + 1) (L := N + 1) (by omega) hA]
  · obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · have hterm (k : ℕ) : (X : R⟦X⟧) ^ ((k + 1) ^ 2 + 0 * (k + 1)) *
          (X ^ ((k + 1) ^ 2 + 0 * (k + 1)) * (if k + 1 + 0 = 0 then 0 else
            (-1) ^ (k + 1 + 0) * X ^ (k + 1 + 0 + 1).choose 2)) =
          (-X ^ (3 - 2 * 0)) ^ (k + 1) * (X ^ 5) ^ (k + 1).choose 2 := by
        have e := two_mul_choose_two_add (k + 1)
        have e' : (k + 1 + 0 + 1).choose 2 = (k + 1) + (k + 1).choose 2 := by
          rw [Nat.choose_succ_succ', Nat.choose_one_right]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), e',
          neg_pow (X ^ (3 - 2 * 0) : R⟦X⟧), ← pow_mul,
          ← pow_mul, show (-1 : R⟦X⟧) ^ (k + 1) * X ^ ((3 - 2 * 0) * (k + 1)) *
          X ^ (5 * (k + 1).choose 2) = (-1) ^ (k + 1) * X ^ (3 * (k + 1) + 5 * (k + 1).choose 2) by
            ring,
          show 3 * (k + 1) + 5 * (k + 1).choose 2 = ((k + 1) ^ 2 + 0 * (k + 1)) +
            ((k + 1) ^ 2 + 0 * (k + 1)) + ((k + 1) + (k + 1).choose 2) by nlinarith]
        ring
      have h0 : (X : R⟦X⟧) ^ (0 ^ 2 + 0 * 0) * (X ^ (0 ^ 2 + 0 * 0) * (if 0 + 0 = 0 then 0 else
          (-1) ^ (0 + 0) * X ^ (0 + 0 + 1).choose 2)) = 0 := by simp
      rw [sum_range_succ', sum_congr rfl fun k _ ↦ hterm k, h0, add_zero,
        mk_sum_range_eq R (K := m + 1) (by omega) hB,
        mk_sum_range_eq R (K := m + 1) (L := N) (by omega) hB]
    · have hterm (r : ℕ) : (X : R⟦X⟧) ^ (r ^ 2 + 1 * r) *
          (X ^ (r ^ 2 + 1 * r) * (if r + 1 = 0 then 0 else
            (-1) ^ (r + 1) * X ^ (r + 1 + 1).choose 2)) =
          (-X ^ (3 - 2 * 1)) ^ (r + 1) * (X ^ 5) ^ (r + 1).choose 2 := by
        have e := two_mul_choose_two_add (r + 1)
        have e' : (r + 1 + 1).choose 2 = (r + 1) + (r + 1).choose 2 := by
          rw [Nat.choose_succ_succ', Nat.choose_one_right]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), e',
          neg_pow (X ^ (3 - 2 * 1) : R⟦X⟧), ← pow_mul,
          ← pow_mul, show (-1 : R⟦X⟧) ^ (r + 1) * X ^ ((3 - 2 * 1) * (r + 1)) *
          X ^ (5 * (r + 1).choose 2) = (-1) ^ (r + 1) * X ^ ((r + 1) + 5 * (r + 1).choose 2) by
            rw [show 3 - 2 * 1 = 1 from rfl]; ring,
          show (r + 1) + 5 * (r + 1).choose 2 = (r ^ 2 + 1 * r) + (r ^ 2 + 1 * r) +
            ((r + 1) + (r + 1).choose 2) by nlinarith]
        ring
      rw [sum_congr rfl fun r _ ↦ hterm r, mk_sum_range_eq R (K := m + 1) (by omega) hB,
        mk_sum_range_eq R (K := m + 1) (L := N) (by omega) hB]

/-- **Rogers–Ramanujan identities, finite form.** For `c ≤ 1` and `N ≥ 3m + 1`, modulo `q^{m+1}`,
`(∑_{k ≤ m} q^{k² + c k} / (q; q)ₖ) ∏_{n<N} (1 - q^{5n+1+c})(1 - q^{5n+4-c}) ≡ 1`. -/
theorem dvd_sum_mul_prod_sub_one {c : ℕ} (hc : c ≤ 1) {m N : ℕ} (hN : 3 * m + 1 ≤ N) :
    (X : R⟦X⟧) ^ (m + 1) ∣ (∑ k ∈ range (m + 1),
      X ^ (k ^ 2 + c * k) * Ring.inverse (qPochhammer (X : R⟦X⟧) X k)) *
        ∏ n ∈ range N, ((1 - X ^ (5 * n + 1 + c)) * (1 - X ^ (5 * n + 4 - c))) - 1 := by
  rw [← mk_eq_mk_iff_dvd, map_one]
  set π := Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ (m + 1)})
  have hU (j : ℕ) : IsUnit (qPochhammer (X : R⟦X⟧) X j) :=
    isUnit_qPochhammer (constantCoeff_X (R := R)) X j
  have hinv (j : ℕ) : π (Ring.inverse (qPochhammer X X j)) * π (qPochhammer X X j) = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel _ (hU j), map_one]
  have hz {e : ℕ} (he : m + 1 ≤ e) : π (X ^ e) = 0 := mk_X_pow_eq_zero he
  -- `1 / (q; q)ⱼ ≡ 1 / (q; q)_{5N}` for `j ≥ m`
  have hP {j : ℕ} (hj : m ≤ j) : π (qPochhammer X X j) = π (qPochhammer X X (5 * N)) := by
    rcases le_total j (5 * N) with h | h
    · exact (mk_eq_mk_iff_dvd.mpr (dvd_qPochhammer_sub_qPochhammer X h
        (pow_dvd_pow X (by omega)))).symm
    · exact mk_eq_mk_iff_dvd.mpr (dvd_qPochhammer_sub_qPochhammer X h (pow_dvd_pow X (by omega)))
  set w := π (Ring.inverse (qPochhammer X X (5 * N))) with hw
  set p := π (qPochhammer X X (5 * N)) with hp
  have hwp : w * p = 1 := hinv _
  have hu {j : ℕ} (hj : m ≤ j) : π (Ring.inverse (qPochhammer X X j)) = w := by
    have h := hinv j
    rw [hP hj] at h
    exact left_inv_eq_right_inv h (by rw [mul_comm]; exact hwp)
  set S := ∑ k ∈ range (m + 1), (X : R⟦X⟧) ^ (k ^ 2 + c * k) * Ring.inverse (qPochhammer X X k)
    with hS
  set Θ := ∑ r ∈ range (5 * N + 1), (X : R⟦X⟧) ^ (r ^ 2 + c * r) *
    (X ^ (r ^ 2 + c * r) * unitBaileyAlpha (X : R⟦X⟧) c r) with hΘ
  have hvan {k : ℕ} (hk : m + 1 ≤ k) : π (X ^ (k ^ 2 + c * k)) = 0 := hz (by nlinarith)
  -- the Bailey identity modulo `q^{m+1}`
  have hB := congrArg π (sum_pow_mul_inverse_qPochhammer_mul (x := (X : R⟦X⟧)) hU hc (5 * N))
  have hL : π (∑ k ∈ range (5 * N + 1), X ^ (k ^ 2 + c * k) *
      Ring.inverse (qPochhammer (X : R⟦X⟧) X k) * Ring.inverse (qPochhammer X X (5 * N - k))) =
        w * π S := by
    rw [hS, mk_sum_range_eq R (K := m + 1) (by omega)
      (fun k hk ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow X (by nlinarith)) _) _),
      map_sum, map_sum, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    rw [map_mul, hu (by omega)]
    ring
  have hR : π (∑ r ∈ range (5 * N + 1), X ^ (r ^ 2 + c * r) *
      (X ^ (r ^ 2 + c * r) * unitBaileyAlpha (X : R⟦X⟧) c r) *
        Ring.inverse (qPochhammer X X (5 * N - r)) *
          Ring.inverse (qPochhammer X X (5 * N + r + c))) = w * w * π Θ := by
    rw [hΘ, map_sum, map_sum, mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [mem_range] at hr
    by_cases hrm : r ≤ m
    · rw [map_mul, map_mul, hu (by omega), hu (by omega)]
      ring
    · rw [map_mul, map_mul, map_mul, map_mul, hvan (by omega)]
      ring
  rw [hL, hR] at hB
  have hpS : p * π S = π Θ := by
    linear_combination p * p * hB - p * π S * hwp + π Θ * (p * w + 1) * hwp
  -- the triple product
  have hJ := mk_eq_mk_iff_dvd.mpr (dvd_qPochhammer_mul_prod_sub_sum (x := (X : R⟦X⟧) ^ 5)
    (a := -X ^ (2 + 2 * c)) (b := -X ^ (3 - 2 * c)) (dvd_pow_self X (by norm_num))
    (by rw [neg_mul_neg, ← pow_add, show 2 + 2 * c + (3 - 2 * c) = 5 by omega]) hN)
  rw [← mk_sum_unitBaileyAlpha_eq R hc (n := 5 * N) (by omega) (by omega), ← hΘ, ← hpS, hp,
    qPochhammer_X_X_five_mul R hc, map_mul, map_mul] at hJ
  set J := π (qPochhammer (X ^ 5) (X ^ 5) N * ∏ n ∈ range N, ((1 + -X ^ (2 + 2 * c) * (X ^ 5) ^ n) *
    (1 + -X ^ (3 - 2 * c) * (X ^ 5) ^ n)))
  have hJu : IsUnit J := by
    refine isUnit_of_mul_isUnit_left (y := π (∏ n ∈ range N,
      ((1 - X ^ (5 * n + 1 + c)) * (1 - X ^ (5 * n + 4 - c))))) ?_
    rw [← map_mul, ← qPochhammer_X_X_five_mul R hc]
    exact (hU _).map π
  have hJdef : J = π (qPochhammer (X ^ 5) (X ^ 5) N) * π (∏ n ∈ range N,
      ((1 + -X ^ (2 + 2 * c) * (X ^ 5) ^ n) * (1 + -X ^ (3 - 2 * c) * (X ^ 5) ^ n))) :=
    map_mul _ _ _
  rw [map_mul]
  refine hJu.mul_left_cancel ?_
  linear_combination (-1) * hJdef - hJ

variable [TopologicalSpace R]

/-- The series `∑ₙ q^{n² + c n} / (q; q)ₙ` converges in `R⟦q⟧` for every `c`. -/
theorem summable_X_pow_mul_inverse_qPochhammer (c : ℕ) :
    Summable fun n : ℕ ↦ (X ^ (n ^ 2 + c * n) * Ring.inverse (qPochhammer X X n) : R⟦X⟧) := by
  nontriviality R using Subsingleton.eq_zero (α := R⟦X⟧)
  refine WithPiTopology.summable_of_tendsto_order_atTop_nhds_top R
    (ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun m ↦ Filter.eventually_atTop.mpr
      ⟨m + 1, fun n hn ↦ ?_⟩)
  grw [← le_order_mul, order_X_pow]
  refine lt_add_of_lt_of_nonneg ?_ (by simp)
  norm_cast
  nlinarith

variable [T2Space R]

/-- **The Rogers–Ramanujan identities.** For `c ≤ 1`, in `R⟦q⟧`,
`∏_{n ≥ 0} 1 / ((1 - q^{5n+1+c})(1 - q^{5n+4-c})) = ∑ₖ q^{k² + c k} / (q; q)ₖ`. -/
theorem hasProd_inverse_rogersRamanujan {c : ℕ} (hc : c ≤ 1) :
    HasProd (fun n : ℕ ↦
      Ring.inverse ((1 - X ^ (5 * n + 1 + c)) * (1 - X ^ (5 * n + 4 - c)) : R⟦X⟧))
      (∑' k : ℕ, X ^ (k ^ 2 + c * k) * Ring.inverse (qPochhammer X X k)) := by
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  refine tendsto_atTop_of_eventually_const (i₀ := range (3 * d + 1)) fun s hs ↦ ?_
  have hsum : coeff d (∑' k : ℕ, X ^ (k ^ 2 + c * k) *
      Ring.inverse (qPochhammer (X : R⟦X⟧) X k)) = coeff d (∑ k ∈ range (d + 1),
        X ^ (k ^ 2 + c * k) * Ring.inverse (qPochhammer (X : R⟦X⟧) X k)) := by
    have h := (summable_X_pow_mul_inverse_qPochhammer R c).hasSum
    rw [WithPiTopology.hasSum_iff_hasSum_coeff] at h
    rw [map_sum]
    refine (h d).unique (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_)
    rw [mem_range] at hk
    rw [coeff_X_pow_mul', ite_eq_right_of_eq_false _ _ (eq_false (by nlinarith))]
  rw [hsum]
  refine coeff_eq_of_mk_eq ?_ (Nat.lt_succ_self d)
  set π := Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ (d + 1)})
  have hFu (n : ℕ) : IsUnit ((1 - X ^ (5 * n + 1 + c)) * (1 - X ^ (5 * n + 4 - c)) : R⟦X⟧) := by
    have h1 : IsUnit (1 - X ^ (5 * n + 1 + c) : R⟦X⟧) := by
      rw [isUnit_iff_constantCoeff]
      simp
    have h2 : IsUnit (1 - X ^ (5 * n + 4 - c) : R⟦X⟧) := by
      rw [show 5 * n + 4 - c = 5 * n + 3 - c + 1 by omega, isUnit_iff_constantCoeff]
      simp
    exact h1.mul h2
  have hinvF (n : ℕ) : π (Ring.inverse ((1 - X ^ (5 * n + 1 + c)) * (1 - X ^ (5 * n + 4 - c)))) *
      π ((1 - X ^ (5 * n + 1 + c)) * (1 - X ^ (5 * n + 4 - c))) = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel _ (hFu n), map_one]
  have hone : ∏ n ∈ s \ range (3 * d + 1),
      π (Ring.inverse ((1 - X ^ (5 * n + 1 + c)) * (1 - X ^ (5 * n + 4 - c)))) = 1 := by
    refine prod_eq_one fun n hn ↦ ?_
    rw [Finset.mem_sdiff, mem_range, not_lt] at hn
    have hF1 : π ((1 - X ^ (5 * n + 1 + c)) * (1 - X ^ (5 * n + 4 - c))) = 1 := by
      rw [map_mul, map_sub, map_sub, map_one, mk_X_pow_eq_zero (by omega),
        mk_X_pow_eq_zero (by omega)]
      ring
    have h := hinvF n
    rwa [hF1, mul_one] at h
  rw [← prod_sdiff hs, map_mul, map_prod, hone, one_mul]
  have hQ : π (∏ n ∈ range (3 * d + 1),
      Ring.inverse ((1 - X ^ (5 * n + 1 + c)) * (1 - X ^ (5 * n + 4 - c)))) *
      π (∏ n ∈ range (3 * d + 1), ((1 - X ^ (5 * n + 1 + c)) * (1 - X ^ (5 * n + 4 - c)))) = 1 := by
    rw [map_prod, map_prod, ← prod_mul_distrib]
    exact prod_eq_one fun n _ ↦ hinvF n
  have hcore := mk_eq_mk_iff_dvd.mpr (dvd_sum_mul_prod_sub_one R hc (m := d) (N := 3 * d + 1)
    le_rfl)
  rw [map_mul, map_one] at hcore
  exact left_inv_eq_right_inv hQ (by rw [mul_comm]; exact hcore)

/-- **First Rogers–Ramanujan identity.** In `R⟦q⟧`,
`∏_{n ≥ 0} 1 / ((1 - q^{5n+1})(1 - q^{5n+4})) = ∑ₙ q^{n²} / (q; q)ₙ`. -/
theorem hasProd_rogersRamanujan_first :
    HasProd (fun n : ℕ ↦ Ring.inverse ((1 - X ^ (5 * n + 1)) * (1 - X ^ (5 * n + 4)) : R⟦X⟧))
      (∑' n : ℕ, X ^ (n ^ 2) * Ring.inverse (qPochhammer X X n)) := by
  simpa using hasProd_inverse_rogersRamanujan R (c := 0) zero_le_one

/-- **Second Rogers–Ramanujan identity.** In `R⟦q⟧`,
`∏_{n ≥ 0} 1 / ((1 - q^{5n+2})(1 - q^{5n+3})) = ∑ₙ q^{n²+n} / (q; q)ₙ`. -/
theorem hasProd_rogersRamanujan_second :
    HasProd (fun n : ℕ ↦ Ring.inverse ((1 - X ^ (5 * n + 2)) * (1 - X ^ (5 * n + 3)) : R⟦X⟧))
      (∑' n : ℕ, X ^ (n ^ 2 + n) * Ring.inverse (qPochhammer X X n)) := by
  simpa using hasProd_inverse_rogersRamanujan R (c := 1) le_rfl

end PowerSeries

namespace Nat.Partition

/-- **The Rogers–Ramanujan identities, combinatorial form.** For `c ≤ 1`, the partitions of `n`
into parts that differ pairwise by at least `2` and are all at least `c + 1` are equinumerous with
the partitions of `n` into parts congruent to `1 + c` or `4 - c` modulo `5`. -/
theorem card_gapTwo_filter_eq_card_restricted {c : ℕ} (hc : c ≤ 1) (n : ℕ) :
    #{p ∈ gapTwo n | ∀ i ∈ p.parts, c + 1 ≤ i} =
      #(_root_.Nat.Partition.restricted n fun i ↦ i % 5 = 1 + c ∨ i % 5 = 4 - c) := by
  have hT := _root_.Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ
    (fun i ↦ i % 5 = 1 + c ∨ i % 5 = 4 - c)
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto] at hT
  specialize hT n
  rw [nhds_discrete, tendsto_pure] at hT
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp hT
  set N := 3 * n + 1 + s₀.sup id
  have hsub : s₀ ≤ range (5 * N) := fun i hi ↦ by
    have := le_sup (f := id) hi
    simp only [id] at this
    rw [mem_range]
    omega
  have h1 := hs₀ _ hsub
  rw [coeff_mk] at h1
  apply Nat.cast_injective (R := ℤ)
  rw [card_gapTwo_eq_coeff ℤ hc n, ← h1]
  refine COMB.PowerSeries.coeff_eq_of_mk_eq ?_ (Nat.lt_succ_self n)
  set π := Ideal.Quotient.mk (Ideal.span {(X : ℤ⟦X⟧) ^ (n + 1)})
  have hcore := COMB.PowerSeries.mk_eq_mk_iff_dvd.mpr
    (COMB.PowerSeries.dvd_sum_mul_prod_sub_one ℤ hc (m := n) (N := N) (by omega))
  rw [map_mul, map_one] at hcore
  have hprod : (∏ i ∈ range (5 * N), if (i + 1) % 5 = 1 + c ∨ (i + 1) % 5 = 4 - c then
      ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) *
        ∏ k ∈ range N, ((1 - X ^ (5 * k + 1 + c)) * (1 - X ^ (5 * k + 4 - c))) = 1 := by
    rw [← COMB.PowerSeries.prod_range_five_mul_ite ℤ hc N, ← prod_mul_distrib]
    refine prod_eq_one fun i _ ↦ ?_
    split_ifs
    · simp_rw [pow_mul]
      exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
    · exact one_mul 1
  have h2 := congrArg π hprod
  rw [map_mul, map_one] at h2
  exact left_inv_eq_right_inv hcore (by rw [mul_comm]; exact h2)

/-- **First Rogers–Ramanujan identity, combinatorial form.** The partitions of `n` into parts
differing pairwise by at least `2` are equinumerous with the partitions of `n` into parts
congruent to `1` or `4` modulo `5`. -/
theorem card_gapTwo_eq_card_restricted (n : ℕ) :
    #(gapTwo n) = #(_root_.Nat.Partition.restricted n fun i ↦ i % 5 = 1 ∨ i % 5 = 4) := by
  have h := card_gapTwo_filter_eq_card_restricted zero_le_one n
  have hf : ∀ p ∈ gapTwo n, ∀ i ∈ p.parts, 0 + 1 ≤ i := fun p _ _ hi ↦ p.parts_pos hi
  rwa [filter_true_of_mem hf] at h

/-- **Second Rogers–Ramanujan identity, combinatorial form.** The partitions of `n` into parts
that differ pairwise by at least `2` and are all at least `2` are equinumerous with the
partitions of `n` into parts congruent to `2` or `3` modulo `5`. -/
theorem card_gapTwo_two_le_eq_card_restricted (n : ℕ) :
    #{p ∈ gapTwo n | ∀ i ∈ p.parts, 2 ≤ i} =
      #(_root_.Nat.Partition.restricted n fun i ↦ i % 5 = 2 ∨ i % 5 = 3) :=
  card_gapTwo_filter_eq_card_restricted le_rfl n

end Nat.Partition

end COMB
