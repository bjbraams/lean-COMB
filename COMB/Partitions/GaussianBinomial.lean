/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Partitions.QPochhammer
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Gaussian binomial coefficients

The Gaussian binomial coefficient `[n k]_q` is the polynomial in `q` defined by the recursion
`[n 0]_q = 1`, `[0 k+1]_q = 0` and `[n+1 k+1]_q = [n k]_q + q^{k+1} [n k+1]_q`. This file
proves that for `k ≤ n` it is the quotient `(q; q)ₙ / ((q; q)ₖ (q; q)ₙ₋ₖ)`, that its coefficients
are nonnegative integers, that the coefficient of `qⁱ` counts the partitions of `i` fitting in a
`k × (n - k)` rectangle, and the finite `q`-binomial theorem
`∏_{i<n} (1 + qⁱ t) = ∑_{k ≤ n} q^{k(k-1)/2} [n k]_q tᵏ`.

The partition interpretation is proved from the recursion: a partition in a `(k+1) × (m+1)`
rectangle either has at most `k` parts or, after lowering each of its `k + 1` parts by one, is a
partition in a `(k+1) × m` rectangle. The bound on the number of parts is TauCeti's
`Nat.Partition.card_parts_le`.

TauCeti's `TauCeti.quantumBinomial` is the symmetric (Lusztig-normalized) coefficient; the
coefficient here, in the variable `q²`, is `q^{k(n-k)}` times the symmetric one.

## Main definitions

* `COMB.Polynomial.gaussianBinomial R n k`: the Gaussian binomial coefficient in `R[X]`.
* `COMB.Nat.Partition.inRectangle i k m`: the partitions of `i` with at most `k` parts, each at
  most `m`.

## Main results

* `COMB.Polynomial.gaussianBinomial_succ_succ`: `[n+1 k+1]_q = [n k]_q + q^{k+1} [n k+1]_q`.
* `COMB.Polynomial.qPochhammer_mul_qPochhammer_mul_gaussianBinomial`: for `k ≤ n`,
  `(q; q)ₖ (q; q)ₙ₋ₖ [n k]_q = (q; q)ₙ`.
* `COMB.Polynomial.coeff_gaussianBinomial_nonneg`: the coefficients are nonnegative.
* `COMB.Polynomial.coeff_gaussianBinomial`: for `k ≤ n`, the coefficient of `qⁱ` is the number
  of partitions of `i` fitting in a `k × (n - k)` rectangle.
* `COMB.Polynomial.prod_one_add_X_pow_mul_X`: the finite `q`-binomial theorem.

## References

* M. Aigner, *A Course in Enumeration*, §1.6, equations (1) and (4), pp. 36–38,
  Proposition 1.1, equation (6), p. 38, and Corollary 1.2, p. 39.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., p. 55, Proposition 1.7.3,
  p. 59, and equation (1.87), p. 68.
* NIST Digital Library of Mathematical Functions, 26.9.4 and 26.9.6, p. 627.
-/

public section

open Finset Polynomial

namespace COMB

namespace Nat.Partition

/-- The partitions of `i` with at most `k` parts, each part at most `m`: the partitions whose
Young diagram fits in a `k × m` rectangle. -/
def inRectangle (i k m : ℕ) : Finset i.Partition :=
  {p | Multiset.card p.parts ≤ k ∧ ∀ j ∈ p.parts, j ≤ m}

/-- A partition lies in the `k × m` rectangle exactly when it has at most `k` parts, each
of size at most `m`. -/
theorem mem_inRectangle {i k m : ℕ} {p : i.Partition} :
    p ∈ inRectangle i k m ↔ Multiset.card p.parts ≤ k ∧ ∀ j ∈ p.parts, j ≤ m := by
  simp [inRectangle]

/-- Lowering every part by one and dropping the parts that become zero. -/
def lowerParts (s : Multiset ℕ) : Multiset ℕ := (s.map (· - 1)).filter (· ≠ 0)

/-- For a multiset of positive integers, lowering every element by one lowers the sum by the
cardinality. -/
theorem sum_lowerParts_add_card {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) :
    (lowerParts s).sum + Multiset.card s = s.sum := by
  have h1 : s.sum = (s.map fun x ↦ (x - 1) + 1).sum := by
    rw [Multiset.map_congr rfl (fun x hx ↦ Nat.sub_add_cancel (hs x hx)), Multiset.map_id']
  have h2 : (lowerParts s).sum = (s.map (· - 1)).sum := by
    conv_rhs => rw [← Multiset.filter_add_not (· ≠ 0) (s.map (· - 1))]
    rw [Multiset.sum_add, lowerParts, left_eq_add, Multiset.sum_eq_zero]
    intro x hx
    simpa using (Multiset.mem_filter.mp hx).2
  rw [h1, Multiset.sum_map_add, h2]
  simp

/-- Raising every element of a multiset of positive integers by one and adjoining `r` ones, then
lowering, recovers the multiset. -/
theorem lowerParts_map_add_one (t : Multiset ℕ) (ht : ∀ x ∈ t, 0 < x) (r : ℕ) :
    lowerParts (t.map (· + 1) + Multiset.replicate r 1) = t := by
  rw [lowerParts, Multiset.map_add, Multiset.filter_add, Multiset.map_map,
    Multiset.map_replicate]
  simp only [Function.comp_def, Nat.add_sub_cancel, Multiset.map_id', Nat.sub_self]
  rw [Multiset.filter_eq_self.mpr fun x hx ↦ (ht x hx).ne', Multiset.filter_eq_nil.mpr
    (fun x hx ↦ by simp [Multiset.eq_of_mem_replicate hx]), add_zero]

/-- For a multiset of positive integers, lowering every element and raising it back, with the
ones restored, recovers the multiset. -/
theorem map_add_one_lowerParts {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) :
    (lowerParts s).map (· + 1) + Multiset.replicate (s.count 1) 1 = s := by
  have h : lowerParts s = (s.filter (· ≠ 1)).map (· - 1) := by
    rw [lowerParts, Multiset.filter_map]
    congr 1
    exact Multiset.filter_congr fun x hx ↦ by have := hs x hx; simp; omega
  rw [h, Multiset.map_map, Multiset.map_congr rfl (fun x hx ↦ ?_), Multiset.map_id',
    ← Multiset.filter_eq' s 1, add_comm]
  · exact Multiset.filter_add_not (· = 1) s
  · have := hs x (Multiset.mem_of_mem_filter hx)
    have := (Multiset.mem_filter.mp hx).2
    simp only [Function.comp_apply]
    omega

/-- Lowering a multiset of positive integers loses exactly its ones. -/
theorem card_lowerParts_add_count {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) :
    Multiset.card (lowerParts s) + s.count 1 = Multiset.card s := by
  conv_rhs => rw [← map_add_one_lowerParts hs]
  simp

/-- If membership in a rectangle family amounts to having no parts, the family has one element
for `i = 0` and none otherwise. -/
theorem card_inRectangle_of_parts_eq_zero {i k m : ℕ}
    (h : ∀ p : i.Partition, p ∈ inRectangle i k m ↔ p.parts = 0) :
    #(inRectangle i k m) = if i = 0 then 1 else 0 := by
  split_ifs with hi
  · subst hi
    rw [show inRectangle 0 k m = univ from eq_univ_of_forall fun p ↦ (h p).mpr (by simp),
      card_univ, Fintype.card_eq_one_iff]
    exact ⟨_root_.Nat.Partition.indiscrete 0, fun p ↦ _root_.Nat.Partition.ext (by simp)⟩
  · refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp ↦ hi ?_)
    rw [← p.parts_sum, (h p).mp hp, Multiset.sum_zero]

/-- The only partition with no parts is the empty partition of `0`. -/
theorem card_inRectangle_zero_left (i m : ℕ) :
    #(inRectangle i 0 m) = if i = 0 then 1 else 0 :=
  card_inRectangle_of_parts_eq_zero fun p ↦ by
    rw [mem_inRectangle, Nat.le_zero, Multiset.card_eq_zero]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩

/-- The only partition with all parts at most `0` is the empty partition of `0`. -/
theorem card_inRectangle_zero_right (i k : ℕ) :
    #(inRectangle i k 0) = if i = 0 then 1 else 0 :=
  card_inRectangle_of_parts_eq_zero fun p ↦ by
    rw [mem_inRectangle]
    refine ⟨fun h ↦ Multiset.eq_zero_of_forall_notMem fun x hx ↦ ?_, fun h ↦ by simp [h]⟩
    have := p.parts_pos hx
    have := h.2 x hx
    omega

/-- Splitting the partitions in a `(k + 1) × (m + 1)` rectangle according to whether they have
`k + 1` parts; lowering each part of those by one gives the recursion. -/
theorem card_inRectangle_succ_succ (i k m : ℕ) :
    #(inRectangle i (k + 1) (m + 1)) = #(inRectangle i k (m + 1)) +
      if k + 1 ≤ i then #(inRectangle (i - (k + 1)) (k + 1) m) else 0 := by
  rw [← card_filter_add_card_filter_not (s := inRectangle i (k + 1) (m + 1))
    (fun p ↦ Multiset.card p.parts ≤ k)]
  congr 1
  · congr 1
    ext p
    simp only [mem_filter, mem_inRectangle]
    constructor
    · exact fun h ↦ ⟨h.2, h.1.2⟩
    · exact fun h ↦ ⟨⟨by omega, h.2⟩, h.1⟩
  split_ifs with hik
  · refine card_bij' (fun p hp ↦ ⟨lowerParts p.parts, ?_, ?_⟩)
      (fun q hq ↦ ⟨q.parts.map (· + 1) + Multiset.replicate (k + 1 - Multiset.card q.parts) 1,
        ?_, ?_⟩) ?_ ?_ ?_ ?_
    · intro x hx
      exact Nat.pos_of_ne_zero (Multiset.mem_filter.mp hx).2
    · simp only [mem_filter, mem_inRectangle] at hp
      have := sum_lowerParts_add_card fun x hx ↦ p.parts_pos hx
      rw [p.parts_sum] at this
      omega
    · intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx
        omega
      · rw [Multiset.eq_of_mem_replicate hx]
        exact one_pos
    · rw [Multiset.sum_add, Multiset.sum_map_add (f := fun x ↦ x) (g := fun _ ↦ 1),
        Multiset.map_id', q.parts_sum, Multiset.map_const', Multiset.sum_replicate,
        Multiset.sum_replicate, smul_eq_mul, smul_eq_mul]
      have := (mem_inRectangle.mp hq).1
      omega
    · intro p hp
      simp only [mem_filter, mem_inRectangle] at hp
      rw [mem_inRectangle]
      refine ⟨(Multiset.card_le_card (Multiset.filter_le _ _)).trans
        (by rw [Multiset.card_map]; omega), fun x hx ↦ ?_⟩
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_mem_filter hx)
      have := hp.1.2 y hy
      omega
    · intro q hq
      have hq' := mem_inRectangle.mp hq
      simp only [mem_filter, mem_inRectangle, Multiset.card_add, Multiset.card_map,
        Multiset.card_replicate]
      refine ⟨⟨by omega, fun x hx ↦ ?_⟩, by omega⟩
      rcases Multiset.mem_add.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
        have := hq'.2 y hy
        omega
      · rw [Multiset.eq_of_mem_replicate hx]
        omega
    · intro p hp
      simp only [mem_filter, mem_inRectangle] at hp
      have hpos : ∀ x ∈ p.parts, 0 < x := fun x hx ↦ p.parts_pos hx
      have := card_lowerParts_add_count hpos
      refine _root_.Nat.Partition.ext ?_
      dsimp only
      rw [show k + 1 - Multiset.card (lowerParts p.parts) = p.parts.count 1 by omega]
      exact map_add_one_lowerParts hpos
    · intro q _
      exact _root_.Nat.Partition.ext (lowerParts_map_add_one _ (fun x hx ↦ q.parts_pos hx) _)
  · refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp ↦ hik ?_)
    simp only [mem_filter, mem_inRectangle] at hp
    have := p.card_parts_le
    omega

end Nat.Partition

namespace Polynomial

variable (R : Type*) [CommSemiring R]

/-- The Gaussian binomial coefficient `[n k]_q` in `R[X]` (with `q = X`), defined by the
`q`-Pascal rule `[n+1 k+1]_q = [n k]_q + q^{k+1} [n k+1]_q` from `[n 0]_q = 1` and
`[0 k+1]_q = 0`. It vanishes for `k > n`. -/
noncomputable def gaussianBinomial : ℕ → ℕ → R[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gaussianBinomial n k + X ^ (k + 1) * gaussianBinomial n (k + 1)

/-- `[n 0]_q = 1` for every `n`. -/
@[simp]
theorem gaussianBinomial_zero_right (n : ℕ) : gaussianBinomial R n 0 = 1 := by
  cases n <;> simp [gaussianBinomial]

/-- `[0 k+1]_q = 0`. -/
@[simp]
theorem gaussianBinomial_zero_succ (k : ℕ) : gaussianBinomial R 0 (k + 1) = 0 := by
  simp [gaussianBinomial]

/-- The `q`-Pascal rule `[n k]_q = [n-1 k-1]_q + q^k [n-1 k]_q`, written for `n, k ≥ 1`. -/
theorem gaussianBinomial_succ_succ (n k : ℕ) :
    gaussianBinomial R (n + 1) (k + 1) =
      gaussianBinomial R n k + X ^ (k + 1) * gaussianBinomial R n (k + 1) := by
  simp [gaussianBinomial]

/-- The Gaussian binomial coefficient `[n k]_q` vanishes for `k > n`. -/
theorem gaussianBinomial_eq_zero_of_lt {n k : ℕ} (h : n < k) : gaussianBinomial R n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [gaussianBinomial_succ_succ, ih (by omega), ih (by omega)]
      simp

/-- `[n n]_q = 1` for every `n`. -/
@[simp]
theorem gaussianBinomial_self (n : ℕ) : gaussianBinomial R n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gaussianBinomial_succ_succ, ih, gaussianBinomial_eq_zero_of_lt R (Nat.lt_succ_self n)]
    simp

/-- A ring homomorphism maps Gaussian binomial coefficients to Gaussian binomial
coefficients. -/
theorem map_gaussianBinomial {S : Type*} [CommSemiring S] (f : R →+* S) (n k : ℕ) :
    (gaussianBinomial R n k).map f = gaussianBinomial S n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [gaussianBinomial_succ_succ, Polynomial.map_add, ih]

/-- The Gaussian binomial coefficients have nonnegative integer coefficients: those over `ℤ`
are the images of those over `ℕ`. -/
theorem map_natCast_gaussianBinomial (n k : ℕ) :
    (gaussianBinomial ℕ n k).map (Nat.castRingHom ℤ) = gaussianBinomial ℤ n k :=
  map_gaussianBinomial ℕ _ n k

/-- The coefficients of the Gaussian binomial coefficient in `ℤ[q]` are nonnegative. -/
theorem coeff_gaussianBinomial_nonneg (n k i : ℕ) : 0 ≤ (gaussianBinomial ℤ n k).coeff i := by
  rw [← map_natCast_gaussianBinomial, coeff_map]
  exact Int.natCast_nonneg _

/-- **Partition interpretation.** For `k ≤ n`, the coefficient of `qⁱ` in `[n k]_q` is the
number of partitions of `i` with at most `k` parts, each at most `n - k`, that is, whose Young
diagram fits in a `k × (n - k)` rectangle. -/
theorem coeff_gaussianBinomial {n k : ℕ} (h : k ≤ n) (i : ℕ) :
    (gaussianBinomial ℕ n k).coeff i = #(Nat.Partition.inRectangle i k (n - k)) := by
  induction n generalizing k i with
  | zero =>
    obtain rfl := Nat.le_zero.mp h
    rw [gaussianBinomial_zero_right, coeff_one, Nat.Partition.card_inRectangle_zero_left]
  | succ n ih =>
    cases k with
    | zero =>
      rw [gaussianBinomial_zero_right, coeff_one, Nat.Partition.card_inRectangle_zero_left]
    | succ k =>
      rw [gaussianBinomial_succ_succ, coeff_add, coeff_X_pow_mul', ih (by omega),
        Nat.add_sub_add_right]
      rcases (Nat.le_of_succ_le_succ h).lt_or_eq with hk | rfl
      · obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
        rw [hm, Nat.Partition.card_inRectangle_succ_succ]
        congr 1
        split_ifs
        · rw [ih hk, show n - (k + 1) = m by omega]
        · rfl
      · rw [gaussianBinomial_eq_zero_of_lt ℕ (Nat.lt_succ_self k), Nat.sub_self,
          Nat.Partition.card_inRectangle_zero_right, Nat.Partition.card_inRectangle_zero_right]
        simp

/-- The coefficient of `tᵏ` in `∏_{i<n} (1 + a qⁱ t)` is `aᵏ q^{k(k-1)/2} [n k]_q`. -/
theorem coeff_prod_one_add_C_mul_X_pow_mul_X (a : R[X]) (n k : ℕ) :
    (∏ i ∈ range n, (1 + C (a * X ^ i) * X : R[X][X])).coeff k =
      a ^ k * X ^ (k * (k - 1) / 2) * gaussianBinomial R n k := by
  induction n generalizing a k with
  | zero => cases k <;> simp [coeff_one]
  | succ n ih =>
    have hprod : ∏ i ∈ range (n + 1), (1 + C (a * X ^ i) * X : R[X][X]) =
        (1 + C a * X) * ∏ i ∈ range n, (1 + C (a * X * X ^ i) * X) := by
      rw [prod_range_succ', mul_comm]
      simp [pow_succ, mul_assoc, mul_comm X]
    rw [hprod]
    cases k with
    | zero =>
      rw [add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero,
        add_zero, ih]
      simp
    | succ k =>
      rw [add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, ih, ih,
        gaussianBinomial_succ_succ, Nat.triangle_succ]
      ring

/-- **Finite `q`-binomial theorem.** In `R[q][t]`,
`∏_{i<n} (1 + qⁱ t) = ∑_{k=0}^{n} q^{k(k-1)/2} [n k]_q tᵏ`. -/
theorem prod_one_add_X_pow_mul_X (n : ℕ) :
    ∏ i ∈ range n, (1 + C (X ^ i) * X : R[X][X]) =
      ∑ k ∈ range (n + 1), C (X ^ (k * (k - 1) / 2) * gaussianBinomial R n k) * X ^ k := by
  have hdeg : (∏ i ∈ range n, (1 + C (X ^ i) * X : R[X][X])).natDegree < n + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ?_)
    refine (sum_le_sum fun i _ ↦ (natDegree_add_le_of_degree_le (by simp)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le) :
        natDegree (1 + C (X ^ i) * X : R[X][X]) ≤ 1)).trans ?_
    simp
  conv_lhs => rw [as_sum_range' _ _ hdeg]
  refine sum_congr rfl fun k _ ↦ ?_
  have h := coeff_prod_one_add_C_mul_X_pow_mul_X R 1 n k
  simp only [one_mul, one_pow] at h
  rw [h, C_mul_X_pow_eq_monomial]

end Polynomial

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- **Quotient formula.** For `k ≤ n`, `(q; q)ₖ (q; q)ₙ₋ₖ [n k]_q = (q; q)ₙ` in `R[q]`; thus
`[n k]_q` is the polynomial `(q; q)ₙ / ((q; q)ₖ (q; q)ₙ₋ₖ)`. -/
theorem qPochhammer_mul_qPochhammer_mul_gaussianBinomial {n k : ℕ} (h : k ≤ n) :
    qPochhammer (X : R[X]) X k * qPochhammer (X : R[X]) X (n - k) * gaussianBinomial R n k =
      qPochhammer (X : R[X]) X n := by
  induction n generalizing k with
  | zero => simp [Nat.le_zero.mp h]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [gaussianBinomial_succ_succ, Nat.add_sub_add_right, qPochhammer_succ, qPochhammer_succ]
      rcases (Nat.le_of_succ_le_succ h).lt_or_eq with hk | rfl
      · obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
        have h1 := ih (k := k) (by omega)
        have h2 := ih (k := k + 1) hk
        rw [show n - (k + 1) = m by omega] at h2
        rw [hm, qPochhammer_succ] at h1 ⊢
        rw [qPochhammer_succ] at h2
        obtain rfl : n = m + k + 1 := by omega
        linear_combination (1 - X * X ^ k) * h1 + (1 - X * X ^ m) * X ^ (k + 1) * h2
      · rw [gaussianBinomial_eq_zero_of_lt R (Nat.lt_succ_self k), Nat.sub_self]
        have h1 := ih (k := k) le_rfl
        rw [Nat.sub_self] at h1
        linear_combination (1 - X * X ^ k) * h1

end Polynomial

end COMB
