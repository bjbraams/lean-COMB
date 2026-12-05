/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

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


/-- **Multiset construction, exponential form.** For a class with finitely many objects of each
size and no object of size `0`, the ordinary generating function of the multiset construction is
`exp (∑_{k ≥ 1} A(xᵏ) / k)`. -/
theorem ogf_mset_eq_exp (hA : ∀ n, Finite {a : A.carrier // A.size a = n})
    (h0 : ∀ a, A.size a ≠ 0) :
    A.mset.ogf = (PowerSeries.exp ℚ).subst
      (∑' k : ℕ, ((k + 1 : ℚ)⁻¹) • A.ogf.subst (PowerSeries.X ^ (k + 1) : ℚ⟦X⟧)) := by
  sorry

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


/-- **Powerset construction, exponential form.** For a class with finitely many objects of each
size and no object of size `0`, the ordinary generating function of the powerset construction is
`exp (∑_{k ≥ 1} (-1)^{k-1} A(xᵏ) / k)`. -/
theorem ogf_pset_eq_exp (hA : ∀ n, Finite {a : A.carrier // A.size a = n})
    (h0 : ∀ a, A.size a ≠ 0) :
    A.pset.ogf = (PowerSeries.exp ℚ).subst
      (∑' k : ℕ, ((-1 : ℚ) ^ k / (k + 1)) • A.ogf.subst (PowerSeries.X ^ (k + 1) : ℚ⟦X⟧)) := by
  sorry

/-- **Cycle construction.** For a class with finitely many objects of each size and no object of
size `0`, the ordinary generating function of the cycle construction is
`∑_{k ≥ 1} φ(k) / k · log (1 - A(xᵏ))⁻¹`, with Euler's totient `φ`. -/
theorem ogf_cyc (hA : ∀ n, Finite {a : A.carrier // A.size a = n}) (h0 : ∀ a, A.size a ≠ 0) :
    A.cyc.ogf = ∑' k : ℕ, ((Nat.totient (k + 1) : ℚ) / (k + 1)) •
      PowerSeries.logOf (1 - A.ogf.subst (PowerSeries.X ^ (k + 1) : ℚ⟦X⟧))⁻¹ := by
  sorry

end CombinatorialClass

end COMB
