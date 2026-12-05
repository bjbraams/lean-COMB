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

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Theorem I.1, p. 27.
* H. S. Wilf, *generatingfunctionology*, Theorem 3.21, equation (3.32), p. 100.
-/

public section

open Finset
open scoped PowerSeries PowerSeries.WithPiTopology

namespace COMB

universe u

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

/-- **Multiset construction, product form.** For a class with finitely many objects of each size
and no object of size `0`, the ordinary generating function of the multiset construction is
`∏_{n ≥ 1} (1 - xⁿ)^{-aₙ}`. -/
theorem hasProd_ogf_mset (hA : ∀ n, Finite {a : A.carrier // A.size a = n})
    (h0 : ∀ a, A.size a ≠ 0) :
    HasProd (fun n : ℕ => ((1 - PowerSeries.X ^ (n + 1) : ℚ⟦X⟧)⁻¹) ^ A.count (n + 1))
      A.mset.ogf := by
  sorry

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
  sorry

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
