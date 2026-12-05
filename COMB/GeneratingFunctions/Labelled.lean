/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.GeneratingFunctions.Exponential
import COMB.GeneratingFunctions.ExponentialFormula
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Labelled combinatorial classes

A labelled class assigns to each `n` a type of objects of size `n` whose atoms carry the labels
`0, …, n - 1`; the number of objects of size `n` is `Nat.card`. Constructions on labelled classes
redistribute labels: a component placed on a set `B` of labels is an object of size `|B|`,
relabelled through the unique increasing bijection `B ≃ Fin |B|`. This is the
order-preserving relabelling of Flajolet and Sedgewick, and it is encoded by indexing the
components by blocks of labels and their sizes.

The constructions are the disjoint union, the labelled product, sequences, sets and cycles of
components. Their exponential generating functions are `A + B`, `A B`, `(1 - A)⁻¹`, `exp A` and
`log (1 - A)⁻¹`, the last three for classes `A` without objects of size `0`.

## Main definitions

* `COMB.LabelledClass`: a labelled combinatorial class.
* `COMB.LabelledClass.egf`: its exponential generating function.
* `COMB.LabelledClass.sum`, `COMB.LabelledClass.prod`, `COMB.LabelledClass.seq`,
  `COMB.LabelledClass.set`, `COMB.LabelledClass.cyc`: the constructions.

## Main results

* `COMB.LabelledClass.egf_sum`, `COMB.LabelledClass.egf_prod`, `COMB.LabelledClass.egf_seq`,
  `COMB.LabelledClass.egf_set`, `COMB.LabelledClass.egf_cyc`: the exponential generating
  functions of the constructions.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Theorem II.1, pp. 103–104, with the
  derivation of SET and CYC on p. 103.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Proposition 5.1.1, pp. 1–2.
-/

public section

open Finset
open scoped PowerSeries

namespace COMB

universe u

/-- A labelled combinatorial class: for each `n`, the type of objects of size `n`, whose atoms
carry the labels `0, …, n - 1`. -/
structure LabelledClass : Type (u + 1) where
  /-- The objects of size `n`. -/
  obj : ℕ → Type u

namespace LabelledClass

variable (A B : LabelledClass.{u})

/-- The number of objects of size `n` (`Nat.card`, so `0` for an infinite type). -/
noncomputable def count (n : ℕ) : ℕ := Nat.card (A.obj n)

/-- The exponential generating function `∑ aₙ xⁿ / n!` of a labelled class, over `ℚ`. -/
noncomputable def egf : ℚ⟦X⟧ := PowerSeries.egf fun n => (A.count n : ℚ)

/-- The coefficient of `xⁿ` in the exponential generating function is `aₙ / n!`. -/
theorem coeff_egf (n : ℕ) :
    PowerSeries.coeff n A.egf = (n.factorial : ℚ)⁻¹ * A.count n := by
  simp [egf]

/-- **Disjoint union.** Objects of size `n` are objects of `A` or of `B` of size `n`. -/
def sum : LabelledClass.{u} := ⟨fun n => A.obj n ⊕ B.obj n⟩

/-- **Labelled product.** An object of size `n` is a set `S` of labels, an object of `A` on the
labels in `S` and an object of `B` on the remaining labels. -/
def prod : LabelledClass.{u} :=
  ⟨fun n => Σ S : Finset (Fin n), A.obj #S × B.obj (n - #S)⟩

/-- **Sequence construction.** An object of size `n` is an ordered sequence of `k` components:
a surjection `f` from the labels onto `Fin k`, whose fibres are the label sets of the components,
and an object of `A` on each fibre. -/
def seq : LabelledClass.{u} :=
  ⟨fun n => Σ k : ℕ, Σ f : {f : Fin n → Fin k // Function.Surjective f},
    ∀ i : Fin k, A.obj #{j | f.1 j = i}⟩

/-- **Set construction.** An object of size `n` is a set partition of the labels with an object
of `A` on each block. -/
def set : LabelledClass.{u} :=
  ⟨fun n => Σ π : Finpartition (univ : Finset (Fin n)), ∀ B : π.parts, A.obj #B.1⟩

/-- **Cycle construction.** An object of size `n` is a nonempty set partition of the labels, a
cyclic order on its blocks (a permutation of the blocks forming a single cycle) and an object of
`A` on each block. -/
def cyc : LabelledClass.{u} :=
  ⟨fun n => Σ π : Finpartition (univ : Finset (Fin n)),
    {σ : Equiv.Perm π.parts // σ.IsCycleOn Set.univ ∧ π.parts.Nonempty} ×
      ∀ B : π.parts, A.obj #B.1⟩

variable {A B}

/-- The exponential generating function of a disjoint union is the sum `A + B`. -/
theorem egf_sum [∀ n, Finite (A.obj n)] [∀ n, Finite (B.obj n)] :
    (A.sum B).egf = A.egf + B.egf := by
  have h : (fun n => ((A.sum B).count n : ℚ)) =
      (fun n => (A.count n : ℚ)) + fun n => (B.count n : ℚ) := by
    funext n
    simp [count, sum, Nat.card_sum]
  rw [egf, h, PowerSeries.egf_add]
  rfl

/-- The exponential generating function of a labelled product is the product `A B`. -/
theorem egf_prod [∀ n, Finite (A.obj n)] [∀ n, Finite (B.obj n)] :
    (A.prod B).egf = A.egf * B.egf := by
  rw [egf, egf, egf, PowerSeries.egf_mul]
  congr 1
  funext n
  have h : (A.prod B).count n = ∑ S : Finset (Fin n), A.count #S * B.count (n - #S) := by
    simp only [count, prod, Nat.card_sigma, Nat.card_prod]
  rw [h, Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← powerset_univ]
  push_cast
  rw [sum_powerset_apply_card (fun k => (A.count k : ℚ) * B.count (n - k)), card_univ,
    Fintype.card_fin]
  simp [nsmul_eq_mul, mul_assoc]

/-- For a class `A` without objects of size `0`, the exponential generating function of the
sequence construction is `(1 - A)⁻¹`. -/
theorem egf_seq [∀ n, Finite (A.obj n)] (hA : IsEmpty (A.obj 0)) :
    A.seq.egf = (1 - A.egf)⁻¹ := by
  sorry

/-- For a class `A` without objects of size `0`, the exponential generating function of the set
construction is `exp A`. -/
theorem egf_set [∀ n, Finite (A.obj n)] (hA : IsEmpty (A.obj 0)) :
    A.set.egf = (PowerSeries.exp ℚ).subst A.egf := by
  have h : (fun n => (A.set.count n : ℚ)) = setPartitionSum 1 fun k => (A.count k : ℚ) := by
    funext n
    simp only [count, set, Nat.card_sigma, Nat.card_pi, setPartitionSum_def, Pi.one_apply,
      one_mul]
    push_cast
    exact sum_congr rfl fun π _ => prod_coe_sort π.parts fun B => (Nat.card (A.obj #B) : ℚ)
  have h0 : (A.count 0 : ℚ) = 0 := by simp [count]
  rw [egf, h, PowerSeries.egf_setPartitionSum_one, h0, map_zero, sub_zero]
  rfl

/-- For a class `A` without objects of size `0`, the exponential generating function of the
cycle construction is `log (1 - A)⁻¹`. -/
theorem egf_cyc [∀ n, Finite (A.obj n)] (hA : IsEmpty (A.obj 0)) :
    A.cyc.egf = PowerSeries.logOf (1 - A.egf)⁻¹ := by
  sorry

end LabelledClass

end COMB
