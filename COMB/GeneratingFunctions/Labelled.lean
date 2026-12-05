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
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.RingTheory.PowerSeries.WellKnown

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

* `COMB.PowerSeries.sum_prod_card_fiber_eq`: `∑_{σ : α → Fin k} ∏ᵢ a(|σ⁻¹(i)|) = n! [xⁿ] (egf a)ᵏ`
  for a type `α` with `n` elements.
* `COMB.Equiv.Perm.natCard_isCycleOn_univ`: a set with `k + 1` elements has `k!` cyclic orders.
* `COMB.LabelledClass.egf_sum`, `COMB.LabelledClass.egf_prod`, `COMB.LabelledClass.egf_seq`,
  `COMB.LabelledClass.egf_set`, `COMB.LabelledClass.egf_cyc`: the exponential generating
  functions of the constructions.

## Implementation notes

The sequence construction is counted through the `k`-fold labelled products (maps onto `Fin k`
whose fibres carry the components), and the set and cycle constructions through the exponential
formula `COMB.PowerSeries.egf_setPartitionSum`, with block weights `1` and `(k - 1)!`. The number
of cyclic orders uses Mathlib's count `Equiv.Perm.card_of_cycleType_singleton` of permutations
with a given cycle type.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Theorem II.1, pp. 103–104, with the
  derivation of SET and CYC on p. 103.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Proposition 5.1.1, pp. 1–2.
-/

public section

open Finset
open scoped PowerSeries Nat

namespace COMB

universe u

namespace PowerSeries

open _root_.PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

omit [Algebra ℚ A] in
/-- Maps `σ : α → Fin (k + 1)` with zero set `S` correspond to maps `{x // x ∉ S} → Fin k`; the
weight `∏ᵢ a(|σ⁻¹(i)|)` splits off the factor `a(|S|)`. -/
theorem sum_filter_prod_card_fiber_eq {α : Type*} [Fintype α] [DecidableEq α] (a : ℕ → A) (k : ℕ)
    (S : Finset α) :
    ∑ σ ∈ univ.filter (fun σ : α → Fin (k + 1) => univ.filter (σ · = 0) = S),
      ∏ i, a #{x | σ x = i} =
      a #S * ∑ τ : {x // x ∉ S} → Fin k, ∏ i, a #{y | τ y = i} := by
  rw [mul_sum]
  have hS : ∀ σ ∈ univ.filter (fun σ : α → Fin (k + 1) => univ.filter (σ · = 0) = S),
      ∀ x, σ x = 0 ↔ x ∈ S := fun σ hσ x => by
    rw [mem_filter] at hσ
    rw [← hσ.2, mem_filter]
    simp
  refine sum_bij' (fun σ hσ y => (σ y.1).pred fun h => y.2 ((hS σ hσ y.1).1 h))
    (fun τ _ x => if h : x ∈ S then 0 else (τ ⟨x, h⟩).succ)
    (fun _ _ => mem_univ _) (fun τ _ => ?_) (fun σ hσ => ?_) (fun τ _ => ?_) (fun σ hσ => ?_)
  · rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    ext x
    by_cases hx : x ∈ S <;> simp [hx, Fin.succ_ne_zero]
  · funext x
    by_cases hx : x ∈ S
    · simp only [hx, dite_true, (hS σ hσ x).2 hx]
    · simp only [hx, dite_false, Fin.succ_pred]
  · funext y
    simp [y.2]
  · rw [Fin.prod_univ_succ, (mem_filter.1 hσ).2]
    congr 1
    refine prod_congr rfl fun i _ => congrArg a ?_
    refine (card_bij (fun y _ => y.1) (fun y hy => ?_) (fun y _ y' _ h => Subtype.ext h)
      fun x hx => ?_).symm
    · rw [mem_filter] at hy ⊢
      exact ⟨mem_univ _, (Fin.pred_eq_iff_eq_succ _).1 hy.2⟩
    · rw [mem_filter] at hx
      have hxS : x ∉ S := fun h => Fin.succ_ne_zero i (hx.2 ▸ (hS σ hσ x).2 h)
      refine ⟨⟨x, hxS⟩, ?_, rfl⟩
      rw [mem_filter]
      exact ⟨mem_univ _, (Fin.pred_eq_iff_eq_succ _).2 hx.2⟩

/-- **Exponential generating function of a power.** For a finite type `α` with `n` elements,
`∑_{σ : α → Fin k} ∏ᵢ a(|σ⁻¹(i)|) = n! [xⁿ] (egf a)ᵏ`: the `k`-fold labelled product. -/
theorem sum_prod_card_fiber_eq (a : ℕ → A) (k : ℕ) :
    ∀ (α : Type u) [Fintype α] [DecidableEq α], ∑ σ : α → Fin k, ∏ i, a #{x | σ x = i} =
      ((Fintype.card α) ! : A) * coeff (Fintype.card α) (egf a ^ k) := by
  induction k with
  | zero =>
    intro α _ _
    simp only [univ_eq_empty, prod_empty, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, mul_one, pow_zero, coeff_one]
    rcases Fintype.card α with _ | n <;> simp
  | succ k ih =>
    intro α _ _
    rw [← sum_fiberwise (s := univ) (g := fun σ : α → Fin (k + 1) => univ.filter (σ · = 0))]
    simp_rw [sum_filter_prod_card_fiber_eq]
    have key : ∀ S : Finset α, a #S * ∑ τ : {x // x ∉ S} → Fin k, ∏ i, a #{y | τ y = i} =
        a #S * ((Fintype.card α - #S) ! * coeff (Fintype.card α - #S) (egf a ^ k)) := by
      intro S
      rw [ih, Fintype.card_subtype_compl, Fintype.card_coe]
    rw [sum_congr rfl fun S _ => key S, ← powerset_univ, sum_powerset_apply_card
      (fun j => a j * ((Fintype.card α - j) ! * coeff (Fintype.card α - j) (egf a ^ k))),
      card_univ]
    generalize Fintype.card α = n
    rw [pow_succ', ← egf_factorial_mul_coeff (egf a ^ k), egf_mul, factorial_mul_coeff_egf,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun j _ => ?_
    rw [nsmul_eq_mul, egf_factorial_mul_coeff]
    ring

/-- The number `(k - 1)!` of cyclic orders on a `k`-element set for `k ≥ 1`, and `0` for `k = 0`.
-/
def cycWeight (k : ℕ) : ℚ := if k = 0 then 0 else ((k - 1) ! : ℚ)

/-- For `E` with zero constant term, `∑_{k ≥ 1} (k - 1)! Eᵏ / k! = log (1 - E)⁻¹`. -/
theorem egf_cycWeight_subst {E : ℚ⟦X⟧} (hE : constantCoeff E = 0) :
    (egf cycWeight).subst E = logOf (1 - E)⁻¹ := by
  have hEs : HasSubst E := HasSubst.of_constantCoeff_zero' hE
  have hc : constantCoeff (1 - E) ≠ 0 := by simp [hE]
  have hinv : constantCoeff (1 - E)⁻¹ = 1 := by simp [constantCoeff_inv, hE]
  have hu : constantCoeff ((1 - E)⁻¹ - 1) = 0 := by rw [map_sub, hinv, map_one, sub_self]
  have hus : HasSubst ((1 - E)⁻¹ - 1) := HasSubst.of_constantCoeff_zero' hu
  have hG : egf (fun k => cycWeight (k + 1)) = mk 1 := by
    ext k
    simp [cycWeight, Nat.factorial_ne_zero]
  have hGE : (mk 1 : ℚ⟦X⟧).subst E = (1 - E)⁻¹ := by
    have h := congrArg (substAlgHom hEs) (mk_one_mul_one_sub_eq_one (S := ℚ))
    rw [map_mul, map_sub, map_one, coe_substAlgHom, subst_X hEs] at h
    exact (PowerSeries.eq_inv_iff_mul_eq_one hc).2 h
  have hL : (d⁄dX (log ℚ)).subst ((1 - E)⁻¹ - 1) = 1 - E := by
    have h := congrArg (substAlgHom hus) (derivative_log_mul_one_add_X (A := ℚ))
    rw [map_mul, map_add, map_one, coe_substAlgHom, subst_X hus, add_sub_cancel] at h
    calc _ = (d⁄dX (log ℚ)).subst ((1 - E)⁻¹ - 1) * ((1 - E)⁻¹ * (1 - E)) := by
          rw [PowerSeries.inv_mul_cancel _ hc, mul_one]
      _ = 1 - E := by rw [← mul_assoc, h, one_mul]
  refine derivative.ext ?_ ?_
  · rw [derivative_subst hEs, derivative_egf, hG, hGE, logOf_eq, derivative_subst hus, hL,
      map_sub, derivative_one, sub_zero, derivative_inv', map_sub, derivative_one, zero_sub]
    have : (1 - E) * (1 - E)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hc
    linear_combination (-(1 - E)⁻¹ * d⁄dX E) * this
  · rw [constantCoeff_logOf hinv]
    have h0 := constantCoeff_subst_of_constantCoeff_zero hE (egf cycWeight)
    rw [constantCoeff_egf] at h0
    simp only [cycWeight, ite_true, Algebra.algebraMap_self, RingHom.id_apply] at h0
    exact h0

end PowerSeries

/-- For a power series `E` over `ℚ` with zero constant term, the coefficient of `xⁿ` in
`(1 - E)⁻¹` is the coefficient of `xⁿ` in `∑_{k ≤ n} Eᵏ`. -/
theorem coeff_inv_one_sub_eq_sum {E : ℚ⟦X⟧} (hE : PowerSeries.constantCoeff E = 0) (n : ℕ) :
    PowerSeries.coeff n (1 - E)⁻¹ = ∑ k ∈ range (n + 1), PowerSeries.coeff n (E ^ k) := by
  have hc : PowerSeries.constantCoeff (1 - E) ≠ 0 := by simp [hE]
  obtain ⟨B, rfl⟩ := PowerSeries.X_dvd_iff.2 hE
  have h : (1 - PowerSeries.X * B)⁻¹ = ∑ k ∈ range (n + 1), (PowerSeries.X * B) ^ k +
      PowerSeries.X ^ (n + 1) * (B ^ (n + 1) * (1 - PowerSeries.X * B)⁻¹) := by
    have hg := geom_sum_mul_neg (PowerSeries.X * B) (n + 1)
    calc (1 - PowerSeries.X * B)⁻¹
        = ((∑ k ∈ range (n + 1), (PowerSeries.X * B) ^ k) * (1 - PowerSeries.X * B) +
            (PowerSeries.X * B) ^ (n + 1)) * (1 - PowerSeries.X * B)⁻¹ := by
          rw [hg, sub_add_cancel, one_mul]
      _ = _ := by
          rw [add_mul, mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one, mul_pow, mul_assoc]
  rw [h, map_add, map_sum, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), add_zero]

/-- If the types `T k` are finite and empty for `k > N`, then `Σ k, T k` has
`∑_{k ≤ N} |T k|` elements. -/
theorem natCard_sigma_eq_sum_range {T : ℕ → Type*} [∀ k, Finite (T k)] (N : ℕ)
    (h : ∀ k, N < k → IsEmpty (T k)) :
    Nat.card (Σ k, T k) = ∑ k ∈ range (N + 1), Nat.card (T k) := by
  let e : (Σ k : Fin (N + 1), T k) ≃ Σ k, T k := Equiv.ofBijective (fun p => ⟨p.1, p.2⟩) ⟨by
    rintro ⟨⟨k, hk⟩, t⟩ ⟨⟨k', hk'⟩, t'⟩ hkk
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 hkk
    exact Sigma.ext rfl h2, by
    rintro ⟨k, t⟩
    have hk : k < N + 1 := by
      by_contra hk
      exact (h k (by omega)).false t
    exact ⟨⟨⟨k, hk⟩, t⟩, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun k => Nat.card (T k)) (N + 1)


namespace Equiv.Perm

/-- On a type with at least two elements, a permutation is a cyclic order on the whole type
exactly when its cycle type is a single cycle through all elements. -/
theorem isCycleOn_univ_iff_cycleType {β : Type*} [Fintype β] [DecidableEq β]
    (hβ : 2 ≤ Fintype.card β) (σ : Equiv.Perm β) :
    σ.IsCycleOn Set.univ ↔ σ.cycleType = {Fintype.card β} := by
  have hnt : (Set.univ : Set β).Nontrivial := by
    rw [Set.nontrivial_univ_iff, ← Fintype.one_lt_card_iff_nontrivial]
    omega
  constructor
  · intro hf
    have hc : σ.IsCycle :=
      Equiv.Perm.isCycle_iff_exists_isCycleOn.2 ⟨Set.univ, hnt, hf, fun x _ => trivial⟩
    have hs : σ.support = univ := eq_univ_iff_forall.2 fun x =>
      Equiv.Perm.mem_support.2 (hf.apply_ne hnt (Set.mem_univ x))
    rw [hc.cycleType, hs, card_univ]
  · intro h
    have hc : σ.IsCycle := Equiv.Perm.card_cycleType_eq_one.1 (by rw [h]; rfl)
    have hs : σ.support = univ := by
      refine eq_univ_of_card _ ?_
      rw [← Equiv.Perm.sum_cycleType, h, Multiset.sum_singleton]
    have h2 := hc.isCycleOn
    have h3 : {x | σ x ≠ x} = Set.univ := Set.eq_univ_of_forall fun x => by
      simp [← Equiv.Perm.mem_support, hs]
    rwa [h3] at h2

/-- There are `k!` cyclic orders on a type with `k + 1` elements. -/
theorem natCard_isCycleOn_univ {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ}
    (h : Fintype.card β = k + 1) :
    Nat.card {σ : Equiv.Perm β // σ.IsCycleOn Set.univ} = k ! := by
  rcases k with _ | k
  · have : Subsingleton β := Fintype.card_le_one_iff_subsingleton.1 h.le
    have e : {σ : Equiv.Perm β // σ.IsCycleOn Set.univ} ≃ Equiv.Perm β :=
      Equiv.subtypeUnivEquiv fun σ => by
        rw [Subsingleton.elim σ 1]
        exact Equiv.Perm.isCycleOn_one.2 Set.subsingleton_of_subsingleton
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, h]
    rfl
  · classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [filter_congr fun σ _ => isCycleOn_univ_iff_cycleType (by omega) σ, h,
      Equiv.Perm.card_of_cycleType_singleton (by omega) (by omega), h, Nat.choose_self,
      mul_one]
    rfl

end Equiv.Perm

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
  have h0 : (A.count 0 : ℚ) = 0 := by simp [count]
  have hE : PowerSeries.constantCoeff A.egf = 0 := by
    rw [egf, PowerSeries.constantCoeff_egf, h0]
  have hT : ∀ n k, (Nat.card (Σ f : {f : Fin n → Fin k // Function.Surjective f},
      ∀ i, A.obj #{j | f.1 j = i}) : ℚ) = n ! * PowerSeries.coeff n (A.egf ^ k) := by
    intro n k
    rw [Nat.card_sigma]
    simp only [Nat.card_pi]
    push_cast
    rw [← sum_subtype (univ.filter Function.Surjective) (by simp)
      (fun f : Fin n → Fin k => ∏ i, (Nat.card (A.obj #{j | f j = i}) : ℚ)), sum_filter_of_ne]
    · have := PowerSeries.sum_prod_card_fiber_eq (fun m => (A.count m : ℚ)) k (Fin n)
      rw [Fintype.card_fin] at this
      exact this
    · intro f _ hf i
      by_contra hi
      refine hf (prod_eq_zero (mem_univ i) ?_)
      have : #{j | f j = i} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun j _ hj => hi ⟨j, hj⟩
      rw [this]
      exact_mod_cast h0
  ext n
  rw [coeff_egf, coeff_inv_one_sub_eq_sum hE]
  have hc : A.seq.count n = ∑ k ∈ range (n + 1), Nat.card (Σ f : {f : Fin n → Fin k //
      Function.Surjective f}, ∀ i, A.obj #{j | f.1 j = i}) := by
    refine natCard_sigma_eq_sum_range n fun k hk => ⟨fun ⟨⟨f, hf⟩, _⟩ => ?_⟩
    have := Fintype.card_le_of_surjective f hf
    simp only [Fintype.card_fin] at this
    omega
  rw [hc]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [hT, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_mul]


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
  have h0 : (A.count 0 : ℚ) = 0 := by simp [count]
  have hE : PowerSeries.constantCoeff A.egf = 0 := by
    rw [egf, COMB.PowerSeries.constantCoeff_egf, h0]
  have h : (fun n => (A.cyc.count n : ℚ)) =
      setPartitionSum COMB.PowerSeries.cycWeight fun k => (A.count k : ℚ) := by
    funext n
    simp only [count, cyc, Nat.card_sigma, Nat.card_prod, Nat.card_pi,
      setPartitionSum_def]
    push_cast
    refine sum_congr rfl fun π _ => ?_
    rw [prod_coe_sort π.parts fun B => (Nat.card (A.obj #B) : ℚ)]
    congr 1
    by_cases hne : π.parts.Nonempty
    · have hpos := hne.card_pos
      rw [Nat.card_congr (Equiv.subtypeEquivRight fun σ => and_iff_left hne),
        Equiv.Perm.natCard_isCycleOn_univ (k := #π.parts - 1) (by rw [Fintype.card_coe]; omega),
        COMB.PowerSeries.cycWeight, ite_eq_right hpos.ne']
    · have : IsEmpty {σ : Equiv.Perm π.parts // σ.IsCycleOn Set.univ ∧ π.parts.Nonempty} :=
        ⟨fun σ => hne σ.2.2⟩
      rw [Nat.card_of_isEmpty, not_nonempty_iff_eq_empty.1 hne]
      simp [COMB.PowerSeries.cycWeight]
  rw [egf, h, COMB.PowerSeries.egf_setPartitionSum, h0, map_zero, sub_zero]
  exact COMB.PowerSeries.egf_cycWeight_subst hE


end LabelledClass

end COMB
