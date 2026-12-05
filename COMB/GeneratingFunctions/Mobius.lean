/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Finset.Interval
public import COMB.GeneratingFunctions.ExponentialFormula
public import Mathlib.RingTheory.PowerSeries.Log
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Order.Partition.Finpartition

/-!
# Möbius inversion and three classical Möbius functions

This file completes Möbius inversion on a locally finite poset in which every principal order
ideal is finite, and evaluates the Möbius function of the Boolean lattice of finite sets, of the
positive integers ordered by divisibility, and of the lattice of set partitions.

Mathlib proves `μ ζ = ζ μ = 1` and the inversion formula in a poset with a bottom element
(`IncidenceAlgebra.moebius_inversion_bot`); TauCeti proves the converse direction under the
weaker hypothesis that principal order ideals are finite (`IncidenceAlgebra.sum_Iic_sum_Iic_mu_mul`,
used here) and Weisner's theorem.

## Main definitions

* `COMB.PNatDvd`: the positive integers ordered by divisibility, a locally finite order.
* `COMB.Finpartition.muWeight k = (-1) ^ (k - 1) (k - 1)!` and
  `COMB.Finpartition.muProd π = ∏_{B ∈ π} muWeight |B|`.

## Main results

* `COMB.IncidenceAlgebra.moebius_inversion_of_locallyFiniteOrderBot`: if every principal order
  ideal is finite and `g x = ∑_{y ≤ x} f y` for all `x`, then `f x = ∑_{y ≤ x} μ(y, x) g y`.
* `COMB.IncidenceAlgebra.sum_Iic_eq_iff`: the two directions of Möbius inversion together.
* `COMB.IncidenceAlgebra.mu_finset`: on finite sets ordered by inclusion,
  `μ(S, T) = (-1) ^ |T \ S|` for `S ⊆ T`.
* `COMB.PNatDvd.mu_apply`: on the divisor order, `μ(m, n)` is the number-theoretic Möbius
  function of `n / m` when `m ∣ n`.
* `COMB.Finpartition.setPartitionSumOn_muWeight`: `∑_π ∏_{B ∈ π} (-1)^{|B|-1} (|B|-1)!` over the
  set partitions `π` of a set `B` is `1` if `|B| ≤ 1` and `0` otherwise.
* `COMB.Finpartition.mu_bot_eq_muProd`: on the lattice of set partitions of a finite set,
  `μ(0̂, π) = ∏_{B ∈ π} (-1)^{|B|-1} (|B|-1)!`.
* `COMB.Finpartition.mu_bot_top`: on the lattice of set partitions of an `(n + 1)`-element set,
  `μ(0̂, 1̂) = (-1) ^ n n!`.

## Implementation notes

The Möbius function of the partition lattice is computed from the exponential formula
`exp (log (1 + x)) = 1 + x` (`COMB.PowerSeries.setPartitionSumOn_eq_factorial_mul_coeff`), which
evaluates `∑_{σ ≤ π} muProd σ` as a product over the blocks of `π`; the interval below `π` is
identified with the families of set partitions of its blocks through TauCeti's
`Finpartition.bind_restrict`, `Finpartition.restrict_bind` and `Finpartition.prod_parts_bind`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Proposition 3.6.2, p. 262,
  Proposition 3.7.1, p. 264, Example 3.8.3, p. 267, Example 3.8.4, pp. 267–268, and
  Example 3.10.4 with equation (3.37), p. 279.
* M. Aigner, *A Course in Enumeration*, Theorem 5.5, p. 194.
-/

public section

open Finset
open scoped Nat

namespace COMB

namespace IncidenceAlgebra

open _root_.IncidenceAlgebra

section Inversion

variable {𝕜 α : Type*} [Ring 𝕜] [PartialOrder α] [LocallyFiniteOrder α]
  [LocallyFiniteOrderBot α] [DecidableEq α]

/-- **Möbius inversion with finite principal order ideals.** Let `α` be a locally finite poset in
which every principal order ideal `{y | y ≤ x}` is finite (no bottom element is assumed). If
`g x = ∑_{y ≤ x} f y` for every `x`, then `f x = ∑_{y ≤ x} μ(y, x) g y` for every `x`. -/
theorem moebius_inversion_of_locallyFiniteOrderBot (f g : α → 𝕜)
    (h : ∀ x, g x = ∑ y ∈ Iic x, f y) (x : α) :
    f x = ∑ y ∈ Iic x, mu 𝕜 y x * g y := by
  simp_rw [h, mul_sum]
  rw [sum_comm' (t' := Iic x) (s' := fun z => Icc z x) fun y z => by
    simp only [mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨⟨h.2, h.1⟩, h.2.trans h.1⟩, fun h => ⟨h.1.2, h.1.1⟩⟩]
  simp [← sum_mul, sum_Icc_mu_left]

/-- **Möbius inversion.** In a locally finite poset with finite principal order ideals,
`g x = ∑_{y ≤ x} f y` for all `x` if and only if `f x = ∑_{y ≤ x} μ(y, x) g y` for all `x`. -/
theorem sum_Iic_eq_iff (f g : α → 𝕜) :
    (∀ x, g x = ∑ y ∈ Iic x, f y) ↔ ∀ x, f x = ∑ y ∈ Iic x, mu 𝕜 y x * g y := by
  refine ⟨moebius_inversion_of_locallyFiniteOrderBot f g, fun h x => ?_⟩
  simp_rw [h]
  exact (_root_.IncidenceAlgebra.sum_Iic_sum_Iic_mu_mul g x).symm

end Inversion

section Boolean

variable {𝕜 α : Type*} [Ring 𝕜] [DecidableEq α]

/-- The alternating sum of `(-1) ^ |V \ S|` over the interval `S ⊆ V ⊆ U` of finite sets is
`1` if `S = U` and `0` otherwise, for `S ⊆ U`. -/
theorem sum_Icc_neg_one_pow_card_sdiff {S U : Finset α} (hSU : S ⊆ U) :
    ∑ V ∈ Icc S U, (-1 : 𝕜) ^ #(V \ S) = if S = U then 1 else 0 := by
  rw [Icc_eq_image_powerset hSU, sum_image fun W hW W' hW' hWW' => ?_]
  · have key : ∀ W ∈ (U \ S).powerset, (-1 : 𝕜) ^ #((S ∪ W) \ S) = (((-1 : ℤ) ^ #W : ℤ) : 𝕜) := by
      intro W hW
      rw [mem_powerset] at hW
      rw [union_sdiff_left, sdiff_eq_self_of_disjoint (disjoint_of_subset_left hW
        disjoint_sdiff_self_left)]
      push_cast
      rfl
    rw [sum_congr rfl key, ← Int.cast_sum, sum_powerset_neg_one_pow_card]
    by_cases h : S = U
    · simp [h]
    · have hne : U \ S ≠ ∅ := fun h' => h (subset_antisymm hSU (sdiff_eq_empty_iff_subset.1 h'))
      simp [h, hne]
  · rw [mem_coe, mem_powerset] at hW hW'
    have hd : Disjoint S W := disjoint_of_subset_right hW disjoint_sdiff
    have hd' : Disjoint S W' := disjoint_of_subset_right hW' disjoint_sdiff
    rw [← union_sdiff_cancel_left hd, ← union_sdiff_cancel_left hd', hWW']

/-- **Möbius function of the Boolean lattice.** For finite sets ordered by inclusion,
`μ(S, T) = (-1) ^ |T \ S|` if `S ⊆ T`, and `μ(S, T) = 0` otherwise. -/
theorem mu_finset (S T : Finset α) :
    mu 𝕜 S T = if S ⊆ T then (-1 : 𝕜) ^ #(T \ S) else 0 := by
  let c : _root_.IncidenceAlgebra 𝕜 (Finset α) :=
    ⟨fun S T => if S ⊆ T then (-1 : 𝕜) ^ #(T \ S) else 0, fun S T h =>
      ite_eq_right h⟩
  have hc : c * zeta 𝕜 = 1 := by
    ext S U
    rw [_root_.IncidenceAlgebra.mul_apply, _root_.IncidenceAlgebra.one_apply]
    by_cases hSU : S ⊆ U
    · rw [← sum_Icc_neg_one_pow_card_sdiff (𝕜 := 𝕜) hSU]
      refine sum_congr rfl fun V hV => ?_
      rw [mem_Icc] at hV
      simp [c, hV.1, hV.2]
    · rw [Icc_eq_empty (fun h => hSU h), sum_empty,
        ite_eq_right fun (h : S = U) => hSU (h ▸ subset_rfl)]
  have : c = mu 𝕜 := by
    calc c = c * (zeta 𝕜 * mu 𝕜) := by rw [zeta_mul_mu, mul_one]
      _ = mu 𝕜 := by rw [← mul_assoc, hc, one_mul]
  rw [← this]
  rfl

end Boolean

end IncidenceAlgebra

/-- The positive integers ordered by divisibility: `m ≤ n` if and only if `m ∣ n`. -/
@[ext]
structure PNatDvd where
  /-- The positive integer underlying an element of the divisor order. -/
  toPNat : ℕ+

namespace PNatDvd

/-- The positive integer `n` regarded as an element of the divisor order. -/
def ofPNat (n : ℕ+) : PNatDvd := ⟨n⟩

instance : DecidableEq PNatDvd := fun a b =>
  decidable_of_iff (a.toPNat = b.toPNat) PNatDvd.ext_iff.symm

instance : PartialOrder PNatDvd where
  le a b := (a.toPNat : ℕ) ∣ b.toPNat
  le_refl a := dvd_refl _
  le_trans _ _ _ := dvd_trans
  le_antisymm a b hab hba := PNatDvd.ext (PNat.coe_injective (Nat.dvd_antisymm hab hba))

/-- In the divisor order, `m ≤ n` means `m ∣ n`. -/
theorem le_def {a b : PNatDvd} : a ≤ b ↔ (a.toPNat : ℕ) ∣ b.toPNat := Iff.rfl

instance : DecidableLE PNatDvd := fun _ _ => decidable_of_iff _ le_def.symm

/-- The divisors of `n` as elements of the divisor order. -/
def divisors (n : PNatDvd) : Finset PNatDvd :=
  (n.toPNat : ℕ).divisors.attach.map
    ⟨fun d => ⟨⟨d.1, Nat.pos_of_mem_divisors d.2⟩⟩, fun d d' h =>
      Subtype.ext (by injection h with h; exact congrArg PNat.val h)⟩

/-- The divisors of `n` in the divisor order are exactly the elements below `n`. -/
theorem mem_divisors {a n : PNatDvd} : a ∈ divisors n ↔ a ≤ n := by
  rw [le_def, divisors, mem_map]
  constructor
  · rintro ⟨d, -, rfl⟩
    exact Nat.dvd_of_mem_divisors d.2
  · intro h
    exact ⟨⟨a.toPNat, Nat.mem_divisors.2 ⟨h, n.toPNat.ne_zero⟩⟩, mem_attach _ _, rfl⟩

instance : LocallyFiniteOrder PNatDvd :=
  LocallyFiniteOrder.ofIcc PNatDvd (fun a b => (divisors b).filter (a ≤ ·)) fun a b x => by
    rw [mem_filter, mem_divisors, and_comm]

/-- The sum of the Möbius function over the divisors of `k` is `1` if `k = 1` and `0` otherwise. -/
theorem sum_divisors_moebius {𝕜 : Type*} [Ring 𝕜] (k : ℕ) :
    ∑ e ∈ k.divisors, (ArithmeticFunction.moebius e : 𝕜) = if k = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction 𝕜 => F k)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := 𝕜))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] at h
  exact h

/-- The sum of `μ(x / a)` over the divisors `x` of `b` that are multiples of `a`. -/
theorem sum_Icc_moebius {𝕜 : Type*} [Ring 𝕜] (a b : ℕ+) (hab : (a : ℕ) ∣ b) :
    ∑ x ∈ Icc (ofPNat a) (ofPNat b), (ArithmeticFunction.moebius ((x.toPNat : ℕ) / a) : 𝕜) =
      ∑ e ∈ ((b : ℕ) / a).divisors, (ArithmeticFunction.moebius e : 𝕜) := by
  have ha : 0 < (a : ℕ) := a.pos
  refine sum_bij' (fun x _ => (x.toPNat : ℕ) / a)
    (fun e he => ofPNat ⟨a * e, Nat.mul_pos ha (Nat.pos_of_mem_divisors he)⟩)
    (fun x hx => ?_) (fun e he => ?_) (fun x hx => ?_) (fun e he => ?_) (fun _ _ => rfl)
  · rw [mem_Icc, le_def, le_def] at hx
    exact Nat.mem_divisors.2 ⟨Nat.div_dvd_div hx.1 hx.2,
      (Nat.div_pos (Nat.le_of_dvd b.pos hab) ha).ne'⟩
  · rw [mem_Icc, le_def, le_def]
    refine ⟨Dvd.intro e rfl, ?_⟩
    have := Nat.mul_dvd_mul_left (a : ℕ) (Nat.dvd_of_mem_divisors he)
    rwa [Nat.mul_div_cancel' hab] at this
  · rw [mem_Icc, le_def] at hx
    exact PNatDvd.ext (PNat.coe_injective (Nat.mul_div_cancel' hx.1))
  · exact Nat.mul_div_cancel_left e ha

/-- **Möbius function of the divisor order.** On the positive integers ordered by divisibility,
`μ(m, n)` is the number-theoretic Möbius function of `n / m` if `m ∣ n`, and `0` otherwise. -/
theorem mu_apply {𝕜 : Type*} [Ring 𝕜] (m n : ℕ+) :
    _root_.IncidenceAlgebra.mu 𝕜 (ofPNat m) (ofPNat n) =
      if (m : ℕ) ∣ n then (ArithmeticFunction.moebius ((n : ℕ) / m) : 𝕜) else 0 := by
  let c : _root_.IncidenceAlgebra 𝕜 PNatDvd :=
    ⟨fun x y => if x ≤ y then (ArithmeticFunction.moebius ((y.toPNat : ℕ) / x.toPNat) : 𝕜)
      else 0, fun x y h => ite_eq_right h⟩
  have hc : c * _root_.IncidenceAlgebra.zeta 𝕜 = 1 := by
    ext x y
    rw [_root_.IncidenceAlgebra.mul_apply, _root_.IncidenceAlgebra.one_apply]
    by_cases hxy : x ≤ y
    · have hs : ∑ z ∈ Icc x y, c x z * _root_.IncidenceAlgebra.zeta 𝕜 z y =
          ∑ z ∈ Icc x y, (ArithmeticFunction.moebius ((z.toPNat : ℕ) / x.toPNat) : 𝕜) :=
        sum_congr rfl fun z hz => by
          rw [mem_Icc] at hz
          simp [c, hz.1, hz.2]
      rw [hs]
      refine (sum_Icc_moebius x.toPNat y.toPNat hxy).trans ?_
      rw [sum_divisors_moebius]
      have hpos : 0 < (x.toPNat : ℕ) := x.toPNat.pos
      by_cases h : x = y
      · subst h
        simp [Nat.div_self hpos]
      · rw [ite_eq_right h, ite_eq_right]
        intro h1
        refine h (PNatDvd.ext (PNat.coe_injective ?_))
        rw [Nat.div_eq_iff_eq_mul_left hpos hxy, one_mul] at h1
        exact h1.symm
    · rw [Icc_eq_empty hxy, sum_empty, ite_eq_right (fun (h : x = y) => hxy (h ▸ le_rfl))]
  have : c = _root_.IncidenceAlgebra.mu 𝕜 := by
    calc c = c * (_root_.IncidenceAlgebra.zeta 𝕜 * _root_.IncidenceAlgebra.mu 𝕜) := by
          rw [_root_.IncidenceAlgebra.zeta_mul_mu, mul_one]
      _ = _root_.IncidenceAlgebra.mu 𝕜 := by rw [← mul_assoc, hc, one_mul]
  rw [← this]
  rfl

end PNatDvd

namespace Finpartition

open Classical in
/-- The set partitions of a finite set, ordered by refinement, form a locally finite order. -/
noncomputable instance instLocallyFiniteOrder {α : Type*} [DecidableEq α] (s : Finset α) :
    LocallyFiniteOrder (Finpartition s) :=
  Fintype.toLocallyFiniteOrder

/-- The weight `(-1) ^ (k - 1) (k - 1)!` of a block of size `k ≥ 1` in the Möbius function of
the partition lattice. -/
def muWeight (k : ℕ) : ℤ := (-1) ^ (k - 1) * ((k - 1)! : ℤ)

/-- The exponential generating function of the block weights, without its constant term, is
`log (1 + x)`. -/
theorem egf_muWeight_sub :
    PowerSeries.egf (fun k => (muWeight k : ℚ)) - PowerSeries.C ((muWeight 0 : ℤ) : ℚ) =
      _root_.PowerSeries.log ℚ := by
  ext n
  rcases n with _ | n
  · simp [muWeight]
  · rw [map_sub, PowerSeries.coeff_egf, PowerSeries.coeff_C, ite_eq_right n.succ_ne_zero, sub_zero,
      PowerSeries.coeff_log, ite_eq_right n.succ_ne_zero, muWeight, Nat.add_sub_cancel,
      Nat.factorial_succ]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    push_cast
    have : (n ! : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
    ring

/-- For a finite set `B`, the sum `∑_π ∏_{b ∈ π} (-1)^{|b|-1} (|b|-1)!` over the set partitions
`π` of `B` is `1` if `|B| ≤ 1` and `0` otherwise, by the exponential formula
`exp (log (1 + x)) = 1 + x`. -/
theorem setPartitionSumOn_muWeight {α : Type*} [DecidableEq α] (B : Finset α) :
    setPartitionSumOn 1 muWeight B = if #B ≤ 1 then 1 else 0 := by
  have h := PowerSeries.setPartitionSumOn_eq_factorial_mul_coeff
    (fun k => (muWeight k : ℚ)) #B 1 B rfl
  rw [egf_muWeight_sub, PowerSeries.egf_one, _root_.PowerSeries.subst_exp_log] at h
  have hc : ((setPartitionSumOn 1 muWeight B : ℤ) : ℚ) =
      setPartitionSumOn 1 (fun k => (muWeight k : ℚ)) B := by
    simp [setPartitionSumOn_def]
  apply Int.cast_injective (α := ℚ)
  rw [hc, h, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
  generalize #B = m
  rcases m with _ | _ | m <;> simp


/-- The product `∏_{B ∈ π} (-1)^{|B|-1} (|B|-1)!` over the blocks of a set partition `π`. -/
def muProd {α : Type*} [DecidableEq α] {s : Finset α} (y : _root_.Finpartition s) : ℤ :=
  ∏ B ∈ y.parts, muWeight #B

/-- The sum of `muProd σ` over the set partitions `σ` refining `π` is `1` if `π` is the partition
into singletons and `0` otherwise. -/
theorem sum_Icc_bot_muProd {α : Type*} [DecidableEq α] {s : Finset α}
    [LocallyFiniteOrder (_root_.Finpartition s)] (x : _root_.Finpartition s) :
    ∑ y ∈ Icc ⊥ x, muProd y = if x = ⊥ then 1 else 0 := by
  classical
  have h1 : ∑ y ∈ Icc ⊥ x, muProd y = ∑ Q ∈ x.parts.pi
      (fun B => (univ : Finset (_root_.Finpartition B))), muProd (x.bind Q) := by
    symm
    refine sum_bij' (fun Q _ => x.bind Q) (fun y _ B hB => y.restrict (x.le hB))
      (fun Q _ => ?_) (fun y _ => ?_) (fun Q _ => ?_) (fun y hy => ?_) (fun _ _ => rfl)
    · rw [mem_Icc]
      exact ⟨bot_le, _root_.Finpartition.bind_le x Q⟩
    · rw [mem_pi]
      exact fun _ _ => mem_univ _
    · funext B hB
      exact _root_.Finpartition.restrict_bind hB
    · exact _root_.Finpartition.bind_restrict (mem_Icc.1 hy).2
  have h2 : ∀ Q : ∀ B ∈ x.parts, _root_.Finpartition B, muProd (x.bind Q) =
      ∏ A ∈ x.parts.attach, ∏ b ∈ (Q A.1 A.2).parts, muWeight #b := fun Q =>
    _root_.Finpartition.prod_parts_bind x Q _
  rw [h1, sum_congr rfl fun Q _ => h2 Q, ← Finset.prod_sum x.parts
    (fun B => (univ : Finset (_root_.Finpartition B))) fun B π => ∏ b ∈ π.parts, muWeight #b]
  have h3 : ∀ B ∈ x.parts, ∑ π ∈ (univ : Finset (_root_.Finpartition B)),
      ∏ b ∈ π.parts, muWeight #b = if #B = 1 then 1 else 0 := fun B hB => by
    have h := setPartitionSumOn_muWeight B
    simp only [setPartitionSumOn_def, Pi.one_apply, one_mul] at h
    rw [h]
    have := card_pos.2 (x.nonempty_of_mem_parts hB)
    by_cases h1 : #B = 1
    · simp [h1]
    · rw [ite_eq_right (by omega), ite_eq_right h1]
  rw [prod_congr rfl h3, prod_boole]
  exact if_congr _root_.Finpartition.eq_bot_iff_forall_card_eq_one.symm rfl rfl

/-- **Möbius function of the partition lattice, lower intervals.** On the lattice of set
partitions of a finite set ordered by refinement, `μ(0̂, π) = ∏_{B ∈ π} (-1)^{|B|-1} (|B|-1)!`,
where `0̂` is the partition into singletons. -/
theorem mu_bot_eq_muProd {α : Type*} [DecidableEq α] {s : Finset α} {𝕜 : Type*} [Ring 𝕜]
    [DecidableEq (_root_.Finpartition s)] [LocallyFiniteOrder (_root_.Finpartition s)]
    (x : _root_.Finpartition s) :
    _root_.IncidenceAlgebra.mu 𝕜 ⊥ x = (muProd x : 𝕜) := by
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    by_cases hx : ⊥ = x
    · subst hx
      rw [_root_.IncidenceAlgebra.mu_self, muProd, prod_eq_one, Int.cast_one]
      intro B hB
      rw [(_root_.Finpartition.eq_bot_iff_forall_card_eq_one).1 rfl B hB]
      rfl
    · rw [_root_.IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hx,
        sum_congr rfl fun y hy => ih y (mem_Ico.1 hy).2]
      have h := sum_Icc_bot_muProd x
      rw [ite_eq_right (Ne.symm hx), Icc_eq_cons_Ico bot_le, sum_cons] at h
      rw [← Int.cast_sum, ← Int.cast_neg, eq_neg_of_add_eq_zero_right h, neg_neg]

open Classical in
/-- **Möbius function of the partition lattice.** On the lattice of set partitions of an
`(n + 1)`-element set ordered by refinement, `μ(0̂, 1̂) = (-1) ^ n n!`, where `0̂` is the
partition into singletons and `1̂` the partition with one block. -/
theorem mu_bot_top {𝕜 : Type*} [Ring 𝕜] (n : ℕ) :
    _root_.IncidenceAlgebra.mu 𝕜 (⊥ : Finpartition (univ : Finset (Fin (n + 1)))) ⊤ =
      (-1) ^ n * n.factorial := by
  rw [mu_bot_eq_muProd, muProd, _root_.Finpartition.parts_top univ_nonempty.ne_empty,
    prod_singleton, card_univ, Fintype.card_fin, muWeight, Nat.add_sub_cancel]
  push_cast
  rfl

end Finpartition

end COMB
