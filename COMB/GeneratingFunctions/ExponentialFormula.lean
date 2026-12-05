/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.GeneratingFunctions.Exponential
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The exponential formula

Let `K` be a `ℚ`-algebra and `g : {1, 2, …} → K`. Weighting a set partition `π` of `[n]` by
`f(|π|) ∏_{B ∈ π} g(|B|)`, where `|π|` is the number of blocks, and summing over all set
partitions gives a sequence `h` whose exponential generating function is `E_f ∘ E_g`, where
`E_g = ∑_{n ≥ 1} g(n) xⁿ / n!` has zero constant term (compositional formula). With `f = 1` this
is the exponential formula `∑ h(n) xⁿ / n! = exp (E_g)`, and with `f(k) = yᵏ` it is the
block-weighted form `exp (y E_g)`.

Set partitions of `[n] = {0, …, n - 1}` are Mathlib's `Finpartition (univ : Finset (Fin n))`;
the empty set has exactly one set partition, with no blocks. The value `g 0` plays no role: it is
removed from the exponential generating function by subtracting the constant term.

## Main definitions

* `COMB.setPartitionSum f g n`: `∑_π f(|π|) ∏_{B ∈ π} g(|B|)` over the set partitions of `[n]`.
* `COMB.setPartitionSumOn f g s`: the same sum over the set partitions of a finite set `s`.

## Main results

* `COMB.setPartitionSumOn_insert`: the recurrence obtained by removing the block of a point.
* `COMB.PowerSeries.egf_setPartitionSum`: the compositional formula `E_h = E_f ∘ E_g`.
* `COMB.PowerSeries.egf_setPartitionSum_pow`: the block-weighted exponential formula.
* `COMB.PowerSeries.egf_setPartitionSum_one`: the exponential formula.

## Implementation notes

The compositional formula is proved by strong induction on the size of the set. Removing the
block `{a} ∪ T` of a point `a` gives `h_f(n + 1) = ∑_j (n choose j) g(j + 1) h_{f(· + 1)}(n - j)`,
and the chain rule `(E_f ∘ G)' = (E_f' ∘ G) G'` (Mathlib's `PowerSeries.derivative_subst`) gives
the same recurrence for the coefficients of `E_f ∘ G`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Theorem 5.1.4, p. 3, Corollary 5.1.6,
  p. 5, and Example 5.2.2, p. 12.
* H. S. Wilf, *generatingfunctionology*, Theorem 3.11, equations (3.5)–(3.6), p. 86.
-/

public section

open Finset
open scoped PowerSeries Nat

namespace COMB

variable {A : Type*} [CommRing A]

/-- The sum `∑_π f(|π|) ∏_{B ∈ π} g(|B|)` over all set partitions `π` of `[n]`, where `|π|` is
the number of blocks of `π` and `|B|` the size of the block `B`. -/
noncomputable def setPartitionSum (f g : ℕ → A) (n : ℕ) : A :=
  ∑ π : Finpartition (univ : Finset (Fin n)), f #π.parts * ∏ B ∈ π.parts, g #B

/-- Unfolding lemma for `COMB.setPartitionSum`. -/
theorem setPartitionSum_def (f g : ℕ → A) (n : ℕ) :
    setPartitionSum f g n =
      ∑ π : Finpartition (univ : Finset (Fin n)), f #π.parts * ∏ B ∈ π.parts, g #B := by
  rw [setPartitionSum]

/-- The empty set has only the empty set partition, so `h(0) = f(0)`. -/
@[simp]
theorem setPartitionSum_zero (f g : ℕ → A) : setPartitionSum f g 0 = f 0 := by
  have h : ∀ π : Finpartition (univ : Finset (Fin 0)), π.parts = ∅ := fun π =>
    π.parts_eq_empty_iff.2 (by simp)
  have : Subsingleton (Finpartition (univ : Finset (Fin 0))) :=
    ⟨fun P Q => Finpartition.ext (by rw [h, h])⟩
  rw [setPartitionSum, Fintype.sum_subsingleton _ ⊥, h, card_empty, prod_empty, mul_one]

/-- Removing a part `b` of a finite partition `P` from the partitioned set leaves the other
parts: the parts of `P.avoid b` are those of `P` other than `b`. -/
theorem Finpartition.parts_avoid_of_mem {α : Type*} [DecidableEq α] {s b : Finset α}
    (P : Finpartition s) (hb : b ∈ P.parts) : (P.avoid b).parts = P.parts.erase b := by
  ext c
  rw [_root_.Finpartition.mem_avoid, mem_erase]
  constructor
  · rintro ⟨d, hd, hdb, rfl⟩
    have hne : d ≠ b := fun h => hdb (h ▸ le_rfl)
    rw [show d \ b = d from sdiff_eq_self_of_disjoint (P.disjoint hd hb hne)]
    exact ⟨hne, hd⟩
  · rintro ⟨hcb, hc⟩
    have hdis := P.disjoint hc hb hcb
    exact ⟨c, hc, fun h => P.ne_bot hc (hdis.eq_bot_of_le h), sdiff_eq_self_of_disjoint hdis⟩

/-- The sum `∑_π f(|π|) ∏_{B ∈ π} g(|B|)` over all set partitions `π` of a finite set `s`. -/
noncomputable def setPartitionSumOn {α : Type*} [DecidableEq α] (f g : ℕ → A) (s : Finset α) :
    A :=
  ∑ π : Finpartition s, f #π.parts * ∏ B ∈ π.parts, g #B

/-- Unfolding lemma for `COMB.setPartitionSumOn`. -/
theorem setPartitionSumOn_def {α : Type*} [DecidableEq α] (f g : ℕ → A) (s : Finset α) :
    setPartitionSumOn f g s = ∑ π : Finpartition s, f #π.parts * ∏ B ∈ π.parts, g #B := by
  rw [setPartitionSumOn]

/-- The sum over the set partitions of `[n]` is the sum over the set partitions of the finite
set `univ : Finset (Fin n)`. -/
theorem setPartitionSum_eq_setPartitionSumOn (f g : ℕ → A) (n : ℕ) :
    setPartitionSum f g n = setPartitionSumOn f g (univ : Finset (Fin n)) := by
  rw [setPartitionSum, setPartitionSumOn]

/-- The empty set has only the empty set partition. -/
@[simp]
theorem setPartitionSumOn_empty {α : Type*} [DecidableEq α] (f g : ℕ → A) :
    setPartitionSumOn f g (∅ : Finset α) = f 0 := by
  have h : ∀ π : Finpartition (∅ : Finset α), π.parts = ∅ := fun π =>
    π.parts_eq_empty_iff.2 rfl
  have : Subsingleton (Finpartition (∅ : Finset α)) :=
    ⟨fun P Q => Finpartition.ext (by rw [h, h])⟩
  rw [setPartitionSumOn, Fintype.sum_subsingleton _ ⊥, h, card_empty, prod_empty, mul_one]

/-- **Recurrence for set partitions.** For `a ∉ s`, a set partition of `{a} ∪ s` is a block
`{a} ∪ T` with `T ⊆ s` together with a set partition of the remaining elements, so
`h_f({a} ∪ s) = ∑_{T ⊆ s} g(|T| + 1) h_{f(· + 1)}(s \ T)`. -/
theorem setPartitionSumOn_insert {α : Type*} [DecidableEq α] (f g : ℕ → A) {a : α}
    {s : Finset α} (ha : a ∉ s) :
    setPartitionSumOn f g (insert a s) = ∑ T ∈ s.powerset,
      g (#T + 1) * setPartitionSumOn (fun k => f (k + 1)) g (insert a s \ insert a T) := by
  have hmaps : ∀ π ∈ (univ : Finset (Finpartition (insert a s))),
      ((π.part a).erase a) ∈ s.powerset := fun π _ => by
    rw [mem_powerset]
    intro x hx
    have hx' := (π.part_subset a) (mem_of_mem_erase hx)
    rw [mem_insert] at hx'
    exact hx'.resolve_left (ne_of_mem_erase hx)
  rw [setPartitionSumOn, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun T hT => ?_
  rw [mem_powerset] at hT
  have haT : a ∉ T := fun h => ha (hT h)
  have hb : insert a T ≠ ⊥ := insert_ne_empty a T
  have hdis : Disjoint (insert a s \ insert a T) (insert a T) := sdiff_disjoint
  have hsup : insert a s \ insert a T ⊔ insert a T = insert a s :=
    sdiff_sup_cancel (insert_subset_insert a hT)
  have hmem : ∀ π : Finpartition (insert a s), (π.part a).erase a = T →
      insert a T ∈ π.parts := fun π h => by
    rw [← h, insert_erase (π.mem_part (mem_insert_self a s))]
    exact π.part_mem.2 (mem_insert_self a s)
  rw [setPartitionSumOn, mul_sum]
  refine sum_bij' (fun π _ => π.avoid (insert a T)) (fun Q _ => Q.extend hb hdis hsup)
    (fun _ _ => mem_univ _) (fun Q _ => ?_) (fun π hπ => ?_) (fun Q _ => ?_) (fun π hπ => ?_)
  · rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [(Q.extend hb hdis hsup).part_eq_of_mem (by simp) (mem_insert_self a T), erase_insert haT]
  · rw [mem_filter] at hπ
    ext1
    rw [_root_.Finpartition.extend_parts, Finpartition.parts_avoid_of_mem π (hmem π hπ.2),
      insert_erase (hmem π hπ.2)]
  · ext1
    rw [Finpartition.parts_avoid_of_mem _ (by simp), _root_.Finpartition.extend_parts,
      erase_insert fun h => Q.ne_bot h (hdis.symm.eq_bot_of_le (Q.le h))]
  · rw [mem_filter] at hπ
    rw [Finpartition.parts_avoid_of_mem π (hmem π hπ.2), ← mul_prod_erase _ _ (hmem π hπ.2),
      ← card_erase_add_one (hmem π hπ.2), card_insert_of_notMem haT]
    ring

namespace PowerSeries

open _root_.PowerSeries

variable [Algebra ℚ A]

/-- **Compositional formula, coefficientwise and for finite sets.** In a `ℚ`-algebra, for every
finite set `s` with `n` elements, `∑_π f(|π|) ∏_{B ∈ π} g(|B|)` over the set partitions `π` of
`s` is `n!` times the coefficient of `xⁿ` in `E_f ∘ E_g`, where `E_g = ∑_{n ≥ 1} g(n) xⁿ / n!`. -/
theorem setPartitionSumOn_eq_factorial_mul_coeff {α : Type*} [DecidableEq α] (g : ℕ → A)
    (n : ℕ) : ∀ (f : ℕ → A) (s : Finset α), #s = n →
      setPartitionSumOn f g s = (n ! : A) * coeff n ((egf f).subst (egf g - C (g 0))) := by
  have hG0 : constantCoeff (egf g - C (g 0)) = 0 := by simp
  have hG : HasSubst (egf g - C (g 0)) := HasSubst.of_constantCoeff_zero' hG0
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f s hs
    rcases n with _ | m
    · rw [card_eq_zero] at hs
      subst hs
      rw [setPartitionSumOn_empty, Nat.factorial_zero, Nat.cast_one, one_mul,
        coeff_zero_eq_constantCoeff_apply]
      have h0 := constantCoeff_subst_of_constantCoeff_zero hG0 (egf f)
      rw [constantCoeff_egf, Algebra.algebraMap_self, RingHom.id_apply] at h0
      exact h0.symm
    · obtain ⟨a, ha⟩ : s.Nonempty := card_pos.1 (by omega)
      have hs' : #(s.erase a) = m := by rw [card_erase_of_mem ha, hs]; rfl
      rw [← insert_erase ha, setPartitionSumOn_insert f g (notMem_erase a s)]
      have key : ∀ T ∈ (s.erase a).powerset, g (#T + 1) *
          setPartitionSumOn (fun k => f (k + 1)) g (insert a (s.erase a) \ insert a T) =
          g (#T + 1) * ((m - #T) ! * coeff (m - #T)
            ((egf fun k => f (k + 1)).subst (egf g - C (g 0)))) := fun T hT => by
        rw [mem_powerset] at hT
        rw [ih (m - #T) (by omega)]
        rw [card_sdiff_of_subset (insert_subset_insert a hT), card_insert_of_notMem
          (notMem_erase a s), card_insert_of_notMem fun h => notMem_erase a s (hT h), hs']
        omega
      rw [sum_congr rfl key, sum_powerset_apply_card
        (fun j => g (j + 1) * ((m - j) ! * coeff (m - j)
          ((egf fun k => f (k + 1)).subst (egf g - C (g 0))))), hs']
      have hd : d⁄dX ((egf f).subst (egf g - C (g 0))) =
          egf (fun k => g (k + 1)) * egf (fun n => (n ! : A) * coeff n
            ((egf fun k => f (k + 1)).subst (egf g - C (g 0)))) := by
        rw [derivative_subst hG, egf_factorial_mul_coeff, derivative_egf, map_sub,
          derivative_C, sub_zero, derivative_egf, mul_comm]
      have h2 := congrArg (fun P => (m ! : A) * coeff m P) hd
      simp only [coeff_derivative, egf_mul, factorial_mul_coeff_egf] at h2
      have h3 : (((m + 1) ! : ℕ) : A) * coeff (m + 1) ((egf f).subst (egf g - C (g 0))) =
          m ! * (coeff (m + 1) ((egf f).subst (egf g - C (g 0))) * (m + 1)) := by
        push_cast [Nat.factorial_succ]
        ring
      rw [h3, h2, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl fun j _ => ?_
      rw [nsmul_eq_mul]
      push_cast
      ring

/-- **Compositional formula.** In a `ℚ`-algebra, let `h(n) = ∑_π f(|π|) ∏_{B ∈ π} g(|B|)`, the
sum over all set partitions `π` of `[n]`. Then `E_h = E_f ∘ E_g` for the exponential generating
functions, where `E_g = ∑_{n ≥ 1} g(n) xⁿ / n!` has zero constant term. -/
theorem egf_setPartitionSum (f g : ℕ → A) :
    egf (setPartitionSum f g) = (egf f).subst (egf g - C (g 0)) := by
  conv_rhs => rw [← egf_factorial_mul_coeff ((egf f).subst (egf g - C (g 0)))]
  congr 1
  funext n
  rw [setPartitionSum_eq_setPartitionSumOn]
  exact setPartitionSumOn_eq_factorial_mul_coeff g n f univ (by simp)

/-- **Block-weighted exponential formula.** In a `ℚ`-algebra, for every `y`, the exponential
generating function of `∑_{n,k} h(n, k) yᵏ`, where `h(n, k)` sums `∏_{B ∈ π} g(|B|)` over the set
partitions `π` of `[n]` with `k` blocks, is `exp (y ∑_{n ≥ 1} g(n) xⁿ / n!)`. Taking `y` to be a
polynomial variable gives the bivariate form. -/
theorem egf_setPartitionSum_pow (y : A) (g : ℕ → A) :
    egf (setPartitionSum (y ^ ·) g) = (exp A).subst (C y * (egf g - C (g 0))) := by
  have hG : HasSubst (egf g - C (g 0)) := HasSubst.of_constantCoeff_zero' (by simp)
  have hyX : HasSubst (y • X : A⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have hE : egf (y ^ ·) = rescale y (exp A) := by
    ext n
    simp [coeff_exp, coeff_rescale, mul_comm]
  rw [egf_setPartitionSum, hE, rescale_eq_subst, subst_comp_subst_apply hyX hG, subst_smul hG,
    subst_X hG, smul_eq_C_mul]

/-- **Exponential formula.** In a `ℚ`-algebra, let `f(n) = ∑_π ∏_{B ∈ π} g(|B|)`, the sum over
all set partitions `π` of `[n]`, so that `f(0) = 1`. Then
`∑_{n ≥ 0} f(n) xⁿ / n! = exp (∑_{n ≥ 1} g(n) xⁿ / n!)`. -/
theorem egf_setPartitionSum_one (g : ℕ → A) :
    egf (setPartitionSum 1 g) = (exp A).subst (egf g - C (g 0)) := by
  rw [egf_setPartitionSum, egf_one]

end PowerSeries

end COMB
