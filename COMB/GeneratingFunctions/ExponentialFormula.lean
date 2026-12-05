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

## Main results

* `COMB.PowerSeries.egf_setPartitionSum`: the compositional formula `E_h = E_f ∘ E_g`.
* `COMB.PowerSeries.egf_setPartitionSum_pow`: the block-weighted exponential formula.
* `COMB.PowerSeries.egf_setPartitionSum_one`: the exponential formula.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Theorem 5.1.4, p. 3, Corollary 5.1.6,
  p. 5, and Example 5.2.2, p. 12.
* H. S. Wilf, *generatingfunctionology*, Theorem 3.11, equations (3.5)–(3.6), p. 86.
-/

public section

open Finset
open scoped PowerSeries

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

namespace PowerSeries

open _root_.PowerSeries

variable [Algebra ℚ A]

/-- **Compositional formula.** In a `ℚ`-algebra, let `h(n) = ∑_π f(|π|) ∏_{B ∈ π} g(|B|)`, the
sum over all set partitions `π` of `[n]`. Then `E_h = E_f ∘ E_g` for the exponential generating
functions, where `E_g = ∑_{n ≥ 1} g(n) xⁿ / n!` has zero constant term. -/
theorem egf_setPartitionSum (f g : ℕ → A) :
    egf (setPartitionSum f g) = (egf f).subst (egf g - C (g 0)) := by
  sorry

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
