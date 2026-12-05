/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.GeneratingFunctions.Exponential
public import COMB.GeneratingFunctions.Mobius
public import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Inclusion–exclusion, binomial inversion and derangements

This file proves inversion on the Boolean lattice of subsets of a finite set, in its superset
form (inclusion–exclusion) and its subset form, binomial inversion for sequences together with
its exponential-generating-function form `B = eˣ A`, and the exponential generating function
`e⁻ˣ / (1 - x)` of the derangement numbers. The subset inversions are Möbius inversion on the
Boolean lattice, whose Möbius function is `COMB.IncidenceAlgebra.mu_finset`.

## Main results

* `COMB.Finset.sum_superset_eq_iff`: `g T = ∑_{U ⊇ T} f U` for all `T` if and only if
  `f T = ∑_{U ⊇ T} (-1) ^ |U \ T| g U` for all `T`.
* `COMB.Finset.sum_subset_eq_iff`: the same for sums over subsets.
* `COMB.sum_choose_eq_iff`: `bₙ = ∑ₖ (n choose k) aₖ` for all `n` if and only if
  `aₙ = ∑ₖ (-1) ^ (n - k) (n choose k) bₖ` for all `n`.
* `COMB.PowerSeries.sum_choose_eq_iff_egf_eq`: the same condition is `egf b = eˣ egf a`.
* `COMB.factorial_eq_sum_choose_mul_numDerangements`: `n! = ∑ₖ (n choose k) Dₖ`.
* `COMB.PowerSeries.one_sub_X_mul_egf_numDerangements`: `(1 - x) ∑ Dₙ xⁿ / n! = e⁻ˣ`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Theorem 2.1.1, p. 195,
  equations (2.9)–(2.10), p. 198, and Example 2.2.1 with equation (2.12), pp. 198–199.
* M. Aigner, *A Course in Enumeration*, Theorem 5.1, p. 184, and p. 64.
-/

public section

open Finset

namespace COMB

namespace Finset

variable {α R : Type*} [DecidableEq α] [Ring R]

/-- **Subset inversion.** For functions `f, g` on the finite subsets of a type,
`g T = ∑_{U ⊆ T} f U` for all `T` if and only if `f T = ∑_{U ⊆ T} (-1) ^ |T \ U| g U` for
all `T`. -/
theorem sum_subset_eq_iff (f g : Finset α → R) :
    (∀ T, g T = ∑ U ∈ T.powerset, f U) ↔
      ∀ T, f T = ∑ U ∈ T.powerset, (-1 : R) ^ #(T \ U) * g U := by
  have hI : ∀ T : Finset α, Iic T = T.powerset := fun T => by ext; simp
  have key := IncidenceAlgebra.sum_Iic_eq_iff (𝕜 := R) f g
  simp only [hI] at key
  rw [key]
  refine forall_congr' fun T => Eq.congr_right (sum_congr rfl fun U hU => ?_)
  rw [IncidenceAlgebra.mu_finset, ite_eq_left (mem_powerset.1 hU)]

/-- **Inclusion–exclusion in inverted form.** For functions `f, g` on the subsets of a finite
type, `g T = ∑_{U ⊇ T} f U` for all `T` if and only if
`f T = ∑_{U ⊇ T} (-1) ^ |U \ T| g U` for all `T`. -/
theorem sum_superset_eq_iff [Fintype α] (f g : Finset α → R) :
    (∀ T, g T = ∑ U with T ⊆ U, f U) ↔
      ∀ T, f T = ∑ U with T ⊆ U, (-1 : R) ^ #(U \ T) * g U := by
  have hI : ∀ (T : Finset α) (φ : Finset α → R), ∑ U with T ⊆ U, φ U = ∑ U ∈ Ici T, φ U :=
    fun T φ => sum_congr (by ext; simp) fun _ _ => rfl
  simp only [hI]
  have hmu : ∀ T U : Finset α, U ∈ Ici T →
      (-1 : R) ^ #(U \ T) = _root_.IncidenceAlgebra.mu R T U := fun T U hU => by
    rw [IncidenceAlgebra.mu_finset, ite_eq_left (mem_Ici.1 hU)]
  refine ⟨fun h T => ?_, fun h T => ?_⟩
  · rw [_root_.IncidenceAlgebra.moebius_inversion_top f g h T]
    exact sum_congr rfl fun U hU => by rw [hmu T U hU]
  · have h' : ∀ U, f U = ∑ V ∈ Ici U, _root_.IncidenceAlgebra.mu R U V * g V := fun U => by
      rw [h U]
      exact sum_congr rfl fun V hV => by rw [hmu U V hV]
    simp_rw [h']
    rw [sum_comm' (t' := Ici T) (s' := fun V => Icc T V) fun U V => by
      simp only [mem_Ici, mem_Icc]
      exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.1.trans h.2⟩, fun h => ⟨h.1.1, h.1.2⟩⟩]
    simp [← sum_mul, _root_.IncidenceAlgebra.sum_Icc_mu_left]

end Finset

section Binomial

variable {R : Type*} [CommRing R]

/-- For `k ≤ m`, `(-1) ^ (m - k) = (-1) ^ m (-1) ^ k`. -/
theorem neg_one_pow_sub_of_le {m k : ℕ} (hk : k ≤ m) :
    (-1 : R) ^ (m - k) = (-1) ^ m * (-1) ^ k := by
  conv_rhs => rw [← Nat.sub_add_cancel hk, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- One direction of binomial inversion, deduced from subset inversion on `Fin n`. -/
theorem sum_choose_inversion (a b : ℕ → R)
    (h : ∀ n, b n = ∑ k ∈ range (n + 1), (n.choose k : R) * a k) (n : ℕ) :
    a n = ∑ k ∈ range (n + 1), (-1 : R) ^ (n - k) * (n.choose k : R) * b k := by
  have hg : ∀ T : Finset (Fin n), b #T = ∑ U ∈ T.powerset, a #U := fun T => by
    rw [sum_powerset_apply_card, h]
    simp [nsmul_eq_mul]
  have key := (Finset.sum_subset_eq_iff (fun U : Finset (Fin n) => a #U) (fun U => b #U)).1 hg
    univ
  simp only [card_univ, Fintype.card_fin] at key
  rw [key]
  have hc : ∀ U ∈ (univ : Finset (Fin n)).powerset, (-1 : R) ^ #(univ \ U) * b #U =
      (fun k => (-1 : R) ^ (n - k) * b k) #U := fun U _ => by
    rw [card_univ_sdiff, Fintype.card_fin]
  rw [sum_congr rfl hc, sum_powerset_apply_card (fun k => (-1 : R) ^ (n - k) * b k), card_univ,
    Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul]
  ring

/-- **Binomial inversion.** For sequences `a, b` in a commutative ring, `bₙ = ∑ₖ (n choose k) aₖ`
for all `n` if and only if `aₙ = ∑ₖ (-1) ^ (n - k) (n choose k) bₖ` for all `n`. -/
theorem sum_choose_eq_iff (a b : ℕ → R) :
    (∀ n, b n = ∑ k ∈ range (n + 1), (n.choose k : R) * a k) ↔
      ∀ n, a n = ∑ k ∈ range (n + 1), (-1 : R) ^ (n - k) * (n.choose k : R) * b k := by
  refine ⟨sum_choose_inversion a b, fun h n => ?_⟩
  have hsq : ∀ m : ℕ, (-1 : R) ^ m * (-1) ^ m = 1 := fun m => by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  -- Apply the first direction to the sign-twisted sequences.
  have key := sum_choose_inversion (fun k => (-1 : R) ^ k * b k) (fun k => (-1 : R) ^ k * a k)
    (fun m => by
      rw [h m, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [neg_one_pow_sub_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk))]
      linear_combination (↑(m.choose k) * b k * (-1) ^ k) * hsq m) n
  calc b n = (-1) ^ n * ((-1) ^ n * b n) := by rw [← mul_assoc, hsq, one_mul]
    _ = _ := by
      rw [key, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [neg_one_pow_sub_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk))]
      linear_combination (↑(n.choose k) * a k * (-1) ^ k * (-1) ^ k) * hsq n +
        (↑(n.choose k) * a k) * hsq k

end Binomial

/-- Counting permutations by their fixed points: `n! = ∑ₖ (n choose k) Dₖ`, where `Dₖ` is the
number of derangements of a `k`-element set. -/
theorem factorial_eq_sum_choose_mul_numDerangements (n : ℕ) :
    (n.factorial : ℤ) = ∑ k ∈ range (n + 1), (n.choose k : ℤ) * numDerangements k := by
  refine ((sum_choose_eq_iff (fun k => (numDerangements k : ℤ)) fun k => (k.factorial : ℤ)).2
    (fun m => ?_)) n
  rw [numDerangements_sum, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [show m + 1 - 1 - j = m - j by omega, Nat.sub_sub_self hj']
  -- `(m - j + 1)(m - j + 2) ⋯ m = (m choose j) j!`
  have h1 := Nat.factorial_mul_ascFactorial (m - j) j
  have h2 := Nat.choose_mul_factorial_mul_factorial hj'
  rw [Nat.sub_add_cancel hj'] at h1
  have h3 : (m - j + 1).ascFactorial j = m.choose j * j.factorial := by
    refine Nat.eq_of_mul_eq_mul_left (m - j).factorial_pos ?_
    rw [h1, ← h2]
    ring
  rw [h3]
  push_cast
  ring

namespace PowerSeries

open _root_.PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- **Binomial inversion for exponential generating functions.** In a `ℚ`-algebra,
`bₙ = ∑ₖ (n choose k) aₖ` for all `n` if and only if `B(x) = eˣ A(x)` for the exponential
generating functions `A` and `B` of `a` and `b`. -/
theorem sum_choose_eq_iff_egf_eq (a b : ℕ → A) :
    (∀ n, b n = ∑ k ∈ range (n + 1), (n.choose k : A) * a k) ↔ egf b = exp A * egf a := by
  rw [← egf_one, mul_comm, egf_mul, egf_inj, funext_iff]
  refine forall_congr' fun n => Eq.congr_right ?_
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

/-- **Exponential generating function of derangements.** In a `ℚ`-algebra, the exponential
generating function `D(x) = ∑ Dₙ xⁿ / n!` of the derangement numbers satisfies
`(1 - x) D(x) = e⁻ˣ`, that is, `D(x) = e⁻ˣ / (1 - x)`. -/
theorem one_sub_X_mul_egf_numDerangements :
    (1 - X) * egf (fun n => (numDerangements n : A)) = rescale (-1) (exp A) := by
  have h := (sum_choose_eq_iff_egf_eq (fun n => (numDerangements n : A))
    fun n => (n.factorial : A)).1 fun n => by
      have := congrArg (Int.cast : ℤ → A) (factorial_eq_sum_choose_mul_numDerangements n)
      push_cast at this
      exact this
  have hf : egf (fun n => (n.factorial : A)) = mk 1 := by
    ext n
    rw [coeff_mk, Pi.one_apply, coeff_egf, ← map_natCast (algebraMap ℚ A), ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), map_one]
  have h1 : exp A * ((1 - X) * egf fun n => (numDerangements n : A)) = 1 := by
    rw [mul_left_comm, ← h, hf, mul_comm, mk_one_mul_one_sub_eq_one]
  calc (1 - X) * egf (fun n => (numDerangements n : A))
      = evalNegHom (exp A) * (exp A * ((1 - X) * egf fun n => (numDerangements n : A))) := by
        rw [← mul_assoc, mul_comm (evalNegHom _), exp_mul_exp_neg_eq_one, one_mul]
    _ = rescale (-1) (exp A) := by rw [h1, mul_one]; rfl

end PowerSeries

end COMB
