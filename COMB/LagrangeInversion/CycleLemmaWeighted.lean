/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.LagrangeInversion.CycleLemma
public import COMB.LagrangeInversion.General
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Algebra.Order.Antidiag.Finsupp

/-!
# The weighted cycle lemma and Lagrange inversion

Let `1 ≤ k ≤ n`. A sequence `(d₀, …, dₙ₋₁)` of nonnegative integers with sum `n - k` has step
list `(1 - d₀, …, 1 - dₙ₋₁)`, whose entries are at most `1` and whose sum is `k`. By the cycle
lemma exactly `k` of its `n` cyclic shifts have all partial sums positive. Cyclic shifts preserve
the sum and every weight `∏ᵢ w(dᵢ)`, so double counting gives the weighted identity

`n ∑_{d good} ∏ᵢ w(dᵢ) = k ∑_{d} ∏ᵢ w(dᵢ)`,

the sums running over sequences with sum `n - k`, *good* meaning that all partial sums of the
step list are positive. With `w(j) = [tʲ] φ` the right-hand sum is `[tⁿ⁻ᵏ] φⁿ`, so the weighted
count of good sequences is `(k/n) [tⁿ⁻ᵏ] φⁿ`. Good sequences are the postfix degree sequences of
ordered forests of `k` plane trees with `n` vertices, and their weighted count is `[xⁿ] fᵏ` for
`f = x φ(f)`; this is the combinatorial proof of Lagrange inversion for powers.

## Main results

* `COMB.nsmul_sum_filter_partialSumsPos_eq`: the weighted cycle lemma identity.
* `COMB.mul_card_filter_partialSumsPos_eq`: its unweighted form.
* `COMB.PowerSeries.nsmul_coeff_pow_eq_nsmul_sum_filter_partialSumsPos`:
  `k [tⁿ⁻ᵏ] φⁿ = n ∑_{d good} ∏ᵢ [t^{dᵢ}] φ` over a commutative semiring.
* `COMB.PowerSeries.coeff_pow_eq_sum_filter_partialSumsPos`: over a `ℚ`-algebra,
  `[xⁿ] fᵏ = ∑_{d good} ∏ᵢ [t^{dᵢ}] φ` when `f = x φ(f)`.

## References

* I. M. Gessel, *Lagrange inversion*, J. Combin. Theory Ser. A 144 (2016), Lemma 4.5.2, p. 244,
  and its application on pp. 243–244.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Lemma 5.3.7, p. 33, and the statement on
  p. 34.
* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed., §7.5, p. 360,
  and p. 363.
-/

public section

open Finset

namespace COMB

/-- The step list `(1 - d₀, …, 1 - dₙ₋₁)` of a sequence of nonnegative integers. -/
@[expose] def stepList {n : ℕ} (d : Fin n → ℕ) : List ℤ :=
  List.ofFn fun i ↦ 1 - (d i : ℤ)

/-- Unfolding lemma for `stepList`. -/
theorem stepList_def {n : ℕ} (d : Fin n → ℕ) : stepList d = List.ofFn fun i ↦ 1 - (d i : ℤ) :=
  rfl

/-- The step list of a cyclic shift is the cyclic shift of the step list. -/
theorem stepList_comp_add {m : ℕ} (d : Fin (m + 1) → ℕ) (j : ℕ) :
    stepList (fun i ↦ d (i + Fin.ofNat (m + 1) j)) = (stepList d).rotate j := by
  refine List.ext_getElem (by simp [stepList]) fun i h₁ h₂ ↦ ?_
  rw [List.getElem_rotate]
  simp only [stepList, List.getElem_ofFn, List.length_ofFn]
  congr 3
  ext
  simp [Fin.val_add, Nat.add_mod]

variable {R : Type*} [CommSemiring R]

/-- **Weighted cycle lemma** (Gessel, Lemma 4.5.2, p. 244, and pp. 243–244; Stanley EC2,
Lemma 5.3.7, p. 33). Let `1 ≤ k ≤ n` and let `w : ℕ → R` be weights in a commutative semiring.
Over the sequences `d = (d₀, …, dₙ₋₁)` of nonnegative integers with sum `n - k`, weighted by
`∏ᵢ w(dᵢ)`, `n` times the weighted number of those whose step list `(1 - dᵢ)ᵢ` has all partial
sums positive is `k` times the weighted number of all of them. -/
theorem nsmul_sum_filter_partialSumsPos_eq (w : ℕ → R) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    n • ∑ d ∈ (Nat.antidiagonalTuple n (n - k)).filter (fun d ↦ List.PartialSumsPos (stepList d)),
        ∏ i, w (d i) =
      k • ∑ d ∈ Nat.antidiagonalTuple n (n - k), ∏ i, w (d i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set S := Nat.antidiagonalTuple (m + 1) (m + 1 - k)
  set W : (Fin (m + 1) → ℕ) → R := fun d ↦ ∏ i, w (d i)
  -- Exactly `k` cyclic shifts of each sequence are good.
  have hcard : ∀ d ∈ S, ((range (m + 1)).filter
      fun j ↦ List.PartialSumsPos (stepList fun i ↦ d (i + Fin.ofNat (m + 1) j))).card = k := by
    intro d hd
    have hlen : (stepList d).length = m + 1 := by simp [stepList]
    simp_rw [stepList_comp_add]
    have key := List.card_filter_partialSumsPos_rotate_eq (stepList d) ?_ hk ?_
    · rwa [hlen] at key
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      omega
    · rw [Nat.mem_antidiagonalTuple] at hd
      rw [stepList, List.sum_ofFn, sum_sub_distrib, ← Nat.cast_sum, hd]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast [Nat.cast_sub hkn]
      ring
  -- Each cyclic shift permutes `S` and preserves the weights.
  have hshift : ∀ j : ℕ, ∑ d ∈ S,
      (if List.PartialSumsPos (stepList fun i ↦ d (i + Fin.ofNat (m + 1) j)) then W d else 0) =
        ∑ d ∈ S.filter (fun d ↦ List.PartialSumsPos (stepList d)), W d := by
    intro j
    rw [sum_filter]
    refine sum_nbij' (fun d i ↦ d (i + Fin.ofNat (m + 1) j))
      (fun d i ↦ d (i - Fin.ofNat (m + 1) j)) (fun d hd ↦ ?_) (fun d hd ↦ ?_)
      (fun d _ ↦ by simp) (fun d _ ↦ by simp) (fun d _ ↦ ?_)
    · simp only [S, Nat.mem_antidiagonalTuple] at hd ⊢
      rw [← hd]
      exact Equiv.sum_comp (Equiv.addRight (Fin.ofNat (m + 1) j)) d
    · simp only [S, Nat.mem_antidiagonalTuple] at hd ⊢
      rw [← hd]
      exact Equiv.sum_comp (Equiv.subRight (Fin.ofNat (m + 1) j)) d
    · simp only [W]
      congr 1
      exact (Equiv.prod_comp (Equiv.addRight (Fin.ofNat (m + 1) j)) fun i ↦ w (d i)).symm
  calc (m + 1) • ∑ d ∈ S.filter (fun d ↦ List.PartialSumsPos (stepList d)), W d
      = ∑ j ∈ range (m + 1), ∑ d ∈ S,
          (if List.PartialSumsPos (stepList fun i ↦ d (i + Fin.ofNat (m + 1) j)) then W d
            else 0) := by
        rw [sum_congr rfl fun j _ ↦ hshift j, sum_const, card_range]
    _ = ∑ d ∈ S, k • W d := by
        rw [sum_comm]
        refine sum_congr rfl fun d hd ↦ ?_
        rw [← sum_filter, sum_const, hcard d hd]
    _ = k • ∑ d ∈ S, W d := (smul_sum ..).symm

/-- **Cycle lemma, counting form.** For `1 ≤ k ≤ n`, `n` times the number of sequences of `n`
nonnegative integers with sum `n - k` whose step list has all partial sums positive is `k` times
the number of all such sequences. -/
theorem mul_card_filter_partialSumsPos_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    n * ((Nat.antidiagonalTuple n (n - k)).filter
        (fun d ↦ List.PartialSumsPos (stepList d))).card =
      k * (Nat.antidiagonalTuple n (n - k)).card := by
  simpa using nsmul_sum_filter_partialSumsPos_eq (R := ℕ) (fun _ ↦ 1) hk hkn

namespace PowerSeries

open _root_.PowerSeries

/-- The coefficient of `tᵐ` in `φⁿ` is the sum over sequences `(d₀, …, dₙ₋₁)` of nonnegative
integers with sum `m` of `∏ᵢ [t^{dᵢ}] φ`. -/
theorem coeff_pow_eq_sum_antidiagonalTuple (φ : R⟦X⟧) (n m : ℕ) :
    coeff m (φ ^ n) = ∑ d ∈ Nat.antidiagonalTuple n m, ∏ i, coeff (d i) φ := by
  have h : φ ^ n = ∏ _i : Fin n, φ := by simp
  rw [h, coeff_prod]
  refine sum_nbij' (fun l ↦ ⇑l) (fun d ↦ Finsupp.equivFunOnFinite.symm d) (fun l hl ↦ ?_)
    (fun d hd ↦ ?_) (fun l _ ↦ by simp) (fun d _ ↦ by simp) (fun l _ ↦ rfl)
  · rw [mem_finsuppAntidiag] at hl
    rw [Nat.mem_antidiagonalTuple]
    simpa using hl.1
  · rw [Nat.mem_antidiagonalTuple] at hd
    rw [mem_finsuppAntidiag]
    exact ⟨by simpa using hd, by simp⟩

/-- **Weighted cycle lemma for powers of a series** (Gessel, Lemma 4.5.2, p. 244, and
pp. 243–244). For a power series `φ` over a commutative semiring and `1 ≤ k ≤ n`,
`k [tⁿ⁻ᵏ] φⁿ = n ∑_d ∏ᵢ [t^{dᵢ}] φ`, the sum over sequences `(d₀, …, dₙ₋₁)` of nonnegative
integers with sum `n - k` whose step list `(1 - dᵢ)ᵢ` has all partial sums positive. -/
theorem nsmul_coeff_pow_eq_nsmul_sum_filter_partialSumsPos (φ : R⟦X⟧) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    k • coeff (n - k) (φ ^ n) =
      n • ∑ d ∈ (Nat.antidiagonalTuple n (n - k)).filter
          (fun d ↦ List.PartialSumsPos (stepList d)), ∏ i, coeff (d i) φ := by
  rw [nsmul_sum_filter_partialSumsPos_eq (fun j ↦ coeff j φ) hk hkn,
    coeff_pow_eq_sum_antidiagonalTuple]

/-- **Lagrange inversion for powers as a weighted forest count** (Gessel, pp. 243–244). Let `K`
be a `ℚ`-algebra, `φ` a power series over `K`, and `f` the power series with `f(0) = 0` and
`f = X φ(f)`. For `1 ≤ k ≤ n`, `[Xⁿ] fᵏ` is the sum of `∏ᵢ [t^{dᵢ}] φ` over the sequences
`(d₀, …, dₙ₋₁)` of nonnegative integers with sum `n - k` whose step list `(1 - dᵢ)ᵢ` has all
partial sums positive, and this sum is `(k/n) [tⁿ⁻ᵏ] φⁿ`. -/
theorem coeff_pow_eq_sum_filter_partialSumsPos {K : Type*} [CommRing K] [Algebra ℚ K]
    {φ f : K⟦X⟧} (hf : constantCoeff f = 0) (hfφ : f = X * φ.subst f) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    coeff n (f ^ k) = ∑ d ∈ (Nat.antidiagonalTuple n (n - k)).filter
        (fun d ↦ List.PartialSumsPos (stepList d)), ∏ i, coeff (d i) φ := by
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [coeff_pow_of_eq_X_mul_subst hf hfφ hk hkn, div_eq_inv_mul, mul_smul,
    Nat.cast_smul_eq_nsmul ℚ, nsmul_coeff_pow_eq_nsmul_sum_filter_partialSumsPos φ hk hkn,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hn, one_smul]

end PowerSeries

end COMB
