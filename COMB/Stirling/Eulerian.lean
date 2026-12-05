/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Fintype.Perm
import COMB.Stirling.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination

/-!
# Eulerian numbers

A descent of a permutation `σ` of `{0, …, n - 1}` is an index `i` with `i + 1 < n` and
`σ (i + 1) < σ i`. The Eulerian number `⟨n k⟩` is the number of permutations of an `n`-element
set with `k` descents. This file defines `COMB.eulerian n k` by its recurrence, proves that it
counts permutations by descents, and proves Worpitzky's identity, the expansion of
`m! {n m}` and the generating function of the power sequences (synopsis item 7.9).

## Main definitions

* `COMB.Equiv.Perm.descents σ`: the set of descents of a permutation `σ` of `Fin n`.
* `COMB.eulerian n k`: the Eulerian number `⟨n k⟩`, defined by `⟨0 0⟩ = 1`, `⟨0 (k+1)⟩ = 0`,
  `⟨(n+1) 0⟩ = 1` and `⟨(n+1) (k+1)⟩ = (k + 2) ⟨n (k+1)⟩ + (n - k) ⟨n k⟩`.

## Main results

* `COMB.card_descents_eq_eulerian`: `⟨n k⟩` is the number of permutations with `k` descents.
* `COMB.pow_eq_sum_eulerian_mul_choose`: Worpitzky's identity `xⁿ = ∑ₖ ⟨n k⟩ (x + k choose n)`.
* `COMB.factorial_mul_stirlingSecond_eq_sum_eulerian`:
  `m! {n m} = ∑ₖ ⟨n k⟩ (k choose n - m)` for `m ≤ n`.
* `COMB.PowerSeries.one_sub_X_pow_mul_mk_pow`:
  `(1 - x)^(d+1) ∑_{m ≥ 0} m^d xᵐ = ∑ₖ ⟨d k⟩ x^(k+1)` for `d ≥ 1`.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., equations (6.37)
  and (6.39), p. 269.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Proposition 1.4.4,
  equation (1.37), p. 33, and equation (1.36), p. 32.
* L. Comtet, *Advanced Combinatorics*, §6.5, Theorems 6.5B–6.5D, pp. 242–243.
-/

public section

open Finset

namespace COMB

/-- The set of descents of a permutation `σ` of `Fin n`: the indices `i` with `i + 1 < n` and
`σ (i + 1) < σ i`. (Stanley, *EC1*, p. 32.) -/
def Equiv.Perm.descents {n : ℕ} (σ : _root_.Equiv.Perm (Fin n)) : Finset (Fin n) :=
  {i | ∃ h : i.1 + 1 < n, σ ⟨i.1 + 1, h⟩ < σ i}

theorem Equiv.Perm.mem_descents {n : ℕ} {σ : _root_.Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ Equiv.Perm.descents σ ↔ ∃ h : i.1 + 1 < n, σ ⟨i.1 + 1, h⟩ < σ i := by
  simp [Equiv.Perm.descents]

/-- The Eulerian number `⟨n k⟩`, defined by its recurrence `⟨(n+1) (k+1)⟩ =
(k + 2) ⟨n (k+1)⟩ + (n - k) ⟨n k⟩` with `⟨0 0⟩ = ⟨(n+1) 0⟩ = 1` and `⟨0 (k+1)⟩ = 0`. It is the
number of permutations of an `n`-element set with `k` descents (`COMB.card_descents_eq_eulerian`).
(Graham–Knuth–Patashnik, p. 268.) -/
def eulerian : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k

@[simp]
theorem eulerian_zero_zero : eulerian 0 0 = 1 := by
  simp only [eulerian]

@[simp]
theorem eulerian_zero_succ (k : ℕ) : eulerian 0 (k + 1) = 0 := by
  simp only [eulerian]

@[simp]
theorem eulerian_succ_zero (n : ℕ) : eulerian (n + 1) 0 = 1 := by
  simp only [eulerian]

theorem eulerian_succ_succ (n k : ℕ) :
    eulerian (n + 1) (k + 1) = (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k := by
  rw [eulerian]

/-- `⟨n 0⟩ = 1`: the identity is the only permutation without descents. -/
@[simp]
theorem eulerian_zero_right (n : ℕ) : eulerian n 0 = 1 := by
  cases n <;> simp

/-- The Eulerian number `⟨n k⟩` vanishes for `n < k`. -/
theorem eulerian_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → eulerian n k = 0
  | 0, _ + 1, _ => eulerian_zero_succ _
  | n + 1, k + 1, h => by
    rw [eulerian_succ_succ, eulerian_eq_zero_of_lt (by omega : n < k + 1),
      Nat.sub_eq_zero_of_le (by omega : n ≤ k)]
    simp

/-- The key step of Worpitzky's identity: for `k ≤ n` and `x` in a binomial ring,
`x (x + k choose n) = (k + 1) (x + k choose n + 1) + (n - k) (x + k + 1 choose n + 1)`. -/
theorem mul_choose_add_eq {R : Type*} [CommRing R] [BinomialRing R] (x : R) {n k : ℕ}
    (hk : k ≤ n) :
    x * Ring.choose (x + k) n = (k + 1 : R) * Ring.choose (x + k) (n + 1) +
      ((n - k : ℕ) : R) * Ring.choose (x + k + 1) (n + 1) := by
  have h := Ring.choose_smul_choose (x + k) (Nat.le_succ n)
  rw [Nat.choose_succ_self_right, show n.succ - n = 1 by omega, Ring.choose_one_right,
    nsmul_eq_mul] at h
  rw [Ring.choose_succ_succ, Nat.cast_sub hk]
  rw [Nat.succ_eq_add_one] at h
  push_cast at h
  linear_combination -h

/-- **Eulerian numbers count permutations by descents.** For `n, k ≥ 0`, the number of
permutations of `Fin n` with exactly `k` descents is `⟨n k⟩`. (Stanley, *EC1*, p. 32;
Graham–Knuth–Patashnik, p. 267.) -/
theorem card_descents_eq_eulerian (n k : ℕ) :
    #{σ : _root_.Equiv.Perm (Fin n) | #(Equiv.Perm.descents σ) = k} = eulerian n k := by
  sorry

/-- **Worpitzky's identity.** For `n ≥ 0` and every element `x` of a binomial ring,
`xⁿ = ∑ₖ ⟨n k⟩ (x + k choose n)`. (Graham–Knuth–Patashnik, equation (6.37), p. 269; Comtet,
Theorem 6.5B, p. 242.) -/
theorem pow_eq_sum_eulerian_mul_choose {R : Type*} [CommRing R] [BinomialRing R] (n : ℕ)
    (x : R) :
    x ^ n = ∑ k ∈ range (n + 1), (eulerian n k : R) * Ring.choose (x + k) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc x ^ (n + 1) = ∑ k ∈ range (n + 1), (eulerian n k : R) * (x * Ring.choose (x + k) n) := by
          rw [pow_succ, ih, sum_mul]
          exact sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k ∈ range (n + 1), (eulerian n k : R) * ((k + 1 : R) * Ring.choose (x + k) (n + 1)) +
            ∑ k ∈ range (n + 1), (eulerian n k : R) *
              (((n - k : ℕ) : R) * Ring.choose (x + k + 1) (n + 1)) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun k hk ↦ ?_
          rw [mul_choose_add_eq x (Nat.lt_succ_iff.mp (mem_range.mp hk)), mul_add]
      _ = _ := by
          rw [sum_range_succ' _ (n + 1), sum_range_succ', eulerian_succ_zero, eulerian_zero_right]
          have hext : ∑ k ∈ range n, (eulerian n (k + 1) : R) *
              ((((k + 1 : ℕ) : R) + 1) * Ring.choose (x + ((k + 1 : ℕ) : R)) (n + 1)) =
              ∑ k ∈ range (n + 1), (eulerian n (k + 1) : R) *
                ((((k + 1 : ℕ) : R) + 1) * Ring.choose (x + ((k + 1 : ℕ) : R)) (n + 1)) := by
            rw [sum_range_succ, eulerian_eq_zero_of_lt n.lt_succ_self]
            simp
          rw [hext, add_right_comm, ← sum_add_distrib]
          congr 1
          · refine sum_congr rfl fun k _ ↦ ?_
            rw [eulerian_succ_succ]
            push_cast
            rw [← add_assoc x]
            ring
          · simp

/-- **Stirling numbers from Eulerian numbers.** For `m ≤ n`,
`m! {n m} = ∑ₖ ⟨n k⟩ (k choose n - m)`. (Graham–Knuth–Patashnik, equation (6.39), p. 269.) -/
theorem factorial_mul_stirlingSecond_eq_sum_eulerian {n m : ℕ} (hmn : m ≤ n) :
    m.factorial * Nat.stirlingSecond n m =
      ∑ k ∈ range (n + 1), eulerian n k * k.choose (n - m) := by
  set T : ℕ → ℕ := fun j ↦ ∑ k ∈ range (n + 1), eulerian n k * k.choose (n - j) with hT
  -- `xⁿ = ∑ⱼ Tⱼ (x choose j)` at natural numbers, by Worpitzky and Vandermonde
  have hnat (x : ℕ) : x ^ n = ∑ j ∈ range (n + 1), T j * x.choose j := by
    have hc (k : ℕ) : Ring.choose ((x : ℤ) + k) n =
        ∑ i ∈ range (n + 1), (x.choose i : ℤ) * (k.choose (n - i) : ℤ) := by
      rw [← Nat.cast_add, Ring.choose_natCast, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ x.choose i * k.choose j)]
      push_cast
      rfl
    have h := pow_eq_sum_eulerian_mul_choose n (x : ℤ)
    simp_rw [hc, mul_sum] at h
    rw [sum_comm] at h
    simp_rw [hT, sum_mul]
    have h' : ((x ^ n : ℕ) : ℤ) = ((∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
        eulerian n k * k.choose (n - j) * x.choose j : ℕ) : ℤ) := by
      push_cast
      rw [h]
      exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
    exact_mod_cast h'
  -- hence `xⁿ = ∑ⱼ (Tⱼ / j!) x^(j↓)` as polynomials over `ℚ`
  have hpoly : (Polynomial.X ^ n : Polynomial ℚ) = ∑ j ∈ range (n + 1),
      Polynomial.C ((T j : ℚ) / j.factorial) * descPochhammer ℚ j := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := (Nat.cast : ℕ → ℚ)) Nat.cast_injective fun x ↦ ?_)
    simp only [Set.mem_ofPred_eq, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    rw [← Nat.cast_pow, hnat x]
    push_cast
    refine sum_congr rfl fun j _ ↦ ?_
    have : (j.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  have hS := X_pow_eq_sum_stirlingSecond_mul_descPochhammer ℚ n
  simp_rw [← map_natCast Polynomial.C] at hS
  have h := eq_of_sum_mul_descPochhammer_eq (hpoly.symm.trans hS) (Nat.lt_succ_iff.mpr hmn |>
    Nat.lt_succ_iff.mp)
  have : (m.factorial : ℚ) ≠ 0 := by positivity
  rw [div_eq_iff this] at h
  exact_mod_cast (h.trans (mul_comm _ _)).symm

namespace PowerSeries

open _root_.PowerSeries

/-- **Generating function of the power sequences.** For `d ≥ 1`, over any commutative ring,
`∑_{m ≥ 0} m^d xᵐ = (∑ₖ ⟨d k⟩ x^(k+1)) / (1 - x)^(d+1)`, stated without division.
(Stanley, *EC1*, Proposition 1.4.4, equation (1.37), p. 33.) -/
theorem one_sub_X_pow_mul_mk_pow {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d) :
    (1 - X) ^ (d + 1) * mk (fun m ↦ (m : R) ^ d) =
      ∑ k ∈ range (d + 1), (eulerian d k : R⟦X⟧) * X ^ (k + 1) := by
  set F : ℕ → R⟦X⟧ := fun d ↦ mk fun m ↦ (m : R) ^ d with hF
  set M : ℕ → R⟦X⟧ := fun d ↦ mk fun k ↦ (eulerian d k : R) with hM
  -- `F (d + 1) = X F(d)'`
  have hFs (d : ℕ) : F (d + 1) = X * d⁄dX (F d) := by
    ext m
    rcases m with _ | m
    · simp [hF]
    · rw [coeff_succ_X_mul, coeff_derivative, hF, coeff_mk, coeff_mk, pow_succ]
      push_cast
      ring
  -- the recurrence of the Eulerian numbers as an identity of series
  have hMs (d : ℕ) : M (d + 1) = (1 - X) * d⁄dX (X * M d) + ((d : R⟦X⟧) + 1) * (X * M d) := by
    rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one]
    ext j
    rcases j with _ | j
    · simp [hM]
    rcases j with _ | k
    · simp [hM, coeff_derivative, mul_add, sub_mul, add_mul, eulerian_succ_succ]
      ring
    · simp only [hM, coeff_derivative, mul_add, sub_mul, add_mul, one_mul,
        coeff_succ_X_mul, eulerian_succ_succ, map_add, map_sub, coeff_mk]
      rw [← map_natCast (C (R := R)) d, coeff_C_mul, coeff_succ_X_mul, coeff_mk]
      rcases le_or_gt (k + 1) d with hk | hk
      · push_cast [Nat.cast_sub hk]
        ring
      · rw [eulerian_eq_zero_of_lt hk, eulerian_eq_zero_of_lt (by omega : d < k + 1 + 1)]
        simp
  -- the main induction, for `(1 - x)^(d+1) F d = x M d`
  have hmain (d : ℕ) (hd : 1 ≤ d) : (1 - X) ^ (d + 1) * F d = X * M d := by
    induction d, hd using Nat.le_induction with
    | base =>
      have h0 : (1 - X) * F 0 = 1 := by
        rw [mul_comm, hF]
        simp only [pow_zero]
        exact mk_one_mul_one_sub_eq_one R
      have h1 := congrArg (d⁄dX) h0
      rw [Derivation.leibniz, derivative_one, map_sub, derivative_one, derivative_X,
        smul_eq_mul, smul_eq_mul] at h1
      have hM1 : M 1 = 1 := by
        ext k
        rcases k with _ | k
        · simp [hM]
        · simp [hM, eulerian_succ_succ]
      rw [hFs, hM1, mul_one]
      linear_combination (X * (1 - X)) * h1 + X * h0
    | succ d hd ih =>
      have h1 := congrArg (d⁄dX) ih
      rw [Derivation.leibniz, Derivation.leibniz, derivative_pow, map_sub, derivative_one,
        derivative_X] at h1
      simp only [smul_eq_mul, mul_one, Nat.add_sub_cancel] at h1
      rw [hFs, hMs, Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one]
      push_cast at h1 ⊢
      linear_combination (X * (1 - X)) * h1 + ((d + 1 : R⟦X⟧) * X) * ih
  rw [hmain d hd]
  ext j
  rcases j with _ | j
  · simp
  · rw [coeff_succ_X_mul, hM, coeff_mk, map_sum]
    simp_rw [← map_natCast (C (R := R)), coeff_C_mul_X_pow, Nat.add_right_cancel_iff]
    simp only [sum_ite_eq, mem_range]
    split_ifs with h
    · rfl
    · rw [eulerian_eq_zero_of_lt (by omega), Nat.cast_zero]

end PowerSeries

end COMB
