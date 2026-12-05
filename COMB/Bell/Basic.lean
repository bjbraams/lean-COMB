/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
import COMB.Stirling.Basic
import COMB.Stirling.GeneratingFunction
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Bell numbers

This file relates Mathlib's Bell numbers `Nat.bell n`, defined by the recurrence
`ϖ_{n+1} = ∑ᵢ (n choose i) ϖ_{n-i}`, to the Stirling numbers of the second kind, and proves their
exponential generating function, Dobiński's formula and Touchard's congruence (synopsis items
8.1 and 8.7). The count of set partitions is `COMB.card_finpartition_eq_bell` in
`COMB.Stirling.Counting`.

## Main results

* `COMB.bell_eq_sum_stirlingSecond`: `ϖₙ = ∑ₖ {n k}`.
* `COMB.PowerSeries.mk_bell`: `∑ₙ ϖₙ xⁿ/n! = exp (eˣ - 1)`.
* `COMB.hasSum_pow_div_factorial`, `COMB.bell_eq_exp_neg_one_mul_tsum`: Dobiński's formula
  `ϖₙ = e⁻¹ ∑_{j ≥ 0} jⁿ/j!`.
* `COMB.bell_add_prime_modEq`: Touchard's congruence `ϖ_{n+p} ≡ ϖₙ + ϖ_{n+1} (mod p)`.

## Implementation notes

Touchard's congruence is proved with the linear functional `φ` on `(ZMod p)[X]` with
`φ(xⁿ) = ϖₙ`. It takes the value `1` on every falling factorial, and the identity
`x^(k↓) (xᵖ - x) = x^((k+p)↓)` in characteristic `p` gives `φ(f xᵖ) = φ(f) + φ(f x)`.

## References

* L. Comtet, *Advanced Combinatorics*, §5.4, Theorem 5.4A, [4a]–[4d], p. 210, and Chapter V
  Supplement, Exercise 11, p. 225.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., equations (1.94e) and (1.94f),
  p. 74.
* J. Pitman, *Combinatorial Stochastic Processes*, equation (1.29), p. 21.
-/

public section

open Finset

namespace COMB

/-- **Bell numbers as row sums of Stirling numbers.** For `n ≥ 0`, `ϖₙ = ∑ₖ {n k}`.
(Comtet, Theorem 5.4A, [4a], p. 210; Stanley, *EC1*, p. 74.) -/
theorem bell_eq_sum_stirlingSecond (n : ℕ) :
    n.bell = ∑ k ∈ range (n + 1), Nat.stirlingSecond n k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp
    · rw [sum_range_succ', Nat.stirlingSecond_succ_zero, add_zero]
      simp_rw [stirlingSecond_succ_succ_eq_sum_choose]
      rw [sum_comm, Nat.bell_succ, ← Nat.range_succ_eq_Iic, ← sum_range_reflect]
      refine sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [← mul_sum, Nat.add_sub_cancel, Nat.choose_symm (by omega : i ≤ n),
        Nat.sub_sub_self hin, ih i (by omega)]
      congr 1
      refine sum_subset (range_subset_range.mpr (by omega)) fun k _ hk ↦ ?_
      simp only [mem_range, not_lt] at hk
      exact Nat.stirlingSecond_eq_zero_of_lt (by omega)

namespace PowerSeries

open _root_.PowerSeries

/-- **Exponential generating function of the Bell numbers.** Over a `ℚ`-algebra,
`∑ₙ ϖₙ xⁿ/n! = exp (eˣ - 1)`. (Comtet, Theorem 5.4A, [4b], p. 210; Stanley, *EC1*,
equation (1.94f), p. 74.) -/
theorem mk_bell (A : Type*) [CommRing A] [Algebra ℚ A] :
    mk (fun n ↦ (n.factorial : ℚ)⁻¹ • (n.bell : A)) = (exp A).subst (exp A - 1) := by
  have h := mk_sum_stirlingSecond_eq (A := A) 1
  simp only [one_pow, mul_one, one_smul] at h
  rw [← h]
  simp [bell_eq_sum_stirlingSecond]

end PowerSeries

/-- For every `k`, `∑_{j ≥ 0} j^(k↓)/j! = e`. -/
theorem hasSum_descFactorial_div_factorial (k : ℕ) :
    HasSum (fun j : ℕ ↦ (j.descFactorial k : ℝ) / j.factorial) (Real.exp 1) := by
  rw [← hasSum_nat_add_iff' k]
  have h0 : ∑ i ∈ range k, ((i.descFactorial k : ℕ) : ℝ) / i.factorial = 0 :=
    sum_eq_zero fun i hi ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hi), Nat.cast_zero, zero_div]
  rw [h0, sub_zero]
  have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at h
  convert h using 1
  funext j
  have hf := Nat.factorial_mul_descFactorial (Nat.le_add_left k j)
  rw [Nat.add_sub_cancel] at hf
  rw [one_pow, ← hf, Nat.cast_mul]
  have : (j.factorial : ℝ) ≠ 0 := by positivity
  have : ((j + k).descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.le_add_left k j)).ne'
  field_simp

/-- **Dobiński's formula.** For `n ≥ 0`, `∑_{j ≥ 0} jⁿ/j! = e ϖₙ`, with `0⁰ = 1`.
(Comtet, Theorem 5.4A, [4d], p. 210; Pitman, equation (1.29), p. 21.) -/
theorem hasSum_pow_div_factorial (n : ℕ) :
    HasSum (fun j : ℕ ↦ (j : ℝ) ^ n / j.factorial) (Real.exp 1 * n.bell) := by
  have h := hasSum_sum (s := range (n + 1)) fun k _ ↦
    (hasSum_descFactorial_div_factorial k).mul_left (Nat.stirlingSecond n k : ℝ)
  rw [← sum_mul, mul_comm, ← Nat.cast_sum, ← bell_eq_sum_stirlingSecond] at h
  convert h using 1
  funext j
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  congr 1
  exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial j n

/-- **Dobiński's formula.** For `n ≥ 0`, `ϖₙ = e⁻¹ ∑_{j ≥ 0} jⁿ/j!`, with `0⁰ = 1`.
(Comtet, Theorem 5.4A, [4d], p. 210; Pitman, equation (1.29), p. 21.) -/
theorem bell_eq_exp_neg_one_mul_tsum (n : ℕ) :
    (n.bell : ℝ) = Real.exp (-1) * ∑' j : ℕ, (j : ℝ) ^ n / j.factorial := by
  rw [(hasSum_pow_div_factorial n).tsum_eq, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

open Polynomial in
/-- **Touchard's congruence.** For every prime `p` and `n ≥ 0`,
`ϖ_{n+p} ≡ ϖₙ + ϖ_{n+1} (mod p)`. (Comtet, Chapter V Supplement, Exercise 11, p. 225, with
`v = 1`.) -/
theorem bell_add_prime_modEq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n + p).bell ≡ n.bell + (n + 1).bell [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  -- the functional `φ` with `φ(xᵐ) = ϖₘ`
  let φ : (ZMod p)[X] →ₗ[ZMod p] ZMod p := lsum fun m ↦ (m.bell : ZMod p) • LinearMap.id
  have hφm (m : ℕ) (a : ZMod p) : φ (monomial m a) = a * m.bell := by
    simp [φ, mul_comm]
  have hφX (m : ℕ) : φ (X ^ m) = m.bell := by
    rw [← monomial_one_right_eq_X_pow, hφm, one_mul]
  -- `φ` is `1` on falling factorials
  have hφd (k : ℕ) : φ (descPochhammer (ZMod p) k) = 1 := by
    rw [descPochhammer_eq_sum_signedStirlingFirst, map_sum]
    simp_rw [C_mul_X_pow_eq_monomial, hφm, bell_eq_sum_stirlingSecond, Nat.cast_sum, mul_sum]
    have h1 (m : ℕ) : ∑ j ∈ range (k + 1),
        (signedStirlingFirst k j : ZMod p) * (Nat.stirlingSecond j m : ZMod p) =
          if k = m then 1 else 0 := by
      have := congrArg (Int.cast : ℤ → ZMod p) (sum_signedStirlingFirst_mul_stirlingSecond k m)
      push_cast at this
      exact this
    have : ∑ m ∈ range (k + 1), ∑ j ∈ range (k + 1),
        (signedStirlingFirst k j : ZMod p) * (Nat.stirlingSecond j m : ZMod p) = 1 := by
      simp [h1]
    rw [← this, sum_comm]
    refine sum_congr rfl fun j hj ↦ ?_
    refine sum_subset (range_subset_range.mpr ?_) fun m _ hm ↦ ?_
    · simpa [Nat.lt_succ_iff] using hj
    · simp only [mem_range, not_lt] at hm
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  -- in characteristic `p`, `x^(p↓) = xᵖ - x`
  have hdp : descPochhammer (ZMod p) p = X ^ p - X := by
    have h1 : 1 < p := hp.one_lt
    rw [← sub_eq_zero]
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id (fun r ↦ ?_) ?_
    · rw [id, eval_sub, eval_sub, eval_pow, eval_X, ZMod.pow_card, sub_self, sub_zero,
        ← ZMod.natCast_zmod_val r, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_zero_iff_lt.mpr (ZMod.val_lt r), Nat.cast_zero]
    · rw [ZMod.card]
      by_cases h0 : descPochhammer (ZMod p) p - (X ^ p - X) = 0
      · rw [h0, natDegree_zero]
        exact hp.pos
      · rw [natDegree_lt_iff_degree_lt h0]
        have hd : (descPochhammer (ZMod p) p).degree = p := by
          rw [degree_eq_natDegree (monic_descPochhammer (ZMod p) p).ne_zero,
            descPochhammer_natDegree]
        calc _ < (descPochhammer (ZMod p) p).degree := degree_sub_lt_left
              (by rw [hd, degree_X_pow_sub_X h1]) (monic_descPochhammer (ZMod p) p).ne_zero
              (by rw [(monic_descPochhammer (ZMod p) p).leadingCoeff,
                (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast h1)).leadingCoeff])
          _ = p := hd
  -- `x^(k↓) xᵖ = x^((k+p)↓) + x^((k+1)↓) + k x^(k↓)`
  have hkey (k : ℕ) : φ (descPochhammer (ZMod p) k * X ^ p) =
      φ (descPochhammer (ZMod p) k) + φ (descPochhammer (ZMod p) k * X) := by
    have hshift : (descPochhammer (ZMod p) p).comp (X - (k : (ZMod p)[X])) = X ^ p - X := by
      rw [hdp, sub_comp, pow_comp, X_comp, ← map_natCast C, sub_pow_char, ← map_pow,
        ZMod.pow_card]
      ring
    have hX : descPochhammer (ZMod p) k * X =
        descPochhammer (ZMod p) (k + 1) + (k : (ZMod p)[X]) * descPochhammer (ZMod p) k := by
      rw [descPochhammer_succ_right]
      ring
    have hp' : descPochhammer (ZMod p) k * X ^ p =
        descPochhammer (ZMod p) (k + p) + descPochhammer (ZMod p) k * X := by
      rw [← descPochhammer_mul, hshift]
      ring
    rw [hp', map_add, hX, map_add, ← nsmul_eq_mul, map_nsmul, hφd, hφd, hφd]
  have hgen : φ (X ^ n * X ^ p) = φ (X ^ n) + φ (X ^ n * X) := by
    rw [X_pow_eq_sum_stirlingSecond_mul_descPochhammer, sum_mul, sum_mul, map_sum, map_sum,
      map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, mul_assoc, ← nsmul_eq_mul, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul,
      map_nsmul, map_nsmul, hkey, smul_add]
  rw [← pow_add, ← pow_succ, hφX, hφX, hφX] at hgen
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, hgen]

end COMB
