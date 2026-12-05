/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Euler.AlternatingList
public import COMB.Euler.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.WellKnown
import COMB.Bernoulli.HigherOrder
import COMB.Euler.Bernoulli

/-!
# Alternating permutations and André's theorem

A permutation `w` of `{0, …, n - 1}` is *alternating* if `w₀ > w₁ < w₂ > ⋯`, that is,
`w (i + 1) < w i` exactly for even `i`. The number `Aₙ` of alternating permutations is the
`n`-th Euler zigzag number (`A₀ = A₁ = 1`). André's theorem identifies its exponential
generating function: `∑ Aₙ xⁿ / n! = sec x + tan x`. Consequently the even-index numbers are the
secant numbers `A_{2n} = (-1)ⁿ E_{2n}` and the odd-index numbers are the tangent numbers
`A_{2n+1} = (-1)ⁿ 2^{2n+2} (2^{2n+2} - 1) B_{2n+2} / (2n + 2)` (synopsis item 14.6, stated with
`2n + 1` in place of `2n - 1` for `n ≥ 1`).

The generating function is stated in product form `(∑ Aₙ Xⁿ / n!) cos X = 1 + sin X` over any
`ℚ`-algebra, with Mathlib's `PowerSeries.cos` and `PowerSeries.sin`.

The proof derives from the recurrence the differential equation `2 Z' = 1 + Z²` for
`Z = ∑ Aₙ Xⁿ / n!`. Over `ℂ`, with `e^{iX}` the rescaled exponential series, the series
`D = Z (i e^{iX} + 1) - (e^{iX} + i)` satisfies `2 D' = c D` for a series `c`, and `D(0) = 0`;
hence `D = 0`, which is equivalent to `Z cos X = 1 + sin X`. The result transfers to `ℚ` by
injectivity of `ℚ → ℂ` and then to any `ℚ`-algebra. The secant and tangent numbers follow by
splitting `Z` into even and odd parts and comparing with the sech generating function of the
Euler numbers and with the values `Eₙ(0)` of the Euler polynomials.

## Main definitions

* `COMB.IsAlternatingPerm w`: `w` is an alternating (down-up) permutation of `Fin n`.
* `COMB.zigzagNumber n`: the number `Aₙ` of alternating permutations of `Fin n`.

## Main results

* `COMB.alternatingListCount_eq_zigzagNumber`: `Aₙ` counts the arrangements of any `n`-element
  linearly ordered set as an alternating list, in either direction.
* `COMB.two_mul_zigzagNumber_succ`: `2 A_{n+1} = ∑_k (n choose k) A_k A_{n-k}` for `n ≥ 1`,
  by splitting at the largest entry (`COMB.alternatingListCount_true_add_false_insert`).
* `COMB.two_mul_derivative_zigzagPowerSeries`: `2 Z' = 1 + Z²`.
* `COMB.zigzagPowerSeries_mul_cos`: André's theorem `(∑ Aₙ Xⁿ / n!) cos X = 1 + sin X`.
* `COMB.zigzagNumber_two_mul`: `A_{2n} = (-1)ⁿ E_{2n}`.
* `COMB.zigzagNumber_two_mul_add_one`: the tangent numbers through Bernoulli numbers.
* `COMB.PowerSeries.two_mul_cos_complex`, `COMB.PowerSeries.two_mul_C_I_mul_sin_complex`: Euler's
  formulas for the cosine and sine series over `ℂ`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., §1.4, p. 32 (definition), and
  Proposition 1.6.1, p. 46.
* L. Comtet, *Advanced Combinatorics*, Chapter 6, Exercise 11, pp. 258–259.
* NIST Digital Library of Mathematical Functions (DLMF), 4.19.5, p. 117, and 24.15.3–24.15.4,
  p. 596.
-/

public section

open Nat Finset

namespace COMB

/-- A permutation `w` of `Fin n` is **alternating** (down-up) if `w₀ > w₁ < w₂ > ⋯`, that is,
for consecutive positions `i` and `i + 1`, `w (i + 1) < w i` holds exactly when `i` is even.
See Stanley, EC1, §1.4, p. 32. -/
def IsAlternatingPerm {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, (j : ℕ) = i + 1 → (w j < w i ↔ Even (i : ℕ))

instance {n : ℕ} : DecidablePred (IsAlternatingPerm (n := n)) := fun w =>
  inferInstanceAs (Decidable (∀ i j : Fin n, (j : ℕ) = i + 1 → (w j < w i ↔ Even (i : ℕ))))

/-- The **Euler zigzag number** `Aₙ`: the number of alternating permutations of `Fin n`. -/
def zigzagNumber (n : ℕ) : ℕ :=
  #{w : Equiv.Perm (Fin n) | IsAlternatingPerm w}

/-- The defining formula of the zigzag numbers: `Aₙ` is the number of alternating
permutations of `n` elements. -/
theorem zigzagNumber_def (n : ℕ) :
    zigzagNumber n = #{w : Equiv.Perm (Fin n) | IsAlternatingPerm w} := by
  rw [zigzagNumber]

/-- Every permutation of `Fin n` with `n ≤ 1` is alternating. -/
theorem isAlternatingPerm_of_le_one {n : ℕ} (hn : n ≤ 1) (w : Equiv.Perm (Fin n)) :
    IsAlternatingPerm w := fun i j h => absurd h (by omega)

/-- `A₀ = 1`: the empty permutation is alternating. -/
@[simp]
theorem zigzagNumber_zero : zigzagNumber 0 = 1 := by
  rw [zigzagNumber_def, filter_true_of_mem fun w _ => isAlternatingPerm_of_le_one (by simp) w]
  rfl

/-- `A₁ = 1`: the unique permutation of one element is alternating. -/
@[simp]
theorem zigzagNumber_one : zigzagNumber 1 = 1 := by
  rw [zigzagNumber_def, filter_true_of_mem fun w _ => isAlternatingPerm_of_le_one le_rfl w]
  rfl

/-- A permutation `w` is alternating iff the list `[w 0, w 1, …]` alternates starting with a
descent. -/
theorem isAlternatingPerm_iff_isAlternatingList_ofFn {n : ℕ} (w : Equiv.Perm (Fin n)) :
    IsAlternatingPerm w ↔ IsAlternatingList false (List.ofFn w) := by
  rw [isAlternatingList_iff_getElem false (List.nodup_ofFn.2 w.injective)]
  simp only [List.length_ofFn, List.getElem_ofFn, iff_true]
  constructor
  · intro h i hi
    exact h ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
  · rintro h ⟨i, hi⟩ ⟨j, hj⟩ (rfl : j = i + 1)
    exact h i hj

/-- The zigzag number `Aₙ` counts the arrangements of `Fin n` as a list alternating starting with
a descent. -/
theorem alternatingListCount_false_univ (n : ℕ) :
    alternatingListCount false (univ : Finset (Fin n)) = zigzagNumber n := by
  rw [zigzagNumber_def, alternatingListCount_def]
  symm
  refine card_bij (fun w _ => List.ofFn w) ?_ ?_ ?_
  · intro w hw
    rw [mem_filter] at hw ⊢
    refine ⟨mem_toFinset_lists.2 ?_, (isAlternatingPerm_iff_isAlternatingList_ofFn w).1 hw.2⟩
    refine (Multiset.Nodup.ext (Multiset.coe_nodup.2 (List.nodup_ofFn.2 w.injective))
      univ.nodup).2 fun x => ?_
    simpa using w.surjective x
  · intro w₁ _ w₂ _ h
    exact Equiv.coe_fn_injective (List.ofFn_injective h)
  · intro l hl
    rw [mem_filter, mem_toFinset_lists] at hl
    have hnd : l.Nodup := Multiset.coe_nodup.1 (hl.1 ▸ univ.nodup)
    have hlen : l.length = n := by
      simpa using congrArg Multiset.card hl.1
    have hinj : Function.Injective fun i : Fin n => l[(i : ℕ)]'(by omega) := fun i j h =>
      Fin.ext ((hnd.getElem_inj_iff).1 h)
    set w := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
    have hw : List.ofFn w = l := List.ext_getElem (by simp [hlen]) fun i _ _ => by simp [w]
    refine ⟨w, ?_, hw⟩
    rw [mem_filter, isAlternatingPerm_iff_isAlternatingList_ofFn, hw]
    exact ⟨mem_univ _, hl.2⟩

/-- The number of arrangements of a finite linearly ordered set `s` as an alternating list, in
either direction, is the zigzag number `A_{#s}`. -/
theorem alternatingListCount_eq_zigzagNumber {α : Type*} [LinearOrder α] (b : Bool)
    (s : Finset α) : alternatingListCount b s = zigzagNumber #s := by
  rw [alternatingListCount_eq_univ_fin]
  cases b
  · exact alternatingListCount_false_univ _
  · rw [← Bool.not_false, alternatingListCount_not_univ_fin]
    exact alternatingListCount_false_univ _

/-- **Recurrence of the zigzag numbers**: for `n ≥ 1`, `2 A_{n+1} = ∑_k (n choose k) A_k A_{n-k}`,
obtained by removing the largest entry of an alternating or reverse-alternating permutation.
See Stanley, EC1, proof of Proposition 1.6.1, p. 46. -/
theorem two_mul_zigzagNumber_succ {n : ℕ} (hn : n ≠ 0) :
    2 * zigzagNumber (n + 1) =
      ∑ k ∈ range (n + 1), n.choose k * zigzagNumber k * zigzagNumber (n - k) := by
  set t := (univ : Finset (Fin (n + 1))).erase (Fin.last n)
  have ht : #t = n := by simp [t]
  have hm : ∀ y ∈ t, y < Fin.last n := fun y hy =>
    Fin.lt_last_iff_ne_last.2 (ne_of_mem_erase hy)
  have key := alternatingListCount_true_add_false_insert hm (card_pos.1 (by omega))
  rw [insert_erase (mem_univ _), alternatingListCount_eq_zigzagNumber,
    alternatingListCount_eq_zigzagNumber, Finset.card_univ, Fintype.card_fin] at key
  rw [two_mul, key]
  calc ∑ S ∈ t.powerset, alternatingListCount true S * alternatingListCount true (t \ S)
      = ∑ S ∈ t.powerset, zigzagNumber #S * zigzagNumber (#t - #S) := by
        refine sum_congr rfl fun S hS => ?_
        rw [alternatingListCount_eq_zigzagNumber, alternatingListCount_eq_zigzagNumber,
          card_sdiff_of_subset (mem_powerset.1 hS)]
    _ = ∑ k ∈ range (#t + 1), (#t).choose k • (zigzagNumber k * zigzagNumber (#t - k)) :=
        sum_powerset_apply_card fun k => zigzagNumber k * zigzagNumber (#t - k)
    _ = _ := by
        rw [ht]
        simp only [smul_eq_mul, mul_assoc]

section PowerSeries

open _root_.PowerSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The exponential generating series `∑ Aₙ Xⁿ / n!` of the zigzag numbers over a `ℚ`-algebra
`R`. -/
noncomputable def zigzagPowerSeries : R⟦X⟧ :=
  mk fun n => algebraMap ℚ R (zigzagNumber n / n !)

/-- The coefficient of `xⁿ` in the exponential generating function of the zigzag numbers
is `Aₙ / n!`. -/
theorem coeff_zigzagPowerSeries (n : ℕ) :
    coeff n (zigzagPowerSeries R) = algebraMap ℚ R (zigzagNumber n / n !) :=
  coeff_mk _ _

/-- The exponential generating function of the zigzag numbers over a `ℚ`-algebra is the
image of the one over `ℚ`. -/
theorem map_zigzagPowerSeries :
    map (algebraMap ℚ R) (zigzagPowerSeries ℚ) = zigzagPowerSeries R := by
  ext n
  simp [coeff_zigzagPowerSeries]

/-- The zigzag series over `ℚ` satisfies `2 Z' = 1 + Z²`. -/
private theorem two_mul_derivative_zigzagPowerSeries_rat :
    2 * d⁄dX (zigzagPowerSeries ℚ) = 1 + zigzagPowerSeries ℚ ^ 2 := by
  ext n
  rw [← map_ofNat (C (R := ℚ)) 2, coeff_C_mul, coeff_derivative, map_add, coeff_one, pow_two,
    coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_zigzagPowerSeries, Algebra.algebraMap_self, RingHom.id_apply]
  rcases n with _ | n
  · norm_num
  have h := two_mul_zigzagNumber_succ n.succ_ne_zero
  have hs : ∑ k ∈ range (n + 1 + 1), (zigzagNumber k / k ! : ℚ) *
      (zigzagNumber (n + 1 - k) / (n + 1 - k)! : ℚ) =
        ((∑ k ∈ range (n + 1 + 1), (n + 1).choose k * zigzagNumber k *
          zigzagNumber (n + 1 - k) : ℕ) : ℚ) / (n + 1)! := by
    rw [cast_sum, sum_div]
    refine sum_congr rfl fun k hk => ?_
    have hc : ((n + 1).choose k : ℚ) * k ! * (n + 1 - k)! = (n + 1)! := by
      exact_mod_cast choose_mul_factorial_mul_factorial (mem_range_succ_iff.1 hk)
    have hC : ((n + 1).choose k : ℚ) ≠ 0 := by
      exact_mod_cast (choose_pos (mem_range_succ_iff.1 hk)).ne'
    rw [← hc]
    push_cast
    field_simp
  rw [ite_eq_right n.succ_ne_zero, zero_add, hs, ← h]
  push_cast
  rw [factorial_succ (n + 1)]
  push_cast
  field_simp

/-- The zigzag series satisfies the differential equation `2 Z' = 1 + Z²`. -/
theorem two_mul_derivative_zigzagPowerSeries :
    2 * d⁄dX (zigzagPowerSeries R) = 1 + zigzagPowerSeries R ^ 2 := by
  have hd : d⁄dX (zigzagPowerSeries R) =
      map (algebraMap ℚ R) (d⁄dX (zigzagPowerSeries ℚ)) := by
    ext n
    simp [coeff_derivative, coeff_zigzagPowerSeries]
  rw [hd, ← map_zigzagPowerSeries R, ← map_ofNat (map (algebraMap ℚ R)) 2, ← map_mul,
    two_mul_derivative_zigzagPowerSeries_rat, map_add, map_one, map_pow]

end PowerSeries

section Complex

open _root_.PowerSeries Complex

/-- A series `D` with `D(0) = 0` solving `2 D' v = D² + c D`, with `v(0) ≠ 0`, vanishes. -/
private theorem eq_zero_of_two_mul_derivative_mul_eq {K : Type*} [Field K] [CharZero K]
    {D v : K⟦X⟧} (c : K) (hv : constantCoeff v ≠ 0) (hD : constantCoeff D = 0)
    (h : 2 * d⁄dX D * v = D ^ 2 + C c * D) : D = 0 := by
  have key (n : ℕ) : ∀ m ≤ n, coeff m D = 0 := by
    induction n with
    | zero =>
      intro m hm
      obtain rfl : m = 0 := by omega
      simpa using hD
    | succ n ih =>
      intro m hm
      rcases (show m ≤ n ∨ m = n + 1 by omega) with hm | rfl
      · exact ih m hm
      have hl : coeff n (2 * d⁄dX D * v) =
          2 * (coeff (n + 1) D * (n + 1)) * constantCoeff v := by
        rw [coeff_mul, sum_eq_single (n, 0)]
        · rw [← map_ofNat (C (R := K)) 2, coeff_C_mul, coeff_derivative,
            coeff_zero_eq_constantCoeff_apply]
        · rintro ⟨i, j⟩ hp hne
          rw [mem_antidiagonal] at hp
          have hi : i < n := by
            by_contra hi
            exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
          rw [← map_ofNat (C (R := K)) 2, coeff_C_mul, coeff_derivative,
            ih (i + 1) (by omega), zero_mul, mul_zero, zero_mul]
        · intro h
          exact absurd (mem_antidiagonal.2 (by simp)) h
      have hr : coeff n (D ^ 2 + C c * D) = 0 := by
        rw [map_add, pow_two, coeff_mul, sum_eq_zero, coeff_C_mul, ih n le_rfl, mul_zero,
          add_zero]
        rintro ⟨i, j⟩ hp
        rw [mem_antidiagonal] at hp
        rw [ih i (by simp only at hp; omega), zero_mul]
      have hc := congrArg (coeff n) h
      rw [hl, hr] at hc
      simpa [hv, Nat.cast_add_one_ne_zero] using hc
  ext m
  simpa using key m m le_rfl

/-- `C I * C I = -1` in `ℂ⟦X⟧`. -/
theorem PowerSeries.C_I_mul_C_I : C I * C I = (-1 : ℂ⟦X⟧) := by
  rw [← map_mul, I_mul_I, map_neg, map_one]

/-- `e^{iX} e^{-iX} = 1`. -/
theorem PowerSeries.rescale_I_exp_mul_rescale_neg_I_exp :
    rescale I (exp ℂ) * rescale (-I) (exp ℂ) = 1 := by
  rw [exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero_apply]
  simp

/-- Euler's formula for the cosine series: `2 cos X = e^{iX} + e^{-iX}`. -/
theorem PowerSeries.two_mul_cos_complex :
    2 * cos ℂ = rescale I (exp ℂ) + rescale (-I) (exp ℂ) := by
  ext n
  rw [← map_ofNat (C (R := ℂ)) 2, coeff_C_mul, map_add, coeff_rescale, coeff_rescale, cos,
    coeff_mk, coeff_exp]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [ite_eq_left ⟨m, rfl⟩, ← two_mul, pow_mul, pow_mul, neg_sq, I_sq,
      show 2 * m / 2 = m by omega]
    simp only [map_div₀, map_pow, map_neg, map_one, map_natCast]
    ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 ⟨m, rfl⟩),
      (show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_pow]
    ring

/-- Euler's formula for the sine series: `2 i sin X = e^{iX} - e^{-iX}`. -/
theorem PowerSeries.two_mul_C_I_mul_sin_complex :
    2 * C I * sin ℂ = rescale I (exp ℂ) - rescale (-I) (exp ℂ) := by
  ext n
  rw [← map_ofNat (C (R := ℂ)) 2, ← map_mul, coeff_C_mul, map_sub, coeff_rescale,
    coeff_rescale, sin, coeff_mk, coeff_exp]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [ite_eq_left ⟨m, rfl⟩, ← two_mul, pow_mul, pow_mul, neg_sq]
    ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 ⟨m, rfl⟩),
      (show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_pow, pow_succ, pow_mul, I_sq,
      show (2 * m + 1) / 2 = m by omega]
    simp only [map_div₀, map_pow, map_neg, map_one, map_natCast]
    ring

/-- The cosine series is even. -/
theorem PowerSeries.rescale_neg_one_cos (R : Type*) [CommRing R] [Algebra ℚ R] :
    rescale (-1) (cos R) = cos R := by
  ext n
  rw [coeff_rescale, cos, coeff_mk]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, one_mul]
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 h), mul_zero]

/-- The sine series is odd. -/
theorem PowerSeries.rescale_neg_one_sin (R : Type*) [CommRing R] [Algebra ℚ R] :
    rescale (-1) (sin R) = -sin R := by
  ext n
  rw [coeff_rescale, sin, map_neg, coeff_mk]
  rcases Nat.even_or_odd n with h | h
  · rw [ite_eq_left h, mul_zero, neg_zero]
  · rw [h.neg_one_pow, neg_one_mul]

/-- André's theorem over `ℂ`. -/
private theorem zigzagPowerSeries_complex_mul_cos :
    zigzagPowerSeries ℂ * cos ℂ = 1 + sin ℂ := by
  set Z := zigzagPowerSeries ℂ
  set Ep := rescale I (exp ℂ)
  set Em := rescale (-I) (exp ℂ)
  have hI := PowerSeries.C_I_mul_C_I
  have hE := PowerSeries.rescale_I_exp_mul_rescale_neg_I_exp
  have hcos := PowerSeries.two_mul_cos_complex
  have hsin := PowerSeries.two_mul_C_I_mul_sin_complex
  have hZ := two_mul_derivative_zigzagPowerSeries ℂ
  have hdE : d⁄dX Ep = C I * Ep := PowerSeries.derivative_rescale_exp ℂ I
  set v := C I * Ep + 1
  set D := Z * v - (Ep + C I)
  have hEp0 : constantCoeff Ep = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
    simp
  have hZ0 : constantCoeff Z = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_zigzagPowerSeries]
    simp
  have hD0 : constantCoeff D = 0 := by
    simp only [D, v, map_sub, map_add, map_mul, hEp0, hZ0, constantCoeff_C, map_one]
    ring
  have hODE : 2 * d⁄dX D * v = D ^ 2 + C (2 * I) * D := by
    have hdD : d⁄dX D = d⁄dX Z * v + Z * (C I * (C I * Ep)) - C I * Ep := by
      simp only [D, v, map_sub, map_add, Derivation.leibniz, smul_eq_mul, hdE, derivative_C,
        Derivation.map_one_eq_zero]
      ring
    rw [hdD, map_mul, map_ofNat]
    linear_combination v ^ 2 * hZ + (1 - Ep ^ 2 + 2 * Z * v * Ep) * hI
  have hv : constantCoeff v ≠ 0 := by
    simp only [v, map_add, map_mul, hEp0, constantCoeff_C, map_one, mul_one]
    intro h
    have := congrArg Complex.re h
    simp at this
  have h1 : Z * v = Ep + C I :=
    sub_eq_zero.1 (eq_zero_of_two_mul_derivative_mul_eq (2 * I) hv hD0 hODE)
  have hu : IsUnit (2 * C I : ℂ⟦X⟧) :=
    isUnit_iff_constantCoeff.2 (by
      rw [map_mul, map_ofNat, constantCoeff_C]
      simp [Complex.I_ne_zero])
  refine hu.mul_left_cancel ?_
  linear_combination (C I * Z) * hcos - hsin + (1 + C I * Em) * h1 +
    (C I - C I * C I * Z) * hE + (Em - Z) * hI

end Complex

/-- **André's theorem**: `(∑ Aₙ Xⁿ / n!) cos X = 1 + sin X`, that is,
`∑ Aₙ Xⁿ / n! = sec X + tan X`, over any `ℚ`-algebra. See Stanley, EC1, Proposition 1.6.1,
p. 46. -/
theorem zigzagPowerSeries_mul_cos (R : Type*) [CommRing R] [Algebra ℚ R] :
    zigzagPowerSeries R * PowerSeries.cos R = 1 + PowerSeries.sin R := by
  have hQ : zigzagPowerSeries ℚ * PowerSeries.cos ℚ = 1 + PowerSeries.sin ℚ := by
    refine PowerSeries.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective ?_
    rw [map_mul, map_add, map_one, map_zigzagPowerSeries, PowerSeries.map_cos,
      PowerSeries.map_sin, zigzagPowerSeries_complex_mul_cos]
  rw [← map_zigzagPowerSeries, ← PowerSeries.map_cos (algebraMap ℚ R),
    ← PowerSeries.map_sin (algebraMap ℚ R), ← map_mul, hQ, map_add, map_one]

/-- **Secant numbers**: `A_{2n} = (-1)ⁿ E_{2n}`. See Comtet, Chapter 6, Exercise 11,
pp. 258–259, and DLMF 4.19.5, p. 117. -/
theorem zigzagNumber_two_mul (n : ℕ) :
    (zigzagNumber (2 * n) : ℤ) = (-1) ^ n * eulerNumber (2 * n) := by
  open _root_.PowerSeries Complex in
  set Z := zigzagPowerSeries ℂ
  set S := eulerNumberPowerSeries ℂ
  have hcosU : IsUnit (cos ℂ) := isUnit_iff_constantCoeff.2 (by
    rw [← coeff_zero_eq_constantCoeff_apply, cos, coeff_mk]
    simp)
  have hZ := zigzagPowerSeries_mul_cos ℂ
  have hZ' : rescale (-1) Z * cos ℂ = 1 - sin ℂ := by
    rw [← PowerSeries.rescale_neg_one_cos, ← map_mul, hZ, map_add, map_one,
      PowerSeries.rescale_neg_one_sin, sub_eq_add_neg]
  have hS : rescale I S * (rescale I (exp ℂ) + rescale (-I) (exp ℂ)) = 2 := by
    have := congrArg (rescale I) (eulerNumberPowerSeries_mul_exp_add_exp_neg ℂ)
    rwa [map_mul, map_add, rescale_rescale, neg_one_mul, map_ofNat] at this
  have key : Z + rescale (-1) Z = C 2 * rescale I S := by
    refine hcosU.mul_right_cancel ?_
    rw [map_ofNat]
    linear_combination hZ + hZ' - hS - rescale I S * PowerSeries.two_mul_cos_complex
  have h := congrArg (coeff (2 * n)) key
  rw [map_add, coeff_rescale, coeff_C_mul, coeff_rescale, coeff_zigzagPowerSeries,
    coeff_eulerNumberPowerSeries, pow_mul, pow_mul, neg_one_sq, one_pow, one_mul, I_sq] at h
  have h' : algebraMap ℚ ℂ (zigzagNumber (2 * n) / (2 * n)!) =
      algebraMap ℚ ℂ ((-1) ^ n * (eulerNumber (2 * n) / (2 * n)!)) := by
    rw [map_mul, map_pow, map_neg, map_one]
    linear_combination h / 2
  have h'' := (algebraMap ℚ ℂ).injective h'
  have hf : ((2 * n)! : ℚ) ≠ 0 := by exact_mod_cast (factorial_pos _).ne'
  field_simp at h''
  exact_mod_cast h''

/-- **Tangent numbers**: `A_{2n+1} = (-1)ⁿ 2^{2n+2} (2^{2n+2} - 1) B_{2n+2} / (2n + 2)`, with the
Bernoulli numbers `Bₙ`. See DLMF 24.15.4, p. 596, and Comtet, Chapter 6, Exercise 11,
pp. 258–259. -/
theorem zigzagNumber_two_mul_add_one (n : ℕ) :
    (zigzagNumber (2 * n + 1) : ℚ) =
      (-1) ^ n * 2 ^ (2 * n + 2) * (2 ^ (2 * n + 2) - 1) * bernoulli (2 * n + 2) /
        (2 * n + 2) := by
  open _root_.PowerSeries Complex in
  set Z := zigzagPowerSeries ℂ
  set Ep := rescale I (exp ℂ)
  set Em := rescale (-I) (exp ℂ)
  set G := mk fun m => Polynomial.aeval (0 : ℂ) ((1 / m ! : ℚ) • Polynomial.euler m)
  set G2 := rescale (2 * I) G
  have hcosU : IsUnit (cos ℂ) := isUnit_iff_constantCoeff.2 (by
    rw [← coeff_zero_eq_constantCoeff_apply, cos, coeff_mk]
    simp)
  have hu : IsUnit (2 * C I : ℂ⟦X⟧) :=
    isUnit_iff_constantCoeff.2 (by
      rw [map_mul, map_ofNat, constantCoeff_C]
      simp [Complex.I_ne_zero])
  have hZ := zigzagPowerSeries_mul_cos ℂ
  have hZ' : rescale (-1) Z * cos ℂ = 1 - sin ℂ := by
    rw [← PowerSeries.rescale_neg_one_cos, ← map_mul, hZ, map_add, map_one,
      PowerSeries.rescale_neg_one_sin, sub_eq_add_neg]
  have hG2 : G2 * (Ep * Ep + 1) = 2 := by
    have hEE : rescale (2 * I) (exp ℂ) = Ep * Ep := by rw [exp_mul_exp_eq_exp_add, ← two_mul]
    have := congrArg (rescale (2 * I)) (Polynomial.euler_generating_function (0 : ℂ))
    rwa [rescale_zero_apply, constantCoeff_exp, map_one, mul_one, map_mul, map_add, map_one,
      map_ofNat, hEE] at this
  have hT : -(C I) * (1 - G2) * cos ℂ = sin ℂ := by
    refine hu.mul_left_cancel ?_
    linear_combination (-(C I * C I) * (1 - G2)) * PowerSeries.two_mul_cos_complex -
      ((1 - G2) * (Ep + Em)) * PowerSeries.C_I_mul_C_I - PowerSeries.two_mul_C_I_mul_sin_complex +
      (G2 * Ep) * PowerSeries.rescale_I_exp_mul_rescale_neg_I_exp - Em * hG2
  have key : Z - rescale (-1) Z = C 2 * (-(C I) * (1 - G2)) := by
    refine hcosU.mul_right_cancel ?_
    rw [map_ofNat]
    linear_combination hZ - hZ' - 2 * hT
  have h := congrArg (coeff (2 * n + 1)) key
  rw [map_sub, coeff_rescale, coeff_C_mul, ← map_neg, coeff_C_mul, map_sub, coeff_one,
    ite_eq_right (by omega), zero_sub, coeff_rescale, coeff_mk, coeff_zigzagPowerSeries,
    map_smul, Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
    Algebra.smul_def,
    pow_succ (-1 : ℂ), pow_mul, neg_one_sq, one_pow, one_mul, mul_pow, pow_succ I, pow_mul I,
    I_sq] at h
  have h' : algebraMap ℚ ℂ (zigzagNumber (2 * n + 1) / (2 * n + 1)!) =
      algebraMap ℚ ℂ ((-1) ^ (n + 1) * 2 ^ (2 * n + 1) * (1 / (2 * n + 1)!) *
        (Polynomial.euler (2 * n + 1)).eval 0) := by
    simp only [map_mul, map_pow, map_neg, map_one, map_ofNat]
    linear_combination h / 2 + (2 ^ (2 * n + 1) * (-1) ^ n * algebraMap ℚ ℂ (1 / (2 * n + 1)!) *
      algebraMap ℚ ℂ ((Polynomial.euler (2 * n + 1)).eval 0)) * I_mul_I
  have h'' := (algebraMap ℚ ℂ).injective h'
  rw [Polynomial.euler_eval_zero] at h''
  have hf : ((2 * n + 1)! : ℚ) ≠ 0 := by exact_mod_cast (factorial_pos _).ne'
  field_simp at h''
  push_cast at h''
  rw [eq_div_iff (by positivity)]
  linear_combination h''

end COMB
