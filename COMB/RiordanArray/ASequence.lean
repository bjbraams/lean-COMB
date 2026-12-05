/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.RiordanArray.Basic

/-!
# The A- and Z-sequences of a Riordan array

Let `R` be a commutative ring. A lower triangular matrix `(d_{n,k})` with invertible diagonal is
a proper Riordan array if and only if it has an *A-sequence*: a sequence `(aⱼ)` with `a₀ ≠ 0`
such that every entry outside column `0` is a fixed linear combination of entries of the previous
row, `d_{n+1,k+1} = ∑ⱼ aⱼ d_{n,k+j}` (Rogers). A proper Riordan array `(d, h)` also has a unique
*Z-sequence* `(zⱼ)`, with `d_{n+1,0} = ∑ⱼ zⱼ d_{n,j}`. With `A = ∑ aⱼ tʲ` and `Z = ∑ zⱼ tʲ`,
`h = t A(h)` and `d = d(0) / (1 - t Z(h))`. This is synopsis item 12.3.

## Main results

* `COMB.riordanArray_succ_succ`: if `h = t A(h)` then
  `d_{n+1,k+1} = ∑ⱼ aⱼ d_{n,k+j}` for the Riordan array `(d, h)`.
* `COMB.exists_toArray_eq_iff_exists_aSequence`: Rogers' characterization of proper Riordan
  arrays by A-sequences.
* `COMB.RiordanGroup.h_eq_X_mul_subst_of_aSequence`: an A-sequence of `(d, h)` satisfies
  `h = t A(h)`.
* `COMB.RiordanGroup.existsUnique_zSequence`: existence and uniqueness of the Z-sequence.
* `COMB.RiordanGroup.d_mul_one_sub_X_mul_subst_of_zSequence`: `d (1 - t Z(h)) = d(0)`.

## References

* L. W. Shapiro, R. Sprugnoli, P. Barry, G.-S. Cheon, T.-X. He, D. Merlini, W. Wang,
  *The Riordan Group and Applications*, Springer, 2022, Section 4.1: Theorem 4.1, p. 70,
  (4.1.2), p. 71, Theorem 4.4, p. 74, and Theorem 4.5, p. 75.
-/

public section

open PowerSeries Finset

namespace COMB

variable {R : Type*} [CommRing R]

/-- **A-sequence recurrence.** If `h = t A(h)` with `A = ∑ aⱼ tʲ`, then the Riordan array
`(d, h)` satisfies `d_{n+1,k+1} = ∑ⱼ aⱼ d_{n,k+j}`, the sum being over `j ≤ n`. Shapiro et al.,
Theorem 4.1, p. 70. -/
theorem riordanArray_succ_succ (d A : R⟦X⟧) {h : R⟦X⟧} (hh : constantCoeff h = 0)
    (hA : h = X * A.subst h) (n k : ℕ) :
    riordanArray d h (n + 1) (k + 1) =
      ∑ j ∈ range (n + 1), coeff j A * riordanArray d h n (k + j) := by
  have key := sum_riordanArray_mul_coeff (d * h ^ k) A hh n
  have e : d * h ^ (k + 1) = X * (d * h ^ k * A.subst h) := by
    rw [pow_succ]
    nth_rw 2 [hA]
    ring
  rw [riordanArray_def, e, coeff_succ_X_mul, ← key]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [riordanArray_def, riordanArray_def, mul_assoc, ← pow_add, mul_comm]

namespace PowerSeries

/-- If `h(0) = 0` and the linear coefficient of `h` is a unit, there is a power series `A` with
`h = t A(h)`, namely `A = t / h̄` with `h̄` the compositional inverse of `h`. Its constant
coefficient is a unit. -/
theorem exists_eq_X_mul_subst {h : R⟦X⟧} (hh : constantCoeff h = 0)
    (hh₁ : IsUnit (coeff 1 h)) :
    ∃ A : R⟦X⟧, IsUnit (constantCoeff A) ∧ h = X * A.subst h := by
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr (constantCoeff_substInvOfIsUnit h hh₁)
  have hu0 : IsUnit (constantCoeff u) := by
    have h1 := coeff_one_substInvOfIsUnit h hh₁
    rw [hu, coeff_one_X_mul] at h1
    rw [h1]
    exact Units.isUnit _
  have hs : HasSubst h := HasSubst.of_constantCoeff_zero' hh
  set B := invOfUnit u hu0.unit
  have huB : u * B = 1 := mul_invOfUnit u hu0.unit hu0.unit_spec.symm
  refine ⟨B, ?_, ?_⟩
  · exact IsUnit.of_mul_eq_one_right _ (by rw [← map_mul, huB, map_one])
  · have hgh : (h.substInvOfIsUnit hh₁).subst h = X := subst_substInvOfIsUnit_left h hh hh₁
    rw [hu, subst_mul hs, subst_X hs] at hgh
    calc h = h * (u.subst h * B.subst h) := by rw [subst_mul_subst_eq_one hh huB, mul_one]
      _ = (h * u.subst h) * B.subst h := by ring
      _ = _ := by rw [hgh]

end PowerSeries

/-- **Rogers' theorem.** Over a nontrivial commutative ring, a lower triangular matrix `M` with
invertible diagonal is the matrix of a proper Riordan array if and only if it has an
A-sequence: a sequence `(aⱼ)` with `a₀ ≠ 0` and `M_{n+1,k+1} = ∑ⱼ aⱼ M_{n,k+j}` for all
`n, k ≥ 0`. Shapiro et al., Theorem 4.1, p. 70. -/
theorem exists_toArray_eq_iff_exists_aSequence [Nontrivial R] (M : ℕ → ℕ → R)
    (hlow : ∀ n k, n < k → M n k = 0) (hdiag : ∀ n, IsUnit (M n n)) :
    (∃ x : RiordanGroup R, x.toArray = M) ↔
      ∃ a : ℕ → R, a 0 ≠ 0 ∧
        ∀ n k, M (n + 1) (k + 1) = ∑ j ∈ range (n + 1), a j * M n (k + j) := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨A, hA0, hA⟩ :=
      PowerSeries.exists_eq_X_mul_subst x.constantCoeff_h x.isUnit_coeff_one_h
    refine ⟨fun j ↦ coeff j A, by simpa using hA0.ne_zero, fun n k ↦ ?_⟩
    rw [RiordanGroup.toArray_def]
    exact riordanArray_succ_succ x.d A x.constantCoeff_h hA n k
  · rintro ⟨a, -, ha⟩
    have ha0u : IsUnit (a 0) := by
      have h11 : M 1 1 = a 0 * M 0 0 := by simpa using ha 0 0
      exact isUnit_of_mul_isUnit_left (h11 ▸ hdiag 1)
    set A : R⟦X⟧ := mk a
    have hA0 : IsUnit (constantCoeff A) := by simpa [A] using ha0u
    -- `h` is the compositional inverse of `P = t / A`.
    set B := invOfUnit A hA0.unit
    have hAB : A * B = 1 := mul_invOfUnit A hA0.unit hA0.unit_spec.symm
    have hB0 : IsUnit (constantCoeff B) :=
      IsUnit.of_mul_eq_one_right _ (by rw [← map_mul, hAB, map_one])
    set P : R⟦X⟧ := X * B
    have hP0 : constantCoeff P = 0 := by simp [P]
    have hP1 : IsUnit (coeff 1 P) := by rwa [PowerSeries.coeff_one_X_mul]
    set h := P.substInvOfIsUnit hP1
    have hh : constantCoeff h = 0 := constantCoeff_substInvOfIsUnit P hP1
    have hs : HasSubst h := HasSubst.of_constantCoeff_zero' hh
    have hPh : P.subst h = X := subst_substInvOfIsUnit_right P hP0 hP1
    rw [subst_mul hs, subst_X hs] at hPh
    have hhA : h = X * A.subst h :=
      calc h = h * (A.subst h * B.subst h) := by
            rw [PowerSeries.subst_mul_subst_eq_one hh hAB, mul_one]
        _ = (h * B.subst h) * A.subst h := by ring
        _ = X * A.subst h := by rw [hPh]
    have hh1 : IsUnit (coeff 1 h) := by
      rwa [hhA, PowerSeries.coeff_one_X_mul, PowerSeries.constantCoeff_subst_eq hh]
    set d : R⟦X⟧ := mk fun n ↦ M n 0
    have hd : IsUnit (constantCoeff d) := by simpa [d] using hdiag 0
    refine ⟨RiordanGroup.mk' d h hd hh hh1, ?_⟩
    ext n k
    rw [RiordanGroup.toArray_def, RiordanGroup.d_mk', RiordanGroup.h_mk']
    induction n generalizing k with
    | zero =>
      rcases k with _ | k
      · simp [d]
      · rw [riordanArray_eq_zero_of_lt d hh (Nat.succ_pos k), hlow 0 (k + 1) (Nat.succ_pos k)]
    | succ n ih =>
      rcases k with _ | k
      · simp [d]
      · rw [riordanArray_succ_succ d A hh hhA, ha]
        exact sum_congr rfl fun j _ ↦ by rw [ih, coeff_mk]

namespace RiordanGroup

/-- An A-sequence of a proper Riordan array `(d, h)` determines `h` by `h = t A(h)`, where
`A = ∑ aⱼ tʲ`. Shapiro et al., (4.1.2), p. 71. -/
theorem h_eq_X_mul_subst_of_aSequence (x : RiordanGroup R) (a : ℕ → R)
    (ha : ∀ n k, x.toArray (n + 1) (k + 1) = ∑ j ∈ range (n + 1), a j * x.toArray n (k + j)) :
    x.h = X * (mk a).subst x.h := by
  have hkey : x.d * x.h = x.d * (X * (mk a).subst x.h) := by
    ext n
    rcases n with _ | n
    · simp [coeff_zero_eq_constantCoeff_apply]
    · rw [mul_left_comm, coeff_succ_X_mul, ← sum_riordanArray_mul_coeff _ _ x.constantCoeff_h]
      have := ha n 0
      simp only [toArray_def, riordanArray_def, zero_add, pow_one] at this
      rw [this]
      exact sum_congr rfl fun j _ ↦ by rw [coeff_mk, mul_comm, riordanArray_def]
  exact x.isUnit_d.mul_left_cancel hkey

/-- The Z-sequence relation `d_{n+1,0} = ∑ⱼ zⱼ d_{n,j}` is equivalent to the identity
`d Z(h) = (d - d(0)) / t` of power series, written as `t d Z(h) = d - d(0)`. -/
theorem zSequence_iff (x : RiordanGroup R) (z : ℕ → R) :
    (∀ n, x.toArray (n + 1) 0 = ∑ j ∈ range (n + 1), z j * x.toArray n j) ↔
      X * (x.d * (mk z).subst x.h) = x.d - C (constantCoeff x.d) := by
  constructor
  · intro hz
    ext n
    rcases n with _ | n
    · simp [coeff_zero_eq_constantCoeff_apply]
    · rw [coeff_succ_X_mul, ← sum_riordanArray_mul_coeff _ _ x.constantCoeff_h, map_sub,
        coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h n.succ_ne_zero), sub_zero]
      have := hz n
      simp only [toArray_def, riordanArray_zero_right] at this
      rw [this]
      exact sum_congr rfl fun j _ ↦ by rw [coeff_mk, mul_comm]
  · intro hz n
    have := congrArg (coeff (n + 1)) hz
    rw [coeff_succ_X_mul, ← sum_riordanArray_mul_coeff _ _ x.constantCoeff_h, map_sub,
      coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h n.succ_ne_zero), sub_zero] at this
    simp only [toArray_def, riordanArray_zero_right]
    rw [← this]
    exact sum_congr rfl fun j _ ↦ by rw [coeff_mk, mul_comm]

/-- **Z-sequence.** A proper Riordan array `(d, h)` has a unique sequence `(zⱼ)` with
`d_{n+1,0} = ∑ⱼ zⱼ d_{n,j}` for all `n`. Shapiro et al., Theorem 4.4, p. 74. -/
theorem existsUnique_zSequence (x : RiordanGroup R) :
    ∃! z : ℕ → R, ∀ n, x.toArray (n + 1) 0 = ∑ j ∈ range (n + 1), z j * x.toArray n j := by
  simp_rw [zSequence_iff]
  have hxx : x⁻¹.h.subst x.h = X := by rw [← h_mul, mul_inv_cancel, h_one]
  have hxx' : x.h.subst x⁻¹.h = X := by rw [← h_mul, inv_mul_cancel, h_one]
  set w : R⟦X⟧ := (mk fun n ↦ coeff (n + 1) x.d) * (x.left⁻¹ : R⟦X⟧ˣ)
  have hw : X * (x.d * w) = x.d - C (constantCoeff x.d) := by
    rw [sub_const_eq_X_mul_shift]
    simp only [w, d_def]
    rw [mul_left_comm (x.left : R⟦X⟧), Units.mul_inv, mul_one]
  have hZ : (mk fun j ↦ coeff j (w.subst x⁻¹.h)) = w.subst x⁻¹.h := by
    ext j
    rw [coeff_mk]
  refine ⟨fun j ↦ coeff j (w.subst x⁻¹.h), ?_, fun z hz ↦ ?_⟩
  · simp only
    rw [hZ, subst_comp_subst_apply x⁻¹.hasSubst_h x.hasSubst_h, hxx, X_subst, hw]
  · have h1 : (mk z).subst x.h = w := by
      apply x.isUnit_d.mul_left_cancel
      ext n
      have := congrArg (coeff (n + 1)) (hz.trans hw.symm)
      rwa [coeff_succ_X_mul, coeff_succ_X_mul] at this
    funext j
    have := congrArg (fun F : R⟦X⟧ ↦ coeff j (F.subst x⁻¹.h)) h1
    rw [subst_comp_subst_apply x.hasSubst_h x⁻¹.hasSubst_h, hxx', X_subst, coeff_mk] at this
    exact this

/-- The Z-sequence determines `d` by `d = d(0) / (1 - t Z(h))`, written as
`d (1 - t Z(h)) = d(0)`, where `Z = ∑ zⱼ tʲ`. Shapiro et al., Theorem 4.5, p. 75. -/
theorem d_mul_one_sub_X_mul_subst_of_zSequence (x : RiordanGroup R) (z : ℕ → R)
    (hz : ∀ n, x.toArray (n + 1) 0 = ∑ j ∈ range (n + 1), z j * x.toArray n j) :
    x.d * (1 - X * (mk z).subst x.h) = C (constantCoeff x.d) := by
  have := (zSequence_iff x z).mp hz
  rw [mul_sub, mul_one, mul_left_comm, this]
  ring

end RiordanGroup

end COMB
