/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.Hypergeometric.ShiftRatio

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Sister Celine's theorem: proper hypergeometric terms satisfy `k`-free recurrences

Let `F` be a proper hypergeometric term with nonzero polynomial factor. For a box
`0 ≤ i ≤ I`, `0 ≤ j ≤ J`, the shift ratios `F(n + j, k + i) / F(n, k)` have a common denominator
`D(n, k)`, with numerators `Q_{ij}(n, k)` whose degree in `k` is at most `deg_k P + 2 (α J + β I)`,
where `α` and `β` are the sums of the absolute values of the coefficients of `n` and of `k` in the
factorial arguments. For `I = 2α + 1` and `J = deg_k P + 2β (2α + 1)` the number `(I + 1)(J + 1)`
of numerators exceeds the dimension `deg_k P + 2(αJ + βI) + 1` of the space of polynomials in `k`
over `K[n]` that contains them, so the numerators are linearly dependent over `K[n]`. A dependence
relation is a nonzero operator `∑_{i, j} c_{ij}(n) N^j K^i` that annihilates `F`.

Bivariate polynomials are viewed as polynomials in `k` with coefficients in `K[n]` through
`COMB.ProperHypergeometricTerm.toPolyInK`.

## Main results

* `COMB.ProperHypergeometricTerm.shiftRatio_mul_celineDen`: the common denominator of the shift
  ratios over a box.
* `COMB.ProperHypergeometricTerm.natDegree_toPolyInK_celineNum_le`: the degree bound for the
  numerators.
* `COMB.ProperHypergeometricTerm.exists_annihilator`: Sister Celine's theorem, the existence of a
  nonzero annihilating operator with polynomial coefficients.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, Theorem 4.4.1, p. 65, and Section 4.3
  (Fasenmyer's method).
-/

public section

open Finset MvPolynomial

namespace COMB

namespace ProperHypergeometricTerm

variable {K : Type*} [Field K]

set_option hygiene false in
/-- The field of rational functions in `n = X 0` and `k = X 1`. -/
local notation "𝔽" => FractionRing (MvPolynomial (Fin 2) K)

/-! ### Bivariate polynomials as polynomials in `k` over `K[n]` -/

/-- A bivariate polynomial in `n = X 0`, `k = X 1` as a polynomial in `k` whose coefficients are
polynomials in `n`. -/
noncomputable def toPolyInK : MvPolynomial (Fin 2) K →ₐ[K] Polynomial (Polynomial K) :=
  aeval ![Polynomial.C (Polynomial.X : Polynomial K), Polynomial.X]

/-- The defining equation of `toPolyInK`. -/
theorem toPolyInK_def :
    toPolyInK (K := K) = aeval ![Polynomial.C (Polynomial.X : Polynomial K), Polynomial.X] := by
  rw [toPolyInK]

/-- `toPolyInK` sends `n` to the constant polynomial `n`. -/
@[simp]
theorem toPolyInK_X_zero :
    toPolyInK (X 0 : MvPolynomial (Fin 2) K) = Polynomial.C Polynomial.X := by
  simp [toPolyInK_def]

/-- `toPolyInK` sends `k` to the variable. -/
@[simp]
theorem toPolyInK_X_one : toPolyInK (X 1 : MvPolynomial (Fin 2) K) = Polynomial.X := by
  simp [toPolyInK_def]

/-- `toPolyInK` on constants. -/
@[simp]
theorem toPolyInK_C (a : K) :
    toPolyInK (C a : MvPolynomial (Fin 2) K) = Polynomial.C (Polynomial.C a) := by
  simp [toPolyInK_def]

/-- The inverse of `toPolyInK`. -/
noncomputable def ofPolyInK : Polynomial (Polynomial K) →+* MvPolynomial (Fin 2) K :=
  Polynomial.eval₂RingHom (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)).toRingHom (X 1)

/-- `ofPolyInK` is a left inverse of `toPolyInK`. -/
theorem ofPolyInK_toPolyInK (p : MvPolynomial (Fin 2) K) : ofPolyInK (toPolyInK p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [ofPolyInK]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    fin_cases i <;> simp [ofPolyInK]

/-- `toPolyInK` is injective. -/
theorem toPolyInK_injective : Function.Injective (toPolyInK (K := K)) :=
  Function.LeftInverse.injective ofPolyInK_toPolyInK

/-- A polynomial in `n` becomes a constant polynomial in `k`. -/
@[simp]
theorem toPolyInK_aeval_X_zero (g : Polynomial K) :
    toPolyInK (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) g) = Polynomial.C g := by
  rw [← Polynomial.aeval_algHom_apply, toPolyInK_X_zero, ← Polynomial.algebraMap_eq,
    Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply, Polynomial.algebraMap_eq]

/-- The shift `n ↦ n + s`, `k ↦ k + t` on polynomials in `k` over `K[n]`. -/
noncomputable def shiftPolyInK (s t : ℕ) :
    Polynomial (Polynomial K) →+* Polynomial (Polynomial K) :=
  (Polynomial.compRingHom (Polynomial.X + Polynomial.C (Polynomial.C (t : K)))).comp
    (Polynomial.mapRingHom (Polynomial.compRingHom (Polynomial.X + Polynomial.C (s : K))))

/-- `toPolyInK` intertwines the shifts. -/
theorem toPolyInK_shift (s t : ℕ) (p : MvPolynomial (Fin 2) K) :
    toPolyInK (shift s t p) = shiftPolyInK s t (toPolyInK p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shiftPolyInK]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul]
    fin_cases i <;> simp [shiftPolyInK]

/-- Shifts do not increase the degree in `k`. -/
theorem natDegree_toPolyInK_shift_le (s t : ℕ) (p : MvPolynomial (Fin 2) K) :
    (toPolyInK (shift s t p)).natDegree ≤ (toPolyInK p).natDegree := by
  rw [toPolyInK_shift, shiftPolyInK, RingHom.comp_apply, Polynomial.coe_compRingHom_apply,
    Polynomial.coe_mapRingHom]
  refine Polynomial.natDegree_comp_le.trans ?_
  rw [Polynomial.natDegree_X_add_C, mul_one]
  exact Polynomial.natDegree_map_le

/-- An affine form `a n + b k + c + e` has degree at most one in `k`. -/
theorem natDegree_toPolyInK_linearForm_add_C_le (abc : ℤ × ℤ × K) (e : K) :
    (toPolyInK (linearForm abc + C e)).natDegree ≤ 1 := by
  have h : toPolyInK (linearForm abc + C e) =
      Polynomial.C ((abc.2.1 : ℤ) : Polynomial K) * Polynomial.X +
        Polynomial.C (((abc.1 : ℤ) : Polynomial K) * Polynomial.X +
          Polynomial.C (abc.2.2 + e)) := by
    simp only [linearForm_def, map_add, toPolyInK_X_zero, toPolyInK_X_one, toPolyInK_C,
      zsmul_eq_mul, map_intCast, map_mul]
    ring
  rw [h]
  exact Polynomial.natDegree_linear_le

/-! ### Rising factorials of bivariate polynomials -/

/-- Ring homomorphisms commute with the evaluation of rising factorials. -/
theorem map_ascPochhammer_eval {R S : Type*} [CommRing R] [CommRing S] {Φ : Type*}
    [FunLike Φ R S] [RingHomClass Φ R S] (φ : Φ) (N : ℕ) (x : R) :
    φ ((ascPochhammer R N).eval x) = (ascPochhammer S N).eval (φ x) := by
  induction N with
  | zero => simp
  | succ N ih => simp [ascPochhammer_succ_eval, ih]

/-- The rising factorial `x (x + 1) ⋯ (x + N - 1)` of a bivariate polynomial `x`. -/
noncomputable def ascEval (x : MvPolynomial (Fin 2) K) (N : ℕ) : MvPolynomial (Fin 2) K :=
  (ascPochhammer _ N).eval x

/-- The defining equation of `ascEval`. -/
theorem ascEval_def (x : MvPolynomial (Fin 2) K) (N : ℕ) :
    ascEval x N = (ascPochhammer _ N).eval x := by
  rw [ascEval]

/-- The rising factorial `x (x + 1) ⋯ (x + N - 1)` is the factorial ratio
`(x - 1 + N)! / (x - 1)!`. -/
theorem algebraMap_ascEval (x : MvPolynomial (Fin 2) K) (N : ℕ) :
    algebraMap _ 𝔽 (ascEval x N) = factorialRatio (algebraMap _ 𝔽 x - 1) N := by
  rw [ascEval_def, map_ascPochhammer_eval, factorialRatio_natCast, sub_add_cancel]

/-- The degree bound `deg_k (x)_N ≤ N` for `x` of degree at most one in `k`. -/
theorem natDegree_toPolyInK_ascEval_le {x : MvPolynomial (Fin 2) K}
    (hx : (toPolyInK x).natDegree ≤ 1) (N : ℕ) : (toPolyInK (ascEval x N)).natDegree ≤ N := by
  rw [ascEval_def, map_ascPochhammer_eval]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ascPochhammer_succ_eval]
    refine Polynomial.natDegree_mul_le.trans (add_le_add ih ?_)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le hx ?_)
    simp

/-- The degree bound for a product over a list. -/
theorem natDegree_toPolyInK_list_prod_le {ι : Type*} (l : List ι)
    (f : ι → MvPolynomial (Fin 2) K) (d : ι → ℕ) (h : ∀ a ∈ l, (toPolyInK (f a)).natDegree ≤ d a) :
    (toPolyInK (l.map f).prod).natDegree ≤ (l.map d).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, List.map_cons, List.sum_cons]
    exact Polynomial.natDegree_mul_le.trans (add_le_add (h a (by simp))
      (ih fun b hb ↦ h b (by simp [hb])))

/-! ### The common denominator over a box -/

/-- The bound `|a| J + |b| I` for the shift `a j + b i` of a factorial argument `a n + b k + c`
over the box `0 ≤ i ≤ I`, `0 ≤ j ≤ J`. -/
def boxBound (I J : ℕ) (abc : ℤ × ℤ × K) : ℕ :=
  abc.1.natAbs * J + abc.2.1.natAbs * I

omit [Field K] in
/-- The defining equation of `boxBound`. -/
theorem boxBound_def (I J : ℕ) (abc : ℤ × ℤ × K) :
    boxBound I J abc = abc.1.natAbs * J + abc.2.1.natAbs * I := by
  rw [boxBound]

omit [Field K] in
/-- `|a j + b i| ≤ |a| J + |b| I` on the box. -/
theorem abs_shift_le_boxBound {I J i j : ℕ} (hi : i ≤ I) (hj : j ≤ J) (abc : ℤ × ℤ × K) :
    -(boxBound I J abc : ℤ) ≤ abc.1 * j + abc.2.1 * i ∧
      abc.1 * j + abc.2.1 * i ≤ boxBound I J abc := by
  have hi' : (i : ℤ) ≤ I := by exact_mod_cast hi
  have hj' : (j : ℤ) ≤ J := by exact_mod_cast hj
  have h1 := le_abs_self abc.1
  have h2 := neg_abs_le abc.1
  have h3 := le_abs_self abc.2.1
  have h4 := neg_abs_le abc.2.1
  have h5 := abs_nonneg abc.1
  have h6 := abs_nonneg abc.2.1
  have h7 : (0 : ℤ) ≤ i := by positivity
  have h8 : (0 : ℤ) ≤ j := by positivity
  rw [boxBound_def]
  push_cast
  constructor <;> nlinarith

/-- The common denominator `D = P ∏ᵢ (ℓᵢ - Bᵢ + 1)_{Bᵢ} ∏ᵢ (mᵢ + 1)_{Bᵢ}` of the shift ratios over
the box `0 ≤ i ≤ I`, `0 ≤ j ≤ J`, where `Bᵢ = |aᵢ| J + |bᵢ| I`. -/
noncomputable def celineDen (F : ProperHypergeometricTerm K) (I J : ℕ) :
    MvPolynomial (Fin 2) K :=
  F.poly *
    (F.num.map fun abc ↦ ascEval (linearForm abc + C (1 - (boxBound I J abc : K)))
      (boxBound I J abc)).prod *
    (F.den.map fun abc ↦ ascEval (linearForm abc + C 1) (boxBound I J abc)).prod

/-- The numerator `Q_{ij} = D F(n + j, k + i) / F(n, k)` over the box. -/
noncomputable def celineNum (F : ProperHypergeometricTerm K) (I J i j : ℕ) :
    MvPolynomial (Fin 2) K :=
  shift j i F.poly *
    (F.num.map fun abc ↦ ascEval (linearForm abc + C (1 - (boxBound I J abc : K)))
      ((boxBound I J abc : ℤ) + (abc.1 * j + abc.2.1 * i)).toNat).prod *
    (F.den.map fun abc ↦ ascEval (linearForm abc + C (((abc.1 * j + abc.2.1 * i : ℤ) : K) + 1))
      ((boxBound I J abc : ℤ) - (abc.1 * j + abc.2.1 * i)).toNat).prod *
    C (F.base ^ i)

/-- The numerator factorial identity
`((ℓ + δ)! / ℓ!) · (ℓ - B + 1)_B = (ℓ - B + 1)_{B + δ}` for `|δ| ≤ B`. -/
theorem factorialRatio_mul_ascEval_num [CharZero K] {I J i j : ℕ} (hi : i ≤ I) (hj : j ≤ J)
    (abc : ℤ × ℤ × K) :
    factorialRatio (algebraMap _ 𝔽 (linearForm abc)) (abc.1 * j + abc.2.1 * i) *
        algebraMap _ 𝔽 (ascEval (linearForm abc + C (1 - (boxBound I J abc : K)))
          (boxBound I J abc)) =
      algebraMap _ 𝔽 (ascEval (linearForm abc + C (1 - (boxBound I J abc : K)))
        ((boxBound I J abc : ℤ) + (abc.1 * j + abc.2.1 * i)).toNat) := by
  obtain ⟨hlo, -⟩ := abs_shift_le_boxBound hi hj abc
  have hx : algebraMap _ 𝔽 (linearForm abc + C (1 - (boxBound I J abc : K))) - 1 =
      algebraMap _ 𝔽 (linearForm abc) + ((-(boxBound I J abc : ℤ) : ℤ) : 𝔽) := by
    simp only [map_add, map_sub, map_one, map_natCast]
    push_cast
    ring
  rw [algebraMap_ascEval, algebraMap_ascEval, hx, Int.toNat_of_nonneg (by omega)]
  by_cases hab : abc.1 = 0 ∧ abc.2.1 = 0
  · simp [hab, boxBound_def]
  have hnz := algebraMap_linearForm_add_intCast_ne_zero abc hab
  have h := factorialRatio_add
    (algebraMap _ 𝔽 (linearForm abc) + ((-(boxBound I J abc : ℤ) : ℤ) : 𝔽)) (fun m ↦ by
      have := hnz (-(boxBound I J abc : ℤ) + m)
      push_cast at this ⊢
      rwa [add_assoc]) (boxBound I J abc : ℤ) (abc.1 * j + abc.2.1 * i)
  rw [h, mul_comm]
  congr 2
  push_cast
  ring

/-- The denominator factorial identity
`((m + δ)! / m!) · (m + δ + 1)_{B - δ} = (m + 1)_B` for `|δ| ≤ B`. -/
theorem factorialRatio_mul_ascEval_den [CharZero K] {I J i j : ℕ} (hi : i ≤ I) (hj : j ≤ J)
    (abc : ℤ × ℤ × K) :
    factorialRatio (algebraMap _ 𝔽 (linearForm abc)) (abc.1 * j + abc.2.1 * i) *
        algebraMap _ 𝔽 (ascEval (linearForm abc + C (((abc.1 * j + abc.2.1 * i : ℤ) : K) + 1))
          ((boxBound I J abc : ℤ) - (abc.1 * j + abc.2.1 * i)).toNat) =
      algebraMap _ 𝔽 (ascEval (linearForm abc + C 1) (boxBound I J abc)) := by
  obtain ⟨-, hhi⟩ := abs_shift_le_boxBound hi hj abc
  have hx : algebraMap _ 𝔽 (linearForm abc + C (((abc.1 * j + abc.2.1 * i : ℤ) : K) + 1)) - 1 =
      algebraMap _ 𝔽 (linearForm abc) + ((abc.1 * j + abc.2.1 * i : ℤ) : 𝔽) := by
    simp only [map_add, map_one, map_intCast]
    ring
  have hx1 : algebraMap _ 𝔽 (linearForm abc + C 1) - 1 = algebraMap _ 𝔽 (linearForm abc) := by
    simp
  rw [algebraMap_ascEval, algebraMap_ascEval, hx, hx1, Int.toNat_of_nonneg (by omega)]
  by_cases hab : abc.1 = 0 ∧ abc.2.1 = 0
  · simp [hab, boxBound_def]
  have h := factorialRatio_add _ (algebraMap_linearForm_add_intCast_ne_zero abc hab)
    (abc.1 * j + abc.2.1 * i) ((boxBound I J abc : ℤ) - (abc.1 * j + abc.2.1 * i))
  rw [add_sub_cancel] at h
  exact h.symm

/-- The rising factorials in the common denominator do not vanish. -/
theorem ascEval_boxBound_ne_zero [CharZero K] (I J : ℕ) (abc : ℤ × ℤ × K) (e : ℤ) :
    ascEval (linearForm abc + C ((e : K) + 1)) (boxBound I J abc) ≠ 0 := by
  intro h0
  have h1 := congrArg (algebraMap _ 𝔽) h0
  rw [algebraMap_ascEval, map_zero] at h1
  by_cases hab : abc.1 = 0 ∧ abc.2.1 = 0
  · simp [hab, boxBound_def] at h1
  refine factorialRatio_ne_zero _ (fun m ↦ ?_) _ h1
  have := algebraMap_linearForm_add_intCast_ne_zero abc hab (e + m)
  simp only [map_add, map_one, map_intCast]
  push_cast at this
  convert this using 1
  ring

/-- The common denominator does not vanish. -/
theorem celineDen_ne_zero [CharZero K] (F : ProperHypergeometricTerm K) (hF : F.poly ≠ 0)
    (I J : ℕ) : celineDen F I J ≠ 0 := by
  rw [celineDen]
  refine mul_ne_zero (mul_ne_zero hF (List.prod_ne_zero fun h ↦ ?_)) (List.prod_ne_zero fun h ↦ ?_)
  · obtain ⟨abc, -, habc⟩ := List.mem_map.1 h
    refine ascEval_boxBound_ne_zero I J abc (-(boxBound I J abc : ℤ)) ?_
    rw [← habc]
    push_cast
    ring_nf
  · obtain ⟨abc, -, habc⟩ := List.mem_map.1 h
    refine ascEval_boxBound_ne_zero I J abc 0 ?_
    rw [← habc]
    simp

/-- **Common denominator** of the shift ratios over the box `0 ≤ i ≤ I`, `0 ≤ j ≤ J`:
`F(n + j, k + i) / F(n, k) · D = Q_{ij}`. -/
theorem shiftRatio_mul_celineDen [CharZero K] (F : ProperHypergeometricTerm K) (hF : F.poly ≠ 0)
    {I J i j : ℕ} (hi : i ≤ I) (hj : j ≤ J) :
    F.shiftRatio j i * algebraMap _ 𝔽 (celineDen F I J) =
      algebraMap _ 𝔽 (celineNum F I J i j) := by
  have hP : algebraMap _ 𝔽 F.poly ≠ 0 := by
    rwa [Ne, (IsFractionRing.injective _ 𝔽).eq_iff' (map_zero _)]
  have hN := congrArg List.prod (List.map_congr_left (l := F.num) fun abc _ ↦
    factorialRatio_mul_ascEval_num (K := K) hi hj abc)
  have hD := congrArg List.prod (List.map_congr_left (l := F.den) fun abc _ ↦
    factorialRatio_mul_ascEval_den (K := K) hi hj abc)
  rw [List.prod_map_mul] at hN hD
  have hDne := prod_factorialRatio_linearForm_ne_zero F.den j i
  rw [shiftRatio_def, celineDen, celineNum]
  simp only [map_mul, map_list_prod, List.map_map, Function.comp_def] at hN hD ⊢
  rw [← hN, ← hD, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, map_pow]
  field_simp

/-- **Degree bound** for the numerators over the box:
`deg_k Q_{ij} ≤ deg_k P + 2 ∑ᵢ Bᵢ`. -/
theorem natDegree_toPolyInK_celineNum_le (F : ProperHypergeometricTerm K) {I J i j : ℕ}
    (hi : i ≤ I) (hj : j ≤ J) :
    (toPolyInK (celineNum F I J i j)).natDegree ≤ (toPolyInK F.poly).natDegree +
      2 * ((F.num.map (boxBound I J)).sum + (F.den.map (boxBound I J)).sum) := by
  rw [celineNum, map_mul, map_mul, map_mul, toPolyInK_C]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, add_zero, mul_add, ← add_assoc]
  refine Polynomial.natDegree_mul_le.trans (add_le_add (Polynomial.natDegree_mul_le.trans
    (add_le_add (natDegree_toPolyInK_shift_le _ _ _) ?_)) ?_)
  · rw [← List.sum_map_mul_left]
    refine natDegree_toPolyInK_list_prod_le _ _ _ fun abc _ ↦ ?_
    refine (natDegree_toPolyInK_ascEval_le (natDegree_toPolyInK_linearForm_add_C_le _ _) _).trans ?_
    have := abs_shift_le_boxBound hi hj abc
    omega
  · rw [← List.sum_map_mul_left]
    refine natDegree_toPolyInK_list_prod_le _ _ _ fun abc _ ↦ ?_
    refine (natDegree_toPolyInK_ascEval_le (natDegree_toPolyInK_linearForm_add_C_le _ _) _).trans ?_
    have := abs_shift_le_boxBound hi hj abc
    omega

/-- **Sister Celine's theorem** (existence of a `k`-free recurrence). Over a field of
characteristic zero, a proper hypergeometric term `F` with nonzero polynomial factor is annihilated
by a nonzero operator with polynomial coefficients: there are `I, J` and polynomials `c_{ij}(n)`,
not all zero, such that `∑_{i ≤ I, j ≤ J} c_{ij}(n) F(n + j, k + i) / F(n, k) = 0`.
See Petkovšek–Wilf–Zeilberger, Theorem 4.4.1, p. 65. -/
theorem exists_annihilator [CharZero K] (F : ProperHypergeometricTerm K) (hF : F.poly ≠ 0) :
    ∃ (I J : ℕ) (c : ℕ → ℕ → Polynomial K), (∃ i ≤ I, ∃ j ≤ J, c i j ≠ 0) ∧
      ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1), polyInN (c i j) * F.shiftRatio j i = 0 := by
  set dP := (toPolyInK F.poly).natDegree
  set α := (F.num.map fun abc ↦ abc.1.natAbs).sum + (F.den.map fun abc ↦ abc.1.natAbs).sum
  set β := (F.num.map fun abc ↦ abc.2.1.natAbs).sum + (F.den.map fun abc ↦ abc.2.1.natAbs).sum
  obtain ⟨I, hI⟩ : ∃ I, I = 2 * α + 1 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = dP + 2 * β * (2 * α + 1) := ⟨_, rfl⟩
  set M := dP + 2 * ((F.num.map (boxBound I J)).sum + (F.den.map (boxBound I J)).sum)
  have hM : M = dP + 2 * (α * J + β * I) := by
    simp only [M, α, β, show boxBound I J = fun abc : ℤ × ℤ × K ↦
      abc.1.natAbs * J + abc.2.1.natAbs * I from funext (boxBound_def I J), List.sum_map_add,
      List.sum_map_mul_right]
    ring
  have hcard : M + 1 < (I + 1) * (J + 1) := by
    rw [hM, hI, hJ]
    nlinarith [Nat.zero_le (α * β), Nat.zero_le dP]
  have hmem (ij : Fin (I + 1) × Fin (J + 1)) :
      toPolyInK (celineNum F I J ij.1 ij.2) ∈ Polynomial.degreeLT (Polynomial K) (M + 1) := by
    rw [Polynomial.mem_degreeLT]
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    exact_mod_cast Nat.lt_succ_of_le (natDegree_toPolyInK_celineNum_le F (Nat.lt_succ_iff.1 ij.1.2)
      (Nat.lt_succ_iff.1 ij.2.2))
  set v : Fin (I + 1) × Fin (J + 1) → (Fin (M + 1) → Polynomial K) := fun ij ↦
    Polynomial.degreeLTEquiv (Polynomial K) (M + 1) ⟨_, hmem ij⟩
  have hnli : ¬LinearIndependent (Polynomial K) v := fun hli ↦ by
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_fin, Module.finrank_fin_fun] at this
    omega
  obtain ⟨g, hg, ij₀, hij₀⟩ := Fintype.not_linearIndependent_iff.1 hnli
  have hrel : ∑ ij, Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (g ij) *
      celineNum F I J ij.1 ij.2 = 0 := by
    apply toPolyInK_injective
    rw [map_sum, map_zero]
    have := congrArg (fun w ↦ ((Polynomial.degreeLTEquiv (Polynomial K) (M + 1)).symm w :
      Polynomial (Polynomial K))) hg
    simpa [v, map_sum, Polynomial.smul_eq_C_mul] using this
  refine ⟨I, J, fun i j ↦ if h : i < I + 1 ∧ j < J + 1 then g (⟨i, h.1⟩, ⟨j, h.2⟩) else 0,
    ⟨ij₀.1, Nat.lt_succ_iff.1 ij₀.1.2, ij₀.2, Nat.lt_succ_iff.1 ij₀.2.2, by
      simp only
      rw [dite_eq_left ⟨ij₀.1.2, ij₀.2.2⟩]
      exact hij₀⟩, ?_⟩
  have hD := celineDen_ne_zero F hF I J
  have hD' : algebraMap _ 𝔽 (celineDen F I J) ≠ 0 := by
    rwa [Ne, (IsFractionRing.injective _ 𝔽).eq_iff' (map_zero _)]
  rw [sum_range, ← mul_left_inj' hD', zero_mul]
  simp only [sum_range, sum_mul]
  rw [← Fintype.sum_prod_type']
  calc ∑ ij : Fin (I + 1) × Fin (J + 1), polyInN (if h : (ij.1 : ℕ) < I + 1 ∧ (ij.2 : ℕ) < J + 1
        then g (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else 0) * F.shiftRatio ij.2 ij.1 *
          algebraMap _ 𝔽 (celineDen F I J)
      = ∑ ij : Fin (I + 1) × Fin (J + 1), algebraMap _ 𝔽
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (g ij) * celineNum F I J ij.1 ij.2) := by
        refine sum_congr rfl fun ij _ ↦ ?_
        rw [dite_eq_left ⟨ij.1.2, ij.2.2⟩, mul_assoc, shiftRatio_mul_celineDen F hF
          (Nat.lt_succ_iff.1 ij.1.2) (Nat.lt_succ_iff.1 ij.2.2), map_mul, polyInN_def]
    _ = 0 := by rw [← map_sum, hrel, map_zero]

end ProperHypergeometricTerm

end COMB
