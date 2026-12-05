/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.LagrangeInversion.General
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Fuss–Catalan numbers

For `s ≥ 1` the Fuss–Catalan numbers `C⁽ˢ⁾ₙ = C(sn, n)/((s - 1)n + 1)` are the coefficients of the
unique power series `Cₛ` with `Cₛ = 1 + X Cₛˢ`; for `s = 2` they are the Catalan numbers. Over a
field of characteristic zero, the powers `Cₛʳ` for arbitrary `r` have the coefficients
`[Xⁿ] Cₛʳ = (r/n) C(sn + r - 1, n - 1)` for `n ≥ 1`. The number of `s`-ary trees with `n`
internal vertices is `C⁽ˢ⁾ₙ`.

## Main definitions

* `COMB.fussCatalan s n`: the Fuss–Catalan number `C(sn, n)/((s - 1)n + 1)`.
* `COMB.fussCatalanSeries R s`: the series `∑ C⁽ˢ⁾ₙ Xⁿ`.
* `COMB.SAryTree s`: `s`-ary trees, in which every internal vertex has `s` ordered children.

## Main results

* `COMB.mul_fussCatalan`: `((s - 1)n + 1) C⁽ˢ⁾ₙ = C(sn, n)`.
* `COMB.fussCatalanSeries_eq`, `COMB.eq_fussCatalanSeries`: `Cₛ = 1 + X Cₛˢ`, uniquely.
* `COMB.coeff_fussCatalanSeries_rpow`: `[Xⁿ] Cₛʳ = (r/n) C(sn + r - 1, n - 1)`, with
  `COMB.coeff_fussCatalanSeries_rpow_of_ne_zero` giving `r/(sn + r) C(sn + r, n)` when
  `sn + r ≠ 0`.
* `COMB.SAryTree.natCard_numInternal_eq`: there are `C⁽ˢ⁾ₙ` `s`-ary trees with `n` internal
  vertices.

Here `Cₛʳ` is `(1 + X)ʳ` (Mathlib's `PowerSeries.binomialSeries`) evaluated at `Cₛ - 1`.

## References

* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed., (5.59)–(5.60),
  pp. 200–201, and (7.67)–(7.69), p. 362.
* R. P. Stanley, *Catalan Numbers*, Problem A14(a)–(b), p. 108.
-/

public section

open PowerSeries

namespace COMB

/-- The Fuss–Catalan number `C⁽ˢ⁾ₙ = C(sn, n)/((s - 1)n + 1)`. For `s = 2` it is the Catalan
number `Cₙ`. -/
def fussCatalan (s n : ℕ) : ℕ :=
  (s * n).choose n / ((s - 1) * n + 1)

/-- The defining identity of the Fuss–Catalan numbers: `((s - 1)n + 1) C⁽ˢ⁾ₙ = C(sn, n)` for
`s ≥ 1`. -/
theorem mul_fussCatalan {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    ((s - 1) * n + 1) * fussCatalan s n = (s * n).choose n := by
  refine Nat.mul_div_cancel' ?_
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rcases n with _ | k
  · simp
  rw [Nat.add_sub_cancel]
  have h1 := Nat.choose_succ_right_eq ((t + 1) * (k + 1)) k
  have h2 : (t + 1) * (k + 1) - k = t * (k + 1) + 1 := by
    rw [add_mul, one_mul]
    omega
  rw [h2] at h1
  have h3 : ((t + 1) * (k + 1)).choose (k + 1) * (t * (k + 1) + 1) =
      ((t + 1) * (k + 1)).choose (k + 1) +
        t * (((t + 1) * (k + 1)).choose k * (t * (k + 1) + 1)) := by
    rw [← h1]
    ring
  have hd : t * (k + 1) + 1 ∣ ((t + 1) * (k + 1)).choose (k + 1) +
      t * (((t + 1) * (k + 1)).choose k * (t * (k + 1) + 1)) := by
    rw [← h3]
    exact dvd_mul_left _ _
  exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) t)).mp hd

/-- The Fuss–Catalan numbers as a quotient by `n`: `C⁽ˢ⁾ₙ₊₁ (n + 1) = C(s(n + 1), n)` for
`s ≥ 1`. -/
theorem fussCatalan_succ_mul {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    fussCatalan s (k + 1) * (k + 1) = (s * (k + 1)).choose k := by
  have h1 := Nat.choose_succ_right_eq (s * (k + 1)) k
  have h2 : s * (k + 1) - k = (s - 1) * (k + 1) + 1 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
    rw [Nat.add_sub_cancel, add_mul, one_mul]
    omega
  rw [h2, ← mul_fussCatalan hs] at h1
  refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos ((s - 1) * (k + 1))) ?_
  rw [← mul_assoc, h1, mul_comm]

/-- The Fuss–Catalan numbers for `s = 2` are the Catalan numbers. -/
theorem fussCatalan_two (n : ℕ) : fussCatalan 2 n = catalan n := by
  rw [fussCatalan, catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
  simp

/-- The Fuss–Catalan series `Cₛ = ∑ C⁽ˢ⁾ₙ Xⁿ` over a commutative ring `R`. -/
noncomputable def fussCatalanSeries (R : Type*) [CommRing R] (s : ℕ) : R⟦X⟧ :=
  mk fun n ↦ (fussCatalan s n : R)

/-- The coefficients of the Fuss–Catalan series. -/
theorem coeff_fussCatalanSeries (R : Type*) [CommRing R] (s n : ℕ) :
    coeff n (fussCatalanSeries R s) = fussCatalan s n :=
  coeff_mk _ _

variable {R : Type*} [CommRing R]

/-- The coefficients of `(1 + X)ᴺ` are binomial coefficients. -/
theorem PowerSeries.coeff_one_add_X_pow (N k : ℕ) :
    coeff k ((1 + X : R⟦X⟧) ^ N) = N.choose k := by
  have h : (1 + X : R⟦X⟧) ^ N = (((1 + Polynomial.X) ^ N : Polynomial R) : R⟦X⟧) := by
    simp
  rw [h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- Over the integers, `Cₛ - 1` is the solution of `f = X (1 + f)ˢ`. -/
theorem fussCatalanSeries_int_eq {s : ℕ} (hs : 1 ≤ s) :
    fussCatalanSeries ℤ s = 1 + PowerSeries.lagrangeSolution ((1 + X) ^ s) := by
  ext n
  rcases n with _ | k
  · simp [coeff_fussCatalanSeries, fussCatalan]
  have h := PowerSeries.natCast_mul_coeff_pow_of_eq_X_mul_subst
    (PowerSeries.constantCoeff_lagrangeSolution ((1 + X : ℤ⟦X⟧) ^ s))
    (PowerSeries.lagrangeSolution_eq _) le_rfl (Nat.le_add_left 1 k)
  rw [pow_one, ← pow_mul, PowerSeries.coeff_one_add_X_pow, Nat.add_sub_cancel, Nat.cast_one,
    one_mul, ← fussCatalan_succ_mul hs, Nat.cast_mul, mul_comm] at h
  simp only [map_add, coeff_one, Nat.add_one_ne_zero, ↓reduceIte, zero_add]
  rw [coeff_fussCatalanSeries]
  exact (mul_right_cancel₀ (by positivity) h).symm

/-- Substituting `f` with `f(0) = 0` into `(1 + X)ˢ` gives `(1 + f)ˢ`. -/
theorem subst_one_add_X_pow {f : R⟦X⟧} (hf : constantCoeff f = 0) (s : ℕ) :
    ((1 + X : R⟦X⟧) ^ s).subst f = (1 + f) ^ s := by
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  rw [← coe_substAlgHom hsf, map_pow, map_add, map_one, substAlgHom_X]

/-- For `s ≥ 1`, `Cₛ - 1` is the solution of `f = X (1 + f)ˢ` over every commutative ring. -/
theorem fussCatalanSeries_eq_one_add {s : ℕ} (hs : 1 ≤ s) :
    fussCatalanSeries R s = 1 + PowerSeries.lagrangeSolution ((1 + X) ^ s) := by
  have h := congrArg (map (Int.castRingHom R)) (fussCatalanSeries_int_eq hs)
  rw [map_add, map_one, PowerSeries.map_lagrangeSolution, map_pow, map_add, map_one,
    map_X] at h
  rw [← h]
  ext n
  simp [coeff_fussCatalanSeries]

/-- **Functional equation of the Fuss–Catalan series** (Graham–Knuth–Patashnik, (5.59), p. 200).
For `s ≥ 1`, `Cₛ = 1 + X Cₛˢ`. -/
theorem fussCatalanSeries_eq {s : ℕ} (hs : 1 ≤ s) :
    fussCatalanSeries R s = 1 + X * fussCatalanSeries R s ^ s := by
  rw [fussCatalanSeries_eq_one_add hs]
  conv_lhs => rw [PowerSeries.lagrangeSolution_eq]
  rw [subst_one_add_X_pow (PowerSeries.constantCoeff_lagrangeSolution _)]

/-- **Uniqueness of the Fuss–Catalan series.** Over a commutative ring, for `s ≥ 1`, the
Fuss–Catalan series is the only power series `C` with `C = 1 + X Cˢ`. -/
theorem eq_fussCatalanSeries {s : ℕ} (hs : 1 ≤ s) {C : R⟦X⟧} (hC : C = 1 + X * C ^ s) :
    C = fussCatalanSeries R s := by
  have h0 : constantCoeff C = 1 := by
    rw [hC]
    simp
  have hf : constantCoeff (C - 1) = 0 := by simp [h0]
  rw [fussCatalanSeries_eq_one_add hs, ← PowerSeries.eq_lagrangeSolution hf, add_sub_cancel]
  rw [subst_one_add_X_pow hf, add_sub_cancel]
  nth_rewrite 1 [hC]
  ring

variable {K : Type*} [Field K] [CharZero K]

/-- The absorption identity `(m + 1) C(r, m + 1) = r C(r - 1, m)` for generalized binomial
coefficients. -/
theorem succ_mul_choose_succ (r : K) (m : ℕ) :
    (m + 1 : K) * Ring.choose r (m + 1) = r * Ring.choose (r - 1) m := by
  have h := Ring.choose_smul_choose r (n := m + 1) (k := 1) (by omega)
  rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.add_sub_cancel,
    Nat.cast_one] at h
  rw [← h]
  push_cast
  ring

/-- The derivative of `(1 + X)ʳ` is `r (1 + X)ʳ⁻¹`. -/
theorem derivative_binomialSeries (r : K) :
    d⁄dX (binomialSeries K r) = C r * binomialSeries K (r - 1) := by
  ext m
  rw [coeff_derivative, coeff_C_mul, binomialSeries_coeff, binomialSeries_coeff, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, mul_comm, ← succ_mul_choose_succ]

/-- The constant coefficient of every power `Cₛʳ` is `1`. -/
theorem constantCoeff_fussCatalanSeries_rpow (s : ℕ) (r : K) :
    constantCoeff ((binomialSeries K r).subst (fussCatalanSeries K s - 1)) = 1 := by
  have hf : constantCoeff (fussCatalanSeries K s - 1) = 0 := by
    rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_fussCatalanSeries]
    simp [fussCatalan]
  have h : constantCoeff ((binomialSeries K r).subst (fussCatalanSeries K s - 1)) =
      constantCoeff (binomialSeries K r) :=
    constantCoeff_subst_of_constantCoeff_zero hf _
  rw [h, binomialSeries_constantCoeff]

/-- **Coefficients of powers of the Fuss–Catalan series** (Graham–Knuth–Patashnik, (5.60),
p. 201). Over a field of characteristic zero, for `s ≥ 1`, every `r` and every `n ≥ 1`,
`[Xⁿ] Cₛʳ = (r/n) C(sn + r - 1, n - 1)`, where `Cₛʳ = (1 + X)ʳ` evaluated at `Cₛ - 1`. -/
theorem coeff_fussCatalanSeries_rpow {s : ℕ} (hs : 1 ≤ s) (r : K) {n : ℕ} (hn : 1 ≤ n) :
    coeff n ((binomialSeries K r).subst (fussCatalanSeries K s - 1)) =
      r / n * Ring.choose ((s * n : ℕ) + r - 1) (n - 1) := by
  rw [fussCatalanSeries_eq_one_add hs, add_sub_cancel_left,
    PowerSeries.coeff_subst_of_eq_X_mul_subst (PowerSeries.constantCoeff_lagrangeSolution _)
      (PowerSeries.lagrangeSolution_eq _) _ hn, derivative_binomialSeries, ← pow_mul,
    ← binomialSeries_nat (R := K), mul_assoc, ← binomialSeries_add, coeff_C_mul,
    binomialSeries_coeff, smul_eq_mul, mul_one, Rat.smul_def]
  push_cast
  rw [show r - 1 + (s : K) * n = s * n + r - 1 by ring]
  ring

/-- **Coefficients of powers of the Fuss–Catalan series, second form**
(Graham–Knuth–Patashnik, (5.60), p. 201). Over a field of characteristic zero, for `s ≥ 1`,
`n ≥ 1` and `sn + r ≠ 0`, `[Xⁿ] Cₛʳ = r/(sn + r) C(sn + r, n)`. -/
theorem coeff_fussCatalanSeries_rpow_of_ne_zero {s : ℕ} (hs : 1 ≤ s) (r : K) {n : ℕ}
    (hn : 1 ≤ n) (hr : (s * n : ℕ) + r ≠ 0) :
    coeff n ((binomialSeries K r).subst (fussCatalanSeries K s - 1)) =
      r / ((s * n : ℕ) + r) * Ring.choose ((s * n : ℕ) + r) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [coeff_fussCatalanSeries_rpow hs r hn, Nat.add_sub_cancel]
  have h := succ_mul_choose_succ (((s * (m + 1) : ℕ) : K) + r) m
  have hm : (m + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hC : Ring.choose (((s * (m + 1) : ℕ) : K) + r) (m + 1) =
      (((s * (m + 1) : ℕ) : K) + r) * Ring.choose (((s * (m + 1) : ℕ) : K) + r - 1) m /
        (m + 1) := by
    rw [eq_div_iff hm, mul_comm, h]
  rw [hC, Nat.cast_add, Nat.cast_one]
  field_simp

/-- An `s`-ary tree: either a leaf, or an internal vertex with `s` ordered subtrees. -/
inductive SAryTree (s : ℕ) : Type
  | leaf : SAryTree s
  | node : (Fin s → SAryTree s) → SAryTree s

namespace SAryTree

/-- The number of internal vertices of an `s`-ary tree. -/
def numInternal {s : ℕ} : SAryTree s → ℕ
  | leaf => 0
  | node c => (∑ i, numInternal (c i)) + 1

/-- The number of internal vertices of a leaf is `0`. -/
theorem numInternal_leaf {s : ℕ} : (leaf : SAryTree s).numInternal = 0 := by
  simp [numInternal]

/-- The number of internal vertices of `node c` is one more than the total over its subtrees. -/
theorem numInternal_node {s : ℕ} (c : Fin s → SAryTree s) :
    (node c).numInternal = (∑ i, (c i).numInternal) + 1 := by
  simp [numInternal]

/-- An `s`-ary tree with `n + 1` internal vertices is a node whose `s` subtrees have `n`
internal vertices in total. -/
def succNumInternalEquiv (s n : ℕ) :
    {t : SAryTree s // t.numInternal = n + 1} ≃
      {c : Fin s → SAryTree s // ∑ i, (c i).numInternal = n} where
  toFun t := match t with
    | ⟨leaf, h⟩ => absurd h (by rw [numInternal_leaf]; omega)
    | ⟨node c, h⟩ => ⟨c, by rw [numInternal_node] at h; omega⟩
  invFun c := ⟨node c.1, by rw [numInternal_node, c.2]⟩
  left_inv := by
    rintro ⟨_ | c, h⟩
    · rw [numInternal_leaf] at h
      omega
    · rfl
  right_inv _ := rfl

/-- The `s`-tuples of subtrees whose numbers of internal vertices are the entries of `l`. -/
def fiberEquiv (s n : ℕ) (l : {l : Fin s → ℕ // l ∈ Finset.univ.piAntidiag n}) :
    {x : {c : Fin s → SAryTree s // ∑ i, (c i).numInternal = n} //
        (⟨fun i ↦ (x.1 i).numInternal, by simpa using x.2⟩ :
          {l : Fin s → ℕ // l ∈ Finset.univ.piAntidiag n}) = l} ≃
      ∀ i, {t : SAryTree s // t.numInternal = l.1 i} where
  toFun x i := ⟨x.1.1 i, congrFun (congrArg Subtype.val x.2) i⟩
  invFun q := ⟨⟨fun i ↦ (q i).1, by
      have hl := (Finset.mem_piAntidiag.mp l.2).1
      simp only [(q _).2]
      exact hl⟩, Subtype.ext (funext fun i ↦ (q i).2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An entry of a tuple with sum `n` is at most `n`. -/
theorem le_of_mem_piAntidiag {s n : ℕ} {l : Fin s → ℕ} (hl : l ∈ Finset.univ.piAntidiag n)
    (i : Fin s) : l i ≤ n := by
  rw [← (Finset.mem_piAntidiag.mp hl).1]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The map sending an `s`-tuple of subtrees to the tuple of their numbers of internal
vertices. -/
def numInternalTuple (s n : ℕ) (x : {c : Fin s → SAryTree s // ∑ i, (c i).numInternal = n}) :
    {l : Fin s → ℕ // l ∈ Finset.univ.piAntidiag n} :=
  ⟨fun i ↦ (x.1 i).numInternal, by simpa using x.2⟩

/-- `s`-tuples of subtrees with `n` internal vertices in total, sorted by the numbers of
internal vertices of the subtrees. -/
def succNumInternalEquivSigma (s n : ℕ) :
    {t : SAryTree s // t.numInternal = n + 1} ≃
      Σ l : {l : Fin s → ℕ // l ∈ Finset.univ.piAntidiag n},
        ∀ i, {t : SAryTree s // t.numInternal = l.1 i} :=
  (succNumInternalEquiv s n).trans <| (Equiv.sigmaFiberEquiv (numInternalTuple s n)).symm.trans <|
    Equiv.sigmaCongrRight (fiberEquiv s n)

/-- Finitely many `s`-ary trees have a given number of internal vertices. -/
theorem finite_numInternal (s n : ℕ) : Finite {t : SAryTree s // t.numInternal = n} := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | m
  · refine @Finite.of_subsingleton _ ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
    cases a with
    | node c => rw [numInternal_node] at ha; omega
    | leaf => cases b with
      | leaf => rfl
      | node c => rw [numInternal_node] at hb; omega
  · have : ∀ l : {l : Fin s → ℕ // l ∈ Finset.univ.piAntidiag m},
        ∀ i, Finite {t : SAryTree s // t.numInternal = l.1 i} := fun l i ↦
      ih _ (Nat.lt_succ_of_le (le_of_mem_piAntidiag l.2 i))
    exact Finite.of_equiv _ (succNumInternalEquivSigma s m).symm

/-- The numbers `aₙ` of `s`-ary trees with `n` internal vertices satisfy
`aₙ₊₁ = ∑_{l₁ + ⋯ + lₛ = n} ∏ᵢ a_{lᵢ}`. -/
theorem natCard_succ (s n : ℕ) :
    Nat.card {t : SAryTree s // t.numInternal = n + 1} =
      ∑ l ∈ Finset.univ.piAntidiag n,
        ∏ i : Fin s, Nat.card {t : SAryTree s // t.numInternal = l i} := by
  have := finite_numInternal s
  rw [Nat.card_congr (succNumInternalEquivSigma s n), Nat.card_sigma,
    ← Finset.sum_coe_sort (Finset.univ.piAntidiag n)]
  exact Finset.sum_congr rfl fun l _ ↦ Nat.card_pi

/-- There is exactly one `s`-ary tree without internal vertices, the leaf. -/
theorem natCard_zero (s : ℕ) : Nat.card {t : SAryTree s // t.numInternal = 0} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨leaf, numInternal_leaf⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  cases a with
  | leaf => rfl
  | node c => rw [numInternal_node] at ha; omega

/-- **Counting `s`-ary trees** (Graham–Knuth–Patashnik, (7.67), p. 362; Stanley, *Catalan
Numbers*, Problem A14(a)–(b), p. 108). For `s ≥ 1` there are
`C⁽ˢ⁾ₙ = C(sn, n)/((s - 1)n + 1)` `s`-ary trees with `n` internal vertices. -/
theorem natCard_numInternal_eq {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    Nat.card {t : SAryTree s // t.numInternal = n} = fussCatalan s n := by
  set G : ℤ⟦X⟧ := mk fun n ↦ (Nat.card {t : SAryTree s // t.numInternal = n} : ℤ) with hG
  suffices h : G = fussCatalanSeries ℤ s by
    have := congrArg (coeff n) h
    rw [hG, coeff_mk, coeff_fussCatalanSeries] at this
    exact_mod_cast this
  refine eq_fussCatalanSeries hs (PowerSeries.ext fun m ↦ ?_)
  rcases m with _ | m
  · simp [hG, natCard_zero]
  simp only [map_add, coeff_one, Nat.add_one_ne_zero, ↓reduceIte, zero_add, coeff_succ_X_mul]
  rw [← Fin.prod_const, coeff_prod, hG, coeff_mk, natCard_succ, Nat.cast_sum]
  symm
  refine Finset.sum_equiv Finsupp.equivFunOnFinite (fun l ↦ ?_) fun l _ ↦ ?_
  · simp
  · simp

end SAryTree

end COMB
