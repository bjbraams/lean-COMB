/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic

/-!
# Riordan arrays and the Riordan group

Let `R` be a commutative ring. For power series `d` and `h` over `R` with `h(0) = 0`, the
*Riordan array* `(d, h)` is the infinite lower triangular matrix with entries
`d_{n,k} = [tⁿ] d(t) h(t)ᵏ`. It is *proper* when `d(0)` and `h'(0)` are units. This file proves
the fundamental theorem of Riordan arrays (synopsis item 12.1) and constructs the Riordan group
(synopsis item 12.2).

The proper Riordan arrays form a group under matrix multiplication with the product law
`(d, h) (e, g) = (d · e(h), g(h))`. We realize this group as the semidirect product
`R⟦X⟧ˣ ⋊ (FormalCoordinate R)ᵐᵒᵖ`, in which the opposite of TauCeti's group of formal
coordinates under composition acts on the units of `R⟦X⟧` by substitution, and we prove that the
map to arrays is injective and turns the group law into the product of lower triangular
matrices.

Throughout, `A.subst h` is Mathlib's substitution `A(h)` of `h` into `A`.

## Main definitions

* `COMB.riordanArray d h`: the array with entries `[tⁿ] d hᵏ`.
* `COMB.RiordanGroup R`: the group of proper Riordan arrays over `R`, with the accessors
  `COMB.RiordanGroup.d`, `COMB.RiordanGroup.h` and the constructor `COMB.RiordanGroup.mk'`.
* `COMB.RiordanGroup.toArray`: the matrix of a proper Riordan array.
* `COMB.RiordanGroup.appellSubgroup`, `COMB.RiordanGroup.lagrangeSubgroup`: the arrays `(d, t)`
  and `(1, h)`.

## Main results

* `COMB.sum_riordanArray_mul_coeff`: the fundamental theorem
  `∑ₖ d_{n,k} aₖ = [tⁿ] d(t) A(h(t))`.
* `COMB.sum_riordanArray_mul_riordanArray`: the product of the arrays `(d, h)` and `(e, g)` is
  the array `(d · e(h), g(h))`.
* `COMB.RiordanGroup.toArray_mul`, `COMB.RiordanGroup.toArray_one`,
  `COMB.RiordanGroup.toArray_injective`: the Riordan group is a group of lower triangular
  matrices under matrix multiplication, with identity matrix `(1, t)`.
* `COMB.RiordanGroup.d_inv`, `COMB.RiordanGroup.h_inv`: `(d, h)⁻¹ = (1 / d(h̄), h̄)`.
* `COMB.RiordanGroup.appellEquiv`: the Appell subgroup is isomorphic to the group of units of
  `R⟦X⟧`.
* `COMB.RiordanGroup.lagrangeEquiv`: `h ↦ (1, h̄)` is an isomorphism from the group of formal
  coordinates under composition onto the Lagrange subgroup.

## References

* L. W. Shapiro, R. Sprugnoli, P. Barry, G.-S. Cheon, T.-X. He, D. Merlini, W. Wang,
  *The Riordan Group and Applications*, Springer, 2022: Definition 3.1, p. 47, Theorem 3.1,
  p. 50, (3.1.5), p. 57, (3.1.2), p. 51, Theorem 3.2, p. 52, and Section 3.2, pp. 58–59.
-/

public section

open PowerSeries Finset

namespace COMB

variable {R : Type*} [CommRing R]

namespace PowerSeries

/-- If `h(0) = 0`, then `[tⁿ] d hᵏ = 0` for `n < k`. -/
theorem coeff_mul_pow_eq_zero_of_lt (d : R⟦X⟧) {h : R⟦X⟧} (hh : constantCoeff h = 0)
    {n k : ℕ} (hnk : n < k) : coeff n (d * h ^ k) = 0 := by
  obtain ⟨u, rfl⟩ := X_dvd_iff.mpr hh
  rw [mul_pow, mul_left_comm, coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

/-- If `h(0) = 0`, then `[tⁿ] hᵏ = 0` for `n < k`. -/
theorem coeff_pow_eq_zero_of_lt {h : R⟦X⟧} (hh : constantCoeff h = 0) {n k : ℕ}
    (hnk : n < k) : coeff n (h ^ k) = 0 := by
  simpa using coeff_mul_pow_eq_zero_of_lt 1 hh hnk

/-- If `h(0) = 0`, then `[tⁿ] A(h) = ∑_{k < N} aₖ [tⁿ] hᵏ` for every `N > n`. -/
theorem coeff_subst_eq_sum {h : R⟦X⟧} (hh : constantCoeff h = 0) (A : R⟦X⟧) {n N : ℕ}
    (hN : n < N) : coeff n (A.subst h) = ∑ k ∈ range N, coeff k A * coeff n (h ^ k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hh),
    finsum_eq_sum_of_support_subset (s := range N)]
  · simp [smul_eq_mul]
  · intro k hk
    rw [Function.mem_support] at hk
    rw [coe_range, Set.mem_Iio]
    by_contra hkN
    exact hk (by rw [coeff_pow_eq_zero_of_lt hh (by omega), smul_zero])

/-- If `h(0) = 0`, then `[tⁿ] d hⁿ = d(0) h'(0)ⁿ`. -/
theorem coeff_mul_pow_self (d : R⟦X⟧) {h : R⟦X⟧} (hh : constantCoeff h = 0) (n : ℕ) :
    coeff n (d * h ^ n) = constantCoeff d * coeff 1 h ^ n := by
  obtain ⟨u, rfl⟩ := X_dvd_iff.mpr hh
  have h1 : coeff 1 (X * u) = coeff 0 u := coeff_succ_X_mul 0 u
  rw [mul_pow, mul_left_comm, coeff_X_pow_mul', ite_eq_left_of_eq_true _ _ (eq_true le_rfl),
    Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, h1,
    coeff_zero_eq_constantCoeff_apply]

/-- The linear coefficient of `t u` is the constant coefficient of `u`. -/
theorem coeff_one_X_mul (u : R⟦X⟧) : coeff 1 (X * u) = constantCoeff u := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact coeff_succ_X_mul 0 u

/-- If `h(0) = 0`, substitution of `h` preserves constant coefficients. -/
@[simp]
theorem constantCoeff_subst_eq {h : R⟦X⟧} (hh : constantCoeff h = 0) (A : R⟦X⟧) :
    constantCoeff (A.subst h) = constantCoeff A :=
  (constantCoeff_subst_of_constantCoeff_zero hh A).trans (Algebra.algebraMap_self_apply _)

/-- If `A B = 1` and `h(0) = 0`, then `A(h) B(h) = 1`. -/
theorem subst_mul_subst_eq_one {A B h : R⟦X⟧} (hh : constantCoeff h = 0) (hAB : A * B = 1) :
    A.subst h * B.subst h = 1 := by
  have hs := HasSubst.of_constantCoeff_zero' hh
  rw [← subst_mul hs, hAB, ← coe_substAlgHom hs, map_one]

end PowerSeries

/-- The **Riordan array** `(d, h)`: the infinite matrix with entries `d_{n,k} = [tⁿ] d(t) h(t)ᵏ`.
When `h(0) = 0` it is lower triangular (`COMB.riordanArray_eq_zero_of_lt`). Shapiro et al.,
Definition 3.1, p. 47. -/
noncomputable def riordanArray (d h : R⟦X⟧) (n k : ℕ) : R :=
  coeff n (d * h ^ k)

/-- Unfolding lemma for `COMB.riordanArray`: `dₙₖ = [tⁿ] d(t) h(t)ᵏ`. Shapiro et al.,
Definition 3.1, p. 47. -/
theorem riordanArray_def (d h : R⟦X⟧) (n k : ℕ) : riordanArray d h n k = coeff n (d * h ^ k) :=
  (rfl)

/-- A Riordan array `(d, h)` with `h(0) = 0` is lower triangular. -/
theorem riordanArray_eq_zero_of_lt (d : R⟦X⟧) {h : R⟦X⟧} (hh : constantCoeff h = 0)
    {n k : ℕ} (hnk : n < k) : riordanArray d h n k = 0 :=
  PowerSeries.coeff_mul_pow_eq_zero_of_lt d hh hnk

/-- The column `0` of the Riordan array `(d, h)` is the coefficient sequence of `d`. -/
@[simp]
theorem riordanArray_zero_right (d h : R⟦X⟧) (n : ℕ) : riordanArray d h n 0 = coeff n d := by
  simp [riordanArray]

/-- The diagonal of the Riordan array `(d, h)` with `h(0) = 0` is `d(0) h'(0)ⁿ`. -/
theorem riordanArray_self (d : R⟦X⟧) {h : R⟦X⟧} (hh : constantCoeff h = 0) (n : ℕ) :
    riordanArray d h n n = constantCoeff d * coeff 1 h ^ n :=
  PowerSeries.coeff_mul_pow_self d hh n

/-- **Fundamental theorem of Riordan arrays.** If `h(0) = 0`, then for every power series
`A = ∑ aₖ tᵏ` we have `∑ₖ d_{n,k} aₖ = [tⁿ] d(t) A(h(t))`, the sum being over `k ≤ n` since the
array is lower triangular. Shapiro et al., Theorem 3.1, p. 50, and (3.1.5), p. 57. -/
theorem sum_riordanArray_mul_coeff (d A : R⟦X⟧) {h : R⟦X⟧} (hh : constantCoeff h = 0)
    (n : ℕ) :
    ∑ k ∈ range (n + 1), riordanArray d h n k * coeff k A = coeff n (d * A.subst h) := by
  have key : ∀ p ∈ antidiagonal n, coeff p.1 d * coeff p.2 (A.subst h) =
      ∑ k ∈ range (n + 1), coeff p.1 d * coeff p.2 (h ^ k) * coeff k A := by
    intro p hp
    have hp2 : p.2 < n + 1 := by
      have := Finset.mem_antidiagonal.mp hp
      omega
    rw [PowerSeries.coeff_subst_eq_sum hh A hp2, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [coeff_mul, sum_congr rfl key, sum_comm]
  exact sum_congr rfl fun k _ ↦ by rw [riordanArray, coeff_mul, sum_mul]

/-- **Product of Riordan arrays.** If `h(0) = 0`, the matrix product of the Riordan arrays
`(d, h)` and `(e, g)` is the Riordan array `(d · e(h), g(h))`. The matrix product is a finite sum
since `(d, h)` is lower triangular. Shapiro et al., (3.1.2), p. 51. -/
theorem sum_riordanArray_mul_riordanArray (d e g : R⟦X⟧) {h : R⟦X⟧}
    (hh : constantCoeff h = 0) (n k : ℕ) :
    ∑ j ∈ range (n + 1), riordanArray d h n j * riordanArray e g j k =
      riordanArray (d * e.subst h) (g.subst h) n k := by
  have hs : HasSubst h := HasSubst.of_constantCoeff_zero' hh
  rw [riordanArray, ← subst_pow hs, mul_assoc, ← subst_mul hs]
  exact sum_riordanArray_mul_coeff d (e * g ^ k) hh n

/-- The action of the opposite of the group of formal coordinates on the units of `R⟦X⟧` by
substitution: `h` acts by `d ↦ d(h)`. -/
noncomputable def riordanAction (R : Type*) [CommRing R] :
    (TauCeti.FormalCoordinate R)ᵐᵒᵖ →* MulAut R⟦X⟧ˣ where
  toFun h := Units.mapEquiv h.unop.substAlgEquiv.toMulEquiv
  map_one' := by
    ext u
    simp
  map_mul' h g := by
    ext u
    simp [TauCeti.FormalCoordinate.subst_subst]

/-- The **Riordan group** over a commutative ring `R`: pairs `(d, h)` with `d` a unit of `R⟦X⟧`
(that is, `d(0)` a unit) and `h` a formal coordinate (`h(0) = 0` and `h'(0)` a unit), with the
product `(d, h) (e, g) = (d · e(h), g(h))`. It is the semidirect product of the units of `R⟦X⟧`
by the opposite of the composition group of formal coordinates. Shapiro et al., Theorem 3.2,
p. 52. -/
abbrev RiordanGroup (R : Type*) [CommRing R] :=
  R⟦X⟧ˣ ⋊[riordanAction R] (TauCeti.FormalCoordinate R)ᵐᵒᵖ

namespace RiordanGroup

/-- The first component `d` of a proper Riordan array `(d, h)`. -/
def d (x : RiordanGroup R) : R⟦X⟧ :=
  x.left

/-- The second component `h` of a proper Riordan array `(d, h)`. -/
def h (x : RiordanGroup R) : R⟦X⟧ :=
  x.right.unop.toPowerSeries

/-- The first component of an element of the Riordan group. Shapiro et al., Theorem 3.2, p. 52. -/
theorem d_def (x : RiordanGroup R) : x.d = x.left :=
  (rfl)

/-- The second component of an element of the Riordan group. Shapiro et al., Theorem 3.2, p. 52. -/
theorem h_def (x : RiordanGroup R) : x.h = x.right.unop.toPowerSeries :=
  (rfl)

/-- The second component `h` of a Riordan group element has `h(0) = 0`. Shapiro et al.,
Definition 3.1, p. 47. -/
@[simp]
theorem constantCoeff_h (x : RiordanGroup R) : constantCoeff x.h = 0 :=
  x.right.unop.constantCoeff_toPowerSeries

/-- The second component `h` of a Riordan group element has `h'(0)` a unit. Shapiro et al.,
Definition 3.1, p. 47. -/
theorem isUnit_coeff_one_h (x : RiordanGroup R) : IsUnit (coeff 1 x.h) :=
  x.right.unop.isUnit_coeff_one

/-- The first component `d` of a Riordan group element is a unit. Shapiro et al., Definition 3.1,
p. 47. -/
theorem isUnit_d (x : RiordanGroup R) : IsUnit x.d :=
  x.left.isUnit

/-- The first component `d` of a Riordan group element has `d(0)` a unit. Shapiro et al.,
Definition 3.1, p. 47. -/
theorem isUnit_constantCoeff_d (x : RiordanGroup R) : IsUnit (constantCoeff x.d) :=
  isUnit_iff_constantCoeff.mp x.isUnit_d

/-- The second component of a Riordan group element can be substituted. Shapiro et al., (3.1.2),
p. 51. -/
theorem hasSubst_h (x : RiordanGroup R) : HasSubst x.h :=
  x.right.unop.hasSubst

/-- Two elements of the Riordan group are equal if their components are. -/
@[ext]
theorem ext {x y : RiordanGroup R} (hd : x.d = y.d) (hh : x.h = y.h) : x = y :=
  SemidirectProduct.ext (Units.ext hd)
    (MulOpposite.unop_injective (TauCeti.FormalCoordinate.ext hh))

/-- The proper Riordan array `(d, h)` as an element of the Riordan group, for `d(0)` a unit,
`h(0) = 0` and `h'(0)` a unit. -/
noncomputable def mk' (d h : R⟦X⟧) (hd : IsUnit (constantCoeff d)) (hh : constantCoeff h = 0)
    (hh₁ : IsUnit (coeff 1 h)) : RiordanGroup R :=
  ⟨(isUnit_iff_constantCoeff.mpr hd).unit, .op ⟨h, hh, hh₁⟩⟩

/-- The first component of `COMB.RiordanGroup.mk'`. Shapiro et al., Definition 3.1, p. 47. -/
@[simp]
theorem d_mk' (d h : R⟦X⟧) (hd : IsUnit (constantCoeff d)) (hh : constantCoeff h = 0)
    (hh₁ : IsUnit (coeff 1 h)) : (mk' d h hd hh hh₁).d = d :=
  (rfl)

/-- The second component of `COMB.RiordanGroup.mk'`. Shapiro et al., Definition 3.1, p. 47. -/
@[simp]
theorem h_mk' (d h : R⟦X⟧) (hd : IsUnit (constantCoeff d)) (hh : constantCoeff h = 0)
    (hh₁ : IsUnit (coeff 1 h)) : (mk' d h hd hh hh₁).h = h :=
  (rfl)

/-- The product law of the Riordan group, first component: `d · e(h)`. -/
@[simp]
theorem d_mul (x y : RiordanGroup R) : (x * y).d = x.d * y.d.subst x.h := by
  simp [d, h, SemidirectProduct.mul_left, riordanAction]

/-- The product law of the Riordan group, second component: `g(h)`. -/
@[simp]
theorem h_mul (x y : RiordanGroup R) : (x * y).h = y.h.subst x.h :=
  (rfl)

/-- The identity of the Riordan group is `(1, t)`. -/
@[simp]
theorem d_one : (1 : RiordanGroup R).d = 1 :=
  (rfl)

/-- The identity of the Riordan group is `(1, t)`. -/
@[simp]
theorem h_one : (1 : RiordanGroup R).h = X :=
  (rfl)

/-- The inverse in the Riordan group has second component the compositional inverse `h̄`. -/
theorem h_inv (x : RiordanGroup R) :
    x⁻¹.h = x.h.substInvOfIsUnit x.isUnit_coeff_one_h :=
  (rfl)

/-- The inverse in the Riordan group: `(d, h)⁻¹ = (1 / d(h̄), h̄)`, that is, its first component
`d'` satisfies `d' · d(h̄) = 1`. Shapiro et al., Theorem 3.2, p. 52. -/
theorem d_inv_mul_subst (x : RiordanGroup R) : x⁻¹.d * x.d.subst x⁻¹.h = 1 := by
  have h1 := congrArg d (inv_mul_cancel x)
  have h2 : x.h.subst x⁻¹.h = X := by
    rw [← h_mul, inv_mul_cancel, h_one]
  rw [d_mul, d_one] at h1
  exact h1

/-- The matrix of a proper Riordan array: the Riordan array `(d, h)` with entries
`[tⁿ] d hᵏ`. -/
noncomputable def toArray (x : RiordanGroup R) : ℕ → ℕ → R :=
  riordanArray x.d x.h

/-- The array of a Riordan group element `(d, h)` is the Riordan array `(d, h)`. Shapiro et al.,
Definition 3.1, p. 47. -/
theorem toArray_def (x : RiordanGroup R) : x.toArray = riordanArray x.d x.h :=
  (rfl)

/-- The matrix of a product in the Riordan group is the matrix product of the matrices. -/
theorem toArray_mul (x y : RiordanGroup R) (n k : ℕ) :
    (x * y).toArray n k = ∑ j ∈ range (n + 1), x.toArray n j * y.toArray j k := by
  rw [toArray, toArray, toArray, sum_riordanArray_mul_riordanArray _ _ _ x.constantCoeff_h,
    d_mul, h_mul]

/-- The matrix of the identity `(1, t)` is the identity matrix. -/
theorem toArray_one (n k : ℕ) : (1 : RiordanGroup R).toArray n k = if n = k then 1 else 0 := by
  simp [toArray, riordanArray, coeff_X_pow]

/-- A proper Riordan array is determined by its matrix: column `0` gives `d`, and column `1`
gives `d h`, from which `h` is recovered since `d` is a unit. -/
theorem toArray_injective : Function.Injective (toArray : RiordanGroup R → ℕ → ℕ → R) := by
  intro x y hxy
  have hd : x.d = y.d := by
    ext n
    simpa [toArray] using congrFun (congrFun hxy n) 0
  have hdh : x.d * x.h = y.d * y.h := by
    ext n
    simpa [toArray, riordanArray] using congrFun (congrFun hxy n) 1
  refine ext hd ?_
  rw [hd] at hdh
  exact y.isUnit_d.mul_left_cancel hdh

/-- The **Appell subgroup**: the proper Riordan arrays `(d, t)`. -/
noncomputable def appellSubgroup (R : Type*) [CommRing R] : Subgroup (RiordanGroup R) :=
  SemidirectProduct.rightHom.ker

/-- An element lies in the Appell subgroup iff its second component is `t`. Shapiro et al.,
Section 3.2, p. 58. -/
theorem mem_appellSubgroup {x : RiordanGroup R} : x ∈ appellSubgroup R ↔ x.h = X := by
  rw [appellSubgroup, MonoidHom.mem_ker, SemidirectProduct.rightHom_eq_right]
  constructor
  · intro hx
    rw [h, hx]
    rfl
  · intro hx
    exact MulOpposite.unop_injective (TauCeti.FormalCoordinate.ext hx)

/-- The Appell subgroup is isomorphic to the multiplicative group of units of `R⟦X⟧`, the series
with unit constant term, by `d ↦ (d, t)`. Shapiro et al., Section 3.2, p. 58. -/
noncomputable def appellEquiv (R : Type*) [CommRing R] : R⟦X⟧ˣ ≃* appellSubgroup R :=
  (MonoidHom.ofInjective SemidirectProduct.inl_injective).trans
    (MulEquiv.subgroupCongr SemidirectProduct.range_inl_eq_ker_rightHom)

/-- The first component of the Appell element of a unit `u` is `u`. Shapiro et al., p. 58. -/
@[simp]
theorem d_appellEquiv (u : R⟦X⟧ˣ) : (appellEquiv R u : RiordanGroup R).d = u :=
  (rfl)

/-- The second component of an Appell element is `t`. Shapiro et al., p. 58. -/
@[simp]
theorem h_appellEquiv (u : R⟦X⟧ˣ) : (appellEquiv R u : RiordanGroup R).h = X :=
  (rfl)

/-- The **Lagrange subgroup**: the proper Riordan arrays `(1, h)`. -/
noncomputable def lagrangeSubgroup (R : Type*) [CommRing R] : Subgroup (RiordanGroup R) :=
  SemidirectProduct.inr.range

/-- An element lies in the Lagrange subgroup iff its first component is `1`. Shapiro et al.,
Section 3.2, p. 59. -/
theorem mem_lagrangeSubgroup {x : RiordanGroup R} : x ∈ lagrangeSubgroup R ↔ x.d = 1 := by
  rw [lagrangeSubgroup, MonoidHom.mem_range]
  constructor
  · rintro ⟨g, rfl⟩
    rfl
  · intro hx
    refine ⟨x.right, ext hx.symm rfl⟩

/-- The Lagrange subgroup is isomorphic to the group of formal coordinates under composition, by
`h ↦ (1, h̄)`. This is a homomorphism because `(1, h) (1, g) = (1, g(h))`. Shapiro et al.,
Section 3.2, p. 59. -/
noncomputable def lagrangeEquiv (R : Type*) [CommRing R] :
    TauCeti.FormalCoordinate R ≃* lagrangeSubgroup R :=
  (MulEquiv.inv' _).trans (MonoidHom.ofInjective SemidirectProduct.inr_injective)

/-- The first component of a Lagrange element is `1`. Shapiro et al., p. 59. -/
@[simp]
theorem d_lagrangeEquiv (g : TauCeti.FormalCoordinate R) :
    (lagrangeEquiv R g : RiordanGroup R).d = 1 :=
  (rfl)

/-- The second component of the Lagrange element of a formal coordinate. Shapiro et al., p. 59. -/
@[simp]
theorem h_lagrangeEquiv (g : TauCeti.FormalCoordinate R) :
    (lagrangeEquiv R g : RiordanGroup R).h =
      g.toPowerSeries.substInvOfIsUnit g.isUnit_coeff_one :=
  (rfl)

end RiordanGroup

end COMB
