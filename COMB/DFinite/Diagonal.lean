/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.DFinite.Hadamard
public import COMB.DFinite.IteratedPowerSeries
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

/-!
# Diagonals of rational power series in two variables are algebraic

Let `K` be a field of any characteristic and let `F = P / Q ∈ K⟦x, y⟧` be a rational power series
in two variables. This file proves that the diagonal `∑ₙ aₙₙ tⁿ` of `F` is algebraic over `K(t)`
(synopsis item 2.5).

Stanley proves this with residues and Puiseux series in characteristic zero. The proof here
replaces Puiseux's theorem by the Weierstrass preparation theorem over the complete local ring
`A = K⟦t⟧`, which holds in every characteristic. Substituting `x = s`, `y = t / s` and clearing
denominators turns `Q` into a polynomial `R(s, t) ∈ K[t][s]` with `R(s, 0) ≠ 0`, and `F` into a
series `G` with `G · R(x, x y) = N(x, x y)` for a second polynomial `N`.

1. Weierstrass preparation writes `R = g h` with `g ∈ A[s]` distinguished of degree `k` (its
   roots are the "small" roots) and `h ∈ A[s]` a unit of `A⟦s⟧`.
2. Weierstrass division gives `N h⁻¹ = g q + r` with `deg r < k`. Then
   `G · g(x, x y) = g(x, x y) q(x, x y) + r(x, x y)`, and the term `r / g` contributes nothing to
   the diagonal, so the diagonal of `G` is `q(0, t)`.
3. The coefficients of `g` are algebraic over `K[t]`: `g` is a monic factor of `R`, so they are
   integral over `K(t)` in the fraction field of `A`. Hence so are those of `h = R / g`.
4. Division by `h` shows that `g` and `h` are coprime in `A[s]`, hence in `F₀[s]` where `F₀` is
   the fraction field of the ring of algebraic series. Solving `N = g α + r h` over `F₀` and
   comparing with step 2 gives `q(0, t) · h(0, t) = α(0, t)`, with `α(0, t)` and `h(0, t)`
   algebraic.

## Main results

* `COMB.PowerSeries.isAlgebraic_diag_of_mul_rescaleInner_eq`: the core statement for a series
  `G` with `G · R(x, x y) = N(x, x y)`.
* `COMB.MvPowerSeries.isAlgebraic_diagonal_of_mul_eq`: if `Q F = P` with polynomials `P`, `Q`
  and `Q ≠ 0`, then the diagonal of `F` is algebraic.

The Weierstrass preparation and division theorems are Mathlib's
`PowerSeries.exists_isWeierstrassFactorization` and
`PowerSeries.IsWeierstrassDivisorAt.isWeierstrassDivisionAt_div_mod`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, 2nd ed., Theorem 6.3.3, p. 195.
-/

public section

open scoped Polynomial PowerSeries

open IsLocalRing

namespace COMB

namespace Polynomial

/-- If `f` is monic and coprime to `u`, then `f α + r u` determines `α` and `r` among the pairs
with `deg r < deg f`. -/
theorem eq_of_mul_add_mul_eq {R : Type*} [CommRing R] [IsDomain R]
    {f u α α' r r' : R[X]} (hf : f.Monic) (hfu : IsCoprime f u) (hr : r.degree < f.degree)
    (hr' : r'.degree < f.degree) (h : f * α + r * u = f * α' + r' * u) : α = α' ∧ r = r' := by
  have hd : f ∣ (r - r') * u := ⟨α' - α, by linear_combination h⟩
  have hrr : r - r' = 0 := _root_.Polynomial.eq_zero_of_dvd_of_degree_lt
    (hfu.dvd_of_dvd_mul_right hd) ((_root_.Polynomial.degree_sub_le _ _).trans_lt (max_lt hr hr'))
  rw [sub_eq_zero] at hrr
  subst hrr
  exact ⟨mul_left_cancel₀ hf.ne_zero (by linear_combination h), rfl⟩

end Polynomial

namespace PowerSeries

open _root_.PowerSeries

section Local

variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- The reduction of a distinguished polynomial modulo the maximal ideal has order equal to its
degree. -/
theorem toNat_order_map_coe {f : A[X]} (hf : f.IsDistinguishedAt (maximalIdeal A)) :
    ((f : A⟦X⟧).map (Ideal.Quotient.mk (maximalIdeal A))).order.toNat = f.natDegree := by
  rw [← hf.coe_natDegree_eq_order_map (f : A⟦X⟧) 1 (by simp) (by simp), ENat.toNat_natCast]

/-- If a polynomial `p` is the product of a distinguished polynomial `f` and a power series `q`,
then `q` is the polynomial `p /ₘ f`. -/
theorem eq_coe_divByMonic_of_coe_eq_mul [IsHausdorff (maximalIdeal A) A] {f p : A[X]}
    (hf : f.IsDistinguishedAt (maximalIdeal A)) {q : A⟦X⟧} (h : (p : A⟦X⟧) = f * q) :
    q = ↑(p /ₘ f) := by
  have e : (f : A⟦X⟧) * q + ((0 : A[X]) : A⟦X⟧) = f * ↑(p /ₘ f) + ↑(p %ₘ f) := by
    rw [_root_.Polynomial.coe_zero, add_zero, ← h, ← _root_.Polynomial.coe_mul,
      ← _root_.Polynomial.coe_add, add_comm, _root_.Polynomial.modByMonic_add_div]
  refine (hf.isWeierstrassDivisorAt'.eq_of_mul_add_eq_mul_add ?_ ?_ e).1
  · rw [toNat_order_map_coe hf]; simp
  · rw [toNat_order_map_coe hf]
    exact (_root_.Polynomial.degree_modByMonic_lt _ hf.monic).trans_le
      _root_.Polynomial.degree_le_natDegree

/-- Let `f` be distinguished and let `w h = 1` for a polynomial `h`. Every polynomial `P` can be
written as `P = f α + r h` with `deg r < deg f`, where `P w = f q + r` is the Weierstrass division
of `P w` by `f` and `q h = α`. -/
theorem exists_eq_mul_add_mul [IsAdicComplete (maximalIdeal A) A] {f h : A[X]}
    (hf : f.IsDistinguishedAt (maximalIdeal A)) {w : A⟦X⟧} (hw : w * h = 1) (P : A[X]) :
    ∃ q : A⟦X⟧, ∃ α r : A[X], r.degree < f.degree ∧ (P : A⟦X⟧) * w = f * q + r ∧
      q * h = α ∧ P = f * α + r * h := by
  have hd := hf.isWeierstrassDivisorAt'.isWeierstrassDivisionAt_div_mod ((P : A⟦X⟧) * w)
  set q := hf.isWeierstrassDivisorAt'.div ((P : A⟦X⟧) * w)
  set r := hf.isWeierstrassDivisorAt'.mod ((P : A⟦X⟧) * w)
  have e1 : (P : A⟦X⟧) = f * (q * h) + r * h := by
    calc (P : A⟦X⟧) = P * w * h := by rw [mul_assoc, hw, mul_one]
      _ = _ := by rw [hd.eq_mul_add]; ring
  have hq : q * h = ↑((P - r * h) /ₘ f) := eq_coe_divByMonic_of_coe_eq_mul hf (by
    rw [_root_.Polynomial.coe_sub, _root_.Polynomial.coe_mul, e1]; ring)
  refine ⟨q, _, r, ?_, hd.eq_mul_add, hq, _root_.Polynomial.coe_injective (R := A) ?_⟩
  · have := hd.degree_lt
    rwa [toNat_order_map_coe hf, ← _root_.Polynomial.degree_eq_natDegree hf.monic.ne_zero]
      at this
  · rw [_root_.Polynomial.coe_add, _root_.Polynomial.coe_mul, _root_.Polynomial.coe_mul, ← hq, e1]

end Local

variable {K : Type*} [Field K]

/-- Power series over a field are complete for their maximal ideal. -/
theorem isAdicComplete_maximalIdeal : IsAdicComplete (maximalIdeal K⟦X⟧) K⟦X⟧ := by
  rw [maximalIdeal_eq_span_X]; infer_instance

local notation "𝒜" => Subalgebra.algebraicClosure K[X] K⟦X⟧

/-- If `c x` and `c ≠ 0` are algebraic power series, then so is `x`. -/
theorem mem_algebraicClosure_of_mul_mem {c x : K⟦X⟧} (hc : c ∈ 𝒜) (hc0 : c ≠ 0)
    (hcx : c * x ∈ 𝒜) : x ∈ 𝒜 := by
  have : IsAlgebraic 𝒜 x := by
    refine ⟨.C ⟨c, hc⟩ * .X - .C ⟨c * x, hcx⟩, fun h ↦ hc0 ?_, ?_⟩
    · simpa using congrArg Subtype.val (congrArg (·.coeff 1) h)
    · simp
  exact this.restrictScalars K[X]

/-- The variable `X` is an algebraic power series. -/
theorem X_mem_algebraicClosure : (X : K⟦X⟧) ∈ 𝒜 := by
  simpa [algebraMap_apply'] using Subalgebra.algebraMap_mem 𝒜 (.X : K[X])

/-- A polynomial over `K⟦X⟧` whose coefficients are algebraic comes from a polynomial over the
ring of algebraic series. -/
theorem exists_map_eq_of_coeff_mem {p : K⟦X⟧[X]} (hp : ∀ i, p.coeff i ∈ 𝒜) :
    ∃ p' : 𝒜[X], p'.map (algebraMap 𝒜 K⟦X⟧) = p :=
  (_root_.Polynomial.lifts_iff_coeff_lifts _).2 fun n ↦ ⟨⟨_, hp n⟩, rfl⟩

/-- Division by a monic polynomial with algebraic coefficients preserves algebraic
coefficients. -/
theorem coeff_divByMonic_mem {p f : K⟦X⟧[X]} (hp : ∀ i, p.coeff i ∈ 𝒜)
    (hf : ∀ i, f.coeff i ∈ 𝒜) (hfm : f.Monic) (i : ℕ) : (p /ₘ f).coeff i ∈ 𝒜 := by
  obtain ⟨p', rfl⟩ := exists_map_eq_of_coeff_mem hp
  obtain ⟨f', rfl⟩ := exists_map_eq_of_coeff_mem hf
  have hf' : f'.Monic := _root_.Polynomial.monic_of_injective Subtype.val_injective hfm
  rw [← _root_.Polynomial.map_divByMonic _ hf', _root_.Polynomial.coeff_map]
  exact ((p' /ₘ f').coeff i).2

/-- A monic factor of a nonzero polynomial with algebraic coefficients has algebraic coefficients:
they are integral over the fraction field of the algebraic series, since the roots of the factor
are roots of the polynomial. -/
theorem coeff_mem_of_dvd {R f : K⟦X⟧[X]} (hR : ∀ i, R.coeff i ∈ 𝒜) (hR0 : R ≠ 0)
    (hf : f.Monic) (hdvd : f ∣ R) (i : ℕ) : f.coeff i ∈ 𝒜 := by
  let _ := FractionRing.liftAlgebra 𝒜 (FractionRing K⟦X⟧)
  obtain ⟨R', rfl⟩ := exists_map_eq_of_coeff_mem hR
  set φ := algebraMap 𝒜 (FractionRing 𝒜)
  set j := algebraMap (FractionRing 𝒜) (FractionRing K⟦X⟧)
  set ψ := algebraMap K⟦X⟧ (FractionRing K⟦X⟧)
  have hφ : R'.map φ ≠ 0 := by
    rintro h
    rw [_root_.Polynomial.map_eq_zero_iff (IsFractionRing.injective _ _)] at h
    simp [h] at hR0
  have hdvd' : f.map ψ ∣ (R'.map φ * .C (R'.map φ).leadingCoeff⁻¹).map j := by
    rw [_root_.Polynomial.map_mul, _root_.Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq 𝒜 K⟦X⟧, ← _root_.Polynomial.map_map]
    exact (_root_.Polynomial.map_dvd ψ hdvd).mul_right _
  have hint := _root_.Polynomial.isIntegral_coeff_of_dvd _ _
    (_root_.Polynomial.monic_mul_leadingCoeff_inv hφ) (hf.map ψ) hdvd' i
  rw [_root_.Polynomial.coeff_map] at hint
  have h1 := (IsFractionRing.isAlgebraic_iff 𝒜 (FractionRing 𝒜) (FractionRing K⟦X⟧)).2
    hint.isAlgebraic
  exact ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom 𝒜 K⟦X⟧ (FractionRing K⟦X⟧))
    (IsFractionRing.injective _ _)).1 h1).restrictScalars K[X]

/-- Let `f` be monic and coprime to `u` over `K⟦X⟧`, and let `f`, `u`, `N` have algebraic
coefficients. Then `c N = f α + r u` with `c ≠ 0` algebraic, `α` with algebraic coefficients and
`deg r < deg f`. The proof solves `N = f α + r u` over the fraction field of the algebraic series
and clears denominators. -/
theorem exists_C_mul_eq_mul_add_mul {f u N : K⟦X⟧[X]} (hf : f.Monic) (hfu : IsCoprime f u)
    (hfA : ∀ i, f.coeff i ∈ 𝒜) (huA : ∀ i, u.coeff i ∈ 𝒜) (hNA : ∀ i, N.coeff i ∈ 𝒜) :
    ∃ c ∈ 𝒜, c ≠ 0 ∧ ∃ α r : K⟦X⟧[X], (∀ i, α.coeff i ∈ 𝒜) ∧ r.degree < f.degree ∧
      .C c * N = f * α + r * u := by
  let _ := FractionRing.liftAlgebra 𝒜 (FractionRing K⟦X⟧)
  obtain ⟨f', rfl⟩ := exists_map_eq_of_coeff_mem hfA
  obtain ⟨u', rfl⟩ := exists_map_eq_of_coeff_mem huA
  obtain ⟨N', rfl⟩ := exists_map_eq_of_coeff_mem hNA
  have hf' : f'.Monic := _root_.Polynomial.monic_of_injective Subtype.val_injective hf
  have hcop : IsCoprime (f'.map (algebraMap 𝒜 (FractionRing 𝒜)))
      (u'.map (algebraMap 𝒜 (FractionRing 𝒜))) := by
    rw [← _root_.Polynomial.isCoprime_map (algebraMap (FractionRing 𝒜) (FractionRing K⟦X⟧))]
    simp only [_root_.Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    rw [IsScalarTower.algebraMap_eq 𝒜 K⟦X⟧, ← _root_.Polynomial.map_map,
      ← _root_.Polynomial.map_map]
    have := hfu.map (_root_.Polynomial.mapRingHom (algebraMap K⟦X⟧ (FractionRing K⟦X⟧)))
    simpa only [_root_.Polynomial.coe_mapRingHom] using this
  obtain ⟨a, b, hab⟩ := hcop
  obtain ⟨b₁, hb₁, h₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors 𝒜)
    (N'.map (algebraMap 𝒜 (FractionRing 𝒜)) * a + (N'.map (algebraMap 𝒜 (FractionRing 𝒜)) * b
      /ₘ f'.map (algebraMap 𝒜 (FractionRing 𝒜))) * u'.map (algebraMap 𝒜 (FractionRing 𝒜)))
  obtain ⟨b₂, hb₂, h₂⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors 𝒜)
    (N'.map (algebraMap 𝒜 (FractionRing 𝒜)) * b %ₘ f'.map (algebraMap 𝒜 (FractionRing 𝒜)))
  set φ := algebraMap 𝒜 (FractionRing 𝒜)
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have hdiv := _root_.Polynomial.modByMonic_add_div (N'.map φ * b) (f'.map φ)
  set α₁ := IsLocalization.integerNormalization (nonZeroDivisors 𝒜)
    (N'.map φ * a + (N'.map φ * b /ₘ f'.map φ) * u'.map φ)
  set ρ₁ := IsLocalization.integerNormalization (nonZeroDivisors 𝒜) (N'.map φ * b %ₘ f'.map φ)
  have hb₁0 : b₁ ≠ 0 := nonZeroDivisors.ne_zero hb₁
  -- Clearing denominators in `N = f (N a + γ u) + ρ u`, where `N b = f γ + ρ`.
  have key : .C (b₁ * b₂) * N' = f' * (.C b₂ * α₁) + (.C b₁ * ρ₁) * u' := by
    apply _root_.Polynomial.map_injective φ hφ
    simp only [_root_.Polynomial.map_mul, _root_.Polynomial.map_add, _root_.Polynomial.map_C,
      h₁, h₂, Algebra.smul_def, _root_.Polynomial.algebraMap_apply, map_mul]
    linear_combination .C (φ b₁) * .C (φ b₂) * ((-N'.map φ) * hab - u'.map φ * hdiv)
  refine ⟨b₁ * b₂, (b₁ * b₂).2, ?_, (.C b₂ * α₁).map (algebraMap 𝒜 K⟦X⟧),
    (.C b₁ * ρ₁).map (algebraMap 𝒜 K⟦X⟧), fun i ↦ ?_, ?_, ?_⟩
  · simpa using mul_ne_zero hb₁0 (nonZeroDivisors.ne_zero hb₂)
  · rw [_root_.Polynomial.coeff_map]; exact Subtype.prop _
  · rw [_root_.Polynomial.degree_map_eq_of_injective Subtype.val_injective,
      _root_.Polynomial.degree_map_eq_of_injective Subtype.val_injective,
      _root_.Polynomial.degree_C_mul hb₁0]
    refine (_root_.Polynomial.degree_mono
      (IsLocalization.integerNormalization_support _ _)).trans_lt ?_
    rw [← _root_.Polynomial.degree_map_eq_of_injective hφ f']
    exact _root_.Polynomial.degree_modByMonic_lt _ (hf'.map φ)
  · simpa [_root_.Polynomial.map_mul] using congrArg (_root_.Polynomial.map (algebraMap 𝒜 K⟦X⟧)) key

/-- **Core of the diagonal theorem.** Let `R`, `N` be polynomials in `x` over `K⟦y⟧` with
algebraic coefficients, with `R` not zero modulo `y`, and let `G` satisfy
`G · R(x, x y) = N(x, x y)`. Then the diagonal `∑ₙ [xⁿ yⁿ] G · Xⁿ` is algebraic. -/
theorem isAlgebraic_diag_of_mul_rescaleInner_eq {R N : K⟦X⟧[X]}
    (hR : (R : K⟦X⟧⟦X⟧).map (residue K⟦X⟧) ≠ 0) (hRA : ∀ i, R.coeff i ∈ 𝒜)
    (hNA : ∀ i, N.coeff i ∈ 𝒜) {G : K⟦X⟧⟦X⟧} (hG : G * rescaleInner R = rescaleInner N) :
    IsAlgebraic K[X] (mk fun n ↦ coeff n (coeff n G)) := by
  have := isAdicComplete_maximalIdeal (K := K)
  obtain ⟨f, h, H⟩ := exists_isWeierstrassFactorization hR
  have hfd := H.isDistinguishedAt
  have hh : h = ↑(R /ₘ f) := eq_coe_divByMonic_of_coe_eq_mul hfd H.eq_mul
  set hp := R /ₘ f
  have hRf : R = f * hp := _root_.Polynomial.coe_injective (R := K⟦X⟧) (by
    rw [_root_.Polynomial.coe_mul, ← hh]; exact H.eq_mul)
  have hR0 : R ≠ 0 := by rintro rfl; simp at hR
  have hfA := coeff_mem_of_dvd hRA hR0 hfd.monic ⟨hp, hRf⟩
  have hpA := coeff_divByMonic_mem hRA hfA hfd.monic
  have hu : IsUnit (hp : K⟦X⟧⟦X⟧) := hh ▸ H.isUnit
  obtain ⟨w, hw⟩ := hu.exists_left_inv
  obtain ⟨-, α₁, r₁, -, -, -, h1⟩ := exists_eq_mul_add_mul hfd hw 1
  have hcop : IsCoprime f hp := ⟨α₁, r₁, by rw [h1]; ring⟩
  obtain ⟨q, α, r, hr, hdiv, hq, hN⟩ := exists_eq_mul_add_mul hfd hw N
  have hlow (i : ℕ) (hi : i < f.natDegree) : constantCoeff (f.coeff i) = 0 := by
    have := hfd.mem hi
    rwa [maximalIdeal_eq_span_X, Ideal.mem_span_singleton, X_dvd_iff] at this
  have hdiag (n : ℕ) : coeff n (coeff n G) = coeff n (constantCoeff q) := by
    refine coeff_coeff_eq_of_mul_rescaleInner_eq hfd.monic hlow
      (by rwa [← _root_.Polynomial.degree_eq_natDegree hfd.monic.ne_zero]) ?_ n
    refine (hu.map rescaleInner).mul_right_cancel ?_
    have e : (N : K⟦X⟧⟦X⟧) = (f * q + r) * hp := by rw [← hdiv, mul_assoc, hw, mul_one]
    rw [mul_assoc, ← map_mul, ← _root_.Polynomial.coe_mul, ← hRf, hG, e, map_mul, map_add,
      map_mul]
  obtain ⟨c, hc, hc0, α', r', hα', hr', hc'⟩ := exists_C_mul_eq_mul_add_mul hfd.monic hcop hfA
    hpA hNA
  have hαα := (Polynomial.eq_of_mul_add_mul_eq hfd.monic hcop hr'
    (by rw [← _root_.Polynomial.smul_eq_C_mul]
        exact (_root_.Polynomial.degree_smul_le _ _).trans_lt hr)
    (hc'.symm.trans (by rw [hN]; ring) :
      f * α' + r' * hp = f * (.C c * α) + (.C c * r) * hp)).1
  have hα0 : α.coeff 0 ∈ 𝒜 := mem_algebraicClosure_of_mul_mem hc hc0
    (by rw [← _root_.Polynomial.coeff_C_mul, ← hαα]; exact hα' 0)
  have hp0 : hp.coeff 0 ≠ 0 := by
    have := isUnit_iff_constantCoeff.1 hu
    rw [_root_.Polynomial.constantCoeff_coe] at this
    exact this.ne_zero
  have hq0 : constantCoeff q ∈ 𝒜 := mem_algebraicClosure_of_mul_mem (hpA 0) hp0 (by
    have := congrArg constantCoeff hq
    rw [map_mul, _root_.Polynomial.constantCoeff_coe, _root_.Polynomial.constantCoeff_coe] at this
    rwa [mul_comm, this])
  have : (mk fun n ↦ coeff n (coeff n G)) = constantCoeff q := by
    ext n; simp [hdiag]
  rw [this]; exact hq0

/-- Multiplying by `(x y)ᵇ` multiplies the diagonal by `Xᵇ`. -/
theorem mk_coeff_coeff_X_mul_C_X_pow_mul (G : K⟦X⟧⟦X⟧) (b : ℕ) :
    (mk fun n ↦ coeff n (coeff n ((X * C X) ^ b * G))) =
      X ^ b * mk fun n ↦ coeff n (coeff n G) := by
  ext n
  rw [mul_pow, mul_assoc, coeff_mk, coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs with hb
  · rw [← map_pow, coeff_C_mul, coeff_X_pow_mul', ite_eq_left hb, coeff_mk]
  · rfl

end PowerSeries

namespace MvPolynomial

open _root_.PowerSeries

variable {K : Type*} [Field K]

/-- For a polynomial `Q = ∑ qₑ x^(e 0) y^(e 1)`, the polynomial
`∑ qₑ s^(M + e 0 - e 1) t^(e 1 - b)` in `s` over `K[t]`. When `b ≤ e 1 ≤ M` on the support of
`Q`, it is `s^M Q(s, t / s) / tᵇ`. -/
noncomputable def diagonalShear (M b : ℕ) (Q : MvPolynomial (Fin 2) K) : K[X][X] :=
  ∑ e ∈ Q.support, .monomial (M + e 0 - e 1) (.C (Q.coeff e) * .X ^ (e 1 - b))

/-- The defining property of `diagonalShear`: with `t = x y` and `s = x`,
`R(x, x y) (x y)ᵇ = x^M Q(x, y)`. -/
theorem rescaleInner_diagonalShear_mul {M b : ℕ} {Q : MvPolynomial (Fin 2) K}
    (hQ : ∀ e ∈ Q.support, b ≤ e 1 ∧ e 1 ≤ M) :
    PowerSeries.rescaleInner ((diagonalShear M b Q).map (algebraMap K[X] K⟦X⟧) : K⟦X⟧⟦X⟧) *
      (X * C X) ^ b = X ^ M * MvPowerSeries.toIterated (Q : _root_.MvPowerSeries (Fin 2) K) := by
  rw [MvPowerSeries.toIterated_coe, diagonalShear, _root_.Polynomial.map_sum,
    ← _root_.Polynomial.coeToPowerSeries.ringHom_apply, map_sum, map_sum, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hQ e he).1
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (hQ e he).2
  simp only [_root_.Polynomial.map_monomial, _root_.Polynomial.coeToPowerSeries.ringHom_apply,
    _root_.Polynomial.coe_monomial, map_mul, map_pow, algebraMap_apply', Algebra.algebraMap_self,
    PowerSeries.map_id, id_eq, _root_.Polynomial.coe_C, _root_.Polynomial.coe_X,
    monomial_eq_C_mul_X_pow, PowerSeries.rescaleInner_X, PowerSeries.rescaleInner_C_X,
    PowerSeries.rescaleInner_C_C]
  rw [hl, hk, Nat.add_sub_cancel_left, show b + k + l + e 0 - (b + k) = l + e 0 by omega]
  ring

/-- If `b` is the least `y`-degree of a monomial of `Q` and `b ≤ M`, then `diagonalShear M b Q` is
not zero modulo `t`. -/
theorem map_residue_diagonalShear_ne_zero {M b : ℕ} {Q : MvPolynomial (Fin 2) K}
    {e₀ : Fin 2 →₀ ℕ} (he₀ : e₀ ∈ Q.support) (hb : e₀ 1 = b) (hbM : b ≤ M)
    (hQ : ∀ e ∈ Q.support, b ≤ e 1) :
    ((diagonalShear M b Q).map (algebraMap K[X] K⟦X⟧) : K⟦X⟧⟦X⟧).map (residue K⟦X⟧) ≠ 0 := by
  intro h
  set k₀ := M + e₀ 0 - b with hk₀
  have := congrArg (coeff k₀) h
  rw [coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff, maximalIdeal_eq_span_X,
    Ideal.mem_span_singleton, X_dvd_iff, _root_.Polynomial.coeff_coe,
    _root_.Polynomial.coeff_map, algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id,
    id_eq, _root_.Polynomial.constantCoeff_coe, diagonalShear,
    _root_.Polynomial.finsetSum_coeff, _root_.Polynomial.finsetSum_coeff,
    Finset.sum_eq_single e₀] at this
  · simp [hk₀, hb, MvPolynomial.mem_support_iff.1 he₀] at this
  · intro e he hne
    simp only [_root_.Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with h1
    · rw [_root_.Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
      intro h2
      have := hQ e he
      have h0 : e 0 = e₀ 0 := by omega
      have h1' : e 1 = e₀ 1 := by omega
      exact absurd (Finsupp.ext fun i ↦ by fin_cases i; exacts [h0, h1']) hne
    · rfl
  · intro h; exact absurd he₀ h

end MvPolynomial

namespace MvPowerSeries

open _root_.PowerSeries

variable {K : Type*} [Field K]

/-- **Diagonals of rational series.** If `Q F = P` for polynomials `P`, `Q` in two variables over
a field with `Q ≠ 0`, then the diagonal of `F` is algebraic over `K[X]`. -/
theorem isAlgebraic_diagonal_of_mul_eq {F : MvPowerSeries (Fin 2) K}
    {P Q : MvPolynomial (Fin 2) K} (hQ : Q ≠ 0) (h : (Q : MvPowerSeries (Fin 2) K) * F = P) :
    IsAlgebraic K[X] (diagonal F) := by
  obtain ⟨e₀, he₀, hmin⟩ := Q.support.exists_min_image (fun e ↦ e 1)
    (MvPolynomial.support_nonempty.2 hQ)
  set b := e₀ 1
  set M := max (Q.degreeOf 1) (P.degreeOf 1)
  have hQd (e) (he : e ∈ Q.support) : b ≤ e 1 ∧ e 1 ≤ M :=
    ⟨hmin e he, (MvPolynomial.monomial_le_degreeOf 1 he).trans (le_max_left _ _)⟩
  have hR := MvPolynomial.rescaleInner_diagonalShear_mul hQd
  have hN := MvPolynomial.rescaleInner_diagonalShear_mul (b := 0) (M := M) (Q := P) fun e he ↦
    ⟨Nat.zero_le _, (MvPolynomial.monomial_le_degreeOf 1 he).trans (le_max_right _ _)⟩
  rw [pow_zero, mul_one] at hN
  have hP : toIterated (Q : MvPowerSeries (Fin 2) K) * toIterated F = toIterated P := by
    rw [← map_mul, h]
  have hcoeff (p : K[X][X]) (i : ℕ) : (p.map (algebraMap K[X] K⟦X⟧)).coeff i ∈
      Subalgebra.algebraicClosure K[X] K⟦X⟧ := by
    rw [_root_.Polynomial.coeff_map]; exact Subalgebra.algebraMap_mem _ _
  have hcore := PowerSeries.isAlgebraic_diag_of_mul_rescaleInner_eq
    (MvPolynomial.map_residue_diagonalShear_ne_zero he₀ rfl (hQd e₀ he₀).2
      fun e he ↦ (hQd e he).1) (hcoeff _) (hcoeff _)
    (G := (X * C X) ^ b * toIterated F)
    (by rw [hN, ← hP]; linear_combination toIterated F * hR)
  have hdiag : (mk fun n ↦ coeff n (coeff n (toIterated F))) = diagonal F := by
    ext n; simp [coeff_coeff_toIterated]
  rw [PowerSeries.mk_coeff_coeff_X_mul_C_X_pow_mul, hdiag] at hcore
  exact PowerSeries.mem_algebraicClosure_of_mul_mem
    (pow_mem PowerSeries.X_mem_algebraicClosure b) (pow_ne_zero _ X_ne_zero) hcore

end MvPowerSeries

end COMB
