/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.UmbralCalculus.Sheffer
public import Mathlib.Algebra.Group.TransferInstance

/-!
# Umbral composition and the Sheffer group

Over a field `K` of characteristic `0`, the umbral composition of polynomial sequences
`rₙ(x) = ∑ₖ aₙₖ xᵏ` and `(sₙ)` is `rₙ(𝐬) = ∑ₖ aₙₖ sₖ(x)` (`COMB.umbralComp`). If `(rₙ)` has
exponential generating function `g(t) e^{x f(t)}` and `(sₙ)` has `h(t) e^{x l(t)}`, then
`(rₙ(𝐬))` has `g(t) h(f(t)) e^{x l(f(t))}` (synopsis item 11.11).

The *Sheffer sequences* (for some delta operator) are the polynomial sequences with generating
function `A(t) e^{x φ(t)}`, `A(0) ≠ 0`, `φ(0) = 0`, `φ'(0) ≠ 0`. Under umbral composition they
form a group, `COMB.ShefferGroup K`, isomorphic to the Riordan group by `x ↦ (shefferPoly x.d x.h)`
(the row polynomials of the exponential Riordan array of `x`). The sequences of binomial type
form a subgroup, the image of the Lagrange subgroup, and the Appell sequences form a subgroup,
the image of the Appell subgroup, isomorphic to the multiplicative group of power series with
nonzero constant term (synopsis item 11.7).

## Main definitions

* `COMB.IsSheffer s`: `(sₙ)` is a Sheffer sequence for some delta operator.
* `COMB.ShefferGroup K`: the group of Sheffer sequences under umbral composition.
* `COMB.RiordanGroup.shefferEquiv`: the isomorphism of the Riordan group with the Sheffer group.
* `COMB.ShefferGroup.binomialTypeSubgroup`, `COMB.ShefferGroup.appellSubgroup`: the subgroups of
  sequences of binomial type and of Appell sequences.

## Main results

* `COMB.egf_umbralComp`: the generating-function law of umbral composition.
* `COMB.isSheffer_iff_exists_isShefferSequence`: `IsSheffer` means Sheffer for some delta
  operator.
* `COMB.ShefferGroup.seq_mul`, `COMB.ShefferGroup.seq_one`: the group law is umbral composition
  and the identity is `(xⁿ)`.
* `COMB.ShefferGroup.mem_binomialTypeSubgroup`, `COMB.ShefferGroup.mem_appellSubgroup`.
* `COMB.ShefferGroup.appellEquiv`: the Appell subgroup is isomorphic to `K⟦X⟧ˣ`.

## References

* S. Roman, *The Umbral Calculus*, Academic Press, 1984, Theorem 3.5.5, p. 44.
* G.-C. Rota, D. Kahaner, A. Odlyzko, *On the foundations of combinatorial theory. VIII.
  Finite operator calculus*, J. Math. Anal. Appl. 42 (1973), Theorem 7, p. 708, and Theorem 7,
  Corollary 2, p. 709.
* L. W. Shapiro et al., *The Riordan Group and Applications*, Springer, 2022, Theorems 6.13–6.14,
  pp. 141–142, and p. 58.
-/

public section

open Polynomial Finset Nat
open PowerSeries (coeff constantCoeff mk exp rescale)
open scoped PowerSeries

namespace COMB

open _root_.COMB.PowerSeries

variable {K : Type*} [Field K] [CharZero K]

/-- **Generating-function law of umbral composition.** If `∑ rₙ(x) tⁿ/n! = g(t) e^{x f(t)}` and
`∑ sₙ(x) tⁿ/n! = h(t) e^{x l(t)}` with `f(0) = l(0) = 0`, then
`∑ rₙ(𝐬)(x) tⁿ/n! = g(t) h(f(t)) e^{x l(f(t))}`. Roman, Theorem 3.5.5, p. 44;
Rota–Kahaner–Odlyzko, Theorem 7, p. 708. -/
theorem egf_umbralComp {r s : ℕ → K[X]} {g f h l : K⟦X⟧} (hf : constantCoeff f = 0)
    (hl : constantCoeff l = 0) (hr : ∀ x, egf r x = g * (rescale x (exp K)).subst f)
    (hs : ∀ x, egf s x = h * (rescale x (exp K)).subst l) (x : K) :
    egf (umbralComp r s) x = g * h.subst f * (rescale x (exp K)).subst (l.subst f) := by
  rw [eq_shefferPoly_of_egf hf hr, eq_shefferPoly_of_egf hl hs, umbralComp_shefferPoly g h l hf hl,
    egf_shefferPoly _ (by rw [PowerSeries.constantCoeff_subst_eq hf, hl])]

/-- A **Sheffer sequence** (for some delta operator): a polynomial sequence with
`∑ sₙ(x) tⁿ/n! = A(t) e^{x ψ(t)}` for some `A` with `A(0) ≠ 0` and some `ψ` with `ψ(0) = 0` and
`ψ'(0) ≠ 0`. Roman, Theorem 2.3.4, p. 18. -/
def IsSheffer (s : ℕ → K[X]) : Prop :=
  ∃ A ψ : K⟦X⟧, constantCoeff A ≠ 0 ∧ constantCoeff ψ = 0 ∧ coeff 1 ψ ≠ 0 ∧
    ∀ x, egf s x = A * (rescale x (exp K)).subst ψ

/-- The Sheffer polynomials of `(A, ψ)` with `A(0) ≠ 0`, `ψ(0) = 0` and `ψ'(0) ≠ 0` form a Sheffer
sequence. -/
theorem isSheffer_shefferPoly {A ψ : K⟦X⟧} (hA : constantCoeff A ≠ 0) (hφ : constantCoeff ψ = 0)
    (hφ₁ : coeff 1 ψ ≠ 0) : IsSheffer (shefferPoly A ψ) :=
  ⟨A, ψ, hA, hφ, hφ₁, egf_shefferPoly A hφ⟩

/-- A Sheffer sequence is the sequence of Sheffer polynomials of its pair `(A, φ)`. Roman,
Theorem 2.3.4, p. 18. -/
theorem IsSheffer.exists_eq_shefferPoly {s : ℕ → K[X]} (hs : IsSheffer s) :
    ∃ A ψ : K⟦X⟧, constantCoeff A ≠ 0 ∧ constantCoeff ψ = 0 ∧ coeff 1 ψ ≠ 0 ∧
      s = shefferPoly A ψ := by
  obtain ⟨A, ψ, hA, hφ, hφ₁, h⟩ := hs
  exact ⟨A, ψ, hA, hφ, hφ₁, eq_shefferPoly_of_egf hφ h⟩

/-- A polynomial sequence is a Sheffer sequence in the sense of `COMB.IsSheffer` if and only if it
is a Sheffer sequence for some delta operator. -/
theorem isSheffer_iff_exists_isShefferSequence {s : ℕ → K[X]} :
    IsSheffer s ↔ ∃ Q : Module.End K K[X], IsDeltaOperator Q ∧ IsShefferSequence Q s := by
  constructor
  · intro hs
    obtain ⟨A, ψ, hA, hφ, hφ₁, rfl⟩ := hs.exists_eq_shefferPoly
    set f := ψ.substInvOfIsUnit hφ₁.isUnit
    have hf : constantCoeff f = 0 := PowerSeries.constantCoeff_substInvOfIsUnit ψ _
    have hf₁ : coeff 1 f ≠ 0 := by
      rw [PowerSeries.coeff_one_substInvOfIsUnit]
      exact Units.ne_zero _
    have hQ := (isDeltaOperator_evalDeriv_iff f).mpr ⟨hf, hf₁⟩
    have hind : (indicator (evalDeriv f)).substInvOfIsUnit
        hQ.coeff_one_indicator_ne_zero.isUnit = ψ := by
      have h1 : indicator (evalDeriv f) = f := indicator_evalDeriv f
      refine (PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X _ hQ.constantCoeff_indicator
        hQ.coeff_one_indicator_ne_zero.isUnit (PowerSeries.HasSubst.of_constantCoeff_zero' hφ)
        ?_).symm
      rw [h1]
      exact PowerSeries.subst_substInvOfIsUnit_left ψ hφ hφ₁.isUnit
    refine ⟨evalDeriv f, hQ, ?_⟩
    have := isShefferSequence_shefferPoly hQ hA
    rwa [hind] at this
  · rintro ⟨Q, hQ, hs⟩
    obtain ⟨A, hA, rfl⟩ := hs.eq_shefferPoly hQ
    refine isSheffer_shefferPoly hA (PowerSeries.constantCoeff_substInvOfIsUnit _ _) ?_
    rw [PowerSeries.coeff_one_substInvOfIsUnit]
    exact Units.ne_zero _

/-- A Sheffer sequence has `deg sₙ = n`. Roman, Theorem 2.3.4, p. 18. -/
theorem IsSheffer.degree_eq {s : ℕ → K[X]} (hs : IsSheffer s) (n : ℕ) : (s n).degree = n := by
  obtain ⟨A, ψ, hA, hφ, hφ₁, rfl⟩ := hs.exists_eq_shefferPoly
  exact degree_shefferPoly hA hφ hφ₁ n

/-! ### The Sheffer group -/

namespace RiordanGroup

/-- The Sheffer sequence of an element `(d, h)` of the Riordan group: the row polynomials of the
exponential Riordan array `[d, h]`, with generating function `d(t) e^{x h(t)}`. -/
noncomputable def toSheffer (x : RiordanGroup K) : ℕ → K[X] :=
  shefferPoly x.d x.h

/-- Unfolding lemma for `COMB.RiordanGroup.toSheffer`. Shapiro et al., Theorem 6.12, p. 140. -/
theorem toSheffer_def (x : RiordanGroup K) : x.toSheffer = shefferPoly x.d x.h :=
  (rfl)

/-- The row polynomials of `[d, h]` form a Sheffer sequence. Shapiro et al., Theorem 6.12,
p. 140. -/
theorem isSheffer_toSheffer (x : RiordanGroup K) : IsSheffer x.toSheffer :=
  isSheffer_shefferPoly x.isUnit_constantCoeff_d.ne_zero x.constantCoeff_h
    x.isUnit_coeff_one_h.ne_zero

/-- The Sheffer sequence of a product is the umbral composition of the Sheffer sequences.
Shapiro et al., Theorem 6.13, p. 141. -/
theorem toSheffer_mul (x y : RiordanGroup K) :
    (x * y).toSheffer = umbralComp x.toSheffer y.toSheffer := by
  rw [toSheffer_def, toSheffer_def, toSheffer_def, d_mul, h_mul,
    umbralComp_shefferPoly _ _ _ x.constantCoeff_h y.constantCoeff_h]

/-- The Sheffer sequence of the identity `[1, t]` is `(xⁿ)`. Shapiro et al., Theorem 6.13,
p. 141. -/
theorem toSheffer_one : (1 : RiordanGroup K).toSheffer = fun n ↦ X ^ n := by
  rw [toSheffer_def, d_one, h_one]
  exact funext shefferPoly_one_X

/-- Distinct elements of the Riordan group have distinct Sheffer sequences. Shapiro et al.,
Theorem 6.13, p. 141. -/
theorem toSheffer_injective : Function.Injective (toSheffer : RiordanGroup K → ℕ → K[X]) := by
  intro x y hxy
  refine toExpArray_injective (funext fun n ↦ funext fun k ↦ ?_)
  rcases le_or_gt k n with hk | hk
  · have h := congrArg (fun s : ℕ → K[X] ↦ (s n).coeff k) hxy
    simp only [toSheffer_def, coeff_shefferPoly, ite_eq_left hk] at h
    rwa [toExpArray_def, toExpArray_def]
  · rw [toExpArray_def, toExpArray_def, expRiordanArray_eq_zero_of_lt _ x.constantCoeff_h hk,
      expRiordanArray_eq_zero_of_lt _ y.constantCoeff_h hk]

/-- Every Sheffer sequence comes from an element of the Riordan group. Shapiro et al.,
Theorem 6.13, p. 141. -/
theorem exists_toSheffer_eq {s : ℕ → K[X]} (hs : IsSheffer s) :
    ∃ x : RiordanGroup K, x.toSheffer = s := by
  obtain ⟨A, ψ, hA, hφ, hφ₁, rfl⟩ := hs.exists_eq_shefferPoly
  exact ⟨mk' A ψ hA.isUnit hφ hφ₁.isUnit, by rw [toSheffer_def, d_mk', h_mk']⟩

end RiordanGroup

variable (K) in
/-- The **Sheffer group**: the Sheffer sequences over `K`, a group under umbral composition
(`COMB.ShefferGroup.seq_mul`). Roman, Theorem 3.5.5, p. 44. -/
@[ext]
structure ShefferGroup where
  /-- The underlying polynomial sequence. -/
  seq : ℕ → K[X]
  isSheffer : IsSheffer seq

namespace RiordanGroup

variable (K) in
/-- The bijection of the Riordan group with the Sheffer sequences. -/
noncomputable def toShefferEquiv : RiordanGroup K ≃ ShefferGroup K :=
  Equiv.ofBijective (fun x ↦ ⟨x.toSheffer, x.isSheffer_toSheffer⟩)
    ⟨fun _ _ h ↦ toSheffer_injective (congrArg ShefferGroup.seq h), fun s ↦
      (exists_toSheffer_eq s.isSheffer).imp fun _ hx ↦ ShefferGroup.ext hx⟩

end RiordanGroup

/-- The group structure on Sheffer sequences, transported from the Riordan group; its product is
umbral composition (`COMB.ShefferGroup.seq_mul`). Roman, Theorem 3.5.5, p. 44. -/
noncomputable instance : Group (ShefferGroup K) :=
  (RiordanGroup.toShefferEquiv K).symm.group

namespace RiordanGroup

variable (K) in
/-- **The Riordan group is isomorphic to the Sheffer group**: `(d, h) ↦ shefferPoly d h`, the row
polynomials of the exponential Riordan array `[d, h]`. Shapiro et al., Theorem 6.13, p. 141. -/
noncomputable def shefferEquiv : RiordanGroup K ≃* ShefferGroup K :=
  ((toShefferEquiv K).symm.mulEquiv).symm

/-- The Sheffer sequence of `x` under `COMB.RiordanGroup.shefferEquiv`. Shapiro et al.,
Theorem 6.13, p. 141. -/
theorem seq_shefferEquiv (x : RiordanGroup K) :
    (shefferEquiv K x).seq = shefferPoly x.d x.h :=
  (rfl)

end RiordanGroup

namespace ShefferGroup

/-- A Sheffer group element is determined by its sequence. Roman, Theorem 3.5.5, p. 44. -/
theorem seq_injective : Function.Injective (seq : ShefferGroup K → ℕ → K[X]) :=
  fun _ _ h ↦ ShefferGroup.ext h

/-- The group law of the Sheffer group is umbral composition. Roman, Theorem 3.5.5, p. 44. -/
theorem seq_mul (r s : ShefferGroup K) : (r * s).seq = umbralComp r.seq s.seq := by
  obtain ⟨x, rfl⟩ := (RiordanGroup.shefferEquiv K).surjective r
  obtain ⟨y, rfl⟩ := (RiordanGroup.shefferEquiv K).surjective s
  rw [← map_mul, RiordanGroup.seq_shefferEquiv, RiordanGroup.seq_shefferEquiv,
    RiordanGroup.seq_shefferEquiv, ← RiordanGroup.toSheffer_def, ← RiordanGroup.toSheffer_def,
    ← RiordanGroup.toSheffer_def, RiordanGroup.toSheffer_mul]

/-- The identity of the Sheffer group is the sequence `(xⁿ)`. -/
theorem seq_one : (1 : ShefferGroup K).seq = fun n ↦ X ^ n := by
  rw [← map_one (RiordanGroup.shefferEquiv K), RiordanGroup.seq_shefferEquiv,
    ← RiordanGroup.toSheffer_def, RiordanGroup.toSheffer_one]

variable (K) in
/-- The subgroup of sequences of binomial type. -/
noncomputable def binomialTypeSubgroup : Subgroup (ShefferGroup K) :=
  (RiordanGroup.lagrangeSubgroup K).map (RiordanGroup.shefferEquiv K).toMonoidHom

/-- **Sequences of binomial type form a subgroup** of the Sheffer group. Roman, Theorem 3.5.5,
p. 44; Rota–Kahaner–Odlyzko, Theorem 7, p. 708. -/
theorem mem_binomialTypeSubgroup {s : ShefferGroup K} :
    s ∈ binomialTypeSubgroup K ↔ IsBinomialType s.seq := by
  rw [binomialTypeSubgroup, Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [RiordanGroup.mem_lagrangeSubgroup] at hx
    refine isBinomialType_iff_egf.mpr ⟨x.h, x.constantCoeff_h, x.isUnit_coeff_one_h.ne_zero,
      fun y ↦ ?_⟩
    rw [MulEquiv.coe_toMonoidHom, RiordanGroup.seq_shefferEquiv, hx,
      egf_shefferPoly _ x.constantCoeff_h, one_mul]
  · intro hs
    obtain ⟨ψ, hφ, hφ₁, h⟩ := isBinomialType_iff_egf.mp hs
    refine ⟨RiordanGroup.mk' 1 ψ (by rw [map_one]; exact isUnit_one) hφ hφ₁.isUnit, by
      rw [RiordanGroup.mem_lagrangeSubgroup, RiordanGroup.d_mk'], ShefferGroup.ext ?_⟩
    rw [MulEquiv.coe_toMonoidHom, RiordanGroup.seq_shefferEquiv, RiordanGroup.d_mk',
      RiordanGroup.h_mk']
    exact (eq_shefferPoly_of_egf hφ fun y ↦ by rw [h, one_mul]).symm

variable (K) in
/-- The subgroup of Appell sequences. -/
noncomputable def appellSubgroup : Subgroup (ShefferGroup K) :=
  (RiordanGroup.appellSubgroup K).map (RiordanGroup.shefferEquiv K).toMonoidHom

/-- **Appell sequences form a subgroup** of the Sheffer group. Rota–Kahaner–Odlyzko, Theorem 7,
Corollary 2, p. 709. -/
theorem mem_appellSubgroup {s : ShefferGroup K} :
    s ∈ appellSubgroup K ↔ IsAppell s.seq := by
  rw [appellSubgroup, Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [RiordanGroup.mem_appellSubgroup] at hx
    refine isAppell_iff_egf.mpr ⟨x.d, x.isUnit_constantCoeff_d.ne_zero, fun y ↦ ?_⟩
    rw [MulEquiv.coe_toMonoidHom, RiordanGroup.seq_shefferEquiv, hx,
      egf_shefferPoly _ PowerSeries.constantCoeff_X, PowerSeries.X_subst]
  · intro hs
    obtain ⟨A, hA, h⟩ := isAppell_iff_egf.mp hs
    refine ⟨RiordanGroup.mk' A PowerSeries.X hA.isUnit PowerSeries.constantCoeff_X
      (by simp), by rw [RiordanGroup.mem_appellSubgroup, RiordanGroup.h_mk'],
      ShefferGroup.ext ?_⟩
    rw [MulEquiv.coe_toMonoidHom, RiordanGroup.seq_shefferEquiv, RiordanGroup.d_mk',
      RiordanGroup.h_mk']
    exact (eq_shefferPoly_of_egf PowerSeries.constantCoeff_X fun y ↦ by
      rw [h, PowerSeries.X_subst]).symm

variable (K) in
/-- **The Appell group is isomorphic to the multiplicative group of power series with nonzero
constant term**: a unit `A` corresponds to the Appell sequence with generating function
`A(t) e^{xt}`. Shapiro et al., Theorem 6.14, p. 142, and p. 58; Roman, Theorem 3.5.5, p. 44. -/
noncomputable def appellEquiv : K⟦X⟧ˣ ≃* appellSubgroup K :=
  (RiordanGroup.appellEquiv K).trans
    ((RiordanGroup.shefferEquiv K).subgroupMap (RiordanGroup.appellSubgroup K))

/-- The Appell sequence of a unit `A` has generating function `A(t) e^{xt}`. Roman, Theorem 2.5.3,
p. 26. -/
theorem seq_appellEquiv (A : K⟦X⟧ˣ) :
    ((appellEquiv K A : appellSubgroup K) : ShefferGroup K).seq =
      shefferPoly (A : K⟦X⟧) PowerSeries.X := by
  rw [← RiordanGroup.d_appellEquiv A, ← RiordanGroup.h_appellEquiv A]
  rfl

end ShefferGroup

end COMB
