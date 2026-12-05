/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.PowerSeries.Swap

/-!
# Power series in two variables as iterated power series

A power series `G ∈ R⟦X⟧⟦X⟧` is read as a power series in two variables, an outer variable `x`
and an inner variable `y`: the coefficient of `xᵐ yⁿ` is `coeff n (coeff m G)`. This file sets up
two ring homomorphisms used to study diagonals of rational power series.

* `COMB.MvPowerSeries.toIterated` identifies `R⟦x, y⟧`, as `MvPowerSeries (Fin 2) R`, with
  `R⟦X⟧⟦X⟧`.
* `COMB.PowerSeries.rescaleInner` is the substitution `G(x, y) ↦ G(x, x y)`. It sends the
  monomial `xᵐ yⁿ` to `xᵐ⁺ⁿ yⁿ`, so the diagonal coefficient of `xⁿ yⁿ` in `rescaleInner G` is the
  coefficient of `x⁰ yⁿ` in `G`.

The main lemma `COMB.PowerSeries.coeff_coeff_eq_zero_of_mul_rescaleInner_eq` is a formal version
of the statement that a rational function `r(s) / g(s)` with `deg r < deg g`, where `g` is monic
of degree `k` with all lower coefficients small, has an expansion in negative powers of `s` only:
under the substitution `x = s`, `y = t / s`, the series `Z` with `Z · g(x, x y) = r(x, x y)` has no
coefficients on or below the diagonal.

## Main definitions

* `COMB.PowerSeries.rescaleInner`: the ring homomorphism `G(x, y) ↦ G(x, x y)` of `R⟦X⟧⟦X⟧`.
* `COMB.MvPowerSeries.toIterated`: the ring homomorphism `R⟦x, y⟧ → R⟦X⟧⟦X⟧`.

## Main results

* `COMB.PowerSeries.coeff_coeff_rescaleInner`: the coefficients of `rescaleInner G`.
* `COMB.PowerSeries.coeff_coeff_eq_zero_of_mul_rescaleInner_eq`: vanishing of the coefficients on
  and below the diagonal of a quotient by a distinguished polynomial.
* `COMB.PowerSeries.coeff_coeff_eq_of_mul_rescaleInner_eq`: the diagonal coefficients of `G` with
  `G · g(x, x y) = g(x, x y) q(x, x y) + r(x, x y)` are those of `q(0, y)`.
* `COMB.MvPowerSeries.coeff_coeff_toIterated`, `COMB.MvPowerSeries.toIterated_coe`: the
  coefficients of `toIterated F`, and its value on a polynomial.

The construction of `rescaleInner` uses TauCeti's exchange of variables `PowerSeries.swap`.
-/

public section

open scoped Polynomial PowerSeries

namespace COMB

namespace PowerSeries

open _root_.PowerSeries

variable {R : Type*} [CommRing R]

/-- The substitution `G(x, y) ↦ G(x, x y)` on power series in an outer variable `x` and an inner
variable `y`: it exchanges the variables, rescales the new outer variable `y` by `x`, and exchanges
the variables back. -/
noncomputable def rescaleInner : R⟦X⟧⟦X⟧ →+* R⟦X⟧⟦X⟧ :=
  swap.comp ((rescale X).comp swap)

/-- The coefficient of `xᵐ yⁿ` in `G(x, x y)` is the coefficient of `xᵐ⁻ⁿ yⁿ` in `G` when `n ≤ m`,
and zero otherwise. -/
theorem coeff_coeff_rescaleInner (G : R⟦X⟧⟦X⟧) (m n : ℕ) :
    coeff n (coeff m (rescaleInner G)) = if n ≤ m then coeff n (coeff (m - n) G) else 0 := by
  simp [rescaleInner, coeff_rescale, coeff_X_pow_mul']

/-- The coefficients of `g(x, x y)` for a polynomial `g` in `x` over `R⟦y⟧`. -/
theorem coeff_coeff_rescaleInner_coe (g : R⟦X⟧[X]) (m n : ℕ) :
    coeff n (coeff m (rescaleInner (g : R⟦X⟧⟦X⟧))) =
      if n ≤ m then coeff n (g.coeff (m - n)) else 0 := by
  rw [coeff_coeff_rescaleInner, Polynomial.coeff_coe]

/-- Rescaling fixes constant power series. -/
theorem rescale_C (a c : R) : rescale a (C c) = C c := by
  ext n
  rcases n with _ | n <;> simp [coeff_rescale, coeff_C]

/-- Constants are fixed by `rescaleInner`. -/
@[simp]
theorem rescaleInner_C_C (a : R) : rescaleInner (C (C a) : R⟦X⟧⟦X⟧) = C (C a) := by
  simp [rescaleInner, swap_C, rescale_C]

/-- The outer variable `x` is fixed by `rescaleInner`. -/
@[simp]
theorem rescaleInner_X : rescaleInner (X : R⟦X⟧⟦X⟧) = X := by
  simp [rescaleInner, swap_X, rescale_C]

/-- The inner variable `y` is sent to `x y`. -/
@[simp]
theorem rescaleInner_C_X : rescaleInner (C X : R⟦X⟧⟦X⟧) = X * C X := by
  simp [rescaleInner, swap_X, swap_C, rescale_X, mul_comm]

/-- Let `g` be a monic polynomial of degree `k` in `x` over `R⟦y⟧` whose coefficients below the
leading one have zero constant term, and let `r` be a polynomial of degree less than `k`. If
`Z · g(x, x y) = r(x, x y)`, then the coefficient of `xᵐ yⁿ` in `Z` vanishes whenever `n ≤ m`. In
the variables `s = x`, `t = x y` this says that `r(s, t) / g(s, t)` only involves negative powers
of `s`. -/
theorem coeff_coeff_eq_zero_of_mul_rescaleInner_eq {Z : R⟦X⟧⟦X⟧} {g r : R⟦X⟧[X]}
    (hg : g.Monic) (hlow : ∀ i < g.natDegree, constantCoeff (g.coeff i) = 0)
    (hr : r.degree < g.natDegree) (h : Z * rescaleInner g = rescaleInner r) :
    ∀ n m, n ≤ m → coeff n (coeff m Z) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m hnm
  set k := g.natDegree
  -- Compare the coefficients of `x^(m + k) yⁿ` on both sides.
  have key := congrArg (fun G ↦ coeff n (coeff (m + k) G)) h
  simp only [coeff_coeff_rescaleInner_coe] at key
  rw [Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr (by norm_cast; omega)),
    map_zero, ite_self, coeff_mul, map_sum] at key
  simp only [coeff_mul, coeff_coeff_rescaleInner_coe] at key
  rw [Finset.sum_eq_single (m, k), Finset.sum_eq_single (n, 0)] at key
  · simpa [show g.coeff k = 1 from hg.coeff_natDegree] using key
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hb : b ≠ 0 := fun hb ↦ hne (by simp_all)
    rw [ih a (by omega) m (by omega), zero_mul]
  · simp
  · rintro ⟨c, d⟩ hcd hne
    rw [Finset.mem_antidiagonal] at hcd
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    split_ifs with h1
    · rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb
        rcases lt_trichotomy d k with hd | hd | hd
        · simp [hlow d hd]
        · exact absurd (by simp only [Prod.mk.injEq]; omega) hne
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      · by_cases h2 : d - b ≤ k
        · rw [ih a (by omega) c (by omega), zero_mul]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, mul_zero]
    · rw [mul_zero]
  · simp

/-- Let `g` be as in `coeff_coeff_eq_zero_of_mul_rescaleInner_eq`. If
`G · g(x, x y) = g(x, x y) q(x, x y) + r(x, x y)` with `deg r < deg g`, then the diagonal
coefficient of `xⁿ yⁿ` in `G` is the coefficient of `yⁿ` in `q(0, y)`. -/
theorem coeff_coeff_eq_of_mul_rescaleInner_eq {G q : R⟦X⟧⟦X⟧} {g r : R⟦X⟧[X]}
    (hg : g.Monic) (hlow : ∀ i < g.natDegree, constantCoeff (g.coeff i) = 0)
    (hr : r.degree < g.natDegree)
    (h : G * rescaleInner g = rescaleInner g * rescaleInner q + rescaleInner r) (n : ℕ) :
    coeff n (coeff n G) = coeff n (constantCoeff q) := by
  have hZ := coeff_coeff_eq_zero_of_mul_rescaleInner_eq (Z := G - rescaleInner q) hg hlow hr
    (by rw [sub_mul, h]; ring) n n le_rfl
  rw [map_sub, map_sub, sub_eq_zero, coeff_coeff_rescaleInner] at hZ
  simpa using hZ

end PowerSeries

namespace MvPowerSeries

open _root_.PowerSeries

variable {R : Type*} [CommRing R]

/-- The identification of power series in two variables `x = X 0` and `y = X 1` with iterated
power series, `x` being the outer and `y` the inner variable. -/
noncomputable def toIterated : MvPowerSeries (Fin 2) R →+* R⟦X⟧⟦X⟧ :=
  (map (_root_.MvPowerSeries.renameEquiv R (Equiv.equivPUnit (Fin 1))).toRingHom).comp
    (_root_.MvPowerSeries.finSuccEquiv R 1).toRingHom

/-- The coefficient of `xᵐ yⁿ` in `toIterated F` is the coefficient of `xᵐ yⁿ` in `F`. -/
theorem coeff_coeff_toIterated (F : MvPowerSeries (Fin 2) R) (m n : ℕ) :
    coeff n (coeff m (toIterated F)) =
      _root_.MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) F := by
  rw [toIterated, RingHom.comp_apply, coeff_map]
  have h1 : (Finsupp.single () n : Unit →₀ ℕ) =
      Finsupp.embDomain (Equiv.equivPUnit (Fin 1)).toEmbedding (Finsupp.single 0 n) := by
    simp [Finsupp.embDomain_single]
  have h2 : (Finsupp.single 0 n : Fin 1 →₀ ℕ).cons m =
      Finsupp.single 0 m + Finsupp.single 1 n := by
    ext i
    fin_cases i
    · simp
    · simpa using Finsupp.cons_succ (M := ℕ) (n := 1) (i := 0) m (Finsupp.single 0 n)
  rw [PowerSeries.coeff_def (s := Finsupp.single () n) (by simp), h1]
  erw [_root_.MvPowerSeries.coeff_embDomain_rename]
  erw [_root_.MvPowerSeries.coeff_coeff_finSuccEquiv, h2]

/-- Constants are sent to constants. -/
@[simp]
theorem toIterated_C (a : R) : toIterated (_root_.MvPowerSeries.C a) = C (C a) := by
  ext m n
  rw [coeff_coeff_toIterated, _root_.MvPowerSeries.coeff_C, coeff_C]
  rcases m with _ | m <;> rcases n with _ | n <;> simp [Finsupp.ext_iff, Fin.forall_fin_two]

/-- The variable `X 0` becomes the outer variable. -/
@[simp]
theorem toIterated_X_zero :
    toIterated (_root_.MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) = X := by
  simp [toIterated]

/-- The variable `X 1` becomes the inner variable. -/
@[simp]
theorem toIterated_X_one :
    toIterated (_root_.MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = C X := by
  ext m n
  rw [coeff_coeff_toIterated, _root_.MvPowerSeries.coeff_X, coeff_C]
  rcases m with _ | m
  · rcases n with _ | _ | n <;> simp [Finsupp.ext_iff, Fin.forall_fin_two, coeff_X]
  · simp [Finsupp.ext_iff, Fin.forall_fin_two]

/-- The image of a polynomial `Q = ∑ qₑ x^(e 0) y^(e 1)` under `toIterated`. -/
theorem toIterated_coe (Q : MvPolynomial (Fin 2) R) :
    toIterated (Q : MvPowerSeries (Fin 2) R) =
      ∑ e ∈ Q.support, C (C (Q.coeff e)) * X ^ (e 0) * (C X) ^ (e 1) := by
  conv_lhs => rw [Q.as_sum]
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [mul_assoc]

end MvPowerSeries

end COMB
