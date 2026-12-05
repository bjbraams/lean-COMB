/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.LinearCombination

/-!
# Gosper's algorithm

A sequence `t : ℕ → K` over a field `K` is a *hypergeometric term* if it satisfies a first-order
recurrence `p(k) t(k + 1) = q(k) t(k)` with polynomial coefficients, `p ≠ 0`. Gosper's algorithm
decides, for a hypergeometric term `t`, whether there is a hypergeometric term `z` with
`z(k + 1) - z(k) = t(k)`, and finds one if it exists (synopsis item 6.3). This file proves the
theorems on which the algorithm rests, over a field (of characteristic zero where stated):

* every such `z` is a rational multiple `z(k) = y(k) t(k)` of `t`;
* the ratio `t(k + 1) / t(k)` has a *Gosper–Petkovšek representation*
  `a(k) c(k + 1) / (b(k) c(k))` with `gcd (a(n), b(n + h)) = 1` for all `h ∈ ℕ`;
* with such a representation, a polynomial solution `x` of *Gosper's equation*
  `a(n) x(n + 1) - b(n - 1) x(n) = c(n)` gives the antidifference
  `z(k) = b(k - 1) x(k) t(k) / c(k)` (soundness);
* every rational solution of Gosper's equation is a polynomial, so a hypergeometric
  antidifference exists only if Gosper's equation has a polynomial solution (completeness);
* the degree of a polynomial solution is bounded in terms of `a`, `b`, `c`.

Rational functions of `k` are represented by pairs of polynomials, and identities between them
are stated with denominators cleared, so that they hold for every `k ∈ ℕ`.

## Main definitions

* `COMB.IsHypergeometricTerm t`: `t` satisfies `p(k) t(k + 1) = q(k) t(k)` for polynomials
  `p ≠ 0` and `q`.

## Main results

* `COMB.IsHypergeometricTerm.exists_eval_mul_eq_eval_mul`: a hypergeometric antidifference `z` of
  a sequence `t` with infinitely many nonzero terms is a rational multiple of `t`.
* `COMB.Gosper.exists_representation`: the Gosper–Petkovšek representation of a rational function.
* `COMB.Gosper.sub_eq_of_eq`: soundness of Gosper's algorithm.
* `COMB.Gosper.natDegree_eq_zero_of_eq`: a rational solution of Gosper's equation is a polynomial.
* `COMB.Gosper.exists_polynomial_solution`: completeness of Gosper's algorithm.
* `COMB.Gosper.natDegree_le_or_eq`: the degree bound for polynomial solutions.
* `COMB.Polynomial.exists_monic_irreducible_dvd_of_not_isCoprime`,
  `COMB.Polynomial.comp_X_add_C_comp_X_add_C`, `COMB.Polynomial.natDegree_comp_X_add_C`: common
  irreducible factors and shifts `X ↦ X + r` of polynomials.
* `COMB.Polynomial.natDegree_comp_X_add_one_sub_self_le`,
  `COMB.Polynomial.coeff_comp_X_add_one_sub_self`: degree and leading coefficient of the forward
  difference `x(n + 1) - x(n)` of a polynomial.

The Gosper–Petkovšek representation is obtained by minimizing `deg a + deg b` and then `deg c`;
this argument needs no assumption on the characteristic. The proof that rational solutions of
Gosper's equation are polynomials follows Petkovšek–Wilf–Zeilberger, Theorem 5.2.1, with common
roots in an algebraic closure in place of common irreducible factors.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, Section 5.1, pp. 75–76; the definition of a
  hypergeometric term over a field of characteristic 0, p. 77; equation (5.2.1), p. 77;
  Theorem 5.2.1, p. 78; Theorem 5.3.1, p. 84; Section 5.4, pp. 86–87.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Section 5.4, pp. 99–101.
-/

public section

open Filter Polynomial

namespace COMB

variable {K : Type*} [Field K]

/-- A sequence `t : ℕ → K` is a *hypergeometric term* if there are polynomials `p ≠ 0` and `q`
with `p(k) t(k + 1) = q(k) t(k)` for all `k ∈ ℕ`, that is, if `t(k + 1) / t(k)` is the rational
function `q / p` of `k`. See Petkovšek–Wilf–Zeilberger, p. 77. -/
def IsHypergeometricTerm (t : ℕ → K) : Prop :=
  ∃ p q : K[X], p ≠ 0 ∧ ∀ k : ℕ, p.eval (k : K) * t (k + 1) = q.eval (k : K) * t k

/-- Defining property of a hypergeometric term. -/
theorem isHypergeometricTerm_iff {t : ℕ → K} :
    IsHypergeometricTerm t ↔
      ∃ p q : K[X], p ≠ 0 ∧ ∀ k : ℕ, p.eval (k : K) * t (k + 1) = q.eval (k : K) * t k :=
  Iff.rfl

/-- **Rationality of hypergeometric antidifferences.** Over a field of characteristic zero, let
`z` be a hypergeometric term with `z(k + 1) - z(k) = t(k)` for all `k`, where `t(k) ≠ 0` for
infinitely many `k`. Then `z = y t` for a rational function `y = u / v`: there are polynomials
`u` and `v ≠ 0` with `v(k) z(k) = u(k) t(k)` for all `k ∈ ℕ`. See Petkovšek–Wilf–Zeilberger,
(5.2.1), p. 77, and Kauers–Paule, Section 5.4, pp. 99–101. -/
theorem IsHypergeometricTerm.exists_eval_mul_eq_eval_mul [CharZero K] {z t : ℕ → K}
    (hz : IsHypergeometricTerm z) (hzt : ∀ k, z (k + 1) - z k = t k) (ht : ∃ᶠ k in atTop, t k ≠ 0) :
    ∃ u v : K[X], v ≠ 0 ∧ ∀ k : ℕ, v.eval (k : K) * z k = u.eval (k : K) * t k := by
  obtain ⟨p, q, hp, hpq⟩ := hz
  have key (k : ℕ) : (q - p).eval (k : K) * z k = p.eval (k : K) * t k := by
    rw [eval_sub]
    linear_combination -(hpq k) + p.eval (k : K) * hzt k
  refine ⟨p, q - p, fun h0 ↦ hp ?_, key⟩
  refine p.eq_zero_of_infinite_isRoot (((Nat.frequently_atTop_iff_infinite.1 ht).image
    Nat.cast_injective.injOn).mono ?_)
  rintro _ ⟨k, hk, rfl⟩
  have := key k
  rw [h0, eval_zero, zero_mul, eq_comm, mul_eq_zero] at this
  exact this.resolve_right hk

namespace Polynomial

/-- Composing the shifts `X ↦ X + r` and `X ↦ X + s` gives the shift `X ↦ X + (r + s)`. -/
theorem comp_X_add_C_comp_X_add_C (f : K[X]) (r s : K) :
    (f.comp (X + C r)).comp (X + C s) = f.comp (X + C (r + s)) := by
  rw [comp_assoc, add_comp, X_comp, C_comp, C_add, add_assoc, add_comm (C s)]

/-- A shift `X ↦ X + r` preserves the degree of a polynomial. -/
theorem natDegree_comp_X_add_C (f : K[X]) (r : K) :
    (f.comp (X + C r)).natDegree = f.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

/-- Two polynomials that are not coprime, the first nonzero, have a monic irreducible common
factor. -/
theorem exists_monic_irreducible_dvd_of_not_isCoprime {x y : K[X]}
    (hx : x ≠ 0) (hxy : ¬IsCoprime x y) :
    ∃ u : K[X], Irreducible u ∧ u.Monic ∧ u ∣ x ∧ u ∣ y := by
  by_contra hcon
  refine hxy (isCoprime_of_irreducible_dvd (fun h ↦ hx h.1) fun z hz hzx hzy ↦ hcon ?_)
  have hz0 : z ≠ 0 := hz.ne_zero
  have hlc : z.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hz0
  have hdvd : z * C z.leadingCoeff⁻¹ ∣ z :=
    ⟨C z.leadingCoeff, by rw [mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, mul_one]⟩
  exact ⟨z * C z.leadingCoeff⁻¹,
    (irreducible_mul_isUnit (isUnit_C.2 (inv_ne_zero hlc).isUnit)).2 hz,
    monic_mul_leadingCoeff_inv hz0, hdvd.trans hzx, hdvd.trans hzy⟩

end Polynomial

namespace Gosper

/-- The relation `p / q = (a / b) · (c(n + 1) / c(n))` with `b`, `c` monic, with denominators
cleared. -/
private def IsRep (p q a b c : K[X]) : Prop :=
  b.Monic ∧ c.Monic ∧ p * b * c = q * a * c.comp (X + C 1)

/-- In a representation of a nonzero `p / q`, the polynomial `a` is nonzero. -/
private theorem IsRep.ne_zero {p q a b c : K[X]} (hp : p ≠ 0) (hR : IsRep p q a b c) :
    a ≠ 0 := by
  rintro rfl
  have := hR.2.2
  rw [mul_zero, zero_mul] at this
  exact mul_ne_zero (mul_ne_zero hp hR.1.ne_zero) hR.2.1.ne_zero this

/-- The telescoping product `u(n - m) ∏_{j < m} u(n - j) = u(n) ∏_{j < m} u(n - j - 1)`. -/
private theorem comp_mul_prod_comp_eq (u : K[X]) (m : ℕ) :
    u.comp (X + C (-(m : K))) *
        (∏ j ∈ Finset.range m, u.comp (X + C (-(j : K) - 1))).comp (X + C 1) =
      u * ∏ j ∈ Finset.range m, u.comp (X + C (-(j : K) - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_comp, Polynomial.comp_X_add_C_comp_X_add_C,
      show -(m : K) - 1 + 1 = -(m : K) by ring,
      show -((m + 1 : ℕ) : K) = -(m : K) - 1 by push_cast; ring]
    linear_combination (u.comp (X + C (-(m : K) - 1))) * ih

/-- A common factor of `a(n)` and `b(n + h)` can be moved into `c`, lowering `deg a + deg b`. -/
private theorem IsRep.reduce_shift {p q a b c u : K[X]} (hR : IsRep p q a b c) (ha : a ≠ 0)
    (h : ℕ) (hu : Irreducible u) (hum : u.Monic) (hua : u ∣ a)
    (hub : u ∣ b.comp (X + C (h : K))) :
    ∃ a' b' c', IsRep p q a' b' c' ∧ a'.natDegree + b'.natDegree < a.natDegree + b.natDegree := by
  obtain ⟨a₁, rfl⟩ := hua
  obtain ⟨w, hw⟩ := hub
  have hU : u.comp (X + C (-(h : K))) ≠ 0 := comp_X_add_C_ne_zero_iff.2 hu.ne_zero
  have hb : b = u.comp (X + C (-(h : K))) * w.comp (X + C (-(h : K))) := by
    have := congrArg (fun f ↦ f.comp (X + C (-(h : K)))) hw
    simpa only [mul_comp, Polynomial.comp_X_add_C_comp_X_add_C, add_neg_cancel, map_zero, add_zero,
      comp_X] using this
  have hwm : w.Monic := hum.of_mul_monic_left (hw ▸ hR.1.comp_X_add_C _)
  refine ⟨a₁, w.comp (X + C (-(h : K))),
    c * ∏ j ∈ Finset.range h, u.comp (X + C (-(j : K) - 1)),
    ⟨hwm.comp_X_add_C _, hR.2.1.mul (monic_prod_of_monic _ _ fun j _ ↦ hum.comp_X_add_C _), ?_⟩,
    ?_⟩
  · have h0 := hR.2.2
    rw [hb] at h0
    apply mul_left_cancel₀ hU
    rw [mul_comp]
    linear_combination (∏ j ∈ Finset.range h, u.comp (X + C (-(j : K) - 1))) * h0 -
      (q * a₁ * c.comp (X + C 1)) * comp_mul_prod_comp_eq u h
  · have hw₀ : w.comp (X + C (-(h : K))) ≠ 0 := comp_X_add_C_ne_zero_iff.2 hwm.ne_zero
    rw [natDegree_mul hu.ne_zero (right_ne_zero_of_mul ha), hb, natDegree_mul hU hw₀,
      Polynomial.natDegree_comp_X_add_C]
    have := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hu)
    omega

/-- A common factor of `a` and `c` can be removed from `c`, keeping `deg a + deg b` and lowering
`deg c`. -/
private theorem IsRep.reduce_left {p q a b c u : K[X]} (hR : IsRep p q a b c) (ha : a ≠ 0)
    (hu : Irreducible u) (hum : u.Monic) (hua : u ∣ a) (huc : u ∣ c) :
    ∃ a' c', IsRep p q a' b c' ∧ a'.natDegree = a.natDegree ∧ c'.natDegree < c.natDegree := by
  obtain ⟨a₁, rfl⟩ := hua
  obtain ⟨c₁, rfl⟩ := huc
  have ha₁ : a₁ ≠ 0 := right_ne_zero_of_mul ha
  have hc₁ : c₁.Monic := hum.of_mul_monic_left hR.2.1
  refine ⟨a₁ * u.comp (X + C 1), c₁, ⟨hR.1, hc₁, ?_⟩, ?_, ?_⟩
  · have h0 := hR.2.2
    rw [mul_comp] at h0
    apply mul_left_cancel₀ hu.ne_zero
    linear_combination h0
  · rw [natDegree_mul ha₁ (comp_X_add_C_ne_zero_iff.2 hu.ne_zero),
      Polynomial.natDegree_comp_X_add_C,
      natDegree_mul hu.ne_zero ha₁, add_comm]
  · rw [natDegree_mul hu.ne_zero hc₁.ne_zero]
    have := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hu)
    omega

/-- A common factor of `b(n)` and `c(n + 1)` can be removed from `c`, keeping `deg a + deg b` and
lowering `deg c`. -/
private theorem IsRep.reduce_right {p q a b c u : K[X]} (hR : IsRep p q a b c)
    (hu : Irreducible u) (hum : u.Monic) (hub : u ∣ b) (huc : u ∣ c.comp (X + C 1)) :
    ∃ b' c', IsRep p q a b' c' ∧ b'.natDegree = b.natDegree ∧ c'.natDegree < c.natDegree := by
  obtain ⟨b₁, rfl⟩ := hub
  obtain ⟨w, hw⟩ := huc
  have hU : u.comp (X + C (-1)) ≠ 0 := comp_X_add_C_ne_zero_iff.2 hu.ne_zero
  have hc : c = u.comp (X + C (-1)) * w.comp (X + C (-1)) := by
    have := congrArg (fun f ↦ f.comp (X + C (-1))) hw
    simpa only [mul_comp, Polynomial.comp_X_add_C_comp_X_add_C, add_neg_cancel, map_zero, add_zero,
      comp_X] using this
  have hwm : w.Monic := hum.of_mul_monic_left (hw ▸ hR.2.1.comp_X_add_C 1)
  have hb₁ : b₁.Monic := hum.of_mul_monic_left hR.1
  refine ⟨b₁ * u.comp (X + C (-1)), w.comp (X + C (-1)),
    ⟨hb₁.mul (hum.comp_X_add_C _), hwm.comp_X_add_C _, ?_⟩, ?_, ?_⟩
  · have h0 := hR.2.2
    rw [hw, hc] at h0
    rw [Polynomial.comp_X_add_C_comp_X_add_C, neg_add_cancel, map_zero, add_zero, comp_X]
    apply mul_left_cancel₀ hu.ne_zero
    linear_combination h0
  · rw [natDegree_mul hb₁.ne_zero hU, Polynomial.natDegree_comp_X_add_C,
      natDegree_mul hu.ne_zero hb₁.ne_zero,
      add_comm]
  · rw [hc, natDegree_mul hU (comp_X_add_C_ne_zero_iff.2 hwm.ne_zero),
      Polynomial.natDegree_comp_X_add_C,
      Polynomial.natDegree_comp_X_add_C]
    have := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hu)
    omega

/-- **Gosper–Petkovšek representation.** Over a field, every nonzero rational function `p / q`
can be written as `p / q = (a / b) · (c(n + 1) / c(n))` with polynomials `a ≠ 0` and monic `b`,
`c` such that `gcd (a(n), b(n + h)) = 1` for every `h ∈ ℕ`, `gcd (a(n), c(n)) = 1` and
`gcd (b(n), c(n + 1)) = 1`. Petkovšek–Wilf–Zeilberger, Theorem 5.3.1, p. 84, state it in
characteristic zero; the existence proof here, by minimizing `deg a + deg b` and then `deg c`,
does not use the characteristic. -/
theorem exists_representation {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ a b c : K[X], a ≠ 0 ∧ b.Monic ∧ c.Monic ∧ p * b * c = q * a * c.comp (X + 1) ∧
      (∀ h : ℕ, IsCoprime a (b.comp (X + C (h : K)))) ∧ IsCoprime a c ∧
      IsCoprime b (c.comp (X + 1)) := by
  classical
  have hex : ∃ n a b c, IsRep p q a b c ∧ a.natDegree + b.natDegree = n :=
    ⟨_, p * C q.leadingCoeff⁻¹, q * C q.leadingCoeff⁻¹, 1,
      ⟨monic_mul_leadingCoeff_inv hq, monic_one, by simp only [one_comp, mul_one]; ring⟩, rfl⟩
  have hex₂ : ∃ m a b c, IsRep p q a b c ∧ a.natDegree + b.natDegree = Nat.find hex ∧
      c.natDegree = m := by
    obtain ⟨a, b, c, h, hn⟩ := Nat.find_spec hex
    exact ⟨_, a, b, c, h, hn, rfl⟩
  obtain ⟨a, b, c, hR, hn, hm⟩ := Nat.find_spec hex₂
  have ha := hR.ne_zero hp
  have hX1 : (X + 1 : K[X]) = X + C 1 := by rw [C_1]
  refine ⟨a, b, c, ha, hR.1, hR.2.1, by rw [hX1]; exact hR.2.2, fun h ↦ ?_, ?_, ?_⟩ <;>
    by_contra hcop
  · obtain ⟨u, hu, hum, hua, hub⟩ :=
      Polynomial.exists_monic_irreducible_dvd_of_not_isCoprime ha hcop
    obtain ⟨a', b', c', hR', hlt⟩ := hR.reduce_shift ha h hu hum hua hub
    exact absurd (Nat.find_min' hex ⟨a', b', c', hR', rfl⟩) (by omega)
  · obtain ⟨u, hu, hum, hua, huc⟩ :=
      Polynomial.exists_monic_irreducible_dvd_of_not_isCoprime ha hcop
    obtain ⟨a', c', hR', hdeg, hlt⟩ := hR.reduce_left ha hu hum hua huc
    exact absurd (Nat.find_min' hex₂ ⟨a', b, c', hR', by omega, rfl⟩) (by omega)
  · rw [hX1] at hcop
    obtain ⟨u, hu, hum, hub, huc⟩ :=
      Polynomial.exists_monic_irreducible_dvd_of_not_isCoprime hR.1.ne_zero hcop
    obtain ⟨b', c', hR', hdeg, hlt⟩ := hR.reduce_right hu hum hub huc
    exact absurd (Nat.find_min' hex₂ ⟨a, b', c', hR', by omega, rfl⟩) (by omega)

/-- **Soundness of Gosper's algorithm.** Let `t : ℕ → K` satisfy
`b(k) c(k) t(k + 1) = a(k) c(k + 1) t(k)` for all `k ∈ ℕ`, where `c(k) ≠ 0` for all `k ∈ ℕ`, and
let the polynomial `x` solve Gosper's equation `a(n) x(n + 1) - b(n - 1) x(n) = c(n)`. Then
`z(k) = b(k - 1) x(k) t(k) / c(k)` satisfies `z(k + 1) - z(k) = t(k)` for all `k ∈ ℕ`.
See Petkovšek–Wilf–Zeilberger, p. 79. -/
theorem sub_eq_of_eq {a b c x : K[X]} {t z : ℕ → K} (hc : ∀ k : ℕ, c.eval (k : K) ≠ 0)
    (ht : ∀ k : ℕ, b.eval (k : K) * c.eval (k : K) * t (k + 1) =
      a.eval (k : K) * c.eval ((k : K) + 1) * t k)
    (hx : a * x.comp (X + 1) - b.comp (X - 1) * x = c)
    (hz : ∀ k : ℕ, c.eval (k : K) * z k = b.eval ((k : K) - 1) * x.eval (k : K) * t k) (k : ℕ) :
    z (k + 1) - z k = t k := by
  have hx' := congrArg (eval (k : K)) hx
  simp only [eval_sub, eval_mul, eval_comp, eval_add, eval_X, eval_one] at hx'
  have hz₁ := hz (k + 1)
  push_cast at hz₁
  rw [add_sub_cancel_right] at hz₁
  have hc₁ := hc (k + 1)
  push_cast at hc₁
  have key : c.eval ((k : K) + 1) * (c.eval (k : K) * (z (k + 1) - z k - t k)) = 0 := by
    linear_combination c.eval (k : K) * hz₁ + x.eval ((k : K) + 1) * ht k -
      c.eval ((k : K) + 1) * hz k + c.eval ((k : K) + 1) * t k * hx'
  rw [← sub_eq_zero]
  simpa [hc₁, hc k] using key

/-- **Rational solutions of Gosper's equation are polynomials.** Over a field of characteristic
zero, let `a, b, c` be polynomials with `gcd (a(n), b(n + h)) = 1` for every `h ∈ ℕ`, and let
`x = f / g` with coprime `f`, `g` and `g ≠ 0` satisfy Gosper's equation
`a(n) x(n + 1) - b(n - 1) x(n) = c(n)`, in the form
`a(n) f(n + 1) g(n) - b(n - 1) f(n) g(n + 1) = c(n) g(n) g(n + 1)`. Then `g` is constant.
See Petkovšek–Wilf–Zeilberger, Theorem 5.2.1, p. 78. -/
theorem natDegree_eq_zero_of_eq [CharZero K] {a b c f g : K[X]}
    (hab : ∀ h : ℕ, IsCoprime a (b.comp (X + C (h : K)))) (hfg : IsCoprime f g) (hg : g ≠ 0)
    (h : a * f.comp (X + 1) * g - b.comp (X - 1) * f * g.comp (X + 1) = c * g * g.comp (X + 1)) :
    g.natDegree = 0 := by
  classical
  let L := AlgebraicClosure K
  have nocommon {p q : K[X]} (hpq : IsCoprime p q) (β : L) (hp : aeval β p = 0) :
      aeval β q ≠ 0 := by
    obtain ⟨u, v, huv⟩ := hpq
    exact fun hq ↦ by simpa [hp, hq] using congrArg (aeval β) huv
  by_contra hdeg
  obtain ⟨α₀, hα₀⟩ := IsAlgClosed.exists_aeval_eq_zero L g
    (by rw [degree_eq_natDegree hg]; exact_mod_cast hdeg)
  set H : Set ℕ := {n | ∃ α : L, aeval α g = 0 ∧ aeval (α + n) g = 0} with hH
  have hfin : H.Finite := by
    let S := (g.aroots L).toFinset
    refine ((Finset.image (fun p : L × L ↦ p.2 - p.1) (S ×ˢ S)).finite_toSet.preimage
      (Nat.cast_injective (R := L)).injOn).subset ?_
    rintro n ⟨α, hα, hαn⟩
    have hg' : g.map (algebraMap K L) ≠ 0 := (Polynomial.map_ne_zero_iff
      (algebraMap K L).injective).2 hg
    simp only [Set.mem_preimage, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_product, Prod.exists]
    refine ⟨α, α + n, ⟨?_, ?_⟩, add_sub_cancel_left α _⟩ <;>
      simp [S, hg, hα, hαn]
  have h0 : 0 ∈ H := ⟨α₀, hα₀, by simpa using hα₀⟩
  obtain ⟨α, hα, hαN⟩ := Nat.sSup_mem ⟨0, h0⟩ hfin.bddAbove
  set N := sSup H
  have hN1 : N + 1 ∉ H := fun hmem ↦ by
    have := le_csSup hfin.bddAbove hmem
    omega
  have hE₁ := congrArg (aeval (α + N)) h
  have hE₂ := congrArg (aeval (α - 1)) h
  simp only [map_sub, map_mul, aeval_comp, map_add, aeval_X, map_one] at hE₁ hE₂
  have hg₁ : aeval (α + N + 1) g ≠ 0 := fun h' ↦ hN1 ⟨α, hα, by push_cast; rwa [← add_assoc]⟩
  have hb : aeval (α + N - 1) b = 0 := by
    rw [hαN] at hE₁
    have h3 : aeval (α + N - 1) b * aeval (α + N) f * aeval (α + N + 1) g = 0 := by
      linear_combination -hE₁
    simpa [nocommon hfg.symm _ hαN, hg₁] using h3
  have hg₂ : aeval (α - 1) g ≠ 0 := fun h' ↦ hN1 ⟨α - 1, h', by
    rw [Nat.cast_succ, show α - 1 + ((N : L) + 1) = α + N by ring]
    exact hαN⟩
  have ha : aeval (α - 1) a = 0 := by
    rw [sub_add_cancel, hα] at hE₂
    have h3 : aeval (α - 1) a * aeval α f * aeval (α - 1) g = 0 := by
      linear_combination hE₂
    simpa [nocommon hfg.symm _ hα, hg₂] using h3
  refine nocommon (hab N) (α - 1) ha ?_
  simp only [aeval_comp, map_add, aeval_X, map_natCast]
  rw [show α - 1 + (N : L) = α + N - 1 by ring]
  exact hb

/-- **Completeness of Gosper's algorithm.** Over a field of characteristic zero, let `t : ℕ → K`
satisfy `b(k) c(k) t(k + 1) = a(k) c(k + 1) t(k)` for all `k ∈ ℕ` and `t(k) ≠ 0` for infinitely
many `k`, where the polynomials `a, b` satisfy `gcd (a(n), b(n + h)) = 1` for every `h ∈ ℕ`. If
some hypergeometric term `z` satisfies `z(k + 1) - z(k) = t(k)` for all `k`, then Gosper's equation
`a(n) x(n + 1) - b(n - 1) x(n) = c(n)` has a polynomial solution `x`.
See Petkovšek–Wilf–Zeilberger, (5.2.1)–(5.2.6), pp. 77–78, and Theorem 5.2.1, p. 78. -/
theorem exists_polynomial_solution [CharZero K] {a b c : K[X]}
    (hab : ∀ h : ℕ, IsCoprime a (b.comp (X + C (h : K)))) {t z : ℕ → K}
    (ht : ∃ᶠ k in atTop, t k ≠ 0)
    (hrat : ∀ k : ℕ, b.eval (k : K) * c.eval (k : K) * t (k + 1) =
      a.eval (k : K) * c.eval ((k : K) + 1) * t k)
    (hz : IsHypergeometricTerm z) (hzt : ∀ k, z (k + 1) - z k = t k) :
    ∃ x : K[X], a * x.comp (X + 1) - b.comp (X - 1) * x = c := by
  classical
  have hX1 : (X + 1 : K[X]) = X + C 1 := by rw [C_1]
  have hXm1 : (X - 1 : K[X]) = X + C (-1) := by rw [C_neg, C_1, sub_eq_add_neg]
  by_cases hb : b = 0
  · have hc0 : c = 0 := by
      obtain ⟨r, hr, hra⟩ :=
        Polynomial.isUnit_iff.1 (isCoprime_zero_right.1 (by simpa [hb] using hab 0))
      refine c.eq_zero_of_infinite_isRoot (((Nat.frequently_atTop_iff_infinite.1 ht).image
        (f := fun k : ℕ ↦ (k : K) + 1)
        (fun x _ y _ h ↦ Nat.cast_injective (add_right_cancel h))).mono ?_)
      rintro _ ⟨k, hk, rfl⟩
      have := hrat k
      simp only [hb, eval_zero, zero_mul, ← hra, eval_C] at this
      simpa [hr.ne_zero, show t k ≠ 0 from hk] using this.symm
    exact ⟨0, by simp [hc0]⟩
  obtain ⟨u, v, hv, huv⟩ := hz.exists_eval_mul_eq_eval_mul hzt ht
  set P := a * c.comp (X + 1) * v * u.comp (X + 1) - b * c * u * v.comp (X + 1) -
    b * c * v * v.comp (X + 1) with hP
  have hP0 : P = 0 := by
    refine P.eq_zero_of_infinite_isRoot (((Nat.frequently_atTop_iff_infinite.1 ht).image
      Nat.cast_injective.injOn).mono ?_)
    rintro _ ⟨k, hk, rfl⟩
    have h1 := huv (k + 1)
    push_cast at h1
    have key : t k * P.eval (k : K) = 0 := by
      simp only [hP, eval_sub, eval_mul, eval_comp, eval_add, eval_X, eval_one]
      linear_combination (-(v.eval (k : K) * u.eval ((k : K) + 1))) * hrat k +
        (-(b.eval (k : K) * c.eval (k : K) * v.eval (k : K))) * h1 +
        (b.eval (k : K) * c.eval (k : K) * v.eval ((k : K) + 1)) * huv k +
        (b.eval (k : K) * c.eval (k : K) * v.eval (k : K) * v.eval ((k : K) + 1)) * hzt k
    exact (mul_eq_zero.1 key).resolve_left hk
  set F := c * u
  set G := b.comp (X - 1) * v
  have hG : G ≠ 0 := mul_ne_zero (by rw [hXm1]; exact comp_X_add_C_ne_zero_iff.2 hb) hv
  have hFG : a * F.comp (X + 1) * G - b.comp (X - 1) * F * G.comp (X + 1) =
      c * G * G.comp (X + 1) := by
    have hbb : (b.comp (X - 1)).comp (X + 1) = b := by
      rw [comp_assoc]; simp
    simp only [F, G, mul_comp, hbb]
    linear_combination (b.comp (X - 1)) * hP0
  set d := GCDMonoid.gcd F G
  have hd : d ≠ 0 := gcd_ne_zero_of_right hG
  have hFf : d * (F / d) = F := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left F G)
  have hGg : d * (G / d) = G := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right F G)
  have hd1 : d.comp (X + 1) ≠ 0 := by rw [hX1]; exact comp_X_add_C_ne_zero_iff.2 hd
  have hfg : a * (F / d).comp (X + 1) * (G / d) - b.comp (X - 1) * (F / d) * (G / d).comp (X + 1) =
      c * (G / d) * (G / d).comp (X + 1) := by
    apply mul_left_cancel₀ (mul_ne_zero hd hd1)
    rw [← hFf, ← hGg, mul_comp, mul_comp] at hFG
    linear_combination hFG
  obtain ⟨g₀, hG₀⟩ : ∃ g₀, G / d = C g₀ := ⟨_, eq_C_of_natDegree_eq_zero
    (natDegree_eq_zero_of_eq hab (isCoprime_div_gcd_div_gcd hG) (right_div_gcd_ne_zero hG) hfg)⟩
  have hg₀ : g₀ ≠ 0 := by
    rintro rfl
    exact right_div_gcd_ne_zero hG (by rw [hG₀, C_0])
  refine ⟨C g₀⁻¹ * (F / d), ?_⟩
  rw [hG₀, C_comp] at hfg
  apply mul_left_cancel₀ (C_ne_zero.2 hg₀)
  have hinv : C g₀⁻¹ * C g₀ = 1 := by rw [← C_mul, inv_mul_cancel₀ hg₀, C_1]
  rw [mul_comp, C_comp]
  linear_combination (C g₀⁻¹) * hfg + (c * C g₀) * hinv

/-- The forward difference `x(n + 1) - x(n)` of a polynomial `x` of degree `d` has degree at most
`d - 1`. -/
theorem _root_.COMB.Polynomial.natDegree_comp_X_add_one_sub_self_le (x : K[X]) :
    (x.comp (X + 1) - x).natDegree ≤ x.natDegree - 1 := by
  rw [show (X + 1 : K[X]) = X + C 1 by rw [C_1], ← taylor_apply, natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rcases (show x.natDegree ≤ N by omega).eq_or_lt with h | h
  · rw [coeff_sub, ← h, coeff_taylor_natDegree, leadingCoeff, sub_self]
  · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt h,
      coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor]), sub_zero]

/-- The coefficient of `n^(d - 1)` in the forward difference `x(n + 1) - x(n)` of a polynomial
`x` of degree `d` is `d` times the leading coefficient of `x`. -/
theorem _root_.COMB.Polynomial.coeff_comp_X_add_one_sub_self (x : K[X]) :
    (x.comp (X + 1) - x).coeff (x.natDegree - 1) = x.natDegree * x.leadingCoeff := by
  rw [show (X + 1 : K[X]) = X + C 1 by rw [C_1], ← taylor_apply]
  rcases Nat.eq_zero_or_eq_succ_pred x.natDegree with h | h
  · rw [eq_C_of_natDegree_eq_zero h]
    simp
  · set e := x.natDegree.pred
    rw [h, Nat.succ_sub_one, coeff_sub, taylor_coeff,
      eval_eq_sum_range' (n := 2) (lt_of_le_of_lt (natDegree_hasseDeriv_le x e) (by omega)),
      leadingCoeff, h]
    simp [Finset.sum_range_succ, hasseDeriv_coeff, add_comm 1 e]

/-- **Degree bound for Gosper's equation.** Let the polynomial `x` solve
`a(n) x(n + 1) - b(n - 1) x(n) = c(n)`. Then either `deg x ≤ deg c + 1`, or `λ d = B - A` for
`d = deg x`, where `λ` is the leading coefficient of `a`, `k` the degree of `a`, and `A`, `B` are
the coefficients of `n^(k - 1)` in `a(n)` and `b(n - 1)`. When `a` and `b`
differ in degree or in leading coefficient the first case holds, and in characteristic zero the
second case determines `d`.
See Petkovšek–Wilf–Zeilberger, Section 5.4, pp. 86–87. -/
theorem natDegree_le_or_eq {a b c x : K[X]} (hx : a * x.comp (X + 1) - b.comp (X - 1) * x = c) :
    x.natDegree ≤ c.natDegree + 1 ∨
      (x.natDegree : K) * a.leadingCoeff =
        (b.comp (X - 1)).coeff (a.natDegree - 1) - a.coeff (a.natDegree - 1) := by
  rcases Nat.eq_zero_or_pos x.natDegree with hd | hd
  · exact Or.inl (by omega)
  have hx0 : x ≠ 0 := by rintro rfl; simp at hd
  set e := a - b.comp (X - 1) with he
  set D := x.comp (X + 1) - x with hD
  have hc : c = a * D + e * x := by rw [← hx, hD, he]; ring
  have hDdeg : D.natDegree ≤ x.natDegree - 1 :=
    COMB.Polynomial.natDegree_comp_X_add_one_sub_self_le x
  by_cases hB : e ≠ 0 ∧ a.natDegree ≤ e.natDegree
  · left
    have h1 : (a * D).natDegree < (e * x).natDegree := by
      rw [natDegree_mul hB.1 hx0]
      calc (a * D).natDegree ≤ a.natDegree + D.natDegree := natDegree_mul_le
        _ < e.natDegree + x.natDegree := by omega
    rw [hc, natDegree_add_eq_right_of_natDegree_lt h1, natDegree_mul hB.1 hx0]
    omega
  have hm : e = 0 ∨ e.natDegree + 1 ≤ a.natDegree := by
    by_cases he0 : e = 0
    · exact Or.inl he0
    · exact Or.inr (by have := not_and.1 hB he0; omega)
  have hex : (e * x).coeff (a.natDegree + x.natDegree - 1) =
      e.coeff (a.natDegree - 1) * x.leadingCoeff := by
    rcases hm with he0 | hm
    · simp [he0]
    · rw [show a.natDegree + x.natDegree - 1 = (a.natDegree - 1) + x.natDegree by omega,
        coeff_mul_add_eq_of_natDegree_le (by omega) le_rfl, leadingCoeff]
  have hax : (a * D).coeff (a.natDegree + x.natDegree - 1) =
      a.leadingCoeff * (x.natDegree * x.leadingCoeff) := by
    rw [show a.natDegree + x.natDegree - 1 = a.natDegree + (x.natDegree - 1) by omega,
      coeff_mul_add_eq_of_natDegree_le le_rfl hDdeg, hD,
      COMB.Polynomial.coeff_comp_X_add_one_sub_self]
    rfl
  by_cases hbr : (x.natDegree : K) * a.leadingCoeff + e.coeff (a.natDegree - 1) = 0
  · right
    rw [he, coeff_sub] at hbr
    linear_combination hbr
  · left
    have hcoef : c.coeff (a.natDegree + x.natDegree - 1) ≠ 0 := by
      rw [hc, coeff_add, hax, hex]
      have hlc : x.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hx0
      intro h0
      exact hbr (by
        have : x.leadingCoeff * ((x.natDegree : K) * a.leadingCoeff +
          e.coeff (a.natDegree - 1)) = 0 := by linear_combination h0
        simpa [hlc] using this)
    have := le_natDegree_of_ne_zero hcoef
    omega

end Gosper

end COMB
