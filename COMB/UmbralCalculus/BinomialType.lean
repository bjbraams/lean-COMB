/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.UmbralCalculus.BasicSequence
public import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Data.Nat.Choose.Cast

/-!
# Sequences of binomial type

Let `K` be a field of characteristic `0`. A polynomial sequence `(pₙ)`, `deg pₙ = n`, is of
*binomial type* if `pₙ(x + y) = ∑ₖ C(n, k) pₖ(x) pₙ₋ₖ(y)` for all `n`, `x` and `y`. The
sequences of binomial type are exactly the basic sequences of delta operators (synopsis
item 11.3); the generating function `∑ pₙ(x) tⁿ / n! = e^{x f̄(t)}` of the basic sequence of
`f(D)` is `COMB.IsBasicSequence.egf_eq`.

The forward direction is the factorization `e^{(x + y) f̄} = e^{x f̄} e^{y f̄}` of the generating
function. For the converse, the delta operator is the linear operator with `Q pₙ = n pₙ₋₁`; the
binomial identity says that `Eʸ pₙ = ∑ₖ C(n, k) pₙ₋ₖ(y) pₖ`, from which `Q` commutes with the
shifts.

## Main definitions

* `COMB.IsBinomialType p`: `(pₙ)` is a polynomial sequence of binomial type.

## Main results

* `COMB.egf_eq_mul_iff`: a product formula for exponential generating functions is a binomial
  convolution of values.
* `COMB.eval_add_shefferPoly`: `sₙ(x + y) = ∑ₖ C(n, k) sₖ(x) pₙ₋ₖ(y)` for the Sheffer polynomials
  `sₙ` of `(g, φ)` and `pₙ` of `(1, φ)`.
* `COMB.IsBasicSequence.isBinomialType`: basic sequences of delta operators are of binomial type.
* `COMB.IsBinomialType.exists_isBasicSequence`: sequences of binomial type are basic sequences
  of delta operators.
* `COMB.isBinomialType_iff`: the characterization.
* `COMB.isBinomialType_iff_egf`: `(pₙ)` is of binomial type iff `∑ pₙ(x) tⁿ / n! = e^{x φ(t)}`
  for a series `φ` with `φ(0) = 0` and `φ'(0) ≠ 0`.

## References

* G.-C. Rota, D. Kahaner, A. Odlyzko, *On the foundations of combinatorial theory. VIII.
  Finite operator calculus*, J. Math. Anal. Appl. 42 (1973), Theorem 1, pp. 689–691.
* S. Roman, *The Umbral Calculus*, Academic Press, 1984, Theorem 2.4.7, p. 26.
* J. P. S. Kung, G.-C. Rota, C. H. Yan, *Combinatorics: The Rota Way*, Cambridge, 2009,
  Theorem 4.3.3, pp. 190–191.
-/

public section

open Polynomial Finset Nat
open PowerSeries (coeff constantCoeff mk exp rescale)
open scoped PowerSeries

namespace COMB

open _root_.COMB.PowerSeries

variable {K : Type*} [Field K] [CharZero K]

/-- A polynomial sequence `(pₙ)` (with `deg pₙ = n`) is of **binomial type** if
`pₙ(x + y) = ∑ₖ C(n, k) pₖ(x) pₙ₋ₖ(y)` for all `n` and all `x, y ∈ K`. Rota–Kahaner–Odlyzko,
p. 689. -/
def IsBinomialType (p : ℕ → K[X]) : Prop :=
  (∀ n, (p n).degree = n) ∧ ∀ n (x y : K),
    (p n).eval (x + y) = ∑ k ∈ range (n + 1), (n.choose k : K) * (p k).eval x * (p (n - k)).eval y

/-- The coefficients of a product of exponential generating functions are binomial
convolutions: `n! [tⁿ] (∑ bₙ(y) tⁿ/n!) (∑ cₙ(z) tⁿ/n!) = ∑ₖ C(n, k) bₖ(y) cₙ₋ₖ(z)`. -/
theorem coeff_egf_mul_egf (b c : ℕ → K[X]) (y z : K) (n : ℕ) :
    coeff n (egf b y * egf c z) = (n ! : K)⁻¹ *
      ∑ k ∈ range (n + 1), (n.choose k : K) * (b k).eval y * (c (n - k)).eval z := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j : ℕ ↦ (coeff i (egf b y) * coeff j (egf c z) : K)), mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [coeff_egf, coeff_egf, Nat.cast_choose K hkn]
  have := Nat.cast_ne_zero (R := K) |>.mpr (factorial_ne_zero k)
  have := Nat.cast_ne_zero (R := K) |>.mpr (factorial_ne_zero (n - k))
  have := Nat.cast_ne_zero (R := K) |>.mpr (factorial_ne_zero n)
  field_simp

/-- `∑ aₙ(x) tⁿ/n! = (∑ bₙ(y) tⁿ/n!) (∑ cₙ(z) tⁿ/n!)` if and only if
`aₙ(x) = ∑ₖ C(n, k) bₖ(y) cₙ₋ₖ(z)` for all `n`. -/
theorem egf_eq_mul_iff {a b c : ℕ → K[X]} {x y z : K} :
    egf a x = egf b y * egf c z ↔ ∀ n, (a n).eval x =
      ∑ k ∈ range (n + 1), (n.choose k : K) * (b k).eval y * (c (n - k)).eval z := by
  refine PowerSeries.ext_iff.trans (forall_congr' fun n ↦ ?_)
  rw [coeff_egf, coeff_egf_mul_egf]
  exact mul_right_inj' (inv_ne_zero (Nat.cast_ne_zero.mpr (factorial_ne_zero n)))

/-- If `∑ aₙ(x) tⁿ/n! = (∑ bₙ(y) tⁿ/n!) (∑ cₙ(z) tⁿ/n!)`, then
`aₙ(x) = ∑ₖ C(n, k) bₖ(y) cₙ₋ₖ(z)`. -/
theorem eval_eq_sum_of_egf_eq_mul {a b c : ℕ → K[X]} {x y z : K}
    (h : egf a x = egf b y * egf c z) (n : ℕ) :
    (a n).eval x = ∑ k ∈ range (n + 1), (n.choose k : K) * (b k).eval y * (c (n - k)).eval z :=
  egf_eq_mul_iff.mp h n

/-- **Sheffer identity** for Sheffer polynomials. If `φ(0) = 0`, the Sheffer polynomials `sₙ` of
`(g, φ)` and `pₙ` of `(1, φ)` satisfy `sₙ(x + y) = ∑ₖ C(n, k) sₖ(x) pₙ₋ₖ(y)`.
Rota–Kahaner–Odlyzko, Proposition 2, pp. 700–701; Roman, Theorem 2.3.9, p. 21. -/
theorem eval_add_shefferPoly (g : K⟦X⟧) {φ : K⟦X⟧} (hφ : constantCoeff φ = 0) (n : ℕ)
    (x y : K) :
    (shefferPoly g φ n).eval (x + y) = ∑ k ∈ range (n + 1),
      (n.choose k : K) * (shefferPoly g φ k).eval x * (shefferPoly 1 φ (n - k)).eval y := by
  refine eval_eq_sum_of_egf_eq_mul ?_ n
  rw [egf_shefferPoly _ hφ, egf_shefferPoly _ hφ, egf_shefferPoly _ hφ, one_mul,
    subst_rescale_exp_add hφ, mul_assoc]

/-- **Basic sequences are of binomial type.** Rota–Kahaner–Odlyzko, Theorem 1, p. 689. -/
theorem IsBasicSequence.isBinomialType {Q : Module.End K K[X]} (hQ : IsDeltaOperator Q)
    {p : ℕ → K[X]} (hp : IsBasicSequence Q p) : IsBinomialType p := by
  have hf := hQ.constantCoeff_indicator
  have hf₁ := hQ.coeff_one_indicator_ne_zero
  rw [← hQ.evalDeriv_indicator] at hp
  refine ⟨hp.degree_eq, fun n x y ↦ ?_⟩
  rw [hp.eq_shefferPoly hf hf₁]
  exact eval_add_shefferPoly 1 (PowerSeries.constantCoeff_substInvOfIsUnit _ _) n x y

namespace IsBinomialType

variable {p : ℕ → K[X]}

omit [CharZero K] in
/-- A sequence of binomial type has `deg pₙ = n`. Rota–Kahaner–Odlyzko, p. 689. -/
theorem degree_eq (hp : IsBinomialType p) (n : ℕ) : (p n).degree = n :=
  hp.1 n

omit [CharZero K] in
/-- The binomial identity `pₙ(x + y) = ∑ₖ C(n, k) pₖ(x) pₙ₋ₖ(y)`. -/
theorem eval_add (hp : IsBinomialType p) (n : ℕ) (x y : K) :
    (p n).eval (x + y) =
      ∑ k ∈ range (n + 1), (n.choose k : K) * (p k).eval x * (p (n - k)).eval y :=
  hp.2 n x y

omit [CharZero K] in
/-- The terms of a sequence of binomial type are nonzero. Rota–Kahaner–Odlyzko, p. 689. -/
theorem ne_zero (hp : IsBinomialType p) (n : ℕ) : p n ≠ 0 := by
  intro h
  have := hp.1 n
  rw [h, degree_zero] at this
  exact WithBot.bot_ne_coe this

omit [CharZero K] in
/-- A sequence of binomial type has `p₀ = 1`. -/
theorem zero_eq_one (hp : IsBinomialType p) : p 0 = 1 := by
  have h0 := eq_C_of_degree_eq_zero (hp.1 0)
  set c := (p 0).coeff 0
  have hc : c ≠ 0 := fun h ↦ hp.ne_zero 0 (by rw [h0, h, C_0])
  have h := hp.2 0 0 0
  simp only [h0, eval_C, zero_add, range_one, sum_singleton, choose_self, Nat.cast_one,
    one_mul, Nat.sub_self] at h
  rw [h0, (mul_eq_left₀ hc).mp h.symm, C_1]

omit [CharZero K] in
/-- A sequence of binomial type has `pₙ(0) = 0` for `n ≥ 1`. -/
theorem eval_zero (hp : IsBinomialType p) {n : ℕ} (hn : n ≠ 0) : (p n).eval 0 = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have h := hp.2 (m + 1) 0 0
    rw [add_zero, sum_range_succ, sum_range_succ', Nat.sub_self, hp.zero_eq_one] at h
    have hmid : ∑ k ∈ range m, ((m + 1).choose (k + 1) : K) * (p (k + 1)).eval 0 *
        (p (m + 1 - (k + 1))).eval 0 = 0 :=
      sum_eq_zero fun k hk ↦ by
        rw [ih (k + 1) (by simp at hk; omega) k.succ_ne_zero, mul_zero, zero_mul]
    rw [hmid, zero_add] at h
    simp only [choose_self, Nat.cast_one, one_mul, eval_one, mul_one, choose_zero_right,
      Nat.sub_zero] at h
    linear_combination -h

/-- The binomial identity as an identity of polynomials in `x`:
`Eʸ pₙ = ∑ₖ C(n, k) pₙ₋ₖ(y) pₖ`. -/
theorem taylor_eq_sum (hp : IsBinomialType p) (y : K) (n : ℕ) :
    taylor y (p n) = ∑ k ∈ range (n + 1), ((n.choose k : K) * (p (n - k)).eval y) • p k := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  refine Polynomial.funext fun x ↦ ?_
  rw [taylor_eval, hp.2 n x y, eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [eval_smul, smul_eq_mul]
  ring

/-- **Sequences of binomial type are basic sequences.** Every polynomial sequence of binomial
type is the basic sequence of a delta operator, namely of the operator `Q` with
`Q pₙ = n pₙ₋₁`. Rota–Kahaner–Odlyzko, Theorem 1, pp. 689–691. -/
theorem exists_isBasicSequence (hp : IsBinomialType p) :
    ∃ Q : Module.End K K[X], IsDeltaOperator Q ∧ IsBasicSequence Q p := by
  set S : Polynomial.Sequence K := ⟨p, hp.1⟩
  have hS : ∀ i, IsUnit (S i).leadingCoeff := fun i ↦
    (leadingCoeff_ne_zero.mpr (hp.ne_zero i)).isUnit
  set B := S.basis hS
  have hB : ∀ i, B i = p i := fun i ↦ S.basis_eq_self hS i
  set Q : Module.End K K[X] := B.constr K fun n ↦ (n : K) • p (n - 1)
  have hQ : ∀ n, Q (p n) = (n : K) • p (n - 1) := fun n ↦ by
    rw [← hB, Module.Basis.constr_basis]
  have hQsucc : ∀ n, Q (p (n + 1)) = ((n + 1 : ℕ) : K) • p n := fun n ↦ by
    rw [hQ, Nat.add_sub_cancel]
  -- `Q` commutes with the shifts.
  have hshift : Q ∈ shiftInvariant K := by
    refine mem_shiftInvariant.mpr fun a r ↦ ?_
    have := B.ext (f₁ := Q ∘ₗ (taylor a : Module.End K K[X]))
      (f₂ := (taylor a : Module.End K K[X]) ∘ₗ Q) fun n ↦ ?_
    · exact LinearMap.congr_fun this r
    rw [hB, LinearMap.comp_apply, LinearMap.comp_apply, hp.taylor_eq_sum, map_sum, hQ, map_smul]
    rcases n with _ | m
    · simp [hQ]
    rw [Nat.add_sub_cancel, hp.taylor_eq_sum, smul_sum, sum_range_succ']
    simp only [map_smul, hQ, Nat.cast_zero, zero_smul, smul_zero, add_zero, Nat.add_sub_cancel,
      smul_smul]
    refine sum_congr rfl fun j hj ↦ ?_
    congr 1
    rw [Nat.add_sub_add_right]
    have := Nat.add_one_mul_choose_eq m j
    have h' : ((m + 1 : ℕ) : K) * (m.choose j : K) = ((m + 1).choose (j + 1) : K) * (j + 1 : ℕ) :=
      by exact_mod_cast this
    linear_combination (-(p (m - j)).eval a) * h'
  -- `Q x` is a nonzero constant.
  have hp1 := eq_X_add_C_of_degree_eq_one (hp.1 1)
  rw [coeff_zero_eq_eval_zero, hp.eval_zero one_ne_zero, C_0, add_zero] at hp1
  set a := (p 1).leadingCoeff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr (hp.ne_zero 1)
  have hX : (X : K[X]) = a⁻¹ • p 1 := by
    rw [hp1, smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
  refine ⟨Q, IsDeltaOperator.intro hshift (inv_ne_zero ha) ?_, ⟨hp.1, hp.zero_eq_one,
    fun n hn ↦ hp.eval_zero hn, hQsucc⟩⟩
  rw [hX, map_smul, hQsucc 0, hp.zero_eq_one, Nat.cast_one, one_smul, smul_eq_C_mul, mul_one]

end IsBinomialType

/-- **Characterization of sequences of binomial type.** A polynomial sequence is of binomial type
if and only if it is the basic sequence of a delta operator. Rota–Kahaner–Odlyzko, Theorem 1,
pp. 689–691; Kung–Rota–Yan, Theorem 4.3.3, pp. 190–191. -/
theorem isBinomialType_iff {p : ℕ → K[X]} :
    IsBinomialType p ↔ ∃ Q : Module.End K K[X], IsDeltaOperator Q ∧ IsBasicSequence Q p :=
  ⟨IsBinomialType.exists_isBasicSequence, fun ⟨_, hQ, hp⟩ ↦ hp.isBinomialType hQ⟩

/-- A polynomial sequence is of binomial type if and only if its exponential generating function
is `e^{x φ(t)}` for a series `φ` with `φ(0) = 0` and `φ'(0) ≠ 0`; then `φ = f̄` where `f(D)` is
its delta operator. Roman, Theorem 2.4.3, p. 25. -/
theorem isBinomialType_iff_egf {p : ℕ → K[X]} :
    IsBinomialType p ↔ ∃ φ : K⟦X⟧, constantCoeff φ = 0 ∧ coeff 1 φ ≠ 0 ∧
      ∀ x, egf p x = (rescale x (exp K)).subst φ := by
  constructor
  · intro hp
    obtain ⟨Q, hQ, hpQ⟩ := hp.exists_isBasicSequence
    have hf := hQ.constantCoeff_indicator
    have hf₁ := hQ.coeff_one_indicator_ne_zero
    rw [← hQ.evalDeriv_indicator] at hpQ
    refine ⟨_, PowerSeries.constantCoeff_substInvOfIsUnit _ _, ?_, hpQ.egf_eq hf hf₁⟩
    rw [PowerSeries.coeff_one_substInvOfIsUnit]
    exact Units.ne_zero _
  · rintro ⟨φ, hφ, hφ₁, h⟩
    have hp : p = shefferPoly 1 φ := eq_shefferPoly_of_egf hφ fun x ↦ by rw [h, one_mul]
    -- `p` is the basic sequence of `f(D)`, `f` the compositional inverse of `φ`.
    set f := φ.substInvOfIsUnit hφ₁.isUnit
    have hf : constantCoeff f = 0 := PowerSeries.constantCoeff_substInvOfIsUnit _ _
    have hf₁ : coeff 1 f ≠ 0 := by
      rw [PowerSeries.coeff_one_substInvOfIsUnit]
      exact Units.ne_zero _
    have hinv : f.substInvOfIsUnit hf₁.isUnit = φ :=
      (PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X _ hf hf₁.isUnit
        (PowerSeries.HasSubst.of_constantCoeff_zero' hφ)
        (PowerSeries.subst_substInvOfIsUnit_left φ hφ hφ₁.isUnit)).symm
    have hb := isBasicSequence_shefferPoly hf hf₁
    rw [hinv, ← hp] at hb
    exact hb.isBinomialType ((isDeltaOperator_evalDeriv_iff f).mpr ⟨hf, hf₁⟩)

end COMB
