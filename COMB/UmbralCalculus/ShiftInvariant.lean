/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Roots

/-!
# Shift-invariant operators on polynomials

Let `R` be a commutative semiring. A power series `f = ∑ fₖ tᵏ` over `R` acts on `R[X]` as the
operator `f(D) = ∑ fₖ Dᵏ`, where `D` is the derivative; the sum is finite on each polynomial since
`Dᵏ p = 0` for `k > deg p`. This action, `COMB.PowerSeries.evalDeriv`, is an `R`-algebra
homomorphism from `R⟦X⟧` to the endomorphisms of `R[X]`.

A linear operator `T` on `R[X]` is *shift-invariant* if it commutes with every shift
`Eᵃ : p(x) ↦ p(x + a)`, which is Mathlib's `Polynomial.taylor a`. The shift-invariant operators
form a subalgebra, `COMB.shiftInvariant R`. Over a field `K` of characteristic `0` every
shift-invariant operator is `T = f(D)` for a unique `f ∈ K⟦X⟧`, namely its *indicator*
`f(t) = ∑ₖ (T xᵏ)(0) tᵏ / k!`, and `f ↦ f(D)` is an algebra isomorphism from `K⟦X⟧` onto the
shift-invariant operators. In particular `Eᵃ = e^{aD}` and `Δ = E¹ - I = e^D - 1`. This is
synopsis item 11.1.

## Main definitions

* `COMB.PowerSeries.evalDeriv f`: the operator `f(D)` on `R[X]`.
* `COMB.PowerSeries.evalDerivAlgHom`: `f ↦ f(D)` as an algebra homomorphism.
* `COMB.shiftInvariant R`: the subalgebra of shift-invariant operators.
* `COMB.indicator T`: the indicator series `∑ₖ (T xᵏ)(0) tᵏ / k!` of an operator.
* `COMB.shiftInvariantEquiv K`: the algebra isomorphism `K⟦X⟧ ≃ₐ[K] shiftInvariant K`.

## Main results

* `COMB.PowerSeries.evalDeriv_mul`: `(f g)(D) = f(D) ∘ g(D)`.
* `COMB.indicator_evalDeriv`: the indicator of `f(D)` is `f`.
* `COMB.evalDeriv_indicator`: every shift-invariant operator is `f(D)` for its indicator `f`.
* `COMB.existsUnique_evalDeriv_eq`: the representation `T = f(D)` is unique.
* `COMB.taylor_eq_evalDeriv_exp`: `Eᵃ = e^{aD}`.
* `COMB.taylor_one_sub_one_eq_evalDeriv`: `Δ = e^D - 1`.

## References

* G.-C. Rota, D. Kahaner, A. Odlyzko, *On the foundations of combinatorial theory. VIII.
  Finite operator calculus*, J. Math. Anal. Appl. 42 (1973): Section 2, p. 687, Theorem 2,
  p. 691, Theorem 3, p. 692, and Section 4, p. 694.
* S. Roman, *The Umbral Calculus*, Academic Press, 1984: (2.2.2), p. 12, (2.2.3), p. 13, p. 14,
  and Theorem 2.2.7 with Corollaries 2.2.8–2.2.9, pp. 15–17.
* J. P. S. Kung, G.-C. Rota, C. H. Yan, *Combinatorics: The Rota Way*, Cambridge, 2009:
  4.3.1, p. 189, and 4.3.5, p. 194.
-/

public section

open Polynomial Finset Nat
open PowerSeries (coeff constantCoeff mk exp rescale)
open scoped PowerSeries

namespace COMB

namespace PowerSeries

variable {R : Type*} [CommSemiring R]

/-- The iterated derivative `Dᵏ` as a power of the derivative endomorphism. -/
theorem derivative_pow_apply (k : ℕ) (p : R[X]) :
    ((derivative : Module.End R R[X]) ^ k) p = derivative^[k] p :=
  pow_apply_eq_iterate _ _ _

/-- The operator `f(D) = ∑ fₖ Dᵏ` applied to `p`, as a function; see `evalDeriv`. -/
noncomputable def evalDerivFun (f : R⟦X⟧) (p : R[X]) : R[X] :=
  ∑ k ∈ range (p.natDegree + 1), coeff k f • derivative^[k] p

/-- The sum defining `f(D) p` may be taken over any range `k < N` with `N > deg p`. -/
theorem evalDerivFun_eq_sum (f : R⟦X⟧) {p : R[X]} {N : ℕ} (hN : p.natDegree < N) :
    evalDerivFun f p = ∑ k ∈ range N, coeff k f • derivative^[k] p := by
  refine sum_subset (range_subset_range.mpr (by omega)) fun k _ hk ↦ ?_
  rw [mem_range, not_lt] at hk
  rw [iterate_derivative_eq_zero (by omega), smul_zero]

/-- The operator `f(D) = ∑ₖ fₖ Dᵏ` on `R[X]`, for `f = ∑ fₖ tᵏ ∈ R⟦X⟧`; on a polynomial `p` the
sum is finite since `Dᵏ p = 0` for `k > deg p`. Roman, (2.2.2), p. 12. -/
noncomputable def evalDeriv (f : R⟦X⟧) : R[X] →ₗ[R] R[X] where
  toFun := evalDerivFun f
  map_add' p q := by
    have hp : p.natDegree < max p.natDegree q.natDegree + 1 := by omega
    have hq : q.natDegree < max p.natDegree q.natDegree + 1 := by omega
    have hpq : (p + q).natDegree < max p.natDegree q.natDegree + 1 :=
      (natDegree_add_le p q).trans_lt (by omega)
    rw [evalDerivFun_eq_sum f hp, evalDerivFun_eq_sum f hq, evalDerivFun_eq_sum f hpq,
      ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← derivative_pow_apply, map_add, smul_add, derivative_pow_apply, derivative_pow_apply]
  map_smul' c p := by
    have hp : p.natDegree < p.natDegree + 1 := by omega
    have hcp : (c • p).natDegree < p.natDegree + 1 :=
      (natDegree_smul_le c p).trans_lt (by omega)
    rw [evalDerivFun_eq_sum f hp, evalDerivFun_eq_sum f hcp, RingHom.id_apply, smul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [iterate_derivative_smul, smul_comm]

/-- `f(D) p = ∑_{k < N} fₖ Dᵏ p` for every `N > deg p`. -/
theorem evalDeriv_eq_sum (f : R⟦X⟧) {p : R[X]} {N : ℕ} (hN : p.natDegree < N) :
    evalDeriv f p = ∑ k ∈ range N, coeff k f • derivative^[k] p :=
  evalDerivFun_eq_sum f hN

/-- `f(D) p = ∑_{k ≤ deg p} fₖ Dᵏ p`. Roman, (2.2.2), p. 12. -/
theorem evalDeriv_apply (f : R⟦X⟧) (p : R[X]) :
    evalDeriv f p = ∑ k ∈ range (p.natDegree + 1), coeff k f • derivative^[k] p :=
  evalDeriv_eq_sum f (lt_add_one _)

/-- `f(D)` does not raise the degree. -/
theorem natDegree_evalDeriv_le (f : R⟦X⟧) (p : R[X]) :
    (evalDeriv f p).natDegree ≤ p.natDegree := by
  rw [evalDeriv_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ (natDegree_smul_le _ _).trans ?_
  exact (natDegree_iterate_derivative p k).trans (Nat.sub_le _ _)

/-- `0(D) = 0`. Roman, (2.2.2), p. 12. -/
@[simp]
theorem evalDeriv_zero : evalDeriv (0 : R⟦X⟧) = 0 := by
  refine LinearMap.ext fun p ↦ ?_
  simp [evalDeriv_apply]

/-- `1(D) = 1`. Roman, (2.2.2), p. 12. -/
@[simp]
theorem evalDeriv_one : evalDeriv (1 : R⟦X⟧) = 1 := by
  refine LinearMap.ext fun p ↦ ?_
  rw [evalDeriv_apply, sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hk), zero_smul]
  · simp

/-- `(f + g)(D) = f(D) + g(D)`. Roman, (2.2.2), p. 12. -/
theorem evalDeriv_add (f g : R⟦X⟧) : evalDeriv (f + g) = evalDeriv f + evalDeriv g := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [evalDeriv_apply, LinearMap.add_apply, map_add, add_smul, sum_add_distrib]

/-- `c(D) = c`. Roman, (2.2.2), p. 12. -/
theorem evalDeriv_C (c : R) : evalDeriv (PowerSeries.C c) = c • (1 : Module.End R R[X]) := by
  refine LinearMap.ext fun p ↦ ?_
  rw [evalDeriv_apply, sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hk), zero_smul]
  · simp

/-- **Multiplicativity.** `(f g)(D) = f(D) ∘ g(D)`. Roman, (2.2.3), p. 13. -/
theorem evalDeriv_mul (f g : R⟦X⟧) : evalDeriv (f * g) = evalDeriv f ∘ₗ evalDeriv g := by
  refine LinearMap.ext fun p ↦ ?_
  set N := p.natDegree + 1
  have hN : p.natDegree < N := lt_add_one _
  have hg : (evalDeriv g p).natDegree < N := (natDegree_evalDeriv_le g p).trans_lt hN
  rw [LinearMap.comp_apply, evalDeriv_eq_sum _ hN, evalDeriv_eq_sum _ hg, evalDeriv_eq_sum _ hN]
  simp_rw [iterate_derivative_sum, iterate_derivative_smul, ← Function.iterate_add_apply,
    smul_sum, smul_smul, PowerSeries.coeff_mul, sum_smul]
  -- Both sides are sums of `fᵢ gⱼ • D^{i+j} p`, the left one over `i + j < N`.
  have hL : ∀ k ∈ range N, ∑ x ∈ antidiagonal k, (coeff x.1 f * coeff x.2 g) •
      derivative^[k] p = ∑ i ∈ range (k + 1), (coeff i f * coeff (k - i) g) •
        derivative^[i + (k - i)] p := by
    intro k _
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ (coeff i f * coeff j g) •
      derivative^[k] p)]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  rw [sum_congr rfl hL, sum_range_diag_flip N (fun i j ↦ (coeff i f * coeff j g) •
    derivative^[i + j] p)]
  refine sum_congr rfl fun i hi ↦ ?_
  refine sum_subset (range_subset_range.mpr (Nat.sub_le _ _)) fun j _ hj ↦ ?_
  rw [mem_range, not_lt] at hj
  rw [iterate_derivative_eq_zero (by omega), smul_zero]

/-- The action `f ↦ f(D)` of `R⟦X⟧` on `R[X]`, as an `R`-algebra homomorphism. Roman, (2.2.3),
p. 13. -/
noncomputable def evalDerivAlgHom (R : Type*) [CommSemiring R] :
    R⟦X⟧ →ₐ[R] Module.End R R[X] where
  toFun := evalDeriv
  map_one' := evalDeriv_one
  map_mul' := evalDeriv_mul
  map_zero' := evalDeriv_zero
  map_add' := evalDeriv_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, PowerSeries.smul_eq_C_mul, mul_one, evalDeriv_C,
      Algebra.algebraMap_eq_smul_one]

/-- The algebra map `f ↦ f(D)` applied to `f`. Roman, (2.2.3), p. 13. -/
@[simp]
theorem evalDerivAlgHom_apply (f : R⟦X⟧) : evalDerivAlgHom R f = evalDeriv f :=
  (rfl)

/-- The series `t` acts as the derivative: `X(D) = D`. -/
@[simp]
theorem evalDeriv_X : evalDeriv (PowerSeries.X : R⟦X⟧) = derivative := by
  refine LinearMap.ext fun p ↦ ?_
  rw [evalDeriv_eq_sum _ (N := p.natDegree + 2) (by omega), sum_eq_single 1]
  · simp
  · intro k _ hk
    rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr (fun h ↦ absurd h hk), zero_smul]
  · simp

/-- `tᵏ` acts as `Dᵏ`. -/
theorem evalDeriv_X_pow (k : ℕ) (p : R[X]) :
    evalDeriv (PowerSeries.X ^ k : R⟦X⟧) p = derivative^[k] p := by
  rw [← evalDerivAlgHom_apply, map_pow, evalDerivAlgHom_apply, evalDeriv_X, derivative_pow_apply]

/-- The iterated derivative commutes with every shift `Eᵃ`. -/
theorem iterate_derivative_taylor (k : ℕ) (a : R) (p : R[X]) :
    derivative^[k] (taylor a p) = taylor a (derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, ← taylor_derivative,
      ← Function.iterate_succ_apply' derivative]

/-- `f(D)` commutes with every shift `Eᵃ`. -/
theorem evalDeriv_taylor (f : R⟦X⟧) (a : R) (p : R[X]) :
    evalDeriv f (taylor a p) = taylor a (evalDeriv f p) := by
  rw [evalDeriv_apply, evalDeriv_apply, natDegree_taylor, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, iterate_derivative_taylor]

end PowerSeries

open _root_.COMB.PowerSeries

section ShiftInvariant

variable (R : Type*) [CommSemiring R]

/-- The subalgebra of **shift-invariant** operators on `R[X]`: the linear operators `T` with
`T Eᵃ = Eᵃ T` for every shift `Eᵃ : p(x) ↦ p(x + a)`. It is the centralizer of the shifts.
Rota–Kahaner–Odlyzko, Section 2, p. 687. -/
noncomputable def shiftInvariant : Subalgebra R (Module.End R R[X]) :=
  Subalgebra.centralizer R (Set.range fun a : R ↦ (taylor a : Module.End R R[X]))

variable {R}

/-- An operator is shift-invariant iff it commutes with every shift `Eᵃ`. Rota–Kahaner–Odlyzko,
p. 687. -/
theorem mem_shiftInvariant {T : Module.End R R[X]} :
    T ∈ shiftInvariant R ↔ ∀ (a : R) (p : R[X]), T (taylor a p) = taylor a (T p) := by
  rw [shiftInvariant, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h a p
    exact (LinearMap.congr_fun (h _ ⟨a, rfl⟩) p).symm
  · rintro h _ ⟨a, rfl⟩
    exact LinearMap.ext fun p ↦ (h a p).symm

/-- Every operator `f(D)` is shift-invariant. -/
theorem evalDeriv_mem_shiftInvariant (f : R⟦X⟧) : evalDeriv f ∈ shiftInvariant R :=
  mem_shiftInvariant.mpr (evalDeriv_taylor f)

/-- Every shift `Eᵃ` is shift-invariant. -/
theorem taylor_mem_shiftInvariant (a : R) :
    (taylor a : Module.End R R[X]) ∈ shiftInvariant R :=
  mem_shiftInvariant.mpr fun b p ↦ by
    rw [taylor_taylor, taylor_taylor, add_comm]

end ShiftInvariant

section Field

variable {K : Type*} [Field K]

/-- The **indicator** of an operator `T` on `K[X]`: the series `∑ₖ (T xᵏ)(0) tᵏ / k!`.
Rota–Kahaner–Odlyzko, Section 4, p. 694. -/
noncomputable def indicator (T : Module.End K K[X]) : K⟦X⟧ :=
  mk fun k ↦ (k ! : K)⁻¹ * (T (X ^ k)).eval 0

/-- The coefficients of the indicator: `[tᵏ] f = (T xᵏ)(0) / k!`. Rota–Kahaner–Odlyzko, p. 694. -/
theorem coeff_indicator (T : Module.End K K[X]) (k : ℕ) :
    coeff k (indicator T) = (k ! : K)⁻¹ * (T (X ^ k)).eval 0 :=
  PowerSeries.coeff_mk _ _

/-- `(f(D) xᵏ)(0) = k! fₖ`. -/
theorem eval_zero_evalDeriv_X_pow (f : K⟦X⟧) (k : ℕ) :
    (evalDeriv f (X ^ k)).eval 0 = k ! * coeff k f := by
  rw [evalDeriv_eq_sum f (N := k + 1) (by simp), eval_finsetSum, sum_eq_single k]
  · simp [iterate_derivative_X_pow_eq_smul, Nat.descFactorial_self, mul_comm]
  · intro j hj hjk
    have hjk' : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hj)) hjk
    simp [iterate_derivative_X_pow_eq_smul, zero_pow (Nat.sub_ne_zero_of_lt hjk')]
  · simp

variable [CharZero K]

/-- The indicator of `f(D)` is `f`: the representation `T = f(D)` determines `f`.
Rota–Kahaner–Odlyzko, Theorem 3, p. 692. -/
@[simp]
theorem indicator_evalDeriv (f : K⟦X⟧) : indicator (evalDeriv f) = f := by
  ext k
  rw [coeff_indicator, eval_zero_evalDeriv_X_pow, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (factorial_ne_zero _)), one_mul]

/-- **Representation of shift-invariant operators.** Over a field of characteristic `0`, every
shift-invariant operator `T` on `K[X]` is `T = f(D)` for its indicator
`f(t) = ∑ₖ (T xᵏ)(0) tᵏ / k!`. Rota–Kahaner–Odlyzko, Theorem 2, p. 691; Roman, Theorem 2.2.7,
p. 15. -/
theorem evalDeriv_indicator {T : Module.End K K[X]} (hT : T ∈ shiftInvariant K) :
    evalDeriv (indicator T) = T := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  refine LinearMap.ext fun p ↦ Polynomial.funext fun a ↦ ?_
  -- `(T p)(a) = (T (Eᵃ p))(0)`, and `Eᵃ p = ∑ₖ (Dᵏ p)(a)/k! xᵏ`.
  have h1 : (T p).eval a = (T (taylor a p)).eval 0 := by
    rw [mem_shiftInvariant.mp hT, taylor_eval, zero_add]
  have h2 : taylor a p = ∑ k ∈ range (p.natDegree + 1),
      C ((k ! : K)⁻¹ * (derivative^[k] p).eval a) * X ^ k := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow (taylor a p), natDegree_taylor]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [taylor_coeff, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (factorial_ne_zero _)),
      one_mul]
  rw [h1, h2, map_sum, eval_finsetSum, evalDeriv_apply, eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← smul_eq_C_mul, map_smul, eval_smul, smul_eq_mul, eval_smul, smul_eq_mul,
    coeff_indicator]
  ring

/-- Every shift-invariant operator is `f(D)` for a unique power series `f`, its indicator.
Rota–Kahaner–Odlyzko, Theorems 2 and 3, pp. 691–692. -/
theorem existsUnique_evalDeriv_eq {T : Module.End K K[X]} (hT : T ∈ shiftInvariant K) :
    ∃! f : K⟦X⟧, evalDeriv f = T :=
  ⟨indicator T, evalDeriv_indicator hT, fun f hf ↦ by rw [← hf, indicator_evalDeriv]⟩

/-- An operator is shift-invariant if and only if it is `f(D)` for some power series `f`;
Roman, Theorem 2.2.7 and Corollary 2.2.9, pp. 15–17. -/
theorem mem_shiftInvariant_iff_exists {T : Module.End K K[X]} :
    T ∈ shiftInvariant K ↔ ∃ f : K⟦X⟧, evalDeriv f = T :=
  ⟨fun hT ↦ ⟨_, evalDeriv_indicator hT⟩, fun ⟨f, hf⟩ ↦ hf ▸ evalDeriv_mem_shiftInvariant f⟩

/-- The operators `f(D)` are injective in `f`. -/
theorem evalDeriv_injective : Function.Injective (evalDeriv : K⟦X⟧ → Module.End K K[X]) :=
  fun f g h ↦ by rw [← indicator_evalDeriv f, h, indicator_evalDeriv]

variable (K) in
/-- **Isomorphism theorem.** Over a field of characteristic `0`, `f ↦ f(D)` is an algebra
isomorphism from `K⟦X⟧` onto the algebra of shift-invariant operators on `K[X]`; its inverse
`T ↦ indicator T` is `COMB.shiftInvariantEquiv_symm_apply`. Rota–Kahaner–Odlyzko, Theorem 3,
p. 692; Kung–Rota–Yan, 4.3.5, p. 194. -/
noncomputable def shiftInvariantEquiv : K⟦X⟧ ≃ₐ[K] shiftInvariant K :=
  AlgEquiv.ofBijective ((evalDerivAlgHom K).codRestrict _ evalDeriv_mem_shiftInvariant)
    ⟨fun _ _ h ↦ evalDeriv_injective (congrArg Subtype.val h),
      fun T ↦ ⟨indicator T, Subtype.ext (evalDeriv_indicator T.2)⟩⟩

/-- The isomorphism `K⟦X⟧ ≃ₐ shift-invariant operators` sends `f` to `f(D)`.
Rota–Kahaner–Odlyzko, Theorem 3, p. 692. -/
@[simp]
theorem coe_shiftInvariantEquiv_apply (f : K⟦X⟧) :
    (shiftInvariantEquiv K f : Module.End K K[X]) = evalDeriv f :=
  (rfl)

/-- The inverse isomorphism sends `T` to its indicator. Rota–Kahaner–Odlyzko, Theorem 3, p. 692. -/
@[simp]
theorem shiftInvariantEquiv_symm_apply (T : shiftInvariant K) :
    (shiftInvariantEquiv K).symm T = indicator (T : Module.End K K[X]) := by
  rw [AlgEquiv.symm_apply_eq]
  exact Subtype.ext (evalDeriv_indicator T.2).symm

/-- **Boole's formula** `Eᵃ = e^{aD}`: the shift by `a` is the operator of the series
`e^{at} = rescale a (exp K)`. Kung–Rota–Yan, 4.3.1, p. 189; Roman, p. 14. -/
theorem taylor_eq_evalDeriv_exp (a : K) :
    (taylor a : Module.End K K[X]) = evalDeriv (rescale a (exp K)) := by
  rw [← evalDeriv_indicator (taylor_mem_shiftInvariant a)]
  congr 1
  ext k
  rw [coeff_indicator, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [mul_comm]

/-- The forward difference `Δ = E¹ - I` is the operator of the series `e^t - 1`. Roman,
p. 14. -/
theorem taylor_one_sub_one_eq_evalDeriv :
    (taylor 1 : Module.End K K[X]) - 1 = evalDeriv (exp K - 1) := by
  rw [taylor_eq_evalDeriv_exp, PowerSeries.rescale_one, RingHom.id_apply,
    ← evalDerivAlgHom_apply, ← evalDerivAlgHom_apply, map_sub, map_one]

end Field

end COMB
