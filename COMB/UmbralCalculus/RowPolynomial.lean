/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.RiordanArray.Exponential
public import COMB.UmbralCalculus.ShiftInvariant

/-!
# Row polynomials, umbral composition and exponential generating functions

This file collects the bookkeeping that connects polynomial sequences with exponential Riordan
arrays, on which the finite operator calculus of synopsis section 11 rests.

* The *row polynomials* of a lower triangular array `M` are `∑ₖ M_{n,k} xᵏ`.
* The *umbral composition* of polynomial sequences `rₙ(x) = ∑ₖ a_{n,k} xᵏ` and `(sₙ)` is the
  sequence `rₙ(𝐬) = ∑ₖ a_{n,k} sₖ(x)`. For row polynomials it corresponds to the matrix
  product of the arrays.
* Over a field `K` of characteristic `0`, the *exponential generating function* of a polynomial
  sequence `(sₙ)` at `x ∈ K` is `∑ₙ sₙ(x) tⁿ / n!`.
* The *Sheffer polynomials* `COMB.shefferPoly g f` are the row polynomials of the exponential
  Riordan array `[g, f]`. Their exponential generating function is `g(t) e^{x f(t)}`
  (`COMB.egf_shefferPoly`), and they are the only polynomial sequence with this generating
  function. The operator `σ(D)` acts on them by `σ(D) [g, f] = [g · σ(f), f]`, and umbral
  composition by the product law of exponential Riordan arrays.

## Main definitions

* `COMB.rowPolynomial M n`: the polynomial `∑_{k ≤ n} M_{n,k} xᵏ`.
* `COMB.umbralComp r s`: the umbral composition `rₙ(𝐬)`.
* `COMB.egf s x`: the series `∑ₙ sₙ(x) tⁿ / n!`.
* `COMB.shefferPoly g f`: the row polynomials of `[g, f]`.

## Main results

* `COMB.umbralComp_rowPolynomial`: umbral composition of row polynomials is the matrix product.
* `COMB.egf_shefferPoly`: `∑ₙ sₙ(x) tⁿ/n! = g(t) e^{x f(t)}` for `sₙ = shefferPoly g f n`.
* `COMB.eq_shefferPoly_of_egf`: a polynomial sequence with this generating function for all
  `x` is `shefferPoly g f`.
* `COMB.umbralComp_shefferPoly`: `[g, f] ∘ [h, l] = [g · h(f), l(f)]` for row polynomials.
* `COMB.evalDeriv_shefferPoly`: `σ(D) sₙ` are the Sheffer polynomials of `(g · σ(f), f)`.
* `COMB.shefferPoly_X_mul_succ`: `shefferPoly (t g) f (n + 1) = (n + 1) shefferPoly g f n`.

## References

* S. Roman, *The Umbral Calculus*, Academic Press, 1984, Theorem 2.3.4, p. 18, and Theorem 3.5.5,
  p. 44.
* L. W. Shapiro, R. Sprugnoli, P. Barry, G.-S. Cheon, T.-X. He, D. Merlini, W. Wang,
  *The Riordan Group and Applications*, Springer, 2022, Theorem 6.12, p. 140.
-/

public section

open Polynomial Finset Nat
open PowerSeries (coeff constantCoeff mk exp rescale)
open scoped PowerSeries

namespace COMB

open _root_.COMB.PowerSeries

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The **row polynomials** `∑_{k ≤ n} M_{n,k} xᵏ` of an array `M`. -/
noncomputable def rowPolynomial (M : ℕ → ℕ → R) (n : ℕ) : R[X] :=
  ∑ k ∈ range (n + 1), C (M n k) * X ^ k

/-- Unfolding lemma for `COMB.rowPolynomial`. Shapiro et al., Theorem 6.12, p. 140. -/
theorem rowPolynomial_def (M : ℕ → ℕ → R) (n : ℕ) :
    rowPolynomial M n = ∑ k ∈ range (n + 1), C (M n k) * X ^ k :=
  (rfl)

/-- The coefficients of a row polynomial are the entries of the row. Shapiro et al.,
Theorem 6.12, p. 140. -/
theorem coeff_rowPolynomial (M : ℕ → ℕ → R) (n k : ℕ) :
    (rowPolynomial M n).coeff k = if k ≤ n then M n k else 0 := by
  rw [rowPolynomial_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp

/-- The value of a row polynomial. Shapiro et al., Theorem 6.12, p. 140. -/
theorem eval_rowPolynomial (M : ℕ → ℕ → R) (n : ℕ) (x : R) :
    (rowPolynomial M n).eval x = ∑ k ∈ range (n + 1), M n k * x ^ k := by
  simp [rowPolynomial_def, eval_finsetSum]

/-- The `n`-th row polynomial has degree at most `n`. Shapiro et al., Theorem 6.12, p. 140. -/
theorem natDegree_rowPolynomial_le (M : ℕ → ℕ → R) (n : ℕ) :
    (rowPolynomial M n).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_rowPolynomial, ite_eq_right (by exact_mod_cast hk.not_ge)]

/-- The row polynomial of degree `n` has degree `n` when the diagonal entry is nonzero. -/
theorem degree_rowPolynomial {M : ℕ → ℕ → R} {n : ℕ} (h : M n n ≠ 0) :
    (rowPolynomial M n).degree = n := by
  refine degree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · exact (degree_le_natDegree).trans (by exact_mod_cast natDegree_rowPolynomial_le M n)
  · rwa [coeff_rowPolynomial, ite_eq_left le_rfl]

/-- The **umbral composition** of polynomial sequences `rₙ(x) = ∑ₖ a_{n,k} xᵏ` and `(sₙ)`:
the sequence `rₙ(𝐬) = ∑ₖ a_{n,k} sₖ(x)`. Roman, Section 3.5, p. 44. -/
noncomputable def umbralComp (r s : ℕ → R[X]) (n : ℕ) : R[X] :=
  (r n).sum fun k a ↦ a • s k

/-- The umbral composition as a sum over `k < N` for any `N > deg rₙ`. -/
theorem umbralComp_eq_sum (r s : ℕ → R[X]) {n N : ℕ} (hN : (r n).natDegree < N) :
    umbralComp r s n = ∑ k ∈ range N, (r n).coeff k • s k :=
  sum_over_range' (r n) (f := fun k a ↦ a • s k) (fun _ ↦ zero_smul R _) N hN

/-- Umbral composition with the powers `xⁿ` on the left is the identity. -/
@[simp]
theorem umbralComp_X_pow_left (s : ℕ → R[X]) : umbralComp (fun n ↦ X ^ n) s = s := by
  funext n
  rw [umbralComp, ← monomial_one_right_eq_X_pow, sum_monomial_index _ _ (zero_smul R _),
    one_smul]

/-- Umbral composition with the powers `xⁿ` on the right is the identity. -/
@[simp]
theorem umbralComp_X_pow_right (r : ℕ → R[X]) : umbralComp r (fun n ↦ X ^ n) = r := by
  funext n
  simp only [umbralComp, smul_X_eq_monomial, sum_monomial_eq]

/-- **Umbral composition of row polynomials** is the matrix product of the arrays, when the
second array is lower triangular. -/
theorem umbralComp_rowPolynomial (M N : ℕ → ℕ → R) (hN : ∀ j k, j < k → N j k = 0) (n : ℕ) :
    umbralComp (rowPolynomial M) (rowPolynomial N) n =
      rowPolynomial (fun n k ↦ ∑ j ∈ range (n + 1), M n j * N j k) n := by
  rw [umbralComp_eq_sum _ _ (Nat.lt_succ_of_le (natDegree_rowPolynomial_le M n))]
  have hrow : ∀ j ∈ range (n + 1),
      rowPolynomial N j = ∑ k ∈ range (n + 1), C (N j k) * X ^ k := by
    intro j hj
    refine sum_subset (range_subset_range.mpr (by simp at hj; omega)) fun k _ hk ↦ ?_
    rw [hN j k (by simpa using hk), C_0, zero_mul]
  rw [sum_congr rfl fun j hj ↦ by rw [hrow j hj, coeff_rowPolynomial, ite_eq_left
    (Nat.lt_succ_iff.mp (mem_range.mp hj)), smul_sum], sum_comm, rowPolynomial_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_sum, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_C_mul, C_mul, mul_assoc]

/-- The linear map `xᵏ ↦ sₖ` on `R[X]` attached to a polynomial sequence `(sₖ)`; the umbral
composition `rₙ(𝐬)` is its value at `rₙ`. -/
noncomputable def umbralLinearMap (s : ℕ → R[X]) : R[X] →ₗ[R] R[X] :=
  Polynomial.lsum fun k ↦ LinearMap.toSpanSingleton R R[X] (s k)

/-- The linear map `xᵏ ↦ sₖ` applied to a polynomial. Roman, Section 3.5, p. 43. -/
theorem umbralLinearMap_apply (s : ℕ → R[X]) (p : R[X]) :
    umbralLinearMap s p = p.sum fun k a ↦ a • s k := by
  simp [umbralLinearMap]

/-- The linear map `xᵏ ↦ sₖ` on a monomial. Roman, Section 3.5, p. 43. -/
theorem umbralLinearMap_monomial (s : ℕ → R[X]) (k : ℕ) (a : R) :
    umbralLinearMap s (monomial k a) = a • s k := by
  rw [umbralLinearMap_apply, sum_monomial_index _ _ (zero_smul R _)]

/-- Umbral composition is the linear map `xᵏ ↦ sₖ` applied to `rₙ`. Roman, Section 3.5, p. 43. -/
theorem umbralComp_eq_umbralLinearMap (r s : ℕ → R[X]) (n : ℕ) :
    umbralComp r s n = umbralLinearMap s (r n) :=
  (umbralLinearMap_apply s (r n)).symm

/-- The linear map of an umbral composition is the composite of the linear maps. Roman,
Theorem 3.5.5, p. 44. -/
theorem umbralLinearMap_umbralComp (s u : ℕ → R[X]) :
    umbralLinearMap (umbralComp s u) = umbralLinearMap u ∘ₗ umbralLinearMap s := by
  refine lhom_ext' fun k ↦ LinearMap.ext fun a ↦ ?_
  simp only [LinearMap.comp_apply, umbralLinearMap_monomial, map_smul,
    umbralComp_eq_umbralLinearMap]

/-- **Associativity of umbral composition.** -/
theorem umbralComp_assoc (r s u : ℕ → R[X]) :
    umbralComp (umbralComp r s) u = umbralComp r (umbralComp s u) := by
  funext n
  simp only [umbralComp_eq_umbralLinearMap, umbralLinearMap_umbralComp, LinearMap.comp_apply]

end CommSemiring

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- The **exponential generating function** `∑ₙ sₙ(x) tⁿ / n!` of a polynomial sequence `(sₙ)`
at a point `x ∈ K`. -/
noncomputable def egf (s : ℕ → K[X]) (x : K) : K⟦X⟧ :=
  mk fun n ↦ (n ! : K)⁻¹ * (s n).eval x

omit [CharZero K] in
/-- The coefficients of the exponential generating function `∑ sₙ(x) tⁿ/n!`. Roman,
Theorem 2.3.4, p. 18. -/
theorem coeff_egf (s : ℕ → K[X]) (x : K) (n : ℕ) :
    coeff n (egf s x) = (n ! : K)⁻¹ * (s n).eval x :=
  PowerSeries.coeff_mk _ _

/-- A polynomial sequence over a field of characteristic `0` is determined by its exponential
generating functions at all points. -/
theorem egf_injective {s s' : ℕ → K[X]} (h : ∀ x, egf s x = egf s' x) : s = s' := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  funext n
  refine Polynomial.funext fun x ↦ ?_
  have := congrArg (coeff n) (h x)
  rw [coeff_egf, coeff_egf] at this
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (factorial_ne_zero n))) this

/-- The **Sheffer polynomials** of a pair `(g, f)`: the row polynomials
`sₙ(x) = ∑ₖ n! [tⁿ] g fᵏ / k! · xᵏ` of the exponential Riordan array `[g, f]`. When `f(0) = 0`
their exponential generating function is `g(t) e^{x f(t)}` (`COMB.egf_shefferPoly`). -/
noncomputable def shefferPoly (g f : K⟦X⟧) : ℕ → K[X] :=
  rowPolynomial (expRiordanArray g f)

/-- Unfolding lemma for `COMB.shefferPoly`. Shapiro et al., Theorem 6.12, p. 140. -/
theorem shefferPoly_def (g f : K⟦X⟧) : shefferPoly g f = rowPolynomial (expRiordanArray g f) :=
  (rfl)

/-- The coefficients of the Sheffer polynomials are the entries of `[g, f]`. Shapiro et al.,
Theorem 6.12, p. 140. -/
theorem coeff_shefferPoly (g f : K⟦X⟧) (n k : ℕ) :
    (shefferPoly g f n).coeff k = if k ≤ n then expRiordanArray g f n k else 0 :=
  coeff_rowPolynomial _ n k

/-- The series `e^{xt}` written as `mk (xᵏ / k!)`. -/
theorem rescale_exp_eq_mk (x : K) :
    rescale x (exp K) = mk fun k ↦ algebraMap ℚ K (1 / k !) * x ^ k := by
  ext k
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_mk, mul_comm]

/-- **Generating function of Sheffer polynomials.** If `f(0) = 0`, the Sheffer polynomials of
`(g, f)` satisfy `∑ₙ sₙ(x) tⁿ / n! = g(t) e^{x f(t)}` for every `x ∈ K`. Shapiro et al.,
Theorem 6.12, p. 140. -/
theorem egf_shefferPoly (g : K⟦X⟧) {f : K⟦X⟧} (hf : constantCoeff f = 0) (x : K) :
    egf (shefferPoly g f) x = g * (rescale x (exp K)).subst f := by
  ext n
  rw [coeff_egf, shefferPoly_def, eval_rowPolynomial, sum_expRiordanArray_mul g hf,
    rescale_exp_eq_mk, map_natCast, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (factorial_ne_zero n)), one_mul]

/-- **Uniqueness.** If `f(0) = 0` and a polynomial sequence `(sₙ)` satisfies
`∑ₙ sₙ(x) tⁿ / n! = g(t) e^{x f(t)}` for every `x ∈ K`, then `sₙ` are the Sheffer polynomials of
`(g, f)`. -/
theorem eq_shefferPoly_of_egf {s : ℕ → K[X]} {g f : K⟦X⟧} (hf : constantCoeff f = 0)
    (h : ∀ x, egf s x = g * (rescale x (exp K)).subst f) : s = shefferPoly g f :=
  egf_injective fun x ↦ by rw [h, egf_shefferPoly g hf]

/-- If `g(0) ≠ 0`, `f(0) = 0` and `f'(0) ≠ 0`, the Sheffer polynomial `sₙ` has degree `n`. -/
theorem degree_shefferPoly {g f : K⟦X⟧} (hg : constantCoeff g ≠ 0) (hf : constantCoeff f = 0)
    (hf₁ : coeff 1 f ≠ 0) (n : ℕ) : (shefferPoly g f n).degree = n := by
  refine degree_rowPolynomial ?_
  rw [expRiordanArray_eq, riordanArray_self g hf, div_self (by positivity), map_one, one_mul]
  exact mul_ne_zero hg (pow_ne_zero _ hf₁)

/-- The constant term of a Sheffer polynomial: `sₙ(0) = n! [tⁿ] g`. -/
theorem eval_zero_shefferPoly (g f : K⟦X⟧) (n : ℕ) :
    (shefferPoly g f n).eval 0 = n ! * coeff n g := by
  rw [shefferPoly_def, eval_rowPolynomial, sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [zero_pow hk, mul_zero]
  · simp

/-- `s₀ = g(0)`. -/
@[simp]
theorem shefferPoly_zero (g f : K⟦X⟧) : shefferPoly g f 0 = C (constantCoeff g) := by
  simp [shefferPoly_def, rowPolynomial_def]

/-- The Sheffer polynomials of `(1, t)` are the powers `xⁿ`. -/
@[simp]
theorem shefferPoly_one_X (n : ℕ) : shefferPoly (1 : K⟦X⟧) PowerSeries.X n = X ^ n := by
  rw [shefferPoly_def, rowPolynomial_def, sum_eq_single n]
  · rw [expRiordanArray_def, one_mul, PowerSeries.coeff_X_pow_self, div_self (by positivity)]
    simp
  · intro k hk hkn
    rw [expRiordanArray_def, one_mul, PowerSeries.coeff_X_pow, ite_eq_right (Ne.symm hkn)]
    simp
  · simp

/-- **Umbral composition of Sheffer polynomials.** If `f(0) = 0`, the umbral composition of the
Sheffer polynomials of `(g, f)` and of `(h, l)` are the Sheffer polynomials of
`(g · h(f), l(f))`. Roman, Theorem 3.5.5, p. 44. -/
theorem umbralComp_shefferPoly (g h l : K⟦X⟧) {f : K⟦X⟧} (hf : constantCoeff f = 0)
    (hl : constantCoeff l = 0) :
    umbralComp (shefferPoly g f) (shefferPoly h l) = shefferPoly (g * h.subst f) (l.subst f) := by
  funext n
  rw [shefferPoly_def, shefferPoly_def, umbralComp_rowPolynomial _ _
    (fun j k hjk ↦ expRiordanArray_eq_zero_of_lt h hl hjk), shefferPoly_def]
  simp_rw [sum_expRiordanArray_mul_expRiordanArray g h l hf]

/-- The Sheffer polynomials of `(σ, t)` are `σ(D) xⁿ`. -/
theorem shefferPoly_X (σ : K⟦X⟧) (n : ℕ) :
    shefferPoly σ PowerSeries.X n = evalDeriv σ (X ^ n) := by
  ext i
  rw [coeff_shefferPoly, evalDeriv_eq_sum σ (N := n + 1) (by simp), finsetSum_coeff]
  simp_rw [iterate_derivative_X_pow_eq_smul, AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow,
    smul_eq_mul]
  split_ifs with hi
  · rw [sum_eq_single (n - i)]
    · rw [ite_eq_left (by omega), expRiordanArray_def, PowerSeries.coeff_mul_X_pow',
        ite_eq_left hi, mul_one]
      have h : ((n ! : ℚ) / i !) = n.descFactorial (n - i) := by
        rw [div_eq_iff (by positivity), ← Nat.factorial_mul_descFactorial (Nat.sub_le n i),
          Nat.sub_sub_self hi]
        push_cast
        ring
      rw [h, map_natCast, mul_comm]
    · intro j hj hjne
      rw [mem_range] at hj
      rw [ite_eq_right (by omega), mul_zero, mul_zero]
    · intro h
      simp at h
  · refine (sum_eq_zero fun j _ ↦ ?_).symm
    rw [ite_eq_right (by omega), mul_zero, mul_zero]

omit [CharZero K] in
/-- `σ(D)` acting on a polynomial sequence is the umbral composition with `σ(D) xᵏ`. -/
theorem evalDeriv_eq_umbralComp (σ : K⟦X⟧) (r : ℕ → K[X]) (n : ℕ) :
    evalDeriv σ (r n) = umbralComp r (fun k ↦ evalDeriv σ (X ^ k)) n := by
  conv_lhs => rw [(r n).as_sum_support_C_mul_X_pow]
  rw [map_sum, umbralComp, Polynomial.sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← smul_eq_C_mul, map_smul]

/-- **Action of `σ(D)` on Sheffer polynomials.** If `f(0) = 0`, then `σ(D)` maps the Sheffer
polynomials of `(g, f)` to those of `(g · σ(f), f)`. -/
theorem evalDeriv_shefferPoly (σ g : K⟦X⟧) {f : K⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    evalDeriv σ (shefferPoly g f n) = shefferPoly (g * σ.subst f) f n := by
  rw [evalDeriv_eq_umbralComp, ← funext (shefferPoly_X σ),
    umbralComp_shefferPoly g σ _ hf PowerSeries.constantCoeff_X,
    PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' hf)]

/-- Multiplying `g` by `t` shifts and scales the Sheffer polynomials:
`shefferPoly (t g) f (n + 1) = (n + 1) shefferPoly g f n`, if `f(0) = 0`. -/
theorem shefferPoly_X_mul_succ (g : K⟦X⟧) {f : K⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    shefferPoly (PowerSeries.X * g) f (n + 1) = ((n + 1 : ℕ) : K) • shefferPoly g f n := by
  ext k
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_shefferPoly, coeff_shefferPoly,
    expRiordanArray_def, mul_assoc, PowerSeries.coeff_succ_X_mul]
  split_ifs with h1 h2 h2
  · rw [expRiordanArray_def, smul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap ℚ K),
      ← map_mul, factorial_succ, Nat.cast_mul, mul_div_assoc]
  · obtain rfl : k = n + 1 := by omega
    rw [PowerSeries.coeff_mul_pow_eq_zero_of_lt g hf (by omega),
      mul_zero, smul_zero]
  · omega
  · rw [smul_zero]

/-- `shefferPoly (t g) f 0 = 0`. -/
@[simp]
theorem shefferPoly_X_mul_zero (g f : K⟦X⟧) : shefferPoly (PowerSeries.X * g) f 0 = 0 := by
  simp

/-- `e^{(x + y) f} = e^{x f} e^{y f}` for `f(0) = 0`. -/
theorem subst_rescale_exp_add {f : K⟦X⟧} (hf : constantCoeff f = 0) (x y : K) :
    (rescale (x + y) (exp K)).subst f = (rescale x (exp K)).subst f * (rescale y (exp K)).subst f
    := by
  rw [← PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero' hf),
    PowerSeries.exp_mul_exp_eq_exp_add]

end Field

end COMB
