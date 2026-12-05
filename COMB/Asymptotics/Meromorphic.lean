/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Calculus.FormalMultilinearSeries
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Coefficient asymptotics of meromorphic functions

Let `f` be meromorphic in the closed disc `|z| ≤ R`, analytic on the circle `|z| = R` and at `0`,
with poles `α₁, …, α_m` in `|z| < R` of orders `r₁, …, r_m`. Then the Taylor coefficients of `f`
at `0` satisfy `fₙ = ∑ⱼ Πⱼ(n) αⱼ⁻ⁿ + O(R⁻ⁿ)` with polynomials `Πⱼ` of degree `rⱼ - 1`.

The Taylor coefficients are those of a power series `p` of `f` at `0`
(`HasFPowerSeriesAt f p 0`), read off with `FormalMultilinearSeries.coeff`. The pole at `α` of
order `r` is expressed by `MeromorphicAt f α` and `meromorphicOrderAt f α = -r`.

## Main results

* `COMB.exists_principalPart`: the principal part at a pole of order `r`.
* `COMB.analyticAt_limUnder_nhdsNE`: removable singularities.
* `COMB.isBigO_iteratedDeriv_div_of_analyticAt`: Taylor coefficients of a function analytic on
  the closed disc `|z| ≤ R` are `O(R⁻ⁿ)` (Cauchy bound on a slightly larger disc).
* `COMB.iteratedDeriv_sub_const_zpow_neg_div`: `[zⁿ] (z - α)^{-j} = K_j(n) α^{-n}` with
  the polynomial `K_j = COMB.poleCoeffPoly α j` of degree `j - 1`.
* `COMB.exists_isBigO_coeff_sub_sum_eval_mul_inv_pow`: the coefficient asymptotics.

The proof subtracts the principal parts at the poles; the difference has removable
singularities and extends to a function analytic on the closed disc. The poles need not lie in
the open disc: a listed pole outside the closed disc contributes a term that is itself
`O(R⁻ⁿ)`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Theorem IV.10, p. 258.
* S. Melczer, *An Invitation to Analytic Combinatorics*, Proposition 2.3, p. 30.
-/

public section

open Filter Asymptotics Polynomial Topology Finset

namespace COMB

/-- The coefficients of a power series of `f` at `x` are `f⁽ⁿ⁾(x) / n!`. -/
theorem coeff_eq_iteratedDeriv_div {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {x : ℂ}
    (hp : HasFPowerSeriesAt f p x) (n : ℕ) :
    p.coeff n = iteratedDeriv n f x / n.factorial := by
  rw [hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt,
    FormalMultilinearSeries.coeff_ofScalars]

/-- `dⁿ/dzⁿ (z - α)^m = m (m - 1) ⋯ (m - n + 1) (z - α)^{m - n}`. -/
theorem iteratedDeriv_sub_const_zpow (α : ℂ) (m : ℤ) (n : ℕ) (x : ℂ) :
    iteratedDeriv n (fun z => (z - α) ^ m) x =
      (∏ i ∈ range n, ((m : ℂ) - i)) * (x - α) ^ (m - n) := by
  rw [iteratedDeriv_comp_sub_const (f := fun z : ℂ => z ^ m), iteratedDeriv_eq_iterate]
  exact iter_deriv_zpow m (x - α) n

/-- `(a + 1)_k a! = (a + k)!` in `ℂ`. -/
theorem ascPochhammer_eval_succ_mul_factorial (a k : ℕ) :
    (ascPochhammer ℂ k).eval ((a : ℂ) + 1) * a.factorial = (a + k).factorial := by
  rw [show (a : ℂ) + 1 = ((a + 1 : ℕ) : ℂ) by push_cast; ring, ← ascPochhammer_eval_cast,
    ascPochhammer_nat_eq_ascFactorial, ← Nat.factorial_mul_ascFactorial, mul_comm]
  push_cast
  ring

/-- The polynomial `K_j(X) = (-α)^{-j} (X + 1)(X + 2) ⋯ (X + j - 1) / (j - 1)!`, with
`[zⁿ] (z - α)^{-j} = K_j(n) α^{-n}`. -/
noncomputable def poleCoeffPoly (α : ℂ) (j : ℕ) : ℂ[X] :=
  C ((-α) ^ (-(j : ℤ)) / (j - 1).factorial) * (ascPochhammer ℂ (j - 1)).comp (X + 1)

/-- For `α ≠ 0`, the polynomial `K_j` has degree `j - 1`. -/
theorem natDegree_poleCoeffPoly {α : ℂ} (hα : α ≠ 0) (j : ℕ) :
    (poleCoeffPoly α j).natDegree = j - 1 := by
  rw [poleCoeffPoly, natDegree_C_mul (by simp [hα, Nat.factorial_ne_zero]),
    natDegree_comp, ascPochhammer_natDegree]
  simp

/-- For `α ≠ 0` and `j ≥ 1`, `[zⁿ] (z - α)^{-j} = K_j(n) α^{-n}`. -/
theorem iteratedDeriv_sub_const_zpow_neg_div {α : ℂ} (hα : α ≠ 0) {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    iteratedDeriv n (fun z => (z - α) ^ (-(j : ℤ))) 0 / n.factorial =
      (poleCoeffPoly α j).eval (n : ℂ) * α⁻¹ ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [iteratedDeriv_sub_const_zpow, poleCoeffPoly, Nat.add_sub_cancel, eval_mul, eval_C,
    eval_comp, eval_add, eval_X, eval_one, zero_sub]
  have hprod : ∀ n : ℕ, ∏ i ∈ range n, ((-((m + 1 : ℕ) : ℤ) : ℤ) - (i : ℂ)) =
      (-1) ^ n * (ascPochhammer ℂ n).eval ((m : ℂ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, ih, ascPochhammer_succ_eval]
      push_cast
      ring
  have h1 := ascPochhammer_eval_succ_mul_factorial m n
  have h2 := ascPochhammer_eval_succ_mul_factorial n m
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [hprod, eq_div_of_mul_eq hm h1, eq_div_of_mul_eq hn h2, add_comm n m,
    zpow_sub₀ (neg_ne_zero.2 hα), zpow_natCast, neg_pow α n, inv_pow]
  have : ((-1 : ℂ) ^ n) ≠ 0 := by simp
  have : (α ^ n) ≠ 0 := pow_ne_zero _ hα
  field_simp

/-- Taylor expansion with remainder via iterated slopes: for every `k`,
`g z = ∑_{i<k} (Dⁱ g)(α) (z - α)ⁱ + (z - α)ᵏ (Dᵏ g)(z)`, where `D h = dslope h α`. -/
theorem eq_sum_add_pow_mul_iterate_dslope (g : ℂ → ℂ) (α z : ℂ) (k : ℕ) :
    g z = ∑ i ∈ range k, (fun h => dslope h α)^[i] g α * (z - α) ^ i +
      (z - α) ^ k * (fun h => dslope h α)^[k] g z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := sub_smul_dslope ((fun h => dslope h α)^[k] g) α z
    rw [smul_eq_mul] at h
    rw [ih, sum_range_succ, Function.iterate_succ_apply']
    linear_combination -(z - α) ^ k * h

/-- Iterated slopes `(h ↦ dslope h α)^[k] g` of an analytic function are analytic. -/
theorem analyticAt_iterate_dslope {g : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g x) (α : ℂ) (k : ℕ) :
    AnalyticAt ℂ ((fun h => dslope h α)^[k] g) x := by
  induction k with
  | zero => exact hg
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.dslope α

/-- **Principal part at a pole.** If `f` is meromorphic at `α` with a pole of order `r`, then
near `α` (punctured), `f(z) = ∑_{i<r} cᵢ (z - α)^{i - r} + H(z)` with `c₀ ≠ 0` and `H` analytic
at `α`. -/
theorem exists_principalPart {f : ℂ → ℂ} {α : ℂ} {r : ℕ} (hf : MeromorphicAt f α)
    (hr : meromorphicOrderAt f α = ((-(r : ℤ) : ℤ) : WithTop ℤ)) :
    ∃ c : ℕ → ℂ, c 0 ≠ 0 ∧ ∃ H : ℂ → ℂ, AnalyticAt ℂ H α ∧
      f =ᶠ[𝓝[≠] α] fun z => ∑ i ∈ range r, c i * (z - α) ^ ((i : ℤ) - r) + H z := by
  obtain ⟨g, hg, hgα, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hr
  refine ⟨fun i => (fun h => dslope h α)^[i] g α, hgα, (fun h => dslope h α)^[r] g,
    analyticAt_iterate_dslope hg α r, ?_⟩
  filter_upwards [hfg, self_mem_nhdsWithin] with z hz hzα
  have hz0 : z - α ≠ 0 := sub_ne_zero.2 hzα
  rw [hz, smul_eq_mul, eq_sum_add_pow_mul_iterate_dslope g α z r, mul_add, mul_sum,
    ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hz0, neg_add_cancel, zpow_zero, one_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← zpow_natCast, mul_left_comm, ← zpow_add₀ hz0, neg_add_eq_sub]

/-- If `F` agrees on a punctured neighbourhood of `z` with a function `H` analytic at `z`, then
`w ↦ lim_{v → w, v ≠ w} F v` agrees with `H` on a neighbourhood of `z`. -/
theorem limUnder_nhdsNE_eventuallyEq {F H : ℂ → ℂ} {z : ℂ} (hH : AnalyticAt ℂ H z)
    (hFH : F =ᶠ[𝓝[≠] z] H) :
    (fun w => limUnder (𝓝[≠] w) F) =ᶠ[𝓝 z] H := by
  have h1 : ∀ᶠ w in 𝓝 z, w ≠ z → F w = H w := eventually_nhdsWithin_iff.1 hFH
  filter_upwards [hH.eventually_analyticAt, eventually_eventually_nhds.2 h1] with w hw hw1
  have h2 : F =ᶠ[𝓝[≠] w] H := by
    rcases eq_or_ne w z with rfl | hwz
    · exact hFH
    · filter_upwards [nhdsWithin_le_nhds hw1, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hwz)]
        with v hv hvz using hv hvz
  exact (((hw.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr' h2.symm).limUnder_eq

/-- **Removable singularities.** If `F` agrees on a punctured neighbourhood of `z` with a function
`H` analytic at `z`, then `w ↦ lim_{v → w, v ≠ w} F v` is analytic at `z`. -/
theorem analyticAt_limUnder_nhdsNE {F H : ℂ → ℂ} {z : ℂ} (hH : AnalyticAt ℂ H z)
    (hFH : F =ᶠ[𝓝[≠] z] H) :
    AnalyticAt ℂ (fun w => limUnder (𝓝[≠] w) F) z :=
  hH.congr (limUnder_nhdsNE_eventuallyEq hH hFH).symm

/-- **Cauchy bound.** If `F` is analytic at every point of the closed disc `|z| ≤ R`, `R > 0`,
then its Taylor coefficients at `0` are `O(R⁻ⁿ)`. -/
theorem isBigO_iteratedDeriv_div_of_analyticAt {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : ∀ z ∈ Metric.closedBall (0 : ℂ) R, AnalyticAt ℂ F z) :
    (fun n : ℕ => iteratedDeriv n F 0 / n.factorial) =O[atTop] fun n : ℕ => R⁻¹ ^ n := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) R).exists_cthickening_subset_open
    (isOpen_analyticAt ℂ F) hF
  rw [cthickening_closedBall hδ.le hR.le] at hsub
  set R' : NNReal := (R + δ / 2).toNNReal with hR'
  have hR'c : (R' : ℝ) = R + δ / 2 := Real.coe_toNNReal _ (by positivity)
  have hR'0 : 0 < R' := by rw [← NNReal.coe_pos, hR'c]; positivity
  have hd : DifferentiableOn ℂ F (Metric.closedBall 0 R') := fun z hz =>
    (hsub (Metric.closedBall_subset_closedBall (by rw [hR'c]; linarith) hz)
      ).differentiableAt.differentiableWithinAt
  have hps := hd.hasFPowerSeriesOnBall hR'0
  have hlt : ((R.toNNReal : NNReal) : ENNReal) < (cauchyPowerSeries F 0 R').radius := by
    refine lt_of_lt_of_le ?_ hps.r_le
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, hR'c, Real.coe_toNNReal _ hR.le]
    linarith
  obtain ⟨C, -, hC⟩ := (cauchyPowerSeries F 0 R').norm_mul_pow_le_of_lt_radius hlt
  refine IsBigO.of_bound C (Eventually.of_forall fun n => ?_)
  rw [← coeff_eq_iteratedDeriv_div hps.hasFPowerSeriesAt,
    ← FormalMultilinearSeries.norm_apply_eq_norm_coef, norm_pow, norm_inv,
    Real.norm_of_nonneg hR.le, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simpa only [Real.coe_toNNReal _ hR.le] using hC n

/-- A finite sum `∑_{i<r} cᵢ (z - α)^{i - r}` is analytic away from `α`. -/
theorem analyticAt_sum_mul_sub_zpow (c : ℕ → ℂ) (α : ℂ) (r : ℕ) {z : ℂ} (hz : z ≠ α) :
    AnalyticAt ℂ (fun w => ∑ i ∈ range r, c i * (w - α) ^ ((i : ℤ) - r)) z := by
  have := Finset.analyticAt_sum (𝕜 := ℂ) (range r)
    (f := fun i w => c i * (w - α) ^ ((i : ℤ) - r)) (c := z) fun i _ =>
      analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.2 hz))
  simpa only [Finset.sum_fn] using this

/-- **Coefficients of a meromorphic function.** Let `R > 0`, let `f` have the power series `p` at
`0`, and let `S` be a finite set of points such that `f` is analytic at every point of the closed
disc `|z| ≤ R` outside `S` and has at each `α ∈ S` a pole of order `r α ≥ 1` (in the main case
the poles lie in the open disc `|z| < R`; listed poles elsewhere are allowed). Then there are
polynomials `Π α` of degree `r α - 1` with `[zⁿ] f = ∑_{α ∈ S} (Π α)(n) α⁻ⁿ + O(R⁻ⁿ)`. -/
theorem exists_isBigO_coeff_sub_sum_eval_mul_inv_pow {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p 0) {R : ℝ} (hR : 0 < R)
    (S : Finset ℂ) (hf : ∀ z : ℂ, ‖z‖ ≤ R → z ∉ S → AnalyticAt ℂ f z) (r : ℂ → ℕ)
    (hr : ∀ α ∈ S, 1 ≤ r α)
    (hpole : ∀ α ∈ S, MeromorphicAt f α ∧ meromorphicOrderAt f α = ((-(r α : ℤ) : ℤ) : WithTop ℤ)) :
    ∃ P : ℂ → ℂ[X], (∀ α ∈ S, (P α).natDegree = r α - 1) ∧
      (fun n : ℕ => p.coeff n - ∑ α ∈ S, (P α).eval (n : ℂ) * α⁻¹ ^ n) =O[atTop]
        fun n : ℕ => R⁻¹ ^ n := by
  -- `0` is not a pole
  have hS0 : ∀ α ∈ S, α ≠ 0 := by
    rintro α hα rfl
    have h := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hpole 0 hα).1).1
      ⟨f 0, hp.analyticAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
    rw [(hpole 0 hα).2] at h
    have := hr 0 hα
    exact absurd (WithTop.coe_le_coe.1 h) (by omega)
  -- principal parts
  have key : ∀ α : ℂ, ∃ c : ℕ → ℂ, ∃ H : ℂ → ℂ, α ∈ S → (c 0 ≠ 0 ∧ AnalyticAt ℂ H α ∧
      f =ᶠ[𝓝[≠] α] fun z => ∑ i ∈ range (r α), c i * (z - α) ^ ((i : ℤ) - r α) + H z) := by
    intro α
    by_cases hα : α ∈ S
    · obtain ⟨c, hc0, H, hH, hfH⟩ := exists_principalPart (hpole α hα).1 (hpole α hα).2
      exact ⟨c, H, fun _ => ⟨hc0, hH, hfH⟩⟩
    · exact ⟨0, 0, fun h => absurd h hα⟩
  choose c H hcH using key
  set Q : ℂ → ℂ → ℂ := fun α z => ∑ i ∈ range (r α), c α i * (z - α) ^ ((i : ℤ) - r α) with hQ
  set F : ℂ → ℂ := fun z => f z - ∑ α ∈ S, Q α z with hFdef
  have hQa : ∀ α z, z ≠ α → AnalyticAt ℂ (Q α) z := fun α z hz =>
    analyticAt_sum_mul_sub_zpow (c α) α (r α) hz
  have hSa : ∀ (T : Finset ℂ) z, z ∉ T → AnalyticAt ℂ (fun w => ∑ α ∈ T, Q α w) z := by
    intro T z hz
    have := Finset.analyticAt_sum (𝕜 := ℂ) T (f := Q) (c := z) fun α hα =>
      hQa α z (fun h => hz (h ▸ hα))
    simpa only [Finset.sum_fn] using this
  -- local analytic models of `F`
  have hloc : ∀ z, ‖z‖ ≤ R → ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧ F =ᶠ[𝓝[≠] z] G := by
    intro z hz
    by_cases hzS : z ∈ S
    · obtain ⟨-, hH, hfH⟩ := hcH z hzS
      refine ⟨fun w => H z w - ∑ β ∈ S.erase z, Q β w,
        hH.sub (hSa _ z (Finset.notMem_erase z S)), ?_⟩
      filter_upwards [hfH] with w hw
      simp only [hFdef, hw, ← Finset.add_sum_erase S _ hzS, hQ]
      ring
    · exact ⟨F, (hf z hz hzS).sub (hSa S z hzS), EventuallyEq.rfl⟩
  set Ft : ℂ → ℂ := fun w => limUnder (𝓝[≠] w) F with hFt
  have hFta : ∀ z ∈ Metric.closedBall (0 : ℂ) R, AnalyticAt ℂ Ft z := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    obtain ⟨G, hG, hFG⟩ := hloc z hz
    exact analyticAt_limUnder_nhdsNE hG hFG
  -- near `0`, `f = Ft + ∑ Q`
  have h0S : (0 : ℂ) ∉ S := fun h => hS0 0 h rfl
  have hF0 : AnalyticAt ℂ F 0 := (hf 0 (by simpa using hR.le) h0S).sub (hSa S 0 h0S)
  have hFt0 : Ft =ᶠ[𝓝 0] F := limUnder_nhdsNE_eventuallyEq hF0 EventuallyEq.rfl
  have hfeq : f =ᶠ[𝓝 0] fun z => Ft z + ∑ α ∈ S, Q α z := by
    filter_upwards [hFt0] with z hz
    rw [hz, hFdef]
    ring
  -- the polynomials
  set P : ℂ → ℂ[X] := fun α => ∑ i ∈ range (r α), C (c α i) * poleCoeffPoly α (r α - i) with hP
  have hQcoeff : ∀ α ∈ S, ∀ n : ℕ, iteratedDeriv n (Q α) 0 / n.factorial =
      (P α).eval (n : ℂ) * α⁻¹ ^ n := by
    intro α hα n
    have hα0 : (0 : ℂ) ≠ α := (hS0 α hα).symm
    simp only [hQ, hP]
    rw [iteratedDeriv_fun_sum (f := fun i z => c α i * (z - α) ^ ((i : ℤ) - r α))
      fun i _ => (analyticAt_const.mul
      ((analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.2 hα0))).contDiffAt,
      sum_div, eval_finsetSum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i < r α := mem_range.1 hi
    rw [iteratedDeriv_const_mul_field, mul_div_assoc,
      show (i : ℤ) - r α = -((r α - i : ℕ) : ℤ) by push_cast [Nat.cast_sub hi'.le]; ring,
      iteratedDeriv_sub_const_zpow_neg_div (hS0 α hα) (by omega), eval_mul, eval_C, mul_assoc]
  have hcoeff : ∀ n : ℕ, p.coeff n =
      iteratedDeriv n Ft 0 / n.factorial + ∑ α ∈ S, (P α).eval (n : ℂ) * α⁻¹ ^ n := by
    intro n
    rw [coeff_eq_iteratedDeriv_div hp, (hfeq.iteratedDeriv_eq n),
      iteratedDeriv_fun_add (hFta 0 (by simp [hR.le])).contDiffAt (hSa S 0 h0S).contDiffAt,
      iteratedDeriv_fun_sum fun α hα => (hQa α 0 (hS0 α hα).symm).contDiffAt, add_div, sum_div]
    congr 1
    exact sum_congr rfl fun α hα => hQcoeff α hα n
  refine ⟨P, fun α hα => ?_, (isBigO_iteratedDeriv_div_of_analyticAt hR hFta).congr_left
    fun n => by rw [hcoeff n]; ring⟩
  obtain ⟨hc0, -, -⟩ := hcH α hα
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (hr α hα)
  have hB : (C (c α 0) * poleCoeffPoly α (k + 1 - 0)).natDegree = k := by
    rw [natDegree_C_mul hc0, natDegree_poleCoeffPoly (hS0 α hα)]
    rfl
  simp only [hP]
  rw [hk, sum_range_succ', Nat.add_sub_cancel]
  rcases k with _ | k
  · rw [range_zero, sum_empty, zero_add, hB]
  · rw [natDegree_add_eq_right_of_natDegree_lt, hB]
    rw [hB]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun i _ => ?_) (Nat.lt_succ_self k)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_poleCoeffPoly (hS0 α hα)]
    omega


end COMB
