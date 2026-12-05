/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Asymptotics.Sum.EulerMaclaurin

/-!
# The Stirling series

As `n → ∞`, for each `m ≥ 1`,

`log n! = n log n - n + ½ log (2πn) + ∑_{k=1}^{m-1} B_{2k} / (2k (2k - 1) n^{2k-1}) + O(n^{1-2m})`,

where `B_{2k}` are the Bernoulli numbers (the even-index values do not depend on the sign
convention for `B₁`).

## Main results

* `COMB.log_factorial_sub_stirling_mem_Icc`: for `n ≥ 1`, the explicit bound
  `0 ≤ log n! - (n log n - n + ½ log (2πn)) ≤ 1 / (12 n)`, deduced from Robbins' stepwise bound
  `Stirling.log_stirlingSeq_sdiff_le` (Mathlib).
* `COMB.isBigO_log_factorial_sub_stirling`: the case `m = 1`, with error `O(1 / n)`.
* `COMB.log_factorial_eq_eulerMaclaurin`: the Euler–Maclaurin formula of order `2m` for
  `log N! = ∑_{j=1}^N log j`, from TauCeti's `TauCeti.sum_Icc_eq_eulerMaclaurin_of_hasDerivAt`.
* `COMB.isBigO_log_factorial_sub_stirlingSeries`: the Stirling series with error
  `O(n^{1-2m})`. The remainder integral `∫_n^N B_{2m}({x}) log^{(2m)}(x) dx` is
  `O(n^{1-2m})` uniformly in `N ≥ n`, and the constant is identified by letting `N → ∞` and
  comparing with the case `m = 1`.

## References

* NIST *Handbook of Mathematical Functions*, DLMF 5.11.1, p. 140.
* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., (9.91), p. 481, and
  p. 488.
-/

public section

open Filter Asymptotics Real Finset Topology

namespace COMB

/-- For `n ≥ 1`, `log n! - (n log n - n + ½ log (2πn)) = log sₙ - log √π`, where `sₙ` is
Mathlib's Stirling sequence `n! / (√(2n) (n / e)ⁿ)`. -/
theorem log_factorial_sub_stirling_eq {n : ℕ} (hn : n ≠ 0) :
    Real.log n.factorial - (n * Real.log n - n + Real.log (2 * π * n) / 2) =
      Real.log (Stirling.stirlingSeq n) - Real.log √π := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Stirling.log_stirlingSeq_formula, Real.log_div hn'.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_sqrt pi_pos.le, show (2 * π * n : ℝ) = 2 * n * π by ring,
    Real.log_mul (by positivity) pi_pos.ne']
  ring

/-- **Stirling's formula with error bound.** For `n ≥ 1`,
`0 ≤ log n! - (n log n - n + ½ log (2πn)) ≤ 1 / (12 n)`. -/
theorem log_factorial_sub_stirling_mem_Icc {n : ℕ} (hn : n ≠ 0) :
    Real.log n.factorial - (n * Real.log n - n + Real.log (2 * π * n) / 2) ∈
      Set.Icc (0 : ℝ) (1 / (12 * (n : ℝ))) := by
  rw [log_factorial_sub_stirling_eq hn]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hlim : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq (k + 1))) atTop
      (𝓝 (Real.log √π)) :=
    ((Real.continuousAt_log (Real.sqrt_pos.2 pi_pos).ne').tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi).comp (tendsto_add_atTop_nat 1)
  constructor
  · exact sub_nonneg.2 (Stirling.log_stirlingSeq'_antitone.le_of_tendsto hlim m)
  · -- `k ↦ log s_{k+1} - 1 / (12 (k + 1))` increases to `log √π`.
    have hmono : Monotone fun k : ℕ =>
        Real.log (Stirling.stirlingSeq (k + 1)) - 1 / (12 * ((k + 1 : ℕ) : ℝ)) := by
      refine monotone_nat_of_le_succ fun k => ?_
      have h := Stirling.log_stirlingSeq_sdiff_le (k + 1)
      have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have : 1 / (12 * ((k + 1 : ℕ) : ℝ)) - 1 / (12 * ((k + 1 + 1 : ℕ) : ℝ)) =
          1 / (12 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) := by
        push_cast
        field_simp
        ring
      linarith
    have hlim' : Tendsto (fun k : ℕ =>
        Real.log (Stirling.stirlingSeq (k + 1)) - 1 / (12 * ((k + 1 : ℕ) : ℝ))) atTop
        (𝓝 (Real.log √π)) := by
      have h0 : Tendsto (fun k : ℕ => 1 / (12 * ((k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 12 : ℝ)
        rw [mul_zero] at this
        refine this.congr fun k => ?_
        push_cast
        field_simp
      simpa using hlim.sub h0
    have := hmono.ge_of_tendsto hlim' m
    linarith

/-- **Stirling's formula, case `m = 1` of the Stirling series.** As `n → ∞`,
`log n! = n log n - n + ½ log (2πn) + O(1 / n)`. -/
theorem isBigO_log_factorial_sub_stirling :
    (fun n : ℕ => Real.log n.factorial - (n * Real.log n - n + Real.log (2 * π * n) / 2))
      =O[atTop] fun n : ℕ => (n : ℝ)⁻¹ := by
  refine IsBigO.of_bound (1 / 12) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  obtain ⟨h0, h1⟩ := log_factorial_sub_stirling_mem_Icc hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (inv_nonneg.2 hn'.le)]
  calc _ ≤ 1 / (12 * (n : ℝ)) := h1
    _ = 1 / 12 * (n : ℝ)⁻¹ := by field_simp

/-- The derivatives of the logarithm: `logIteratedDeriv 0 = log` and, for `i ≥ 1`,
`logIteratedDeriv i x = (-1)^(i+1) (i-1)! x^(-i)`, the `i`-th derivative of `log` on `x > 0`. -/
noncomputable def logIteratedDeriv (i : ℕ) (x : ℝ) : ℝ :=
  if i = 0 then Real.log x else (-1) ^ (i + 1) * (i - 1).factorial * x ^ (-(i : ℤ))

/-- For `x > 0`, the derivative of `logIteratedDeriv i` at `x` is `logIteratedDeriv (i + 1) x`. -/
theorem hasDerivAt_logIteratedDeriv (i : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logIteratedDeriv i) (logIteratedDeriv (i + 1) x) x := by
  rcases i with _ | j
  · have h : logIteratedDeriv 0 = Real.log := funext fun y => by simp [logIteratedDeriv]
    rw [h]
    simpa [logIteratedDeriv] using Real.hasDerivAt_log hx.ne'
  · have h : logIteratedDeriv (j + 1) = fun y => (-1) ^ (j + 2) * (j.factorial : ℝ) *
        y ^ (-((j + 1 : ℕ) : ℤ)) := funext fun y => by simp [logIteratedDeriv]
    rw [h]
    convert (hasDerivAt_zpow (-((j + 1 : ℕ) : ℤ)) x (Or.inl hx.ne')).const_mul
      ((-1) ^ (j + 2) * (j.factorial : ℝ)) using 1
    simp only [logIteratedDeriv, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel, Nat.factorial_succ]
    rw [show -((j + 1 : ℕ) : ℤ) - 1 = -((j + 1 + 1 : ℕ) : ℤ) by push_cast; ring]
    push_cast
    ring

/-- `∑_{j=1}^N log j = log N!`. -/
theorem sum_log_eq_log_factorial (N : ℕ) :
    ∑ j ∈ Icc (1 : ℤ) N, Real.log (j : ℝ) = Real.log N.factorial := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsum : Icc (1 : ℤ) ((N + 1 : ℕ) : ℤ) = insert ((N : ℤ) + 1) (Icc (1 : ℤ) (N : ℤ)) := by
      ext j; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [hsum, sum_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    push_cast
    ring

open scoped Nat in
/-- **Euler–Maclaurin formula for `log N!`.** For `m ≥ 1` and `N ≥ 1`,
`log N! = N log N - N + 1 + ½ log N + ∑_{s=2}^{2m} Bₛ/s! (g_{s-1}(N) - g_{s-1}(1))
  - 1/(2m)! ∫_1^N B_{2m}({x}) g_{2m}(x) dx`, where `gᵢ` is the `i`-th derivative of `log`. -/
theorem log_factorial_eq_eulerMaclaurin {m : ℕ} (hm : 1 ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    Real.log N.factorial = N * Real.log N - N + 1 + Real.log N / 2 +
      ∑ s ∈ Icc 2 (2 * m), (bernoulli s / s ! : ℝ) *
        (logIteratedDeriv (s - 1) N - logIteratedDeriv (s - 1) 1) -
      1 / (2 * m)! * ∫ x in (1 : ℝ)..N,
        bernoulliFun (2 * m) (Int.fract x) * logIteratedDeriv (2 * m) x := by
  have hN' : ((1 : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by exact_mod_cast hN
  have hd : ∀ i, ∀ x ∈ Set.Icc ((1 : ℤ) : ℝ) ((N : ℤ) : ℝ),
      HasDerivAt (logIteratedDeriv i) (logIteratedDeriv (i + 1) x) x := fun i x hx =>
    hasDerivAt_logIteratedDeriv i (by push_cast at hx; linarith [hx.1])
  have hc : ∀ i, ContinuousOn (logIteratedDeriv i) (Set.Icc ((1 : ℤ) : ℝ) ((N : ℤ) : ℝ)) :=
    fun i x hx => (hd i x hx).continuousAt.continuousWithinAt
  have hEM := TauCeti.sum_Icc_eq_eulerMaclaurin_of_hasDerivAt (g := logIteratedDeriv)
    (a := 1) (n := N) (by exact_mod_cast hN) (k := 2 * m) (by omega) (fun i _ => hc i)
    (fun i _ x hx => hd i x (Set.Ioo_subset_Icc_self hx))
    ((hc _).intervalIntegrable_of_Icc hN')
  have h0 : ∀ x, logIteratedDeriv 0 x = Real.log x := fun x => by simp [logIteratedDeriv]
  simp only [h0, smul_eq_mul, Int.cast_one, Int.cast_natCast, Real.log_one,
    sum_log_eq_log_factorial] at hEM
  rw [hEM, integral_log]
  simp only [Real.log_one, mul_zero, sub_zero, pow_mul, neg_one_sq, one_pow]
  ring

open scoped Nat in
/-- For `k ≥ 1` and `x > 0`, `B_{2k}/(2k)! · log^{(2k-1)}(x) = B_{2k} / (2k (2k - 1) x^{2k-1})`. -/
theorem bernoulli_mul_logIteratedDeriv {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    (bernoulli (2 * k) / (2 * k)! : ℝ) * logIteratedDeriv (2 * k - 1) x =
      (bernoulli (2 * k) : ℝ) / (2 * k * (2 * k - 1) * x ^ (2 * k - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : 2 * (1 + j) - 1 = 2 * j + 1 := by omega
  have h2 : 2 * (1 + j) = 2 * j + 1 + 1 := by omega
  rw [h1, h2]
  simp only [logIteratedDeriv, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
    Nat.add_sub_cancel, zpow_neg, zpow_natCast, Nat.factorial_succ]
  have : (0 : ℝ) < x ^ (2 * j + 1) := by positivity
  have : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  rw [show (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 by rw [pow_succ, pow_succ, pow_mul]; norm_num]
  have : (2 * (1 + (j : ℝ)) - 1) ≠ 0 := ne_of_gt (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
  field_simp
  ring

open scoped Nat in
/-- For `m ≥ 1` and `x > 0`, the Bernoulli terms `∑_{s=2}^{2m} Bₛ/s! · log^{(s-1)}(x)` are the
Stirling-series terms `∑_{k=1}^{m-1} B_{2k} / (2k (2k - 1) x^{2k-1})` plus the term `s = 2m`
(the odd-index terms vanish). -/
theorem sum_bernoulli_mul_logIteratedDeriv {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    ∑ s ∈ Icc 2 (2 * m), (bernoulli s / s ! : ℝ) * logIteratedDeriv (s - 1) x =
      ∑ k ∈ Ico 1 m, (bernoulli (2 * k) : ℝ) / (2 * k * (2 * k - 1) * x ^ (2 * k - 1)) +
        (bernoulli (2 * m) / (2 * m)! : ℝ) * logIteratedDeriv (2 * m - 1) x := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h3 : bernoulli (2 * m + 1) = 0 := bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega)
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega), ih, sum_Ico_succ_top hm, h3,
      ← bernoulli_mul_logIteratedDeriv hm hx]
    simp

open scoped Nat in
/-- **Tail bound for the Euler–Maclaurin remainder of `log`.** For `m ≥ 1` there is `C` with
`|∫_n^N B_{2m}({x}) log^{(2m)}(x) dx| ≤ C / n^{2m-1}` for all `1 ≤ n ≤ N`. -/
theorem abs_integral_bernoulliFun_mul_logIteratedDeriv_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C, ∀ n N : ℕ, 1 ≤ n → n ≤ N →
      |∫ x in (n : ℝ)..N, bernoulliFun (2 * m) (Int.fract x) * logIteratedDeriv (2 * m) x| ≤
        C * ((n : ℝ) ^ (2 * m - 1))⁻¹ := by
  obtain ⟨Cb, hCb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_bernoulliFun (2 * m)).continuousOn
  obtain ⟨q, hq⟩ : ∃ q, 2 * m = q + 1 := ⟨2 * m - 1, by omega⟩
  have hq1 : 1 ≤ q := by omega
  refine ⟨Cb * q ! / q, fun n N hn hnN => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0 ⟨le_rfl, zero_le_one⟩)
  have hg : ∀ x : ℝ,
      logIteratedDeriv (2 * m) x = (-1) ^ (q + 2) * q ! * x ^ (-((q + 1 : ℕ) : ℤ)) := by
    intro x; simp [logIteratedDeriv, hq]
  have hbound : ∀ x ∈ Set.Ioc (n : ℝ) N,
      ‖bernoulliFun (2 * m) (Int.fract x) * logIteratedDeriv (2 * m) x‖ ≤
        Cb * q ! * x ^ (-((q + 1 : ℕ) : ℤ)) := by
    intro x hx
    have hx0 : 0 < x := hn0.trans hx.1
    rw [hg, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_natCast, Real.norm_of_nonneg (zpow_nonneg hx0.le _), ← mul_assoc]
    gcongr
    exact hCb _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hnot : (0 : ℝ) ∉ Set.uIcc (n : ℝ) N := by
    rw [Set.uIcc_of_le hnN']; exact fun h => hn0.not_ge h.1
  have hint : IntervalIntegrable (fun x : ℝ => Cb * q ! * x ^ (-((q + 1 : ℕ) : ℤ)))
      MeasureTheory.volume n N :=
    (intervalIntegral.intervalIntegrable_zpow (Or.inr hnot)).const_mul _
  refine (Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_of_norm_le hnN'
    (Eventually.of_forall hbound) hint).trans ?_
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by omega, hnot⟩)]
  have e : -((q + 1 : ℕ) : ℤ) + 1 = -(q : ℤ) := by push_cast; ring
  rw [e, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, hq, Nat.add_sub_cancel]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  push_cast
  rw [show (-((q : ℝ) + 1) + 1) = -q by ring, div_neg, ← neg_div, neg_sub]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  calc _ = Cb * q ! / q * (((n : ℝ) ^ q)⁻¹ - ((N : ℝ) ^ q)⁻¹) := by ring
    _ ≤ _ := by
      gcongr
      exact sub_le_self _ (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _))

open scoped Nat in
/-- **Stirling series.** For every `m ≥ 1`, as `n → ∞`,
`log n! = n log n - n + ½ log (2πn) + ∑_{k=1}^{m-1} B_{2k} / (2k (2k - 1) n^{2k-1}) + O(n^{1-2m})`.
-/
theorem isBigO_log_factorial_sub_stirlingSeries {m : ℕ} (hm : 1 ≤ m) :
    (fun n : ℕ => Real.log n.factorial - (n * Real.log n - n + Real.log (2 * π * n) / 2 +
      ∑ k ∈ Ico 1 m, (bernoulli (2 * k) : ℝ) / (2 * k * (2 * k - 1) * (n : ℝ) ^ (2 * k - 1))))
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 - 2 * (m : ℝ)) := by
  set St : ℕ → ℝ := fun n => ∑ k ∈ Ico 1 m,
    (bernoulli (2 * k) : ℝ) / (2 * k * (2 * k - 1) * (n : ℝ) ^ (2 * k - 1)) with hSt
  set E : ℕ → ℝ := fun n => Real.log n.factorial -
    (n * Real.log n - n + Real.log (2 * π * n) / 2 + St n) with hE
  set cT : ℝ := (bernoulli (2 * m) : ℝ) / (2 * m * (2 * m - 1)) with hcT
  set I : ℕ → ℝ := fun n => ∫ x in (1 : ℝ)..n,
    bernoulliFun (2 * m) (Int.fract x) * logIteratedDeriv (2 * m) x with hI
  set K : ℝ := 1 - ∑ s ∈ Icc 2 (2 * m), (bernoulli s / s ! : ℝ) * logIteratedDeriv (s - 1) 1 -
    Real.log (2 * π) / 2 with hK
  have hEq : ∀ n : ℕ, 1 ≤ n →
      E n = K + cT * ((n : ℝ) ^ (2 * m - 1))⁻¹ - 1 / (2 * m)! * I n := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hT : (bernoulli (2 * m) / (2 * m)! : ℝ) * logIteratedDeriv (2 * m - 1) n =
        cT * ((n : ℝ) ^ (2 * m - 1))⁻¹ := by
      rw [bernoulli_mul_logIteratedDeriv hm hn0, hcT, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    simp only [hE, hI, log_factorial_eq_eulerMaclaurin hm hn, mul_sub, sum_sub_distrib,
      sum_bernoulli_mul_logIteratedDeriv hm hn0, hT,
      Real.log_mul (by positivity : 2 * π ≠ 0) hn0.ne', hSt, hK]
    ring
  -- integrability of the remainder integrand
  have hii : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → IntervalIntegrable
      (fun x => bernoulliFun (2 * m) (Int.fract x) * logIteratedDeriv (2 * m) x)
      MeasureTheory.volume (a : ℝ) b := by
    intro a b ha hb
    have hc : ContinuousOn (logIteratedDeriv (2 * m)) (Set.uIcc (a : ℝ) b) := by
      intro x hx
      have h1 : (1 : ℝ) ≤ min (a : ℝ) b := le_min (by exact_mod_cast ha) (by exact_mod_cast hb)
      have hx1 : min (a : ℝ) b ≤ x := (Set.mem_uIcc.1 hx).elim
        (fun h => (min_le_left _ _).trans h.1) (fun h => (min_le_right _ _).trans h.1)
      have hx0 : 0 < x := by linarith
      exact (hasDerivAt_logIteratedDeriv _ hx0).continuousAt.continuousWithinAt
    simpa only [smul_eq_mul] using hc.intervalIntegrable.bernoulliFun_fract_smul (2 * m)
  obtain ⟨C, hC⟩ := abs_integral_bernoulliFun_mul_logIteratedDeriv_le hm
  set D : ℝ := 2 * |cT| + 1 / (2 * m)! * C
  have hdiff : ∀ n N : ℕ, 1 ≤ n → n ≤ N → |E n - E N| ≤ D * ((n : ℝ) ^ (2 * m - 1))⁻¹ := by
    intro n N hn hnN
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : ((N : ℝ) ^ (2 * m - 1))⁻¹ ≤ ((n : ℝ) ^ (2 * m - 1))⁻¹ := by
      gcongr
    have hsub : I N - I n = ∫ x in (n : ℝ)..N,
        bernoulliFun (2 * m) (Int.fract x) * logIteratedDeriv (2 * m) x := by
      simpa [hI] using intervalIntegral.integral_interval_sub_left
        (hii 1 N le_rfl (hn.trans hnN)) (hii 1 n le_rfl hn)
    have hCn := hC n N hn hnN
    rw [← hsub] at hCn
    rw [hEq n hn, hEq N (hn.trans hnN)]
    have h1 : |cT * ((N : ℝ) ^ (2 * m - 1))⁻¹| ≤ |cT| * ((n : ℝ) ^ (2 * m - 1))⁻¹ := by
      rw [abs_mul, abs_of_nonneg (a := ((N : ℝ) ^ (2 * m - 1))⁻¹) (by positivity)]; gcongr
    have h2 : |cT * ((n : ℝ) ^ (2 * m - 1))⁻¹| = |cT| * ((n : ℝ) ^ (2 * m - 1))⁻¹ := by
      rw [abs_mul, abs_of_nonneg (a := ((n : ℝ) ^ (2 * m - 1))⁻¹) (by positivity)]
    have h3 : (0 : ℝ) ≤ 1 / (2 * m)! := by positivity
    calc _ = |cT * ((n : ℝ) ^ (2 * m - 1))⁻¹ - cT * ((N : ℝ) ^ (2 * m - 1))⁻¹ +
          1 / (2 * m)! * (I N - I n)| := by ring_nf
      _ ≤ |cT * ((n : ℝ) ^ (2 * m - 1))⁻¹| + |cT * ((N : ℝ) ^ (2 * m - 1))⁻¹| +
          1 / (2 * m)! * |I N - I n| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg h3]
        gcongr
        exact abs_sub _ _
      _ ≤ _ := by
        rw [h2]
        have := mul_le_mul_of_nonneg_left hCn h3
        simp only [D]
        nlinarith
  -- `E N → 0`
  have hlim : Tendsto E atTop (𝓝 0) := by
    have hS : Tendsto St atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ k ∈ Ico 1 m, 0 by simp]
      refine tendsto_finsetSum _ fun k hk => ?_
      have hk1 : 1 ≤ k := (mem_Ico.1 hk).1
      have hpos : (0 : ℝ) < 2 * k * (2 * k - 1) := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        nlinarith
      have hp : Tendsto (fun n : ℕ => 2 * k * (2 * k - 1) * (n : ℝ) ^ (2 * k - 1)) atTop atTop :=
        ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hpos
      exact tendsto_const_nhds.div_atTop hp
    have hS0 := isBigO_log_factorial_sub_stirling.trans_tendsto
      tendsto_inv_atTop_nhds_zero_nat
    simpa [hE, sub_add_eq_sub_sub] using hS0.sub hS
  refine IsBigO.of_bound D ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : |E n| ≤ D * ((n : ℝ) ^ (2 * m - 1))⁻¹ := by
    have ht : Tendsto (fun N => |E n - E N|) atTop (𝓝 |E n - 0|) :=
      (tendsto_const_nhds.sub hlim).abs
    rw [sub_zero] at ht
    exact le_of_tendsto ht (by
      filter_upwards [eventually_ge_atTop n] with N hN using hdiff n N hn hN)
  have hr : (n : ℝ) ^ (1 - 2 * (m : ℝ)) = ((n : ℝ) ^ (2 * m - 1))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hn0.le, Nat.cast_sub (by omega)]
    push_cast
    ring_nf
  rw [Real.norm_eq_abs, hr, Real.norm_of_nonneg (by positivity)]
  exact hb


end COMB
