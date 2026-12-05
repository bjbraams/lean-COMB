/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt
public import Mathlib.Topology.Algebra.Group.Basic

import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Int
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Wilf–Zeilberger pairs

A pair of functions `F G : ℕ → ℤ → E` with values in an additive group is a *WZ pair* if
`F (n + 1, k) - F (n, k) = G (n, k + 1) - G (n, k)` for all `n ≥ 0` and all integers `k`. This file
proves the certification principle of the WZ method (synopsis item 6.5): if `G (n, k) → 0` as
`k → ±∞` for each `n` and the series `∑_k F (n, k)` converges for each `n`, then its sum does not
depend on `n`. Convergence is taken in the weakest natural sense, that of the symmetric partial
sums `∑_{|k| ≤ N} F (n, k)` (Mathlib's summation filter `SummationFilter.symmetricIcc ℤ`); an
unconditional version is derived.

In the WZ method `F` is hypergeometric and `G = R F` for a rational *certificate* `R`, so that the
hypothesis becomes a rational-function identity; the principle itself needs no such structure.

## Main definitions

* `COMB.IsWZPair F G`: the WZ equation `F (n + 1, k) - F (n, k) = G (n, k + 1) - G (n, k)`.

## Main results

* `COMB.Int.sum_Ico_sub`: telescoping over an integer interval.
* `COMB.IsWZPair.hasSum_symmetricIcc_eq`: the symmetric sums of a WZ pair are independent of `n`.
* `COMB.IsWZPair.tsum_eq`: the same for unconditionally summable `F (n, ·)`.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, Section 7.1: the WZ equation (7.1.2) and
  WZ pairs, p. 124; the certificate, p. 126; Theorem 7.1.1, p. 127.
-/

public section

open Filter Finset SummationFilter
open scoped Topology

namespace COMB

namespace Int

/-- Telescoping over an interval of integers: for `m ≤ n`,
`∑_{m ≤ k < n} (G (k + 1) - G k) = G n - G m`. -/
theorem sum_Ico_sub {E : Type*} [AddCommGroup E] (G : ℤ → E) {m n : ℤ} (h : m ≤ n) :
    ∑ k ∈ Ico m n, (G (k + 1) - G k) = G n - G m := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = m + t := ⟨(n - m).toNat, by omega⟩
  clear h
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one,
      ← Finset.insert_Ico_right_eq_Ico_succ (by omega), Finset.sum_insert (by simp), ih,
      Order.succ_eq_add_one]
    abel

/-- Telescoping over a symmetric interval of integers:
`∑_{-N ≤ k ≤ N} (G (k + 1) - G k) = G (N + 1) - G (-N)`. -/
theorem sum_Icc_neg_sub {E : Type*} [AddCommGroup E] (G : ℤ → E) (N : ℕ) :
    ∑ k ∈ Icc (-(N : ℤ)) N, (G (k + 1) - G k) = G (N + 1) - G (-N) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, sum_Ico_sub _ (by omega)]

end Int

variable {E : Type*} [AddCommGroup E]

/-- `F G : ℕ → ℤ → E` form a *Wilf–Zeilberger pair* if
`F (n + 1, k) - F (n, k) = G (n, k + 1) - G (n, k)` for all `n ∈ ℕ` and `k ∈ ℤ`.
See Petkovšek–Wilf–Zeilberger, (7.1.2), p. 124. -/
def IsWZPair (F G : ℕ → ℤ → E) : Prop :=
  ∀ n k, F (n + 1) k - F n k = G n (k + 1) - G n k

/-- Defining property of a Wilf–Zeilberger pair. -/
theorem isWZPair_iff {F G : ℕ → ℤ → E} :
    IsWZPair F G ↔ ∀ n k, F (n + 1) k - F n k = G n (k + 1) - G n k :=
  Iff.rfl

namespace IsWZPair

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E] {F G : ℕ → ℤ → E}

/-- **Wilf–Zeilberger certification.** Let `F, G` be a WZ pair with values in a Hausdorff
topological additive group. If `G (n, k) → 0` as `k → ±∞` for each `n`, and for each `n` the
symmetric partial sums `∑_{|k| ≤ N} F (n, k)` converge to `S n`, then `S n = S 0` for all `n`.
See Petkovšek–Wilf–Zeilberger, Theorem 7.1.1, p. 127. -/
theorem hasSum_symmetricIcc_eq (h : IsWZPair F G)
    (hG_top : ∀ n, Tendsto (G n) atTop (𝓝 0)) (hG_bot : ∀ n, Tendsto (G n) atBot (𝓝 0))
    {S : ℕ → E} (hS : ∀ n, HasSum (F n) (S n) (symmetricIcc ℤ)) (n : ℕ) :
    S n = S 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    have hsum := ((hasSum_symmetricIcc_iff.1 (hS (n + 1))).sub (hasSum_symmetricIcc_iff.1 (hS n)))
    have hdiff : Tendsto (fun N : ℕ ↦ G n (N + 1) - G n (-N)) atTop (𝓝 0) := by
      simpa using ((hG_top n).comp (tendsto_atTop_add_const_right _ 1
        tendsto_natCast_atTop_atTop)).sub
        ((hG_bot n).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    refine sub_eq_zero.1 (tendsto_nhds_unique hsum (hdiff.congr fun N ↦ ?_))
    rw [← Int.sum_Icc_neg_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (h n k).symm

/-- **Wilf–Zeilberger certification**, unconditional form. Let `F, G` be a WZ pair with values
in a Hausdorff topological additive group. If `G (n, k) → 0` as `k → ±∞` and `F (n, ·)` is
summable for each `n`, then `∑_k F (n, k)` does not depend on `n`. See Petkovšek–Wilf–Zeilberger,
Theorem 7.1.1, p. 127. -/
theorem tsum_eq (h : IsWZPair F G)
    (hG_top : ∀ n, Tendsto (G n) atTop (𝓝 0)) (hG_bot : ∀ n, Tendsto (G n) atBot (𝓝 0))
    (hF : ∀ n, Summable (F n)) (n : ℕ) :
    ∑' k, F n k = ∑' k, F 0 k :=
  h.hasSum_symmetricIcc_eq hG_top hG_bot
    (fun m ↦ ((hF m).hasSum.mono_left (symmetricIcc ℤ).le_atTop)) n

end IsWZPair

end COMB
