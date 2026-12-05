/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Rescaling fixes constants

The substitution `f(z) ↦ f(c z)` (`PowerSeries.rescale c`) fixes the constant power series.

## Main results

* `COMB.PowerSeries.rescale_C`: `rescale c (C b) = C b`.
-/

public section

open PowerSeries

namespace COMB

namespace PowerSeries

/-- The substitution `f(z) ↦ f(c z)` fixes constants. -/
theorem rescale_C {S : Type*} [CommSemiring S] (c b : S) : rescale c (C b) = C b := by
  refine _root_.PowerSeries.ext fun n ↦ ?_
  rw [coeff_rescale, coeff_C]
  split_ifs with h <;> simp [h]

end PowerSeries

end COMB
