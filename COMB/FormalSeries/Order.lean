/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Order

/-!
# Vanishing coefficients of powers

If a power series `g` has no constant term, then `gᵏ` is divisible by `Xᵏ`, so its coefficients
below degree `k` vanish.

## Main results

* `COMB.PowerSeries.coeff_pow_eq_zero_of_lt`: `[tⁿ] gᵏ = 0` for `n < k` when `g(0) = 0`.
-/

public section

open PowerSeries

namespace COMB

namespace PowerSeries

variable {R : Type*} [CommSemiring R]

/-- If `g` has zero constant coefficient, then the coefficient of `tⁿ` in `gᵏ` vanishes for
`n < k`. -/
theorem coeff_pow_eq_zero_of_lt {g : R⟦X⟧} (hg : constantCoeff g = 0) {n k : ℕ} (h : n < k) :
    coeff n (g ^ k) = 0 :=
  coeff_of_lt_order _ ((Nat.cast_lt.mpr h).trans_le (le_order_pow_of_constantCoeff_eq_zero _ hg))

end PowerSeries

end COMB
