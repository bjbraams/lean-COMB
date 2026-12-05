/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The Chu–Vandermonde identity and Gauss's summation theorem

For `n ∈ ℕ` and `(c)ₙ ≠ 0`, the terminating Gaussian hypergeometric series at `1` is
`₂F₁(-n, b; c; 1) = (c - b)ₙ / (c)ₙ` (Chu–Vandermonde). This is the terminating case of Gauss's
summation theorem `₂F₁(a, b; c; 1) = Γ(c) Γ(c - a - b) / (Γ(c - a) Γ(c - b))`, valid for complex
`a, b, c` with `Re (c - a - b) > 0` and `c ∉ {0, -1, -2, …}` (synopsis item 6.1).

Here `₂F₁` is Mathlib's `ordinaryHypergeometric` and `(x)ₙ` is the rising factorial
`(ascPochhammer 𝕂 n).eval x`. The terminating identity is derived from TauCeti's Chu–Vandermonde
identity with denominators cleared, `TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer`.

## Main results

* `COMB.sum_ascPochhammer_neg_natCast_mul_div`: the terminating sum
  `∑_{k ≤ n} (-n)ₖ (b)ₖ / ((c)ₖ k!) = (c - b)ₙ / (c)ₙ` over a field of characteristic zero.
* `COMB.ordinaryHypergeometric_neg_natCast_one`: `₂F₁(-n, b; c; 1) = (c - b)ₙ / (c)ₙ`.
* `COMB.Complex.ordinaryHypergeometric_one`: Gauss's summation theorem.

## References

* NIST Handbook of Mathematical Functions (DLMF), 15.4.20 and 15.4.24, p. 387.
* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., (5.92) and (5.93),
  p. 212.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, p. 97.
-/

public section

open Finset Polynomial

namespace COMB

variable {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]

/-- **Chu–Vandermonde identity**, terminating sum form. Over a field of characteristic zero, for
`n ∈ ℕ` and `(c)ₙ ≠ 0`, `∑_{k ≤ n} (-n)ₖ (b)ₖ / ((c)ₖ k!) = (c - b)ₙ / (c)ₙ`, where `(x)ₖ` is the
rising factorial. See DLMF 15.4.24, p. 387, and Graham–Knuth–Patashnik, (5.93), p. 212. -/
theorem sum_ascPochhammer_neg_natCast_mul_div (n : ℕ) (b c : 𝕂)
    (hc : (ascPochhammer 𝕂 n).eval c ≠ 0) :
    ∑ k ∈ range (n + 1), (k.factorial : 𝕂)⁻¹ * (ascPochhammer 𝕂 k).eval (-(n : 𝕂)) *
        (ascPochhammer 𝕂 k).eval b * ((ascPochhammer 𝕂 k).eval c)⁻¹ =
      (ascPochhammer 𝕂 n).eval (c - b) / (ascPochhammer 𝕂 n).eval c := by
  rw [eq_div_iff hc, Finset.sum_mul, ← TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k + (n - k) = n := by have := Finset.mem_range.1 hk; omega
  have hsplit := TauCeti.ascPochhammer_add_eval c k (n - k)
  rw [hkn] at hsplit
  have hck : (ascPochhammer 𝕂 k).eval c ≠ 0 := by
    intro h0
    exact hc (by rw [hsplit, h0, zero_mul])
  have hfac : (k.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [hsplit, TauCeti.ascPochhammer_eval_neg_natCast]
  field_simp

variable {𝔸 : Type*} [Ring 𝔸] [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]

/-- **Chu–Vandermonde identity.** Over a field `𝕂` of characteristic zero, for `n ∈ ℕ` and
`(c)ₙ ≠ 0`, the terminating Gaussian hypergeometric series satisfies
`₂F₁(-n, b; c; 1) = (c - b)ₙ / (c)ₙ`, evaluated in any topological `𝕂`-algebra.
See DLMF 15.4.24, p. 387, and Graham–Knuth–Patashnik, (5.93), p. 212. -/
theorem ordinaryHypergeometric_neg_natCast_one (n : ℕ) (b c : 𝕂)
    (hc : (ascPochhammer 𝕂 n).eval c ≠ 0) :
    ordinaryHypergeometric (-(n : 𝕂)) b c (1 : 𝔸) =
      algebraMap 𝕂 𝔸 ((ascPochhammer 𝕂 n).eval (c - b) / (ascPochhammer 𝕂 n).eval c) := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := range (n + 1))]
  · simp_rw [one_pow]
    rw [← Finset.sum_smul, sum_ascPochhammer_neg_natCast_mul_div n b c hc,
      Algebra.algebraMap_eq_smul_one]
  intro k hk
  rw [TauCeti.ascPochhammer_eval_neg_natCast, Nat.choose_eq_zero_of_lt
    (by simpa using hk), Nat.cast_zero]
  simp

/-- **Gauss's summation theorem.** For complex `a, b, c` with `Re (c - a - b) > 0` and `c` not a
nonpositive integer, `₂F₁(a, b; c; 1) = Γ(c) Γ(c - a - b) / (Γ(c - a) Γ(c - b))`. When `c - a` or
`c - b` is a nonpositive integer, both sides vanish (Mathlib's `Γ` takes the value `0` at its
poles). See DLMF 15.4.20, p. 387, and Graham–Knuth–Patashnik, (5.92), p. 212. -/
theorem Complex.ordinaryHypergeometric_one {a b c : ℂ} (habc : 0 < (c - a - b).re)
    (hc : ∀ m : ℕ, c ≠ -m) :
    ordinaryHypergeometric a b c (1 : ℂ) =
      Complex.Gamma c * Complex.Gamma (c - a - b) /
        (Complex.Gamma (c - a) * Complex.Gamma (c - b)) := by
  sorry

end COMB
