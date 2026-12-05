/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The Pfaff–Saalschütz identity

For `n ∈ ℕ`, the balanced terminating series `₃F₂` at `1` has the closed form
`₃F₂(-n, a, b; c, 1 + a + b - c - n; 1) = (c - a)ₙ (c - b)ₙ / ((c)ₙ (c - a - b)ₙ)`
whenever the denominators are nonzero (synopsis item 6.2), where `(x)ₖ` is the rising factorial
`(ascPochhammer 𝕂 k).eval x`. The series is written out as the finite sum
`∑_{k ≤ n} (-n)ₖ (a)ₖ (b)ₖ / ((c)ₖ (1 + a + b - c - n)ₖ k!)`.

After clearing denominators the identity becomes the polynomial identity
`∑_{k ≤ n} (n choose k) (a)ₖ (b)ₖ (c + k)ₙ₋ₖ (c - a - b)ₙ₋ₖ = (c - a)ₙ (c - b)ₙ`, valid in every
commutative ring; it is the coefficient form of Euler's transformation
`(1 - z)^(a + b - c) ₂F₁(a, b; c; z) = ₂F₁(c - a, c - b; c; z)`.

The cleared identity is proved by induction on `n` from the first-order recurrence of the sums,
which is a Wilf–Zeilberger telescoping in `k`.

## Main results

* `COMB.sum_choose_mul_ascPochhammer_succ`: the recurrence `Sₙ₊₁ = (c - a + n) (c - b + n) Sₙ`
  for the sums on the left.
* `COMB.sum_choose_mul_ascPochhammer_eq`: the identity with denominators cleared, in a
  commutative ring.
* `COMB.pfaff_saalschutz`: the Pfaff–Saalschütz identity over a field of characteristic zero.

## References

* NIST Handbook of Mathematical Functions (DLMF), 16.4.3, p. 406.
* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., (5.97), p. 214.
* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, identity (III), p. 43.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, p. 97.
-/

public section

open Finset Polynomial

namespace COMB

/-- The recurrence behind the Pfaff–Saalschütz identity: in a commutative ring, the sums
`Sₙ = ∑_{k ≤ n} (n choose k) (a)ₖ (b)ₖ (c + k)ₙ₋ₖ (c - a - b)ₙ₋ₖ` satisfy
`Sₙ₊₁ = (c - a + n) (c - b + n) Sₙ`. The proof is a Wilf–Zeilberger telescoping argument with
`G(n, k + 1) = -(n choose k) (a)ₖ₊₁ (b)ₖ₊₁ (c + k)ₙ₋ₖ (c - a - b)ₙ₋ₖ`. -/
theorem sum_choose_mul_ascPochhammer_succ {R : Type*} [CommRing R] (n : ℕ) (a b c : R) :
    ∑ k ∈ range (n + 1 + 1), ((n + 1).choose k : R) * (ascPochhammer R k).eval a *
        (ascPochhammer R k).eval b * (ascPochhammer R (n + 1 - k)).eval (c + k) *
        (ascPochhammer R (n + 1 - k)).eval (c - a - b) =
      (c - a + n) * (c - b + n) *
        ∑ k ∈ range (n + 1), (n.choose k : R) * (ascPochhammer R k).eval a *
          (ascPochhammer R k).eval b * (ascPochhammer R (n - k)).eval (c + k) *
          (ascPochhammer R (n - k)).eval (c - a - b) := by
  set T : ℕ → ℕ → R := fun m k ↦ (m.choose k : R) * (ascPochhammer R k).eval a *
    (ascPochhammer R k).eval b * (ascPochhammer R (m - k)).eval (c + k) *
    (ascPochhammer R (m - k)).eval (c - a - b) with hT
  set g : ℕ → R := fun k ↦ (n.choose k : R) * (ascPochhammer R (k + 1)).eval a *
    (ascPochhammer R (k + 1)).eval b * (ascPochhammer R (n - k)).eval (c + k) *
    (ascPochhammer R (n - k)).eval (c - a - b) with hg
  have h0 : T (n + 1) 0 - (c - a + n) * (c - b + n) * T n 0 = -g 0 := by
    simp only [hT, hg, Nat.choose_zero_right, Nat.cast_one, ascPochhammer_zero, eval_one,
      Nat.sub_zero, Nat.cast_zero, add_zero, ascPochhammer_succ_eval]
    ring
  have hs (k : ℕ) :
      T (n + 1) (k + 1) - (c - a + n) * (c - b + n) * T n (k + 1) = g k - g (k + 1) := by
    rcases lt_trichotomy k n with hk | rfl | hk
    · obtain ⟨j, rfl⟩ : ∃ j, n = k + 1 + j := ⟨n - (k + 1), by omega⟩
      have e1 : k + 1 + j + 1 - (k + 1) = j + 1 := by omega
      have e2 : k + 1 + j - (k + 1) = j := by omega
      have e3 : k + 1 + j - k = j + 1 := by omega
      have hch := Nat.choose_succ_right_eq (k + 1 + j) k
      rw [e3] at hch
      have hch' : ((k + 1 + j).choose (k + 1) : R) * (k + 1) =
          ((k + 1 + j).choose k : R) * (j + 1) := by
        have := congrArg (Nat.cast : ℕ → R) hch
        push_cast at this
        exact this
      have hck := TauCeti.ascPochhammer_add_eval (c + k) 1 j
      rw [add_comm 1 j, ascPochhammer_one, eval_X, Nat.cast_one, add_assoc c] at hck
      simp only [hT, hg, e1, e2, e3, Nat.choose_succ_succ', Nat.cast_add, hck,
        ascPochhammer_succ_eval j, ascPochhammer_succ_eval (k + 1) a,
        ascPochhammer_succ_eval (k + 1) b]
      push_cast
      linear_combination (-(ascPochhammer R (k + 1)).eval a * (ascPochhammer R (k + 1)).eval b *
        (ascPochhammer R j).eval (c + (k + 1)) * (ascPochhammer R j).eval (c - a - b) *
        (c - a - b + j)) * hch'
    · simp [hT, hg]
    · simp [hT, hg, Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hk),
        Nat.choose_eq_zero_of_lt (hk.trans (Nat.lt_succ_self k))]
  have hTn : T n (n + 1) = 0 := by simp [hT]
  have hgn : g (n + 1) = 0 := by simp [hg]
  have key : ∑ k ∈ range (n + 2), T (n + 1) k -
      (c - a + n) * (c - b + n) * ∑ k ∈ range (n + 1), T n k = 0 := by
    calc _ = ∑ k ∈ range (n + 2), (T (n + 1) k - (c - a + n) * (c - b + n) * T n k) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_succ (T n) (n + 1), hTn,
            add_zero]
      _ = ∑ k ∈ range (n + 1), (g k - g (k + 1)) + -g 0 := by
          rw [Finset.sum_range_succ', h0]
          exact congrArg (· + -g 0) (Finset.sum_congr rfl fun k _ ↦ hs k)
      _ = 0 := by rw [Finset.sum_range_sub', hgn]; ring
  exact sub_eq_zero.1 key

/-- **Pfaff–Saalschütz identity**, with denominators cleared. In a commutative ring, for
`n ∈ ℕ`, `∑_{k ≤ n} (n choose k) (a)ₖ (b)ₖ (c + k)ₙ₋ₖ (c - a - b)ₙ₋ₖ = (c - a)ₙ (c - b)ₙ`, where
`(x)ₖ` is the rising factorial. See DLMF 16.4.3, p. 406, and Graham–Knuth–Patashnik, (5.97),
p. 214. -/
theorem sum_choose_mul_ascPochhammer_eq {R : Type*} [CommRing R] (n : ℕ) (a b c : R) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * (ascPochhammer R k).eval a *
        (ascPochhammer R k).eval b * (ascPochhammer R (n - k)).eval (c + k) *
        (ascPochhammer R (n - k)).eval (c - a - b) =
      (ascPochhammer R n).eval (c - a) * (ascPochhammer R n).eval (c - b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_choose_mul_ascPochhammer_succ, ih, ascPochhammer_succ_eval n (c - a),
      ascPochhammer_succ_eval n (c - b)]
    ring

/-- **Pfaff–Saalschütz identity.** Over a field of characteristic zero, for `n ∈ ℕ` with
`(c)ₙ ≠ 0` and `(c - a - b)ₙ ≠ 0`,
`∑_{k ≤ n} (-n)ₖ (a)ₖ (b)ₖ / ((c)ₖ (1 + a + b - c - n)ₖ k!)` equals
`(c - a)ₙ (c - b)ₙ / ((c)ₙ (c - a - b)ₙ)`,
that is, `₃F₂(-n, a, b; c, 1 + a + b - c - n; 1) = (c - a)ₙ (c - b)ₙ / ((c)ₙ (c - a - b)ₙ)`. The
condition `(c - a - b)ₙ ≠ 0` is equivalent to `(1 + a + b - c - n)ₙ ≠ 0`, so all denominators on
both sides are nonzero. See DLMF 16.4.3, p. 406, Graham–Knuth–Patashnik, (5.97), p. 214, and
Petkovšek–Wilf–Zeilberger, identity (III), p. 43. -/
theorem pfaff_saalschutz {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] (n : ℕ) (a b c : 𝕂)
    (hc : (ascPochhammer 𝕂 n).eval c ≠ 0) (habc : (ascPochhammer 𝕂 n).eval (c - a - b) ≠ 0) :
    ∑ k ∈ range (n + 1), (k.factorial : 𝕂)⁻¹ * (ascPochhammer 𝕂 k).eval (-(n : 𝕂)) *
        (ascPochhammer 𝕂 k).eval a * (ascPochhammer 𝕂 k).eval b *
        ((ascPochhammer 𝕂 k).eval c)⁻¹ * ((ascPochhammer 𝕂 k).eval (1 + a + b - c - n))⁻¹ =
      (ascPochhammer 𝕂 n).eval (c - a) * (ascPochhammer 𝕂 n).eval (c - b) /
        ((ascPochhammer 𝕂 n).eval c * (ascPochhammer 𝕂 n).eval (c - a - b)) := by
  rw [eq_div_iff (mul_ne_zero hc habc), Finset.sum_mul, ← sum_choose_mul_ascPochhammer_eq]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hc' := TauCeti.ascPochhammer_add_eval c k (n - k)
  have hd' := TauCeti.ascPochhammer_add_eval (c - a - b) (n - k) k
  rw [Nat.add_sub_cancel' hkn] at hc'
  rw [Nat.sub_add_cancel hkn] at hd'
  have he := TauCeti.ascPochhammer_eval_neg_sub_add_one (R := 𝕂) (c - a - b + (n - k : ℕ)) k
  rw [show -(c - a - b + ((n - k : ℕ) : 𝕂)) - k + 1 = 1 + a + b - c - n by
    rw [Nat.cast_sub hkn]; ring] at he
  have hck : (ascPochhammer 𝕂 k).eval c ≠ 0 := fun h0 ↦ hc (by rw [hc', h0, zero_mul])
  have hdk : (ascPochhammer 𝕂 k).eval (c - a - b + (n - k : ℕ)) ≠ 0 :=
    fun h0 ↦ habc (by rw [hd', h0, mul_zero])
  have hfac : (k.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [he, hc', hd', TauCeti.ascPochhammer_eval_neg_natCast]
  field_simp

end COMB
