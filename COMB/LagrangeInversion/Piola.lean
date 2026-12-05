/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Derivation.Determinant

/-!
# The Piola identity

Let `S` be a commutative ring with a family of derivations `Dⱼ`, `j ∈ n`, and let `N` be a square
matrix over `S` whose rows are "gradients": `Dⱼ Nₗᵣ = Dᵣ Nₗⱼ` for all `l, j, r`. Then the columns
of the adjugate matrix are divergence free: `∑ⱼ Dⱼ (adj N)ⱼₖ = 0` for every `k`. When `Nₗⱼ = ∂ⱼ gₗ`
is the Jacobian matrix of a map `g`, this is the classical Piola identity of continuum mechanics;
in formal power series it is the reason why the residue of a Jacobian is invariant under change of
variables, which underlies the multivariate Lagrange inversion formula.

The proof differentiates each cofactor with Jacobi's formula (TauCeti's
`Derivation.leibniz_det`) and pairs the resulting second-order cofactors, which are alternating,
against the symmetric derivatives `Dⱼ Nₗᵣ`.

## Main results

* `COMB.Matrix.sum_derivation_adjugate_eq_zero`: the Piola identity.

## References

* I. M. Gessel, *A combinatorial proof of the multivariable Lagrange inversion formula*,
  J. Combin. Theory Ser. A 45 (1987), 178–195.
-/

public section

open Finset

namespace COMB

namespace Matrix

open _root_.Matrix

variable {n S : Type*} [Fintype n] [DecidableEq n] [CommRing S]

omit [DecidableEq n] in
/-- A double sum of products of a symmetric array and an alternating array vanishes. -/
theorem sum_sum_mul_eq_zero_of_symm {s c : n → n → S} (hs : ∀ j r, s j r = s r j)
    (hc : ∀ j r, c j r + c r j = 0) (hc' : ∀ j, c j j = 0) :
    ∑ j, ∑ r, s j r * c j r = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun x _ ↦ x.swap) (fun x _ ↦ ?_) (fun x _ hx h ↦ hx ?_)
    (by simp) (by simp)
  · rw [Prod.fst_swap, Prod.snd_swap, hs x.2, ← mul_add, add_comm, hc, mul_zero]
  · rw [show x.2 = x.1 from congrArg Prod.fst h, hc', mul_zero]

/-- Determinants with two rows replaced are alternating in the two new rows. -/
theorem det_updateRow_updateRow_add_swap (N : Matrix n n S) {k l : n} (hkl : k ≠ l)
    (a b : n → S) :
    ((N.updateRow k a).updateRow l b).det + ((N.updateRow k b).updateRow l a).det = 0 := by
  set F : (n → S) → (n → S) → S := fun a b ↦ ((N.updateRow k a).updateRow l b).det with hF
  have hF₀ (v : n → S) : F v v = 0 :=
    det_zero_of_row_eq hkl (by simp [hkl])
  have hadd₁ (a a' b : n → S) : F (a + a') b = F a b + F a' b := by
    simp only [hF]
    rw [updateRow_comm _ hkl, det_updateRow_add, updateRow_comm _ hkl, updateRow_comm _ hkl]
  have hadd₂ (a b b' : n → S) : F a (b + b') = F a b + F a b' := by
    simp only [hF, det_updateRow_add]
  have h := hF₀ (a + b)
  rw [hadd₁, hadd₂, hadd₂, hF₀, hF₀, zero_add, add_zero] at h
  exact h

variable {R : Type*} [CommSemiring R] [Algebra R S]

/-- The derivative of the `(j, k)` cofactor of `N` along `Dⱼ`, by Jacobi's formula, as a sum of
second-order cofactors. -/
theorem derivation_adjugate_apply (D : Derivation R S S) (N : Matrix n n S) (j k : n) :
    D (adjugate N j k) = ∑ l ∈ univ.erase k, ∑ r,
      D (N l r) * ((N.updateRow k (Pi.single j 1)).updateRow l (Pi.single r 1)).det := by
  rw [adjugate_apply, D.leibniz_det]
  simp only [trace, diag_apply, Matrix.mul_apply, map_apply]
  rw [Finset.sum_comm, ← Finset.sum_erase_add _ _ (mem_univ k)]
  have h₀ : ∑ r, adjugate (N.updateRow k (Pi.single j 1)) r k *
      D (N.updateRow k (Pi.single j 1) k r) = 0 :=
    sum_eq_zero fun r _ ↦ by
      rw [updateRow_self, Pi.single_apply]
      split_ifs <;> simp
  rw [h₀, add_zero]
  refine sum_congr rfl fun l hl ↦ sum_congr rfl fun r _ ↦ ?_
  rw [updateRow_ne (ne_of_mem_erase hl), adjugate_apply, mul_comm]

/-- **The Piola identity.** If `Dⱼ Nₗᵣ = Dᵣ Nₗⱼ` for all `l, j, r`, then every column of the
adjugate of `N` is divergence free: `∑ⱼ Dⱼ (adj N)ⱼₖ = 0`. -/
theorem sum_derivation_adjugate_eq_zero (D : n → Derivation R S S) (N : Matrix n n S)
    (hN : ∀ l j r, D j (N l r) = D r (N l j)) (k : n) :
    ∑ j, D j (adjugate N j k) = 0 := by
  simp_rw [derivation_adjugate_apply]
  rw [Finset.sum_comm]
  refine sum_eq_zero fun l hl ↦ sum_sum_mul_eq_zero_of_symm (fun j r ↦ hN l j r)
    (fun j r ↦ det_updateRow_updateRow_add_swap N (ne_of_mem_erase hl).symm _ _) fun j ↦ ?_
  exact det_zero_of_row_eq (ne_of_mem_erase hl)
    (by rw [updateRow_self, updateRow_ne (ne_of_mem_erase hl).symm, updateRow_self])

end Matrix

end COMB
