/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.DFinite.Hadamard
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic
public import COMB.DFinite.Algebraic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Taylor
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Closure properties of D-finite power series

Let `K` be a field of characteristic zero. A power series `f ∈ K⟦X⟧` is D-finite if it satisfies
a linear differential equation `∑ᵢ pᵢ(X) f⁽ⁱ⁾ = 0` with polynomial coefficients, not all zero;
this is TauCeti's `PowerSeries.IsDFinite K f`, which also proves that `f` is D-finite exactly when
its coefficient sequence is P-recursive (`PowerSeries.isDFinite_iff_pRecursive`) and that D-finite
series are closed under sums and products (`PowerSeries.IsDFinite.add`,
`PowerSeries.IsDFinite.mul`), and `COMB.PowerSeries.isDFinite_of_isAlgebraic` proves that
algebraic series are D-finite. This file treats the remaining closure theorems of synopsis
item 2.6:

* D-finite series are closed under Hadamard products, over any field, by the closure of
  P-recursive sequences under termwise products;
* substituting an algebraic series with zero constant term into a D-finite series gives a
  D-finite series.

## Main results

* `COMB.PowerSeries.IsDFinite.hadamard`: closure under Hadamard products.
* `COMB.PowerSeries.IsDFinite.subst`: closure under substitution of algebraic series with zero
  constant term.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, 2nd ed., Theorem 6.4.10, p. 208, and
  Theorem 6.4.12, p. 210.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Theorem B.2, p. 749.
-/

public section

open Polynomial _root_.PowerSeries
open scoped PowerSeries

namespace COMB

namespace PowerSeries

variable {K : Type*} [Field K] [CharZero K]

/-! ### P-recursive sequences and Hadamard products -/

section Hadamard

variable {F : Type*} [Field F]

/-- The `F[X]`-algebra structure on sequences `ℕ → F` in which a polynomial `p` multiplies the
`n`-th term by `p(n)`. -/
@[instance_reducible]
private noncomputable def seqAlgebra : Algebra F[X] (ℕ → F) :=
  (RingHom.pi fun n : ℕ ↦ Polynomial.evalRingHom (n : F)).toAlgebra

attribute [local instance] seqAlgebra

private theorem seq_smul_apply (p : F[X]) (u : ℕ → F) (n : ℕ) :
    (p • u) n = p.eval (n : F) * u n := rfl

/-- Shifting a sequence turns multiplication by `p(n)` into multiplication by `p(n + 1)`. -/
private theorem shift_smul (p : F[X]) (u : ℕ → F) :
    (fun n ↦ (p • u) (n + 1)) = taylor 1 p • fun n ↦ u (n + 1) := by
  funext n
  simp [seq_smul_apply, taylor_eval]

/-- If a sequence satisfies a polynomial recurrence with nonzero leading coefficient, then nonzero
multiples of all its shifts lie in a finitely generated `F[X]`-submodule. -/
private theorem exists_finset_of_recurrence {a : ℕ → F} {r : ℕ} {q : Fin (r + 1) → F[X]}
    (hq : q (Fin.last r) ≠ 0) (h : ∀ n : ℕ, ∑ i, (q i).eval (n : F) * a (n + i) = 0) :
    ∃ s : Finset (ℕ → F), ∀ m, ∃ ρ : F[X], ρ ≠ 0 ∧
      ρ • (fun n ↦ a (n + m)) ∈ Submodule.span F[X] (s : Set (ℕ → F)) := by
  classical
  set σ : ℕ → ℕ → F := fun m n ↦ a (n + m)
  have hσ (m : ℕ) : (fun n ↦ σ m (n + 1)) = σ (m + 1) :=
    funext fun n ↦ congrArg a (by omega)
  set S := Submodule.span F[X] (((Finset.range r).image σ : Finset (ℕ → F)) : Set (ℕ → F))
  have hmem (i : ℕ) (hi : i < r) : σ i ∈ S :=
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem σ (Finset.mem_range.2 hi)))
  have hlast : q (Fin.last r) • σ r ∈ S := by
    have h' : q (Fin.last r) • σ r = -∑ i : Fin r, q i.castSucc • σ i := by
      funext n
      have hn := h n
      rw [Fin.sum_univ_castSucc] at hn
      simp only [Pi.neg_apply, Finset.sum_apply, seq_smul_apply, σ, Fin.val_last,
        Fin.val_castSucc] at hn ⊢
      linear_combination hn
    rw [h']
    exact S.neg_mem (S.sum_mem fun i _ ↦ S.smul_mem _ (hmem i i.isLt))
  have hle (i : ℕ) (hi : i ≤ r) : q (Fin.last r) • σ i ∈ S := by
    rcases hi.lt_or_eq with hi | rfl
    · exact S.smul_mem _ (hmem i hi)
    · exact hlast
  have hS : ∀ y ∈ S, q (Fin.last r) • (fun n ↦ y (n + 1)) ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      rw [hσ]
      exact hle (i + 1) (Finset.mem_range.1 hi)
    | zero =>
      have e : (fun n ↦ (0 : ℕ → F) (n + 1)) = 0 := rfl
      rw [e, smul_zero]
      exact S.zero_mem
    | add y z _ _ hy hz =>
      have e : (fun n ↦ (y + z) (n + 1)) = (fun n ↦ y (n + 1)) + fun n ↦ z (n + 1) := rfl
      rw [e, smul_add]
      exact S.add_mem hy hz
    | smul p y _ hy =>
      rw [shift_smul, smul_comm]
      exact S.smul_mem _ hy
  refine ⟨(Finset.range r).image σ, fun m ↦ ?_⟩
  induction m with
  | zero => exact ⟨_, hq, hle 0 (Nat.zero_le r)⟩
  | succ m ih =>
    obtain ⟨ρ, hρ, hm⟩ := ih
    refine ⟨q (Fin.last r) * taylor 1 ρ, mul_ne_zero hq (by rwa [Ne, taylor_eq_zero]), ?_⟩
    have := hS _ hm
    rwa [shift_smul, smul_smul, hσ] at this

/-- If nonzero multiples of all shifts of a sequence lie in a finitely generated
`F[X]`-submodule, then the sequence satisfies a nontrivial polynomial recurrence. -/
private theorem exists_recurrence_of_finset {a : ℕ → F} (s : Finset (ℕ → F))
    (hs : ∀ m, ∃ ρ : F[X], ρ ≠ 0 ∧
      ρ • (fun n ↦ a (n + m)) ∈ Submodule.span F[X] (s : Set (ℕ → F))) :
    ∃ (r : ℕ) (q : Fin (r + 1) → F[X]), q ≠ 0 ∧
      ∀ n : ℕ, ∑ i, (q i).eval (n : F) * a (n + i) = 0 := by
  obtain ⟨ρ, hρ, hmem⟩ := Submodule.exists_smul_mem_of_forall_exists_smul_mem _
    (Finset.range (s.card + 1)) fun m _ ↦ hs m
  have hli : ¬LinearIndependent F[X] fun i : Fin (s.card + 1) ↦ fun n ↦ a (n + i) := by
    intro hli
    have hli' : LinearIndependent F[X] fun i : Fin (s.card + 1) ↦ ρ • fun n ↦ a (n + i) :=
      hli.smul_of_isRightRegular (w := fun _ ↦ ρ) fun _ ↦ (isRegular_iff_ne_zero.2 hρ).right
    have := linearIndependent_le_span' _ hli' (s : Set (ℕ → F)) (by
      rintro _ ⟨i, rfl⟩
      exact hmem i (Finset.mem_range.2 i.isLt))
    simp at this
  obtain ⟨q, hq, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hli
  exact ⟨s.card, q, fun h0 ↦ hi (congrFun h0 i), fun n ↦ by
    simpa [seq_smul_apply] using congrFun hq n⟩

/-- A nontrivial polynomial recurrence can be shortened to one with nonzero leading
coefficient. -/
private theorem exists_recurrence_last_ne_zero {a : ℕ → F} :
    ∀ {r : ℕ} {q : Fin (r + 1) → F[X]}, q ≠ 0 →
      (∀ n : ℕ, ∑ i, (q i).eval (n : F) * a (n + i) = 0) →
      ∃ (r : ℕ) (q : Fin (r + 1) → F[X]), q (Fin.last r) ≠ 0 ∧
        ∀ n : ℕ, ∑ i, (q i).eval (n : F) * a (n + i) = 0
  | 0, q, hq, h => ⟨0, q, fun h0 ↦ hq (funext fun i ↦ by rwa [Fin.fin_one_eq_zero i]), h⟩
  | r + 1, q, hq, h => by
    by_cases hlast : q (Fin.last (r + 1)) = 0
    · refine exists_recurrence_last_ne_zero (q := fun i ↦ q i.castSucc)
        (fun h0 ↦ hq (funext fun i ↦ ?_)) fun n ↦ ?_
      · induction i using Fin.lastCases with
        | last => exact hlast
        | cast j => exact congrFun h0 j
      · simpa [Fin.sum_univ_castSucc, hlast] using h n
    · exact ⟨r + 1, q, hlast, h⟩

/-- The coefficients of a D-finite series have shifts with nonzero multiples in a finitely
generated `F[X]`-submodule of sequences. -/
private theorem exists_finset_of_isDFinite {h : F⟦X⟧} (hh : IsDFinite F h) :
    ∃ s : Finset (ℕ → F), ∀ m, ∃ ρ : F[X], ρ ≠ 0 ∧
      ρ • (fun n ↦ coeff (n + m) h) ∈ Submodule.span F[X] (s : Set (ℕ → F)) := by
  obtain ⟨r, q, hq, hrec⟩ := isDFinite_iff_pRecursive.1 hh
  exact exists_finset_of_recurrence (a := fun n ↦ coeff n h) hq fun n ↦ by
    simpa [smul_eq_mul] using hrec n

omit [CharZero K] in
/-- **Hadamard products of D-finite series.** The Hadamard product of two D-finite power series
over a field is D-finite: the termwise product of two sequences satisfying polynomial recurrences
satisfies one. -/
theorem IsDFinite.hadamard {f g : K⟦X⟧} (hf : IsDFinite K f) (hg : IsDFinite K g) :
    IsDFinite K (PowerSeries.hadamard f g) := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_of_isDFinite hf
  obtain ⟨t, ht⟩ := exists_finset_of_isDFinite hg
  have hspan : Submodule.span K[X] (s : Set (ℕ → K)) * Submodule.span K[X] (t : Set (ℕ → K)) ≤
      Submodule.span K[X] (Finset.image₂ (· * ·) s t : Set (ℕ → K)) := by
    rw [Submodule.span_mul_span, Finset.coe_image₂]
    rfl
  obtain ⟨r, q, hq, hrec⟩ := exists_recurrence_of_finset
    (a := fun n ↦ coeff n (PowerSeries.hadamard f g)) (Finset.image₂ (· * ·) s t) fun m ↦ by
      obtain ⟨ρ, hρ, hm⟩ := hs m
      obtain ⟨ρ', hρ', hm'⟩ := ht m
      refine ⟨ρ * ρ', mul_ne_zero hρ hρ', ?_⟩
      have e : (ρ * ρ') • (fun n ↦ coeff (n + m) (PowerSeries.hadamard f g)) =
          (ρ • fun n ↦ coeff (n + m) f) * (ρ' • fun n ↦ coeff (n + m) g) := by
        funext n
        simp only [Pi.mul_apply, seq_smul_apply, coeff_hadamard, eval_mul]
        ring
      rw [e]
      exact hspan (Submodule.mul_mem_mul hm hm')
  obtain ⟨r, q, hq, hrec⟩ :=
    exists_recurrence_last_ne_zero (a := fun n ↦ coeff n (PowerSeries.hadamard f g)) hq hrec
  exact isDFinite_iff_pRecursive.2 ⟨r, q, hq, fun n ↦ by simpa [smul_eq_mul] using hrec n⟩

end Hadamard

omit [CharZero K] in
/-- Substituting a series `g` into a polynomial gives an element of the `K[X]`-algebra
generated by `g`. -/
theorem subst_coe_mem_adjoin {g : K⟦X⟧} (hs : HasSubst g) (q : K[X]) :
    (q : K⟦X⟧).subst g ∈ Algebra.adjoin K[X] {g} := by
  rw [subst_coe hs]
  exact Algebra.adjoin_le (S := (Algebra.adjoin K[X] {g}).restrictScalars K)
    (Set.singleton_subset_iff.2 (Algebra.subset_adjoin rfl)) (aeval_mem_adjoin_singleton K g)

omit [CharZero K] in
/-- Substituting zero into a power series `f` gives the constant polynomial `f(0)`. -/
theorem subst_zero_eq_coe (f : K⟦X⟧) :
    f.subst (0 : K⟦X⟧) = ((Polynomial.C (constantCoeff f) : K[X]) : K⟦X⟧) := by
  rw [subst_zero_eq_C_constantCoeff, Polynomial.coe_C]
  simp only [MvPowerSeries.map_C, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

omit [CharZero K] in
/-- Let `f` satisfy `∑ᵢ pᵢ f⁽ⁱ⁾ = 0` with `pₙ ≠ 0`, and let `g ≠ 0` with `g(0) = 0` satisfy
`P(g) = 0` for a nonzero `P ∈ K[X][Y]` of degree `d`. Then for `j ≤ n` the series `f⁽ʲ⁾(g)` have
nonzero `K[X]`-multiples in the span of the `gᵏ f⁽ⁱ⁾(g)`, `k < d`, `i < n`. -/
theorem subst_iterate_derivative_mem_saturation {f g : K⟦X⟧} {n : ℕ} {p : Fin (n + 1) → K[X]}
    (hpn : p (Fin.last n) ≠ 0) (hode : ∑ i, p i • (d⁄dX)^[i] f = 0) {P : K[X][X]}
    (hP0 : P ≠ 0) (hPg : aeval g P = 0) (hg₀ : constantCoeff g = 0) (hg0 : g ≠ 0) {j : ℕ}
    (hj : j ≤ n) : ((d⁄dX)^[j] f).subst g ∈ Submodule.saturation
      (powerSpan g P.natDegree fun i : Fin n ↦ ((d⁄dX)^[i] f).subst g) := by
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero' hg₀
  set A := Algebra.adjoin K[X] {g}
  set u : ℕ → K⟦X⟧ := fun j ↦ ((d⁄dX)^[j] f).subst g
  set Sat := Submodule.saturation (powerSpan g P.natDegree fun i : Fin n ↦ u i)
  have hmulA {a : K⟦X⟧} (ha : a ∈ A) {y : K⟦X⟧} (hy : y ∈ Sat) : a * y ∈ Sat :=
    mul_mem_saturation_powerSpan hP0 hPg ha hy
  have hu {j : ℕ} (hj : j < n) : u j ∈ Sat := by
    simpa using mul_mem_saturation_powerSpan_of_mem (w := fun i : Fin n ↦ u i) hP0 hPg
      A.one_mem ⟨j, hj⟩
  rcases Nat.lt_or_eq_of_le hj with hj | rfl
  · exact hu hj
  -- The differential equation of `f`, evaluated at `g`.
  have hsub : ∑ i : Fin (j + 1), (p i : K⟦X⟧).subst g * u i = 0 := by
    have h := congrArg (substAlgHom (R := K) hs) hode
    simpa only [map_sum, map_zero, Algebra.smul_def, algebraMap_polynomial_apply, map_mul,
      coe_substAlgHom] using h
  -- The leading coefficient `pⱼ(g)` is nonzero and divides a nonzero polynomial.
  have hc0 : (p (Fin.last j) : K⟦X⟧).subst g ≠ 0 := by
    rw [Ne, subst_eq_zero_iff hg₀ hg0, Polynomial.coe_eq_zero_iff]
    exact hpn
  obtain ⟨t, ht, r, hr, hct⟩ :=
    exists_mul_eq_algebraMap ⟨P, hP0, hPg⟩ (subst_coe_mem_adjoin hs _) hc0
  refine Submodule.mem_saturation_of_smul_mem hr ?_
  rw [Fin.sum_univ_castSucc] at hsub
  simp only [Fin.val_last, Fin.val_castSucc] at hsub
  have h : r • u j = -(t * ∑ i : Fin j, ((p i.castSucc : K⟦X⟧).subst g * u i)) := by
    rw [Algebra.smul_def, ← hct]
    linear_combination t * hsub
  rw [h]
  exact Sat.neg_mem (hmulA ht (Sat.sum_mem fun i _ ↦
    hmulA (subst_coe_mem_adjoin hs _) (hu i.isLt)))

/-- **Algebraic substitution.** Over a field of characteristic zero, if `f` is D-finite and `g`
is algebraic with zero constant term, then `f(g)` is D-finite. -/
theorem IsDFinite.subst {f g : K⟦X⟧} (hf : IsDFinite K f) (hg : IsAlgebraic K[X] g)
    (hg₀ : constantCoeff g = 0) : IsDFinite K (f.subst g) := by
  classical
  by_cases hg0 : g = 0
  · rw [hg0, subst_zero_eq_coe]
    exact isDFinite_polynomial K _
  obtain ⟨n, p, hpn, hode⟩ := isDFinite_def.1 hf
  obtain ⟨P, hP0, hPg⟩ := id hg
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero' hg₀
  set A := Algebra.adjoin K[X] {g}
  set u : ℕ → K⟦X⟧ := fun j ↦ ((d⁄dX)^[j] f).subst g
  set w : Fin n → K⟦X⟧ := fun j ↦ u j
  set Sat := Submodule.saturation (powerSpan g P.natDegree w)
  have hmulA {a : K⟦X⟧} (ha : a ∈ A) {y : K⟦X⟧} (hy : y ∈ Sat) : a * y ∈ Sat :=
    mul_mem_saturation_powerSpan hP0 hPg ha hy
  have hu {j : ℕ} (hj : j ≤ n) : u j ∈ Sat :=
    subst_iterate_derivative_mem_saturation hpn hode hP0 hPg hg₀ hg0 hj
  -- Multiplication by `g'` preserves `Sat`.
  obtain ⟨r', hr', hrg⟩ := exists_smul_derivative_mem_adjoin hg
  have hDg {y : K⟦X⟧} (hy : y ∈ Sat) : d⁄dX g * y ∈ Sat :=
    Submodule.mem_saturation_of_smul_mem hr' (by rw [← smul_mul_assoc]; exact hmulA hrg hy)
  have hDS : ∀ y ∈ powerSpan g P.natDegree w, d⁄dX y ∈ Sat := by
    intro y hy
    induction hy using _root_.Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨k, j⟩, rfl⟩ := hy
      have e : d⁄dX (g ^ (k : ℕ) * w j) = g ^ (k : ℕ) * (d⁄dX g * u (j + 1)) +
          ((k : ℕ) • g ^ ((k : ℕ) - 1)) * (d⁄dX g * u j) := by
        simp only [w, u, Derivation.leibniz, Derivation.leibniz_pow, derivative_subst hs,
          Function.iterate_succ_apply', smul_eq_mul, nsmul_eq_mul]
        ring
      rw [e]
      exact Sat.add_mem (hmulA (A.pow_mem (Algebra.subset_adjoin rfl) _) (hDg (hu j.isLt)))
        (hmulA (A.nsmul_mem (A.pow_mem (Algebra.subset_adjoin rfl) _) _) (hDg (hu j.isLt.le)))
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact Sat.add_mem hy hz
    | smul c y hy' hy =>
      rw [derivative_polynomial_smul]
      exact Sat.add_mem (Sat.smul_mem _ (Submodule.le_saturation _ hy')) (Sat.smul_mem _ hy)
  refine isDFinite_iff_exists_smul_iterate_mem_span.2
    ⟨Finset.univ.image fun q : Fin P.natDegree × Fin n ↦ g ^ (q.1 : ℕ) * w q.2, fun m ↦ ?_⟩
  have hm : (d⁄dX)^[m] (f.subst g) ∈ Sat := by
    induction m with
    | zero => exact hu (Nat.zero_le n)
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact derivative_mem_saturation hDS ih
  obtain ⟨r, hr, hm⟩ := Submodule.mem_saturation.1 hm
  exact ⟨r, hr, by simpa [Finset.coe_image] using hm⟩

end PowerSeries

end COMB
