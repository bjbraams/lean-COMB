/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Fintype.Perm
import COMB.Stirling.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination

/-!
# Eulerian numbers

A descent of a permutation `σ` of `{0, …, n - 1}` is an index `i` with `i + 1 < n` and
`σ (i + 1) < σ i`. The Eulerian number `⟨n k⟩` is the number of permutations of an `n`-element
set with `k` descents. This file defines `COMB.eulerian n k` by its recurrence, proves that it
counts permutations by descents, and proves Worpitzky's identity, the expansion of
`m! {n m}` and the generating function of the power sequences (synopsis item 7.9).

## Main definitions

* `COMB.Equiv.Perm.descents σ`: the set of descents of a permutation `σ` of `Fin n`.
* `COMB.Fin.descents f`: the set of descents of a word `f : Fin n → α`.
* `COMB.Equiv.Perm.insertLast n`: the bijection `Fin (n + 1) × Sₙ ≃ Sₙ₊₁` inserting the largest
  letter into a one-line word.
* `COMB.eulerian n k`: the Eulerian number `⟨n k⟩`, defined by `⟨0 0⟩ = 1`, `⟨0 (k+1)⟩ = 0`,
  `⟨(n+1) 0⟩ = 1` and `⟨(n+1) (k+1)⟩ = (k + 2) ⟨n (k+1)⟩ + (n - k) ⟨n k⟩`.

## Main results

* `COMB.Fin.card_descents_insertNth`: inserting a largest letter creates one new descent, except
  at the end of the word or just after a descent.
* `COMB.card_descents_eq_eulerian`: `⟨n k⟩` is the number of permutations with `k` descents.
* `COMB.pow_eq_sum_eulerian_mul_choose`: Worpitzky's identity `xⁿ = ∑ₖ ⟨n k⟩ (x + k choose n)`.
* `COMB.factorial_mul_stirlingSecond_eq_sum_eulerian`:
  `m! {n m} = ∑ₖ ⟨n k⟩ (k choose n - m)` for `m ≤ n`.
* `COMB.PowerSeries.one_sub_X_pow_mul_mk_pow`:
  `(1 - x)^(d+1) ∑_{m ≥ 0} m^d xᵐ = ∑ₖ ⟨d k⟩ x^(k+1)` for `d ≥ 1`.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., equations (6.37)
  and (6.39), p. 269.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Proposition 1.4.4,
  equation (1.37), p. 33, and equation (1.36), p. 32.
* L. Comtet, *Advanced Combinatorics*, §6.5, Theorems 6.5B–6.5D, pp. 242–243.
-/

public section

open Finset

namespace COMB

/-- The set of descents of a permutation `σ` of `Fin n`: the indices `i` with `i + 1 < n` and
`σ (i + 1) < σ i`. (Stanley, *EC1*, p. 32.) -/
def Equiv.Perm.descents {n : ℕ} (σ : _root_.Equiv.Perm (Fin n)) : Finset (Fin n) :=
  {i | ∃ h : i.1 + 1 < n, σ ⟨i.1 + 1, h⟩ < σ i}

/-- A position `i` is a descent of the permutation `σ` exactly when `i + 1 < n` and
`σ(i + 1) < σ(i)`. -/
theorem Equiv.Perm.mem_descents {n : ℕ} {σ : _root_.Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ Equiv.Perm.descents σ ↔ ∃ h : i.1 + 1 < n, σ ⟨i.1 + 1, h⟩ < σ i := by
  simp [Equiv.Perm.descents]

/-- The Eulerian number `⟨n k⟩`, defined by its recurrence `⟨(n+1) (k+1)⟩ =
(k + 2) ⟨n (k+1)⟩ + (n - k) ⟨n k⟩` with `⟨0 0⟩ = ⟨(n+1) 0⟩ = 1` and `⟨0 (k+1)⟩ = 0`. It is the
number of permutations of an `n`-element set with `k` descents (`COMB.card_descents_eq_eulerian`).
(Graham–Knuth–Patashnik, p. 268.) -/
def eulerian : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k

/-- The Eulerian number `⟨0, 0⟩` is `1`. -/
theorem eulerian_zero_zero : eulerian 0 0 = 1 := by
  simp only [eulerian]

/-- `A(0, k + 1) = 0`: the empty permutation has no descents. -/
@[simp]
theorem eulerian_zero_succ (k : ℕ) : eulerian 0 (k + 1) = 0 := by
  simp only [eulerian]

/-- `A(n + 1, 0) = 1`: the identity is the only permutation with no descents. -/
@[simp]
theorem eulerian_succ_zero (n : ℕ) : eulerian (n + 1) 0 = 1 := by
  simp only [eulerian]

/-- The defining recurrence `A(n + 1, k + 1) = (k + 2) A(n, k + 1) + (n - k) A(n, k)` of the
Eulerian numbers. -/
theorem eulerian_succ_succ (n k : ℕ) :
    eulerian (n + 1) (k + 1) = (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k := by
  rw [eulerian]

/-- `⟨n 0⟩ = 1`: the identity is the only permutation without descents. -/
@[simp]
theorem eulerian_zero_right (n : ℕ) : eulerian n 0 = 1 := by
  cases n <;> simp [eulerian_zero_zero]

/-- The Eulerian number `⟨n k⟩` vanishes for `n < k`. -/
theorem eulerian_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → eulerian n k = 0
  | 0, _ + 1, _ => eulerian_zero_succ _
  | n + 1, k + 1, h => by
    rw [eulerian_succ_succ, eulerian_eq_zero_of_lt (by omega : n < k + 1),
      Nat.sub_eq_zero_of_le (by omega : n ≤ k)]
    simp

/-- The key step of Worpitzky's identity: for `k ≤ n` and `x` in a binomial ring,
`x (x + k choose n) = (k + 1) (x + k choose n + 1) + (n - k) (x + k + 1 choose n + 1)`. -/
theorem mul_choose_add_eq {R : Type*} [CommRing R] [BinomialRing R] (x : R) {n k : ℕ}
    (hk : k ≤ n) :
    x * Ring.choose (x + k) n = (k + 1 : R) * Ring.choose (x + k) (n + 1) +
      ((n - k : ℕ) : R) * Ring.choose (x + k + 1) (n + 1) := by
  have h := Ring.choose_smul_choose (x + k) (Nat.le_succ n)
  rw [Nat.choose_succ_self_right, show n.succ - n = 1 by omega, Ring.choose_one_right,
    nsmul_eq_mul] at h
  rw [Ring.choose_succ_succ, Nat.cast_sub hk]
  rw [Nat.succ_eq_add_one] at h
  push_cast at h
  linear_combination -h

section Descents

variable {α : Type*} [LinearOrder α]

/-- The set of descents of a word `f : Fin n → α`: the indices `i` with `i + 1 < n` and
`f (i + 1) < f i`. -/
def Fin.descents {n : ℕ} (f : Fin n → α) : Finset (Fin n) :=
  {i | ∃ h : i.1 + 1 < n, f ⟨i.1 + 1, h⟩ < f i}

/-- Membership in the descent set of a word. -/
theorem Fin.mem_descents {n : ℕ} {f : Fin n → α} {i : Fin n} :
    i ∈ Fin.descents f ↔ ∃ h : i.1 + 1 < n, f ⟨i.1 + 1, h⟩ < f i := by
  simp [Fin.descents]

/-- The descents of a permutation are the descents of its one-line word. -/
theorem Equiv.Perm.descents_eq_fin_descents {n : ℕ} (σ : _root_.Equiv.Perm (Fin n)) :
    Equiv.Perm.descents σ = Fin.descents σ := by
  ext i
  rw [Equiv.Perm.mem_descents, Fin.mem_descents]

/-- A word of length at most one has no descents. -/
theorem Fin.descents_eq_empty_of_le_one {n : ℕ} (hn : n ≤ 1) (f : Fin n → α) :
    Fin.descents f = ∅ :=
  eq_empty_of_forall_notMem fun i hi ↦ by
    obtain ⟨h, -⟩ := Fin.mem_descents.mp hi
    omega

/-- Relabelling the letters of a word by a strictly monotone map preserves its descents. -/
theorem Fin.descents_comp_strictMono {β : Type*} [LinearOrder β] {n : ℕ} (f : Fin n → α)
    {g : α → β} (hg : StrictMono g) : Fin.descents (g ∘ f) = Fin.descents f := by
  ext i
  simp only [Fin.mem_descents, Function.comp_apply, hg.lt_iff_lt]

/-- The word `a :: g` has a descent at `0` if and only if `g` is nonempty and its first letter is
smaller than `a`. -/
theorem Fin.zero_mem_descents_cons_iff {n : ℕ} (a : α) (g : Fin n → α) :
    (0 : Fin (n + 1)) ∈ Fin.descents (Fin.cons a g : Fin (n + 1) → α) ↔
      ∃ h : 0 < n, g ⟨0, h⟩ < a := by
  rw [Fin.mem_descents]
  constructor
  · rintro ⟨h, hlt⟩
    exact ⟨by simpa using h, hlt⟩
  · rintro ⟨h, hlt⟩
    exact ⟨by simpa using h, hlt⟩

/-- The word `a :: g` has a descent at `j + 1` if and only if `g` has a descent at `j`. -/
theorem Fin.succ_mem_descents_cons_iff {n : ℕ} (a : α) (g : Fin n → α) (j : Fin n) :
    j.succ ∈ Fin.descents (Fin.cons a g : Fin (n + 1) → α) ↔ j ∈ Fin.descents g := by
  rw [Fin.mem_descents, Fin.mem_descents]
  constructor
  · rintro ⟨h, hlt⟩
    have h' : j.1 + 1 < n := by simp only [Fin.val_succ] at h; omega
    have e : (⟨j.succ.1 + 1, h⟩ : Fin (n + 1)) = (⟨j.1 + 1, h'⟩ : Fin n).succ := Fin.ext (by simp)
    rw [e, Fin.cons_succ, Fin.cons_succ] at hlt
    exact ⟨h', hlt⟩
  · rintro ⟨h, hlt⟩
    have h' : j.succ.1 + 1 < n + 1 := by simp only [Fin.val_succ]; omega
    have e : (⟨j.succ.1 + 1, h'⟩ : Fin (n + 1)) = (⟨j.1 + 1, h⟩ : Fin n).succ := Fin.ext (by simp)
    refine ⟨h', ?_⟩
    rw [e, Fin.cons_succ, Fin.cons_succ]
    exact hlt

/-- The descents of `a :: g` are the shifted descents of `g`, together with `0` when the first
letter of `g` is smaller than `a`. -/
theorem Fin.card_descents_cons {n : ℕ} (a : α) (g : Fin n → α) :
    #(Fin.descents (Fin.cons a g : Fin (n + 1) → α)) =
      (if ∃ h : 0 < n, g ⟨0, h⟩ < a then 1 else 0) + #(Fin.descents g) := by
  simp only [Fin.descents, card_filter]
  rw [Fin.sum_univ_succ]
  congr 1
  · exact if_congr (Fin.mem_descents.symm.trans (Fin.zero_mem_descents_cons_iff a g)) rfl rfl
  · exact sum_congr rfl fun j _ ↦ if_congr (Fin.mem_descents.symm.trans
      ((Fin.succ_mem_descents_cons_iff a g j).trans Fin.mem_descents)) rfl rfl

/-- The positions `p` at which inserting into the word `f` a letter larger than all of its letters
creates no new descent: the end of the word and the positions just after a descent of `f`. -/
def Fin.descentSlots {n : ℕ} (f : Fin n → α) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) ((Fin.descents f).map (Fin.succEmb n))

/-- A word with `d` descents has `d + 1` descent slots. -/
theorem Fin.card_descentSlots {n : ℕ} (f : Fin n → α) :
    #(Fin.descentSlots f) = #(Fin.descents f) + 1 := by
  rw [Fin.descentSlots, card_insert_of_notMem, card_map]
  simp only [mem_map, Fin.coe_succEmb, not_exists, not_and]
  intro i hi h
  obtain ⟨hi1, -⟩ := Fin.mem_descents.mp hi
  have := congrArg Fin.val h
  simp only [Fin.val_succ, Fin.val_last] at this
  omega

/-- The initial position is a descent slot only for the empty word. -/
theorem Fin.zero_mem_descentSlots_iff {n : ℕ} (f : Fin n → α) :
    (0 : Fin (n + 1)) ∈ Fin.descentSlots f ↔ n = 0 := by
  simp only [Fin.descentSlots, mem_insert, mem_map, Fin.coe_succEmb, Fin.succ_ne_zero,
    and_false, exists_false, or_false]
  constructor
  · intro h
    simpa using (congrArg Fin.val h).symm
  · rintro rfl
    rfl

/-- The position `x + 1` is a descent slot of `f` if and only if `x` is the last position or a
descent of `f`. -/
theorem Fin.succ_mem_descentSlots_iff {n : ℕ} (f : Fin (n + 1) → α) (x : Fin (n + 1)) :
    x.succ ∈ Fin.descentSlots f ↔ x = Fin.last n ∨ x ∈ Fin.descents f := by
  simp only [Fin.descentSlots, mem_insert, mem_map, Fin.coe_succEmb, Fin.succ_inj,
    exists_eq_right, ← Fin.succ_last]

/-- **Inserting a maximal letter.** Inserting into a word `f` of length `n`, at position `p`, a
letter `M` larger than all letters of `f` creates exactly one new descent, unless `p` is the end of
the word or the position just after a descent of `f`. -/
theorem Fin.card_descents_insertNth {n : ℕ} (f : Fin n → α) {M : α} (hM : ∀ i, f i < M)
    (p : Fin (n + 1)) :
    #(Fin.descents (Fin.insertNth p M f : Fin (n + 1) → α)) =
      #(Fin.descents f) + if p ∈ Fin.descentSlots f then 0 else 1 := by
  induction n with
  | zero =>
    obtain rfl : p = 0 := Subsingleton.elim (α := Fin 1) p 0
    rw [Fin.descents_eq_empty_of_le_one le_rfl, Fin.descents_eq_empty_of_le_one (Nat.zero_le 1),
      ite_eq_left ((Fin.zero_mem_descentSlots_iff f).mpr rfl), add_zero, card_empty, card_empty]
  | succ m ih =>
    obtain ⟨a, g, rfl⟩ : ∃ a g, f = Fin.cons a g := ⟨f 0, Fin.tail f, (Fin.cons_self_tail f).symm⟩
    have ha : a < M := by simpa using hM 0
    have hg : ∀ i, g i < M := fun i ↦ by simpa using hM i.succ
    induction p using Fin.cases with
    | zero =>
      rw [Fin.insertNth_zero', Fin.card_descents_cons, ite_eq_left ⟨m.succ_pos, ha⟩,
        ite_eq_right (by rw [Fin.zero_mem_descentSlots_iff]; omega), add_comm]
    | succ q =>
      rw [Fin.insertNth_succ_cons, Fin.card_descents_cons, ih g hg q, Fin.card_descents_cons]
      simp only [Fin.succ_mem_descentSlots_iff]
      induction q using Fin.cases with
      | zero =>
        have e1 : ¬ ∃ h : 0 < m + 1,
            (Fin.insertNth 0 M g : Fin (m + 1) → α) ⟨0, h⟩ < a := by
          rintro ⟨h, hlt⟩
          rw [Fin.insertNth_zero'] at hlt
          exact lt_asymm ha hlt
        rw [ite_eq_right e1, zero_add]
        simp only [Fin.zero_mem_descentSlots_iff, Fin.zero_mem_descents_cons_iff]
        rcases m with _ | m
        · simp
        · have hl : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := fun h ↦ by
            simpa using congrArg Fin.val h
          by_cases hP : g 0 < a
          · simp [hP, hl, add_comm]
          · simp [hP, hl]
      | succ r =>
        rcases m with _ | m
        · exact r.elim0
        obtain ⟨b, g', rfl⟩ : ∃ b g', g = Fin.cons b g' :=
          ⟨g 0, Fin.tail g, (Fin.cons_self_tail g).symm⟩
        rw [Fin.insertNth_succ_cons]
        simp only [Fin.succ_mem_descentSlots_iff, Fin.succ_mem_descents_cons_iff, ← Fin.succ_last,
          Fin.succ_inj]
        have e : (∃ h : 0 < m + 1 + 1,
            (Fin.cons b (Fin.insertNth r M g') : Fin (m + 2) → α) ⟨0, h⟩ < a) ↔
            ∃ h : 0 < m + 1, (Fin.cons b g' : Fin (m + 1) → α) ⟨0, h⟩ < a :=
          ⟨fun ⟨_, h⟩ ↦ ⟨m.succ_pos, h⟩, fun ⟨_, h⟩ ↦ ⟨(m + 1).succ_pos, h⟩⟩
        rw [if_congr e rfl rfl, add_assoc]

end Descents

/-- Inserting the letter `n` at position `p` into the one-line word of a permutation of `Fin n`
gives the one-line word of a permutation of `Fin (n + 1)`. -/
theorem insertLastAux (n : ℕ) (p : Fin (n + 1)) (τ : _root_.Equiv.Perm (Fin n)) :
    Function.Bijective
      (Fin.insertNth p (Fin.last n) (Fin.castSucc ∘ τ) : Fin (n + 1) → Fin (n + 1)) :=
  Finite.surjective_iff_bijective.mp fun y ↦ by
    induction y using Fin.lastCases with
    | last => exact ⟨p, Fin.insertNth_apply_same _ _ _⟩
    | cast z =>
      refine ⟨p.succAbove (τ.symm z), ?_⟩
      rw [Fin.insertNth_apply_succAbove, Function.comp_apply, _root_.Equiv.apply_symm_apply]

/-- **Inserting the largest letter.** The permutation of `Fin (n + 1)` whose one-line word is
obtained from that of a permutation `τ` of `Fin n` by inserting the largest letter `n` at
position `p`. Every permutation of `Fin (n + 1)` arises from exactly one pair `(p, τ)`. -/
noncomputable def Equiv.Perm.insertLast (n : ℕ) :
    Fin (n + 1) × _root_.Equiv.Perm (Fin n) ≃ _root_.Equiv.Perm (Fin (n + 1)) where
  toFun x := _root_.Equiv.ofBijective
    (Fin.insertNth x.1 (Fin.last n) (Fin.castSucc ∘ x.2) : Fin (n + 1) → Fin (n + 1))
    (insertLastAux n x.1 x.2)
  invFun σ := (σ.symm (Fin.last n), _root_.Equiv.ofBijective
    (fun i ↦ (σ ((σ.symm (Fin.last n)).succAbove i)).castPred fun h ↦
      Fin.succAbove_ne _ i (σ.injective (h.trans (σ.apply_symm_apply _).symm)))
    (Finite.injective_iff_bijective.mp fun i j h ↦
      Fin.succAbove_right_injective (σ.injective (Fin.castPred_inj.mp h))))
  left_inv := by
    rintro ⟨p, τ⟩
    have hp : (_root_.Equiv.ofBijective
        (Fin.insertNth p (Fin.last n) (Fin.castSucc ∘ τ) : Fin (n + 1) → Fin (n + 1))
        (insertLastAux n p τ)).symm (Fin.last n) = p :=
      (_root_.Equiv.symm_apply_eq _).mpr (by
        rw [_root_.Equiv.ofBijective_apply, Fin.insertNth_apply_same])
    refine Prod.ext hp (_root_.Equiv.ext fun i ↦ Fin.castSucc_injective _ ?_)
    simp only [_root_.Equiv.ofBijective_apply, Fin.castSucc_castPred, hp,
      Fin.insertNth_apply_succAbove, Function.comp_apply]
  right_inv σ := by
    refine _root_.Equiv.ext fun j ↦ ?_
    dsimp only
    rw [_root_.Equiv.ofBijective_apply]
    revert j
    rw [← funext_iff, Fin.insertNth_eq_iff]
    refine ⟨(σ.apply_symm_apply _).symm, funext fun i ↦ ?_⟩
    simp [Fin.removeNth]

/-- The one-line word of `insertLast n (p, τ)` is that of `τ` with the letter `n` inserted at
position `p`. -/
theorem Equiv.Perm.insertLast_apply (n : ℕ) (x : Fin (n + 1) × _root_.Equiv.Perm (Fin n)) :
    ⇑(Equiv.Perm.insertLast n x) =
      (Fin.insertNth x.1 (Fin.last n) (Fin.castSucc ∘ x.2) : Fin (n + 1) → Fin (n + 1)) := by
  rw [Equiv.Perm.insertLast]
  rfl

/-- For a permutation `τ` of `Fin n` with `d` descents, the number of positions `p` at which
inserting the letter `n` gives a permutation with `k` descents is `d + 1` if `k = d`, `n - d` if
`k = d + 1`, and `0` otherwise. -/
theorem card_insertLast_descents (n k : ℕ) (τ : _root_.Equiv.Perm (Fin n)) :
    #{p : Fin (n + 1) | #(Equiv.Perm.descents (Equiv.Perm.insertLast n (p, τ))) = k} =
      (if #(Equiv.Perm.descents τ) = k then #(Equiv.Perm.descents τ) + 1 else 0) +
        if #(Equiv.Perm.descents τ) + 1 = k then n - #(Equiv.Perm.descents τ) else 0 := by
  set d := #(Equiv.Perm.descents τ) with hd
  set S := Fin.descentSlots (Fin.castSucc ∘ τ) with hS
  have hdS : #(Fin.descents (Fin.castSucc ∘ τ)) = d := by
    rw [Fin.descents_comp_strictMono _ Fin.strictMono_castSucc, hd,
      Equiv.Perm.descents_eq_fin_descents]
  have hcardS : #S = d + 1 := by rw [hS, Fin.card_descentSlots, hdS]
  have hdes : ∀ p, #(Equiv.Perm.descents (Equiv.Perm.insertLast n (p, τ))) =
      d + if p ∈ S then 0 else 1 := fun p ↦ by
    rw [Equiv.Perm.descents_eq_fin_descents, Equiv.Perm.insertLast_apply, ← hdS]
    exact Fin.card_descents_insertNth (Fin.castSucc ∘ τ) (fun i ↦ Fin.castSucc_lt_last _) p
  have hcompl : #(univ.filter fun p : Fin (n + 1) ↦ p ∉ S) = n - d := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n + 1)))) (· ∈ S)
    rw [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fin, hcardS] at this
    omega
  have hterm : ∀ p ∈ (univ : Finset (Fin (n + 1))),
      (if #(Equiv.Perm.descents (Equiv.Perm.insertLast n (p, τ))) = k then 1 else 0) =
        if p ∈ S then (if d = k then 1 else 0) else (if d + 1 = k then 1 else 0) := by
    intro p _
    rw [hdes p]
    split_ifs <;> omega
  rw [card_filter, sum_congr rfl hterm, sum_ite, sum_const, sum_const, filter_mem_eq_inter,
    univ_inter, hcardS, hcompl, smul_eq_mul, smul_eq_mul]
  split_ifs <;> omega

/-- **Eulerian numbers count permutations by descents.** For `n, k ≥ 0`, the number of
permutations of `Fin n` with exactly `k` descents is `⟨n k⟩`. (Stanley, *EC1*, p. 32;
Graham–Knuth–Patashnik, p. 267.) -/
theorem card_descents_eq_eulerian (n k : ℕ) :
    #{σ : _root_.Equiv.Perm (Fin n) | #(Equiv.Perm.descents σ) = k} = eulerian n k := by
  induction n generalizing k with
  | zero =>
    have h : ∀ σ : _root_.Equiv.Perm (Fin 0), #(Equiv.Perm.descents σ) = 0 := fun σ ↦ by
      rw [Equiv.Perm.descents_eq_fin_descents, Fin.descents_eq_empty_of_le_one (Nat.zero_le 1),
        card_empty]
    rcases k with _ | k
    · simp [h]
    · simp [h]
  | succ n ih =>
    rw [card_equiv (Equiv.Perm.insertLast n).symm
        (t := univ.filter fun x ↦ #(Equiv.Perm.descents (Equiv.Perm.insertLast n x)) = k)
        (fun σ ↦ by simp),
      ← univ_product_univ, card_filter, sum_product, sum_comm]
    rw [sum_congr rfl fun τ _ ↦ by rw [← card_filter, card_insertLast_descents]]
    rcases k with _ | k
    · have h : ∀ τ ∈ (univ : Finset (_root_.Equiv.Perm (Fin n))),
          ((if #(Equiv.Perm.descents τ) = 0 then #(Equiv.Perm.descents τ) + 1 else 0) +
            if #(Equiv.Perm.descents τ) + 1 = 0 then n - #(Equiv.Perm.descents τ) else 0) =
          if #(Equiv.Perm.descents τ) = 0 then 1 else 0 := fun τ _ ↦ by
        by_cases hd : #(Equiv.Perm.descents τ) = 0 <;> simp [hd]
      rw [sum_congr rfl h, ← card_filter, ih, eulerian_zero_right, eulerian_zero_right]
    · have h : ∀ τ ∈ (univ : Finset (_root_.Equiv.Perm (Fin n))),
          ((if #(Equiv.Perm.descents τ) = k + 1 then #(Equiv.Perm.descents τ) + 1 else 0) +
            if #(Equiv.Perm.descents τ) + 1 = k + 1 then n - #(Equiv.Perm.descents τ) else 0) =
          (if #(Equiv.Perm.descents τ) = k + 1 then k + 2 else 0) +
            if #(Equiv.Perm.descents τ) = k then n - k else 0 := fun τ _ ↦ by
        split_ifs <;> omega
      rw [sum_congr rfl h, sum_add_distrib]
      simp only [sum_ite, sum_const, smul_eq_mul, add_zero, mul_zero]
      rw [ih, ih, eulerian_succ_succ]
      ring

/-- **Worpitzky's identity.** For `n ≥ 0` and every element `x` of a binomial ring,
`xⁿ = ∑ₖ ⟨n k⟩ (x + k choose n)`. (Graham–Knuth–Patashnik, equation (6.37), p. 269; Comtet,
Theorem 6.5B, p. 242.) -/
theorem pow_eq_sum_eulerian_mul_choose {R : Type*} [CommRing R] [BinomialRing R] (n : ℕ)
    (x : R) :
    x ^ n = ∑ k ∈ range (n + 1), (eulerian n k : R) * Ring.choose (x + k) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc x ^ (n + 1) = ∑ k ∈ range (n + 1), (eulerian n k : R) * (x * Ring.choose (x + k) n) := by
          rw [pow_succ, ih, sum_mul]
          exact sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k ∈ range (n + 1), (eulerian n k : R) * ((k + 1 : R) * Ring.choose (x + k) (n + 1)) +
            ∑ k ∈ range (n + 1), (eulerian n k : R) *
              (((n - k : ℕ) : R) * Ring.choose (x + k + 1) (n + 1)) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun k hk ↦ ?_
          rw [mul_choose_add_eq x (Nat.lt_succ_iff.mp (mem_range.mp hk)), mul_add]
      _ = _ := by
          rw [sum_range_succ' _ (n + 1), sum_range_succ', eulerian_succ_zero, eulerian_zero_right]
          have hext : ∑ k ∈ range n, (eulerian n (k + 1) : R) *
              ((((k + 1 : ℕ) : R) + 1) * Ring.choose (x + ((k + 1 : ℕ) : R)) (n + 1)) =
              ∑ k ∈ range (n + 1), (eulerian n (k + 1) : R) *
                ((((k + 1 : ℕ) : R) + 1) * Ring.choose (x + ((k + 1 : ℕ) : R)) (n + 1)) := by
            rw [sum_range_succ, eulerian_eq_zero_of_lt n.lt_succ_self]
            simp
          rw [hext, add_right_comm, ← sum_add_distrib]
          congr 1
          · refine sum_congr rfl fun k _ ↦ ?_
            rw [eulerian_succ_succ]
            push_cast
            rw [← add_assoc x]
            ring
          · simp

/-- **Stirling numbers from Eulerian numbers.** For `m ≤ n`,
`m! {n m} = ∑ₖ ⟨n k⟩ (k choose n - m)`. (Graham–Knuth–Patashnik, equation (6.39), p. 269.) -/
theorem factorial_mul_stirlingSecond_eq_sum_eulerian {n m : ℕ} (hmn : m ≤ n) :
    m.factorial * Nat.stirlingSecond n m =
      ∑ k ∈ range (n + 1), eulerian n k * k.choose (n - m) := by
  set T : ℕ → ℕ := fun j ↦ ∑ k ∈ range (n + 1), eulerian n k * k.choose (n - j) with hT
  -- `xⁿ = ∑ⱼ Tⱼ (x choose j)` at natural numbers, by Worpitzky and Vandermonde
  have hnat (x : ℕ) : x ^ n = ∑ j ∈ range (n + 1), T j * x.choose j := by
    have hc (k : ℕ) : Ring.choose ((x : ℤ) + k) n =
        ∑ i ∈ range (n + 1), (x.choose i : ℤ) * (k.choose (n - i) : ℤ) := by
      rw [← Nat.cast_add, Ring.choose_natCast, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ x.choose i * k.choose j)]
      push_cast
      rfl
    have h := pow_eq_sum_eulerian_mul_choose n (x : ℤ)
    simp_rw [hc, mul_sum] at h
    rw [sum_comm] at h
    simp_rw [hT, sum_mul]
    have h' : ((x ^ n : ℕ) : ℤ) = ((∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
        eulerian n k * k.choose (n - j) * x.choose j : ℕ) : ℤ) := by
      push_cast
      rw [h]
      exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
    exact_mod_cast h'
  -- hence `xⁿ = ∑ⱼ (Tⱼ / j!) x^(j↓)` as polynomials over `ℚ`
  have hpoly : (Polynomial.X ^ n : Polynomial ℚ) = ∑ j ∈ range (n + 1),
      Polynomial.C ((T j : ℚ) / j.factorial) * descPochhammer ℚ j := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := (Nat.cast : ℕ → ℚ)) Nat.cast_injective fun x ↦ ?_)
    simp only [Set.mem_ofPred_eq, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    rw [← Nat.cast_pow, hnat x]
    push_cast
    refine sum_congr rfl fun j _ ↦ ?_
    have : (j.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  have hS := X_pow_eq_sum_stirlingSecond_mul_descPochhammer ℚ n
  simp_rw [← map_natCast Polynomial.C] at hS
  have h := eq_of_sum_mul_descPochhammer_eq (hpoly.symm.trans hS) (Nat.lt_succ_iff.mpr hmn |>
    Nat.lt_succ_iff.mp)
  have : (m.factorial : ℚ) ≠ 0 := by positivity
  rw [div_eq_iff this] at h
  exact_mod_cast (h.trans (mul_comm _ _)).symm

namespace PowerSeries

open _root_.PowerSeries

/-- **Generating function of the power sequences.** For `d ≥ 1`, over any commutative ring,
`∑_{m ≥ 0} m^d xᵐ = (∑ₖ ⟨d k⟩ x^(k+1)) / (1 - x)^(d+1)`, stated without division.
(Stanley, *EC1*, Proposition 1.4.4, equation (1.37), p. 33.) -/
theorem one_sub_X_pow_mul_mk_pow {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d) :
    (1 - X) ^ (d + 1) * mk (fun m ↦ (m : R) ^ d) =
      ∑ k ∈ range (d + 1), (eulerian d k : R⟦X⟧) * X ^ (k + 1) := by
  set F : ℕ → R⟦X⟧ := fun d ↦ mk fun m ↦ (m : R) ^ d with hF
  set M : ℕ → R⟦X⟧ := fun d ↦ mk fun k ↦ (eulerian d k : R) with hM
  -- `F (d + 1) = X F(d)'`
  have hFs (d : ℕ) : F (d + 1) = X * d⁄dX (F d) := by
    ext m
    rcases m with _ | m
    · simp [hF]
    · rw [coeff_succ_X_mul, coeff_derivative, hF, coeff_mk, coeff_mk, pow_succ]
      push_cast
      ring
  -- the recurrence of the Eulerian numbers as an identity of series
  have hMs (d : ℕ) : M (d + 1) = (1 - X) * d⁄dX (X * M d) + ((d : R⟦X⟧) + 1) * (X * M d) := by
    rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one]
    ext j
    rcases j with _ | j
    · simp [hM]
    rcases j with _ | k
    · simp [hM, coeff_derivative, mul_add, sub_mul, add_mul, eulerian_succ_succ]
      ring
    · simp only [hM, coeff_derivative, mul_add, sub_mul, add_mul, one_mul,
        coeff_succ_X_mul, eulerian_succ_succ, map_add, map_sub, coeff_mk]
      rw [← map_natCast (C (R := R)) d, coeff_C_mul, coeff_succ_X_mul, coeff_mk]
      rcases le_or_gt (k + 1) d with hk | hk
      · push_cast [Nat.cast_sub hk]
        ring
      · rw [eulerian_eq_zero_of_lt hk, eulerian_eq_zero_of_lt (by omega : d < k + 1 + 1)]
        simp
  -- the main induction, for `(1 - x)^(d+1) F d = x M d`
  have hmain (d : ℕ) (hd : 1 ≤ d) : (1 - X) ^ (d + 1) * F d = X * M d := by
    induction d, hd using Nat.le_induction with
    | base =>
      have h0 : (1 - X) * F 0 = 1 := by
        rw [mul_comm, hF]
        simp only [pow_zero]
        exact mk_one_mul_one_sub_eq_one R
      have h1 := congrArg (d⁄dX) h0
      rw [Derivation.leibniz, derivative_one, map_sub, derivative_one, derivative_X,
        smul_eq_mul, smul_eq_mul] at h1
      have hM1 : M 1 = 1 := by
        ext k
        rcases k with _ | k
        · simp [hM]
        · simp [hM, eulerian_succ_succ]
      rw [hFs, hM1, mul_one]
      linear_combination (X * (1 - X)) * h1 + X * h0
    | succ d hd ih =>
      have h1 := congrArg (d⁄dX) ih
      rw [Derivation.leibniz, Derivation.leibniz, derivative_pow, map_sub, derivative_one,
        derivative_X] at h1
      simp only [smul_eq_mul, mul_one, Nat.add_sub_cancel] at h1
      rw [hFs, hMs, Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one]
      push_cast at h1 ⊢
      linear_combination (X * (1 - X)) * h1 + ((d + 1 : R⟦X⟧) * X) * ih
  rw [hmain d hd]
  ext j
  rcases j with _ | j
  · simp
  · rw [coeff_succ_X_mul, hM, coeff_mk, map_sum]
    simp_rw [← map_natCast (C (R := R)), coeff_C_mul_X_pow, Nat.add_right_cancel_iff]
    simp only [sum_ite_eq, mem_range]
    split_ifs with h
    · rfl
    · rw [eulerian_eq_zero_of_lt (by omega), Nat.cast_zero]

end PowerSeries

end COMB
