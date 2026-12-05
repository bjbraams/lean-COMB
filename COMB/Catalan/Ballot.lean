/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import COMB.LagrangeInversion.CycleLemma
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Combinatorics.NoncrossingPartition.Narayana
public import TauCeti.Combinatorics.NoncrossingPartition.Catalan
import COMB.Catalan.PlaneTree
import COMB.LagrangeInversion.General
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Ballot numbers and Narayana numbers

The ballot theorem with positive partial sums, and the Narayana numbers as counts of Dyck paths
by peaks.

## Main definitions

* `COMB.ballotSequences a b`: the sequences of `a` terms `+1` and `b` terms `-1`.
* `COMB.narayana n k = (1/n) C(n, k) C(n, k - 1)`.
* `COMB.DyckWord.numPeaks p`: the number of peaks `UD` of a Dyck word.

## Main results

* `COMB.card_filter_partialSumsPos_ballotSequences`: for `a > b`, the number of sequences of `a`
  terms `+1` and `b` terms `-1` with all partial sums positive is `(a - b)/(a + b) C(a + b, a)`.
  The proof counts the good cyclic shifts with the cycle lemma.
* `COMB.card_filter_numPeaks_eq_narayana`: `N(n, k)` Dyck paths of semilength `n` have `k`
  peaks.
* `COMB.sum_narayana_eq_catalan`: `∑_{k=1}^n N(n, k) = Cₙ`.

## References

* R. P. Stanley, *Catalan Numbers*, Problem A2(b), p. 102, and Problem A46(a), pp. 124–125.
* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed., §7.5, p. 363.
-/

public section

open Finset

namespace COMB

/-- The sequences of `a` terms `+1` and `b` terms `-1`, as lists of integers. -/
def ballotSequences (a b : ℕ) : Finset (List ℤ) :=
  ((univ : Finset (Finset (Fin (a + b)))).filter (·.card = a)).image fun s ↦
    List.ofFn fun i ↦ if i ∈ s then 1 else -1

/-- A list belongs to `ballotSequences a b` exactly when it has length `a + b`, every entry is
`1` or `-1`, and `1` occurs `a` times. -/
theorem mem_ballotSequences {a b : ℕ} {l : List ℤ} :
    l ∈ ballotSequences a b ↔
      l.length = a + b ∧ (∀ x ∈ l, x = 1 ∨ x = -1) ∧ l.count 1 = a := by
  have key : ∀ t : Finset (Fin (a + b)),
      #{i | (if i ∈ t then (1 : ℤ) else -1) = 1} = #t := fun t ↦ by
    congr 1
    ext i
    by_cases hi : i ∈ t <;> simp [hi]
  constructor
  · simp only [ballotSequences, mem_image, mem_filter, mem_univ, true_and]
    rintro ⟨t, ht, rfl⟩
    refine ⟨List.length_ofFn, fun x hx ↦ ?_, by rw [List.count_ofFn, key, ht]⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    by_cases hi : i ∈ t <;> simp [hi]
  · rintro ⟨hlen, hent, hcnt⟩
    have hl : List.ofFn (fun i : Fin (a + b) ↦ l[i.val]'(by omega)) = l :=
      List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp
    simp only [ballotSequences, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨univ.filter fun i : Fin (a + b) ↦ l[i.val]'(by omega) = 1, ?_, ?_⟩
    · have hc := List.count_ofFn (fun i : Fin (a + b) ↦ l[i.val]'(by omega)) 1
      rw [hl] at hc
      rw [← hc, hcnt]
    · conv_rhs => rw [← hl]
      congr 1
      funext i
      rcases hent _ (List.getElem_mem (by omega : i.val < l.length)) with h | h <;> simp [h]

/-- Rotations preserve `ballotSequences a b`. -/
theorem rotate_mem_ballotSequences {a b : ℕ} {l : List ℤ} (hl : l ∈ ballotSequences a b)
    (j : ℕ) : l.rotate j ∈ ballotSequences a b := by
  rw [mem_ballotSequences] at hl ⊢
  obtain ⟨h1, h2, h3⟩ := hl
  exact ⟨by rw [List.length_rotate, h1], fun x hx ↦ h2 x ((List.rotate_perm l j).subset hx),
    by rw [(List.rotate_perm l j).count_eq, h3]⟩

/-- There are `C(a + b, a)` sequences of `a` terms `+1` and `b` terms `-1`. -/
theorem card_ballotSequences (a b : ℕ) : #(ballotSequences a b) = (a + b).choose a := by
  have hp : (univ : Finset (Finset (Fin (a + b)))).filter (·.card = a) =
      powersetCard a univ := by
    ext t
    simp
  rw [ballotSequences, card_image_of_injOn, hp, card_powersetCard, card_univ, Fintype.card_fin]
  intro s _ t _ hst
  have h := congrFun (List.ofFn_injective hst)
  ext i
  have hi := h i
  by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;> simp_all

/-- A list of entries `±1` has sum `2 · (number of 1s) - length`. -/
theorem sum_add_length_of_forall_eq_one_or (l : List ℤ) (hl : ∀ x ∈ l, x = 1 ∨ x = -1) :
    l.sum + l.length = 2 * l.count 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons, List.length_cons, List.count_cons]
    have := ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
    rcases hl x List.mem_cons_self with rfl | rfl <;> simp <;> linarith

/-- **Ballot theorem** (Stanley, *Catalan Numbers*, Problem A2(b), p. 102;
Graham–Knuth–Patashnik, §7.5, p. 363). For `a > b`, the number of sequences of `a` terms `+1`
and `b` terms `-1` all of whose partial sums are positive is `(a - b)/(a + b) C(a + b, a)`. -/
theorem card_filter_partialSumsPos_ballotSequences {a b : ℕ} (h : b < a) :
    (a + b) * ((ballotSequences a b).filter List.PartialSumsPos).card =
      (a - b) * (a + b).choose a := by
  classical
  set A := ballotSequences a b
  -- Each sequence has `a - b` good cyclic shifts, by the cycle lemma.
  have h1 : ∀ l ∈ A, #{j ∈ range (a + b) | List.PartialSumsPos (l.rotate j)} = a - b := by
    intro l hl
    obtain ⟨hlen, hent, hcnt⟩ := mem_ballotSequences.mp hl
    have hsum := sum_add_length_of_forall_eq_one_or l hent
    rw [hlen, hcnt] at hsum
    rw [← hlen]
    refine List.card_filter_partialSumsPos_rotate_eq l
      (fun x hx ↦ by rcases hent x hx with rfl | rfl <;> norm_num) (by omega) ?_
    rw [Nat.cast_sub h.le]
    push_cast at hsum
    linarith
  -- Each good sequence arises from exactly one sequence by each rotation.
  have h2 : ∀ j ∈ range (a + b),
      #{l ∈ A | List.PartialSumsPos (l.rotate j)} = #(A.filter List.PartialSumsPos) := by
    intro j hj
    rw [mem_range] at hj
    refine card_nbij' (fun l ↦ l.rotate j) (fun u ↦ u.rotate (a + b - j)) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [mem_coe, mem_filter] at hl ⊢
      exact ⟨rotate_mem_ballotSequences hl.1 j, hl.2⟩
    · intro u hu
      simp only [mem_coe, mem_filter] at hu ⊢
      have hlen := (mem_ballotSequences.mp hu.1).1
      refine ⟨rotate_mem_ballotSequences hu.1 _, ?_⟩
      rw [List.rotate_rotate, Nat.sub_add_cancel hj.le, ← hlen, List.rotate_length]
      exact hu.2
    · intro l hl
      simp only [mem_coe, mem_filter] at hl
      have hlen := (mem_ballotSequences.mp hl.1).1
      dsimp only
      rw [List.rotate_rotate, Nat.add_sub_cancel' hj.le, ← hlen, List.rotate_length]
    · intro u hu
      simp only [mem_coe, mem_filter] at hu
      have hlen := (mem_ballotSequences.mp hu.1).1
      dsimp only
      rw [List.rotate_rotate, Nat.sub_add_cancel hj.le, ← hlen, List.rotate_length]
  have hdouble := sum_comm (s := A) (t := range (a + b))
    (f := fun l j ↦ if List.PartialSumsPos (l.rotate j) then 1 else 0)
  simp only [← card_filter] at hdouble
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, card_range, nsmul_eq_mul,
    nsmul_eq_mul, card_ballotSequences, Nat.cast_id, Nat.cast_id] at hdouble
  rw [← hdouble, mul_comm]

/-- The Narayana number `N(n, k) = (1/n) C(n, k) C(n, k - 1)`; it is `0` for `n = 0`. -/
def narayana (n k : ℕ) : ℕ :=
  n.choose k * n.choose (k - 1) / n

/-- The defining property of the Narayana numbers: `n N(n, k) = C(n, k) C(n, k - 1)` for
`1 ≤ k`. -/
theorem mul_narayana {n k : ℕ} (hk : 1 ≤ k) :
    n * narayana n k = n.choose k * n.choose (k - 1) := by
  refine Nat.mul_div_cancel' ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, ← TauCeti.NoncrossingPartition.card_fin_mul_card_parts_eq n j]
  exact dvd_mul_right _ _

/-- For `n ≥ 1` and `k ≥ 1`, the Narayana number `N(n, k)` counts the noncrossing partitions of
`[n]` with `k` blocks (TauCeti's count of noncrossing partitions by blocks). -/
theorem narayana_eq_card_noncrossingPartition {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    narayana n k =
      #{P : TauCeti.NoncrossingPartition (univ : Finset (Fin n)) | #P.1.parts = k} := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine Nat.eq_of_mul_eq_mul_left hn ?_
  rw [mul_narayana hk, Nat.add_sub_cancel,
    TauCeti.NoncrossingPartition.card_fin_mul_card_parts_eq n j]

/-- The number of peaks of a Dyck word: occurrences of an up step immediately followed by a
down step. -/
def DyckWord.numPeaks (p : DyckWord) : ℕ :=
  (p.toList.zip p.toList.tail).count (DyckStep.U, DyckStep.D)

/-- The number of occurrences of `U` immediately followed by `D` in a list of steps. -/
private def peaksList (l : List DyckStep) : ℕ := (l.zip l.tail).count (DyckStep.U, DyckStep.D)

/-- The empty list has no peaks. -/
private theorem peaksList_nil : peaksList [] = 0 := rfl

/-- A one-letter list has no peaks. -/
private theorem peaksList_singleton (a : DyckStep) : peaksList [a] = 0 := rfl

/-- Peaks of `a :: b :: l`. -/
private theorem peaksList_cons_cons (a b : DyckStep) (l : List DyckStep) :
    peaksList (a :: b :: l) =
      peaksList (b :: l) + if a = DyckStep.U ∧ b = DyckStep.D then 1 else 0 := by
  simp only [peaksList, List.tail_cons, List.zip_cons_cons, List.count_cons, beq_iff_eq,
    Prod.mk.injEq]

/-- Peaks of a concatenation: those of the parts, and possibly one at the junction. -/
private theorem peaksList_append (x y : List DyckStep) :
    peaksList (x ++ y) = peaksList x + peaksList y +
      if x.getLast? = some DyckStep.U ∧ y.head? = some DyckStep.D then 1 else 0 := by
  induction x with
  | nil => simp [peaksList_nil]
  | cons a x ih =>
    rcases x with _ | ⟨c, x⟩
    · rcases y with _ | ⟨b, y⟩
      · simp [peaksList_singleton, peaksList_nil]
      · simp [peaksList_cons_cons, peaksList_singleton]
    · rw [List.cons_append, List.cons_append, peaksList_cons_cons, ← List.cons_append, ih,
        peaksList_cons_cons, List.getLast?_cons_cons]
      ring

/-- Peaks of `U L D R` for a Dyck word `L`: one peak `UD` if `L` is empty. -/
private theorem peaksList_nest_append (L R : List DyckStep) (hL : L = [] ∨
    (L.head? = some DyckStep.U ∧ L.getLast? = some DyckStep.D)) :
    peaksList (DyckStep.U :: (L ++ [DyckStep.D]) ++ R) =
      (if L = [] then 1 else peaksList L) + peaksList R := by
  rw [peaksList_append, List.getLast?_cons, List.getLast?_append, List.getLast?_singleton]
  rcases hL with rfl | ⟨h1, h2⟩
  · simp [peaksList_cons_cons, peaksList_singleton]
  · obtain _ | ⟨b, L'⟩ := L
    · simp at h1
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    rw [List.cons_append, peaksList_cons_cons, ← List.cons_append, peaksList_append, h2]
    simp [peaksList_singleton]

/-- A Dyck word is empty, or starts with `U` and ends with `D`. -/
private theorem toList_eq_nil_or (q : DyckWord) : q.toList = [] ∨
    (q.toList.head? = some DyckStep.U ∧ q.toList.getLast? = some DyckStep.D) := by
  by_cases h : q.toList = []
  · exact Or.inl h
  · exact Or.inr ⟨by rw [List.head?_eq_some_head h, q.head_eq_U h],
      by rw [List.getLast?_eq_some_getLast h, q.getLast_eq_D h]⟩

/-- The number of nodes of a binary tree with empty left subtree; under the rotation
correspondence these are the leaves of the plane forest. -/
private def leftLeaves : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l r => (if l = .nil then 1 else 0) + leftLeaves l + leftLeaves r

/-- The peaks of the Dyck word of a binary tree are its nodes with empty left subtree. -/
private theorem numPeaks_ofTree : ∀ b, DyckWord.numPeaks (DyckWord.ofTree b) = leftLeaves b
  | .nil => rfl
  | .node _ l r => by
    have h := peaksList_nest_append (DyckWord.ofTree l).toList (DyckWord.ofTree r).toList
      (toList_eq_nil_or _)
    have hnil : (DyckWord.ofTree l).toList = [] ↔ l = .nil := by
      rw [DyckWord.toList_eq_nil, ← DyckWord.equivTree_symm_apply,
        Equiv.symm_apply_eq, DyckWord.equivTree_apply]
      simp [DyckWord.toTree]
    rw [leftLeaves, ← numPeaks_ofTree l, ← numPeaks_ofTree r]
    refine h.trans ?_
    by_cases hl : l = .nil
    · subst hl
      rfl
    · simp only [mt hnil.mp hl, hl, ↓reduceIte, zero_add]
      rfl

/-- The weight `y^{#leaves}` of the plane forest encoded by a binary tree. -/
private theorem prod_weight_binaryTreeToForest {M : Type*} [CommMonoid M] (y : M) :
    ∀ b, ((PlaneTree.binaryTreeToForest b).map
      (PlaneTree.weight fun i ↦ if i = 0 then y else 1)).prod = y ^ leftLeaves b
  | .nil => by simp [PlaneTree.binaryTreeToForest_nil, leftLeaves]
  | .node _ l r => by
    rw [PlaneTree.binaryTreeToForest_node, List.map_cons, List.prod_cons, PlaneTree.weight_node,
      prod_weight_binaryTreeToForest y l, prod_weight_binaryTreeToForest y r, leftLeaves]
    cases l <;> simp [PlaneTree.binaryTreeToForest_nil, PlaneTree.binaryTreeToForest_node,
      pow_add, mul_comm]

/-- The weight `y^{#leaves}` of the plane tree encoded by a nonempty binary tree. -/
private theorem weight_ofBinaryTree {M : Type*} [CommMonoid M] (y : M) {b : BinaryTree Unit}
    (hb : b ≠ .nil) :
    (PlaneTree.ofBinaryTree b).weight (fun i ↦ if i = 0 then y else 1) = y ^ leftLeaves b := by
  rw [PlaneTree.ofBinaryTree_def, PlaneTree.weight_node, prod_weight_binaryTreeToForest]
  cases b
  · exact absurd rfl hb
  · simp [PlaneTree.binaryTreeToForest_node]

/-- Dyck paths with `k` peaks correspond to binary trees with `n` nodes, `k` of which have an
empty left subtree. -/
private theorem card_filter_numPeaks_eq_card_leftLeaves (n k : ℕ) :
    ((univ : Finset {p : DyckWord // p.semilength = n}).filter
      fun p ↦ DyckWord.numPeaks p.1 = k).card =
      ((BinaryTree.treesOfNumNodesEq n).filter fun b ↦ leftLeaves b = k).card := by
  have hs : ∀ b : BinaryTree Unit, (DyckWord.ofTree b).semilength = b.numNodes := fun b ↦ by
    rw [← DyckWord.numNodes_toTree, DyckWord.toTree_ofTree]
  refine card_bij' (fun p _ ↦ p.1.toTree) (fun b hb ↦ ⟨DyckWord.ofTree b, ?_⟩) ?_ ?_ ?_ ?_
  · rw [mem_filter, BinaryTree.mem_treesOfNumNodesEq] at hb
    rw [hs, hb.1]
  · intro p hp
    rw [mem_filter] at hp ⊢
    rw [BinaryTree.mem_treesOfNumNodesEq, DyckWord.numNodes_toTree, ← numPeaks_ofTree,
      DyckWord.ofTree_toTree]
    exact ⟨p.2, hp.2⟩
  · intro b hb
    rw [mem_filter] at hb ⊢
    exact ⟨mem_univ _, by rw [numPeaks_ofTree, hb.2]⟩
  · intro p _
    exact Subtype.ext (DyckWord.ofTree_toTree p.1)
  · intro b _
    exact DyckWord.toTree_ofTree b

open _root_.PowerSeries in
/-- The coefficient of `Xⁿ` in a term of the binomial expansion of `(y + X/(1 - X))ⁿ⁺¹`. -/
private theorem coeff_term {n j : ℕ} (hn : 1 ≤ n) (y : Polynomial ℤ) :
    coeff n ((C y) ^ j * (X * PowerSeries.mk 1) ^ (n + 1 - j) *
      ((n + 1).choose j : (Polynomial ℤ)⟦X⟧)) =
      if 1 ≤ j ∧ j ≤ n then (((n + 1).choose j * (n - 1).choose (n - j) : ℕ) : Polynomial ℤ) * y ^ j
      else 0 := by
  rw [← map_pow, ← map_natCast C, mul_pow, mul_comm, ← mul_assoc, ← map_mul,
    coeff_C_mul, coeff_X_pow_mul']
  by_cases hj : 1 ≤ j ∧ j ≤ n
  · simp only [show n + 1 - j ≤ n by omega, hj, and_self, ↓reduceIte]
    rw [show n + 1 - j = n - j + 1 by omega, mk_one_pow_eq_mk_choose_add, coeff_mk,
      show n - (n - j + 1) = j - 1 by omega, show n - j + (j - 1) = n - 1 by omega]
    push_cast
    ring
  · simp only [hj, ↓reduceIte]
    split_ifs with h
    · rw [show n + 1 - j = 0 by omega]
      simp [show n ≠ 0 by omega]
    · rw [mul_zero]

open _root_.PowerSeries in
/-- Lagrange inversion count: `(n + 1) · #{binary trees with n nodes and k left-empty
nodes} = C(n + 1, k) C(n - 1, n - k)`. -/
private theorem succ_mul_card_leftLeaves {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n + 1) * ((BinaryTree.treesOfNumNodesEq n).filter fun b ↦ leftLeaves b = k).card =
      (n + 1).choose k * (n - 1).choose (n - k) := by
  set y : Polynomial ℤ := Polynomial.X
  set w : ℕ → Polynomial ℤ := fun i ↦ if i = 0 then y else 1
  have h := COMB.PowerSeries.natCast_mul_coeff_pow_of_eq_X_mul_subst
    (PlaneTree.constantCoeff_weightSeries w) (PlaneTree.weightSeries_eq w) le_rfl
    (Nat.le_add_left 1 n)
  have hφ : PowerSeries.mk w = C y + X * PowerSeries.mk 1 := by
    ext i
    rcases i with _ | i
    · simp [w]
    · simp [w, coeff_succ_X_mul]
  rw [pow_one, Nat.cast_one, one_mul, PlaneTree.coeff_succ_weightSeries, Nat.add_sub_cancel,
    hφ, add_pow, map_sum] at h
  have hL : ∀ b ∈ BinaryTree.treesOfNumNodesEq n,
      (PlaneTree.ofBinaryTree b).weight w = y ^ leftLeaves b := fun b hb ↦ by
    refine weight_ofBinaryTree y fun hb0 ↦ ?_
    rw [BinaryTree.mem_treesOfNumNodesEq, hb0] at hb
    simp [BinaryTree.numNodes] at hb
    omega
  rw [sum_congr rfl hL] at h
  simp only [coeff_term hn] at h
  have h2 := congrArg (fun p : Polynomial ℤ ↦ p.coeff k) h
  simp only [Polynomial.coeff_natCast_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
    apply_ite (fun p : Polynomial ℤ ↦ p.coeff k), y] at h2
  simp only [Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at h2
  rw [sum_boole, sum_eq_single_of_mem k (mem_range.mpr (by omega)) fun j _ hj ↦ by
    simp [Ne.symm hj]] at h2
  simp only [hk, hkn, and_self, ↓reduceIte, eq_comm (a := k)] at h2
  exact_mod_cast h2

/-- **Narayana numbers count Dyck paths by peaks** (Stanley, *Catalan Numbers*, Problem A46(a),
pp. 124–125). For `n ≥ 1` and `1 ≤ k ≤ n`, exactly `N(n, k)` Dyck paths of semilength `n` have
`k` peaks. -/
theorem card_filter_numPeaks_eq_narayana {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((univ : Finset {p : DyckWord // p.semilength = n}).filter
      fun p ↦ DyckWord.numPeaks p.1 = k).card = narayana n k := by
  rw [card_filter_numPeaks_eq_card_leftLeaves]
  have h1 := succ_mul_card_leftLeaves hn hk hkn
  have h2 := mul_narayana (n := n) hk
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, show m + 1 - (j + 1) = m - j by omega,
    Nat.choose_symm (by omega : j ≤ m)] at h1
  rw [Nat.add_sub_cancel] at h2
  have e1 := Nat.add_one_mul_choose_eq m j
  have e2 := Nat.add_one_mul_choose_eq (m + 1) j
  refine Nat.eq_of_mul_eq_mul_left (show 0 < (m + 1) * (m + 1 + 1) by positivity) ?_
  zify at h1 h2 e1 e2 ⊢
  linear_combination (m + 1 : ℤ) * h1 - (m + 1 + 1 : ℤ) * h2 +
    ((m + 1 + 1).choose (j + 1) : ℤ) * e1 - ((m + 1).choose (j + 1) : ℤ) * e2


/-- **The Narayana numbers sum to the Catalan number** (Stanley, *Catalan Numbers*,
Problem A46(a), pp. 124–125). For `n ≥ 1`, `∑_{k=1}^n N(n, k) = Cₙ`. -/
theorem sum_narayana_eq_catalan {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, narayana n k = catalan n := by
  rw [sum_congr rfl fun k hk ↦ narayana_eq_card_noncrossingPartition hn (mem_Icc.mp hk).1,
    ← TauCeti.NoncrossingPartition.card_fin_eq_catalan, ← card_univ]
  refine (card_eq_sum_card_fiberwise fun P _ ↦ ?_).symm
  have h1 := P.1.parts_nonempty (by
    rw [Finset.bot_eq_empty]
    exact (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).ne_empty)
  have h2 := P.1.card_parts_le_card
  rw [card_univ, Fintype.card_fin] at h2
  exact mem_Icc.mpr ⟨h1.card_pos, h2⟩

end COMB
