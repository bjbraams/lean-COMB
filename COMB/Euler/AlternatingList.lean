/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.List
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.Sort

/-!
# Alternating lists

A list `l = [a₀, a₁, …]` in a linear order is *alternating* starting with an ascent if
`a₀ < a₁ > a₂ < ⋯`, and starting with a descent if `a₀ > a₁ < a₂ > ⋯`. We count the
arrangements of a finite set `s` as an alternating list. The count depends only on the
cardinality of `s` and not on the starting direction, and removing the largest element gives the
recurrence behind the zigzag numbers: an arrangement of `insert m t`, with `m` larger than every
element of `t`, that is alternating in either direction splits at `m` into two lists that are
alternating starting with an ascent, one on a subset `S ⊆ t` (read backwards from `m`) and one
on `t \ S`.

## Main definitions

* `COMB.IsAlternatingList b l`: `l` alternates, starting with an ascent if `b = true` and with a
  descent if `b = false`.
* `COMB.alternatingListCount b s`: the number of arrangements of the finite set `s` as a list `l`
  with `IsAlternatingList b l`.

## Main results

* `COMB.alternatingListCount_map_of_strictMono`, `COMB.alternatingListCount_map_of_strictAnti`:
  transport of the count along monotone and antitone embeddings.
* `COMB.alternatingListCount_eq_univ_fin`, `COMB.alternatingListCount_not_univ_fin`: the count
  depends only on the cardinality and not on the starting direction.
* `COMB.alternatingListCount_true_add_false_insert`: the splitting recurrence at the largest
  element.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., proof of Proposition 1.6.1, p. 46.
-/

public section

open Finset

namespace COMB

variable {α β : Type*}

section LinearOrder

variable [LinearOrder α]

/-- A list `l = [a₀, a₁, …]` is **alternating** starting with an ascent (`b = true`,
`a₀ < a₁ > a₂ < ⋯`) or with a descent (`b = false`, `a₀ > a₁ < a₂ > ⋯`). Lists of length at most
one are alternating in both senses. See Stanley, EC1, §1.4, p. 32. -/
def IsAlternatingList : Bool → List α → Prop
  | _, [] => True
  | _, [_] => True
  | b, a :: c :: l => (if b then a < c else c < a) ∧ IsAlternatingList (!b) (c :: l)

/-- The empty list alternates in both directions. -/
@[simp]
theorem isAlternatingList_nil (b : Bool) : IsAlternatingList b ([] : List α) := by
  simp [IsAlternatingList]

/-- A singleton list alternates in both directions. -/
@[simp]
theorem isAlternatingList_singleton (b : Bool) (a : α) : IsAlternatingList b [a] := by
  simp [IsAlternatingList]

/-- Unfolding `IsAlternatingList` at the first two entries. -/
@[simp]
theorem isAlternatingList_cons_cons (b : Bool) (a c : α) (l : List α) :
    IsAlternatingList b (a :: c :: l) ↔
      (if b then a < c else c < a) ∧ IsAlternatingList (!b) (c :: l) := by
  rw [IsAlternatingList]

/-- Alternation of a list is decidable. -/
instance decidableIsAlternatingList : ∀ (b : Bool) (l : List α),
    Decidable (IsAlternatingList b l)
  | _, [] => isTrue (isAlternatingList_nil _)
  | _, [_] => isTrue (isAlternatingList_singleton _ _)
  | b, a :: c :: l =>
    have := decidableIsAlternatingList (!b) (c :: l)
    decidable_of_iff' _ (isAlternatingList_cons_cons b a c l)

/-- A list of distinct elements is alternating iff `l[i + 1] < l[i]` holds exactly at the even
positions `i` when it starts with a descent, and exactly at the odd positions when it starts with
an ascent. -/
theorem isAlternatingList_iff_getElem : ∀ (b : Bool) {l : List α}, l.Nodup →
    (IsAlternatingList b l ↔
      ∀ i (h : i + 1 < l.length), (l[i + 1] < l[i] ↔ (Even i ↔ b = false)))
  | b, [], _ => by simp
  | b, [a], _ => by simp
  | b, a :: c :: l, hl => by
    have hac : a ≠ c := fun h => by simp [h] at hl
    rw [isAlternatingList_cons_cons, isAlternatingList_iff_getElem (!b) hl.of_cons]
    constructor
    · rintro ⟨h0, h⟩ (_ | i) hi
      · cases b
        · simpa using h0
        · simpa using h0.le
      · have := h i (by simpa using hi)
        cases b <;> simpa [Nat.even_add_one] using this
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · have := h 0 (by simp)
        cases b
        · simpa using this
        · simpa using lt_of_le_of_ne (not_lt.1 (by simpa using this)) hac
      · have := h (i + 1) (by simpa using hi)
        cases b <;> simpa [Nat.even_add_one] using this

/-- Alternation is preserved by a strictly monotone map. -/
theorem isAlternatingList_map_of_strictMono [LinearOrder β] {f : α → β} (hf : StrictMono f) :
    ∀ (b : Bool) (l : List α), IsAlternatingList b (l.map f) ↔ IsAlternatingList b l
  | _, [] => by simp
  | _, [_] => by simp
  | b, a :: c :: l => by
    have := isAlternatingList_map_of_strictMono hf (!b) (c :: l)
    simp only [List.map_cons] at this ⊢
    simp only [isAlternatingList_cons_cons, hf.lt_iff_lt, this]

/-- A strictly antitone map exchanges the two directions of alternation. -/
theorem isAlternatingList_map_of_strictAnti [LinearOrder β] {f : α → β} (hf : StrictAnti f) :
    ∀ (b : Bool) (l : List α), IsAlternatingList b (l.map f) ↔ IsAlternatingList (!b) l
  | _, [] => by simp
  | _, [_] => by simp
  | b, a :: c :: l => by
    have := isAlternatingList_map_of_strictAnti hf (!b) (c :: l)
    simp only [List.map_cons] at this ⊢
    cases b <;> simp only [Bool.not_false, Bool.not_true] at this <;>
      simp [hf.lt_iff_gt, this]

/-- A list of length at least two cannot alternate in both directions. -/
theorem not_isAlternatingList_true_and_false {l : List α} (hl : 2 ≤ l.length) :
    ¬(IsAlternatingList true l ∧ IsAlternatingList false l) := by
  rcases l with _ | ⟨a, _ | ⟨c, l⟩⟩
  · simp at hl
  · simp at hl
  · simp only [isAlternatingList_cons_cons, ↓reduceIte, Bool.false_eq_true]
    rintro ⟨⟨h, -⟩, h', -⟩
    exact lt_asymm h h'

/-- Splitting a list at an entry `x`: the list `u.reverse ++ x :: v` alternates in some direction
iff the lists `x :: u` and `x :: v` read away from `x` alternate in a common direction. -/
theorem exists_isAlternatingList_reverse_append_cons : ∀ (x : α) (u v : List α),
    (∃ b, IsAlternatingList b (u.reverse ++ x :: v)) ↔
      ∃ b, IsAlternatingList b (x :: u) ∧ IsAlternatingList b (x :: v)
  | x, [], v => by simp
  | x, a :: u, v => by
    rw [List.reverse_cons, List.append_assoc, List.singleton_append,
      exists_isAlternatingList_reverse_append_cons a u (x :: v)]
    simp only [isAlternatingList_cons_cons]
    constructor
    · rintro ⟨b, h1, h2, h3⟩
      exact ⟨!b, ⟨by cases b <;> simpa using h2, by simpa using h1⟩, h3⟩
    · rintro ⟨b, ⟨h1, h2⟩, h3⟩
      exact ⟨!b, h2, by cases b <;> simpa using h1, by simpa using h3⟩

/-- Prepending an element larger than all entries: `x :: w` alternates starting with a descent
iff `w` alternates starting with an ascent. -/
theorem isAlternatingList_false_cons_iff {x : α} {w : List α} (hx : ∀ y ∈ w, y < x) :
    IsAlternatingList false (x :: w) ↔ IsAlternatingList true w := by
  cases w with
  | nil => simp
  | cons y w => simp [hx y (by simp)]

/-- Prepending an element larger than all entries: `x :: w` alternates starting with an ascent
only if `w` is empty. -/
theorem isAlternatingList_true_cons_iff {x : α} {w : List α} (hx : ∀ y ∈ w, y < x) :
    IsAlternatingList true (x :: w) ↔ w = [] := by
  cases w with
  | nil => simp
  | cons y w => simp [lt_asymm (hx y (by simp))]

/-- Splitting at the largest entry `x`: `u.reverse ++ x :: v` alternates in some direction iff
`u` and `v` both alternate starting with an ascent. -/
theorem exists_isAlternatingList_reverse_append_cons_iff_of_forall_lt {x : α} {u v : List α}
    (hu : ∀ y ∈ u, y < x) (hv : ∀ y ∈ v, y < x) :
    (∃ b, IsAlternatingList b (u.reverse ++ x :: v)) ↔
      IsAlternatingList true u ∧ IsAlternatingList true v := by
  rw [exists_isAlternatingList_reverse_append_cons]
  constructor
  · rintro ⟨(_ | _), h1, h2⟩
    · exact ⟨(isAlternatingList_false_cons_iff hu).1 h1,
        (isAlternatingList_false_cons_iff hv).1 h2⟩
    · rw [isAlternatingList_true_cons_iff hu] at h1
      rw [isAlternatingList_true_cons_iff hv] at h2
      subst h1 h2
      simp
  · rintro ⟨h1, h2⟩
    exact ⟨false, (isAlternatingList_false_cons_iff hu).2 h1,
      (isAlternatingList_false_cons_iff hv).2 h2⟩

/-- The number of arrangements of the finite set `s` as a list `l` (each element once) with
`IsAlternatingList b l`. -/
def alternatingListCount (b : Bool) (s : Finset α) : ℕ :=
  #{l ∈ s.val.lists.toFinset | IsAlternatingList b l}

/-- Defining equation of `alternatingListCount`. -/
theorem alternatingListCount_def (b : Bool) (s : Finset α) :
    alternatingListCount b s = #{l ∈ s.val.lists.toFinset | IsAlternatingList b l} := by
  rw [alternatingListCount]

end LinearOrder

/-- A list belongs to `s.lists` iff it lists the multiset `s`. -/
theorem mem_toFinset_lists [DecidableEq α] {s : Multiset α} {l : List α} :
    l ∈ s.lists.toFinset ↔ (l : Multiset α) = s := by
  rw [Multiset.mem_toFinset, Multiset.mem_lists_iff, Multiset.quot_mk_to_coe, eq_comm]

/-- Arrangements of `s.map f` are the images of arrangements of `s` under an embedding `f`. -/
theorem card_filter_toFinset_lists_map [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    (s : Finset α) (P : List α → Prop) (Q : List β → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ l, Q (l.map f) ↔ P l) :
    #{l ∈ (s.map f).val.lists.toFinset | Q l} = #{l ∈ s.val.lists.toFinset | P l} := by
  symm
  refine card_bij (fun l _ => l.map f) ?_ ?_ ?_
  · intro l hl
    rw [mem_filter, mem_toFinset_lists] at hl ⊢
    refine ⟨?_, (h l).2 hl.2⟩
    rw [Finset.map_val, ← hl.1, Multiset.map_coe]
  · intro l₁ _ l₂ _ h12
    exact List.map_injective_iff.2 f.injective h12
  · intro l' hl'
    rw [mem_filter, mem_toFinset_lists] at hl'
    obtain ⟨l, rfl⟩ : ∃ l : List α, l.map f = l' := by
      have hmem : ∀ y ∈ l', ∃ a, f a = y := fun y hy => by
        have : y ∈ (s.map f).val := hl'.1 ▸ Multiset.mem_coe.2 hy
        obtain ⟨a, -, ha⟩ := Finset.mem_map.1 this
        exact ⟨a, ha⟩
      clear hl'
      induction l' with
      | nil => exact ⟨[], rfl⟩
      | cons y l' ih =>
        obtain ⟨a, rfl⟩ := hmem y (by simp)
        obtain ⟨l, rfl⟩ := ih fun z hz => hmem z (by simp [hz])
        exact ⟨a :: l, rfl⟩
    refine ⟨l, ?_, rfl⟩
    rw [mem_filter, mem_toFinset_lists]
    refine ⟨Multiset.map_injective f.injective ?_, (h l).1 hl'.2⟩
    rw [Multiset.map_coe, hl'.1, Finset.map_val]

section LinearOrder

variable [LinearOrder α] [LinearOrder β]

/-- The count of alternating arrangements is invariant under strictly monotone embeddings. -/
theorem alternatingListCount_map_of_strictMono (f : α ↪ β) (hf : StrictMono f) (b : Bool)
    (s : Finset α) : alternatingListCount b (s.map f) = alternatingListCount b s := by
  rw [alternatingListCount_def, alternatingListCount_def]
  exact card_filter_toFinset_lists_map f s _ _ (isAlternatingList_map_of_strictMono hf b)

/-- A strictly antitone embedding exchanges the counts for the two directions. -/
theorem alternatingListCount_map_of_strictAnti (f : α ↪ β) (hf : StrictAnti f) (b : Bool)
    (s : Finset α) : alternatingListCount b (s.map f) = alternatingListCount (!b) s := by
  rw [alternatingListCount_def, alternatingListCount_def]
  exact card_filter_toFinset_lists_map f s _ _ (isAlternatingList_map_of_strictAnti hf b)

/-- The count of alternating arrangements of `s` depends only on the cardinality of `s`. -/
theorem alternatingListCount_eq_univ_fin (b : Bool) (s : Finset α) :
    alternatingListCount b s = alternatingListCount b (univ : Finset (Fin #s)) := by
  conv_lhs => rw [← map_orderEmbOfFin_univ s rfl]
  exact alternatingListCount_map_of_strictMono _ (s.orderEmbOfFin rfl).strictMono b _

/-- The count of alternating arrangements does not depend on the starting direction. -/
theorem alternatingListCount_not_univ_fin (b : Bool) (n : ℕ) :
    alternatingListCount (!b) (univ : Finset (Fin n)) =
      alternatingListCount b (univ : Finset (Fin n)) := by
  conv_rhs => rw [← map_univ_equiv Fin.revPerm]
  exact (alternatingListCount_map_of_strictAnti _ Fin.rev_strictAnti b _).symm

/-- **Splitting at the largest element.** If `m` exceeds every element of the nonempty set `t`,
the arrangements of `insert m t` alternating in either direction are counted by
`∑_{S ⊆ t} c(S) c(t \ S)`, where `c` counts arrangements alternating with an initial ascent.
See Stanley, EC1, proof of Proposition 1.6.1, p. 46. -/
theorem alternatingListCount_true_add_false_insert {m : α} {t : Finset α}
    (hm : ∀ y ∈ t, y < m) (ht : t.Nonempty) :
    alternatingListCount true (insert m t) + alternatingListCount false (insert m t) =
      ∑ S ∈ t.powerset, alternatingListCount true S * alternatingListCount true (t \ S) := by
  have hmt : m ∉ t := fun h => lt_irrefl m (hm m h)
  have hval : (insert m t).val = m ::ₘ t.val := insert_val_of_notMem hmt
  have hor (l : List α) :
      (IsAlternatingList true l ∨ IsAlternatingList false l) ↔ ∃ b, IsAlternatingList b l :=
    ⟨fun h => h.elim (⟨true, ·⟩) (⟨false, ·⟩), fun ⟨b, h⟩ => by
      cases b
      exacts [Or.inr h, Or.inl h]⟩
  rw [alternatingListCount_def, alternatingListCount_def, ← card_union_of_disjoint, ← filter_or]
  swap
  · refine disjoint_filter.2 fun l hl h1 h2 => not_isAlternatingList_true_and_false ?_ ⟨h1, h2⟩
    rw [mem_toFinset_lists] at hl
    have hlen := congrArg Multiset.card hl
    rw [Multiset.coe_card, ← card_def, card_insert_of_notMem hmt] at hlen
    have := ht.card_pos
    omega
  simp_rw [alternatingListCount_def, ← card_product]
  rw [← card_sigma]
  symm
  refine card_bij (fun p _ => p.2.1.reverse ++ m :: p.2.2) ?_ ?_ ?_
  · rintro ⟨S, u, v⟩ hp
    simp only [mem_sigma, mem_powerset, mem_product, mem_filter, mem_toFinset_lists] at hp
    obtain ⟨hS, ⟨hu, hau⟩, hv, hav⟩ := hp
    have hu' : ∀ y ∈ u, y < m := fun y hy =>
      hm y (hS (Finset.mem_def.2 (hu ▸ Multiset.mem_coe.2 hy)))
    have hv' : ∀ y ∈ v, y < m := fun y hy =>
      hm y (mem_sdiff.1 (Finset.mem_def.2 (hv ▸ Multiset.mem_coe.2 hy))).1
    rw [mem_filter, mem_toFinset_lists, hor]
    refine ⟨?_, (exists_isAlternatingList_reverse_append_cons_iff_of_forall_lt hu' hv').2
      ⟨hau, hav⟩⟩
    dsimp only
    rw [hval, ← Multiset.coe_add, Multiset.coe_reverse, ← Multiset.cons_coe, Multiset.add_cons, hu,
      hv, sdiff_val, add_tsub_cancel_of_le (val_le_iff.2 hS)]
  · rintro ⟨S, u, v⟩ hp ⟨S', u', v'⟩ hp' h
    simp only [mem_sigma, mem_powerset, mem_product, mem_filter, mem_toFinset_lists] at hp hp'
    have hmu : m ∉ u.reverse := fun h' =>
      hmt (hp.1 (Finset.mem_def.2 (hp.2.1.1 ▸ Multiset.mem_coe.2 (List.mem_reverse.1 h'))))
    have hmv : m ∉ v := fun h' =>
      hmt (mem_sdiff.1 (Finset.mem_def.2 (hp.2.2.1 ▸ Multiset.mem_coe.2 h'))).1
    obtain ⟨huu, -, rfl⟩ := (List.append_cons_inj_of_notMem hmu hmv).1 h
    obtain rfl := List.reverse_injective huu
    obtain rfl : S = S' := Finset.val_inj.1 (hp.2.1.1.symm.trans hp'.2.1.1)
    rfl
  · intro l hl
    rw [mem_filter, mem_toFinset_lists, hor] at hl
    obtain ⟨hl, hex⟩ := hl
    have hnd : l.Nodup := Multiset.coe_nodup.1 (hl ▸ (insert m t).nodup)
    have hml : m ∈ l := Multiset.mem_coe.1 (hl ▸ Finset.mem_def.1 (mem_insert_self m t))
    obtain ⟨a, v, rfl⟩ := List.append_of_mem hml
    have h1 : (a : Multiset α) + v = t.val := by
      rw [hval, ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.add_cons] at hl
      exact (Multiset.cons_inj_right m).1 hl
    have ha : ∀ y ∈ a, y ∈ t := fun y hy =>
      Finset.mem_def.2 (h1 ▸ Multiset.mem_add.2 (Or.inl (Multiset.mem_coe.2 hy)))
    have hv : ∀ y ∈ v, y ∈ t := fun y hy =>
      Finset.mem_def.2 (h1 ▸ Multiset.mem_add.2 (Or.inr (Multiset.mem_coe.2 hy)))
    have hand : a.Nodup := (List.nodup_append.1 hnd).1
    have halt := (exists_isAlternatingList_reverse_append_cons_iff_of_forall_lt
      (u := a.reverse) (x := m) (v := v) (fun y hy => hm y (ha y (List.mem_reverse.1 hy)))
      (fun y hy => hm y (hv y hy))).1 (by simpa using hex)
    refine ⟨⟨a.toFinset, a.reverse, v⟩, ?_, by simp⟩
    simp only [mem_sigma, mem_powerset, mem_product, mem_filter, mem_toFinset_lists]
    refine ⟨fun y hy => ha y (List.mem_toFinset.1 hy), ⟨?_, halt.1⟩, ?_, halt.2⟩
    · rw [Multiset.coe_reverse, List.toFinset_val, hand.dedup]
    · rw [sdiff_val, ← h1, List.toFinset_val, hand.dedup, add_tsub_cancel_left]

end LinearOrder

end COMB
