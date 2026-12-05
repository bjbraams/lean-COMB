/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Data.Nat.Choose.Multinomial
public import COMB.LagrangeInversion.Existence
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.MvPolynomial.Basic
import COMB.LagrangeInversion.General

/-!
# Plane trees

A plane tree (ordered rooted tree) is a root together with an ordered list of plane trees, its
subtrees. This file defines plane trees, counts them by vertices through the rotation
correspondence with binary trees, and states their role in Lagrange inversion.

## Main definitions

* `COMB.PlaneTree`: plane trees.
* `COMB.PlaneTree.numVertices`: the number of vertices.
* `COMB.PlaneTree.ofNumVertices n`: the finset of plane trees with `n` vertices.
* `COMB.PlaneTree.weight w t`: the product over the vertices `v` of `t` of `w (deg⁺ v)`, where
  `deg⁺ v` is the number of children of `v`.
* `COMB.PlaneTree.outDegrees t`: the multiset of the numbers of children of the vertices.

## Main results

* `COMB.PlaneTree.card_ofNumVertices_succ`: there are `Cₙ` plane trees with `n + 1` vertices.
* `COMB.PlaneTree.coeff_eq_sum_weight`: if `f = X φ(f)`, then `[Xⁿ] f` is the sum over plane
  trees with `n` vertices of `∏ᵥ φ_{deg⁺ v}`.
* `COMB.PlaneTree.natCast_mul_card_filter_outDegrees_eq`: the number of plane trees with `nᵢ`
  vertices of out-degree `i`, where `∑ nᵢ = n` and `∑ (1 - i) nᵢ = 1`, is
  `(1/n) (n; n₀, n₁, …)`.

## References

* R. P. Stanley, *Catalan Numbers*, Theorem 1.5.1, p. 8, and item 6, p. 16.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, §5.4, (5.58)–(5.62), pp. 40–41, and
  Theorem 5.3.10, p. 36, with Example 5.3.11, p. 37.
-/

public section

namespace COMB

/-- A plane tree (ordered rooted tree): a root together with the ordered list of its subtrees.
A leaf is `node []`. -/
inductive PlaneTree : Type
  | node : List PlaneTree → PlaneTree

namespace PlaneTree

/-- The number of vertices of a plane tree. -/
def numVertices : PlaneTree → ℕ
  | node cs => (cs.map numVertices).sum + 1

/-- The number of vertices of `node cs` is one more than the total number of vertices of the
subtrees `cs`. -/
theorem numVertices_node (cs : List PlaneTree) :
    (node cs).numVertices = (cs.map numVertices).sum + 1 := by
  simp [numVertices]

/-- A plane tree has at least one vertex. -/
theorem numVertices_pos (t : PlaneTree) : 0 < t.numVertices := by
  cases t
  simp [numVertices]

/-- The rotation correspondence from plane forests to binary trees: the first tree `node cs` of
the forest becomes a binary node whose left subtree encodes `cs` and whose right subtree encodes
the remaining trees. -/
def forestToBinaryTree : List PlaneTree → BinaryTree Unit
  | [] => .nil
  | node cs :: ts => .node () (forestToBinaryTree cs) (forestToBinaryTree ts)

/-- The inverse of the rotation correspondence, from binary trees to plane forests. -/
def binaryTreeToForest : BinaryTree Unit → List PlaneTree
  | .nil => []
  | .node _ l r => node (binaryTreeToForest l) :: binaryTreeToForest r

/-- The empty binary tree encodes the empty forest. -/
theorem binaryTreeToForest_nil : binaryTreeToForest .nil = [] := by
  rw [binaryTreeToForest]

/-- The binary tree `node l r` encodes the forest whose first tree has the subtrees encoded by
`l`, followed by the forest encoded by `r`. -/
theorem binaryTreeToForest_node (a : Unit) (l r : BinaryTree Unit) :
    binaryTreeToForest (.node a l r) = node (binaryTreeToForest l) :: binaryTreeToForest r := by
  rw [binaryTreeToForest]

/-- `forestToBinaryTree` is a left inverse of `binaryTreeToForest`. -/
theorem forestToBinaryTree_binaryTreeToForest :
    ∀ b, forestToBinaryTree (binaryTreeToForest b) = b
  | .nil => by simp [binaryTreeToForest, forestToBinaryTree]
  | .node _ l r => by
    simp [binaryTreeToForest, forestToBinaryTree, forestToBinaryTree_binaryTreeToForest l,
      forestToBinaryTree_binaryTreeToForest r]

/-- `binaryTreeToForest` is a left inverse of `forestToBinaryTree`. -/
theorem binaryTreeToForest_forestToBinaryTree :
    ∀ f, binaryTreeToForest (forestToBinaryTree f) = f
  | [] => by simp [binaryTreeToForest, forestToBinaryTree]
  | node cs :: ts => by
    simp [binaryTreeToForest, forestToBinaryTree, binaryTreeToForest_forestToBinaryTree cs,
      binaryTreeToForest_forestToBinaryTree ts]

/-- The rotation correspondence matches the vertices of a plane forest with the internal nodes
of a binary tree. -/
theorem numNodes_forestToBinaryTree :
    ∀ f, (forestToBinaryTree f).numNodes = (f.map numVertices).sum
  | [] => by simp [forestToBinaryTree]
  | node cs :: ts => by
    simp only [forestToBinaryTree, BinaryTree.numNodes, numNodes_forestToBinaryTree cs,
      numNodes_forestToBinaryTree ts, List.map_cons, List.sum_cons, numVertices_node]
    omega

/-- The plane tree whose root has the subtrees encoded by a binary tree. -/
def ofBinaryTree (b : BinaryTree Unit) : PlaneTree :=
  node (binaryTreeToForest b)

/-- Unfolding lemma for `ofBinaryTree`. -/
theorem ofBinaryTree_def (b : BinaryTree Unit) :
    ofBinaryTree b = node (binaryTreeToForest b) := by
  rw [ofBinaryTree]

/-- Distinct binary trees give distinct plane trees. -/
theorem ofBinaryTree_injective : Function.Injective ofBinaryTree := by
  intro b c h
  simp only [ofBinaryTree, node.injEq] at h
  rw [← forestToBinaryTree_binaryTreeToForest b, h, forestToBinaryTree_binaryTreeToForest]

/-- The plane trees with `n` vertices. -/
def ofNumVertices : ℕ → Finset PlaneTree
  | 0 => ∅
  | n + 1 => (BinaryTree.treesOfNumNodesEq n).map ⟨ofBinaryTree, ofBinaryTree_injective⟩

/-- A plane tree belongs to `ofNumVertices n` exactly when it has `n` vertices. -/
theorem mem_ofNumVertices {t : PlaneTree} {n : ℕ} : t ∈ ofNumVertices n ↔ t.numVertices = n := by
  rcases n with _ | n
  · simp only [ofNumVertices, Finset.notMem_empty, false_iff]
    exact (numVertices_pos t).ne'
  · simp only [ofNumVertices, Finset.mem_map, BinaryTree.mem_treesOfNumNodesEq,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨b, rfl, rfl⟩
      rw [ofBinaryTree, numVertices_node, ← numNodes_forestToBinaryTree,
        forestToBinaryTree_binaryTreeToForest]
    · intro h
      obtain ⟨cs⟩ := t
      refine ⟨forestToBinaryTree cs, ?_, by rw [ofBinaryTree,
        binaryTreeToForest_forestToBinaryTree]⟩
      rw [numVertices_node] at h
      rw [numNodes_forestToBinaryTree]
      omega

/-- **Plane trees are counted by the Catalan numbers** (Stanley, *Catalan Numbers*,
Theorem 1.5.1, p. 8). There are `Cₙ` plane trees with `n + 1` vertices. -/
theorem card_ofNumVertices_succ (n : ℕ) : (ofNumVertices (n + 1)).card = catalan n := by
  rw [ofNumVertices, Finset.card_map, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-- The weight of a plane tree for a family `w` of vertex weights: the product over its
vertices `v` of `w (deg⁺ v)`, where `deg⁺ v` is the number of children of `v`. -/
def weight {R : Type*} [CommMonoid R] (w : ℕ → R) : PlaneTree → R
  | node cs => w cs.length * (cs.map (weight w)).prod

/-- The weight of `node cs` is `w (length cs)` times the product of the weights of `cs`. -/
theorem weight_node {R : Type*} [CommMonoid R] (w : ℕ → R) (cs : List PlaneTree) :
    (node cs).weight w = w cs.length * (cs.map (weight w)).prod := by
  simp [weight]

/-- The multiset of out-degrees of a plane tree: one entry, the number of children, for each
vertex. -/
def outDegrees : PlaneTree → Multiset ℕ
  | node cs => cs.length ::ₘ (cs.map outDegrees).sum

/-- The out-degrees of `node cs` are the length of `cs` together with the out-degrees of the
subtrees. -/
theorem outDegrees_node (cs : List PlaneTree) :
    (node cs).outDegrees = cs.length ::ₘ (cs.map outDegrees).sum := by
  simp [outDegrees]

section Weighted

open _root_.PowerSeries Finset

variable {R : Type*} [CommRing R] (w : ℕ → R)

/-- The polynomial `u^{length cs} ∏_{t ∈ cs} weight w t` recording the number of trees and the
total weight of a plane forest `cs`. -/
noncomputable def forestPoly (cs : List PlaneTree) : Polynomial R :=
  Polynomial.monomial cs.length (cs.map (weight w)).prod

/-- The linear map `∑ₖ aₖ uᵏ ↦ ∑ₖ aₖ w k` on polynomials. -/
noncomputable def lengthEval : Polynomial R →ₗ[R] R :=
  Polynomial.lsum fun d ↦ LinearMap.mulRight R (w d)

/-- `lengthEval w` sends the monomial `a uᵈ` to `a · w d`. -/
theorem lengthEval_monomial (d : ℕ) (a : R) :
    lengthEval w (Polynomial.monomial d a) = a * w d := by
  simp [lengthEval]

/-- The weight of a tree is `lengthEval w` of the forest polynomial of its subtrees. -/
theorem weight_node_eq_lengthEval (cs : List PlaneTree) :
    (node cs).weight w = lengthEval w (forestPoly w cs) := by
  rw [weight_node, forestPoly, lengthEval_monomial, mul_comm]

/-- Adding a tree to a forest multiplies its polynomial by `weight w t · u`. -/
theorem forestPoly_cons (t : PlaneTree) (cs : List PlaneTree) :
    forestPoly w (t :: cs) = Polynomial.C (t.weight w) * Polynomial.X * forestPoly w cs := by
  rw [forestPoly, forestPoly, mul_assoc, Polynomial.X_mul_monomial, Polynomial.C_mul_monomial,
    List.length_cons, List.map_cons, List.prod_cons]

/-- The forest polynomial of the forest encoded by a binary tree `node l r`. -/
theorem forestPoly_binaryTreeToForest_node (l r : BinaryTree Unit) :
    forestPoly w (binaryTreeToForest (.node () l r)) =
      Polynomial.C ((ofBinaryTree l).weight w) * Polynomial.X *
        forestPoly w (binaryTreeToForest r) := by
  rw [binaryTreeToForest, forestPoly_cons, ofBinaryTree]

/-- The generating function `∑ₙ (∑_{|t| = n} weight w t) Xⁿ` of weighted plane trees. -/
noncomputable def weightSeries : R⟦X⟧ :=
  mk fun n ↦ ∑ t ∈ ofNumVertices n, t.weight w

/-- The generating function of weighted plane forests, with `u` marking the number of trees. -/
noncomputable def forestSeries : (Polynomial R)⟦X⟧ :=
  mk fun n ↦ ∑ b ∈ BinaryTree.treesOfNumNodesEq n, forestPoly w (binaryTreeToForest b)

/-- There is no plane tree with no vertices. -/
theorem constantCoeff_weightSeries : constantCoeff (weightSeries w) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, weightSeries, ofNumVertices]

/-- The coefficient of `Xⁿ⁺¹` in the tree series, as a sum over binary trees with `n` nodes. -/
theorem coeff_succ_weightSeries (n : ℕ) :
    coeff (n + 1) (weightSeries w) =
      ∑ b ∈ BinaryTree.treesOfNumNodesEq n, (ofBinaryTree b).weight w := by
  rw [weightSeries, coeff_mk, ofNumVertices, sum_map]
  rfl

/-- A tree with `n + 1` vertices is a root above a forest with `n` vertices. -/
theorem coeff_succ_weightSeries_eq_lengthEval (n : ℕ) :
    coeff (n + 1) (weightSeries w) = lengthEval w (coeff n (forestSeries w)) := by
  rw [coeff_succ_weightSeries, forestSeries, coeff_mk, map_sum]
  exact sum_congr rfl fun b _ ↦ weight_node_eq_lengthEval w _

/-- The constant coefficient of the tree series with polynomial coefficients vanishes. -/
theorem constantCoeff_map_weightSeries :
    constantCoeff (map Polynomial.C (weightSeries w)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_weightSeries, map_zero]

/-- The forest series satisfies `A = 1 + u T A`, where `T` is the weighted tree series. -/
theorem forestSeries_eq :
    forestSeries w =
      1 + C Polynomial.X * (map Polynomial.C (weightSeries w) * forestSeries w) := by
  have hT : coeff 0 (weightSeries w) = 0 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_weightSeries]
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | n
  · simp [forestSeries, forestPoly, binaryTreeToForest, constantCoeff_map_weightSeries]
  simp only [map_add, coeff_one, Nat.add_one_ne_zero, ↓reduceIte, zero_add]
  rw [coeff_C_mul, coeff_mul, Nat.sum_antidiagonal_succ]
  simp only [coeff_map, hT, map_zero, zero_mul, zero_add, mul_sum]
  have hdisj : ((antidiagonal n : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint fun ij ↦
      BinaryTree.pairwiseNode (BinaryTree.treesOfNumNodesEq ij.1)
        (BinaryTree.treesOfNumNodesEq ij.2) := by
    simp_rw [Set.PairwiseDisjoint, Set.Pairwise, Function.onFun, disjoint_left]
    aesop
  rw [forestSeries, coeff_mk, BinaryTree.treesOfNumNodesEq_succ, sum_biUnion hdisj, ← forestSeries]
  refine sum_congr rfl fun ij _ ↦ ?_
  rw [sum_map, sum_product, coeff_succ_weightSeries, forestSeries, coeff_mk, map_sum, sum_mul,
    mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  refine (forestPoly_binaryTreeToForest_node w l r).trans ?_
  ring

/-- The coefficients of the forest series: `[Xⁿ] A = ∑_{d ≤ n} [Xⁿ] Tᵈ uᵈ`. -/
theorem coeff_forestSeries (n : ℕ) :
    coeff n (forestSeries w) =
      ∑ d ∈ range (n + 1), Polynomial.C (coeff n (weightSeries w ^ d)) * Polynomial.X ^ d := by
  set y := C Polynomial.X * map Polynomial.C (weightSeries w) with hy
  have h1 : forestSeries w = 1 + y * forestSeries w := by
    rw [hy, mul_assoc]
    exact forestSeries_eq w
  have hA : ∀ N, forestSeries w = (∑ d ∈ range N, y ^ d) + y ^ N * forestSeries w := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, pow_succ]
      conv_lhs => rw [ih, h1]
      ring
  obtain ⟨z, hz⟩ : X ∣ y := X_dvd_iff.mpr (by simp [y, constantCoeff_map_weightSeries])
  have htail : coeff n (y ^ (n + 1) * forestSeries w) = 0 := by
    rw [hz, mul_pow, mul_assoc, coeff_X_pow_mul']
    simp only [show ¬(n + 1 ≤ n) by omega, ↓reduceIte]
  rw [hA (n + 1), map_add, htail, add_zero, map_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [hy, mul_pow, ← map_pow, ← map_pow, coeff_C_mul, coeff_map, mul_comm]

/-- The weighted tree series satisfies `T = X φ(T)`, where `φ = ∑ₖ w k Xᵏ`. -/
theorem weightSeries_eq : weightSeries w = X * (mk w).subst (weightSeries w) := by
  have hT := constantCoeff_weightSeries w
  ext n
  rcases n with _ | n
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hT, map_mul,
      constantCoeff_X, zero_mul]
  rw [coeff_succ_X_mul, coeff_succ_weightSeries_eq_lengthEval, coeff_forestSeries, map_sum,
    coeff_subst' (HasSubst.of_constantCoeff_zero' hT)]
  obtain ⟨z, hz⟩ : X ∣ weightSeries w := X_dvd_iff.mpr hT
  rw [finsum_eq_sum_of_support_subset _ (s := range (n + 1)) fun d hd ↦ ?_]
  · refine sum_congr rfl fun d _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial.symm.trans rfl, lengthEval_monomial, coeff_mk,
      smul_eq_mul, mul_comm]
  · rw [Function.mem_support] at hd
    rw [coe_range, Set.mem_Iio]
    by_contra h
    apply hd
    rw [hz, mul_pow, coeff_X_pow_mul']
    simp only [show ¬(d ≤ n) by omega, ↓reduceIte, smul_zero]

/-- **Plane trees and Lagrange inversion** (Stanley EC2, §5.4, (5.58)–(5.62), pp. 40–41). Let
`R` be a commutative ring, `φ = ∑ₖ φₖ Xᵏ` a power series over `R`, and `f` the power series with
`f(0) = 0` and `f = X φ(f)`. Then `[Xⁿ] f` is the sum over the plane trees `t` with `n` vertices
of `∏ᵥ φ_{deg⁺ v}`, the product over the vertices of `t` of the coefficient of `φ` indexed by the
number of children. -/
theorem coeff_eq_sum_weight {φ f : R⟦X⟧} (hf : constantCoeff f = 0)
    (hfφ : f = X * φ.subst f) (n : ℕ) :
    coeff n f = ∑ t ∈ ofNumVertices n, t.weight (fun k ↦ coeff k φ) := by
  have hφ : mk (fun k ↦ coeff k φ) = φ := by ext; simp
  have hT := weightSeries_eq (fun k ↦ coeff k φ)
  rw [hφ] at hT
  rw [COMB.PowerSeries.eq_lagrangeSolution hf hfφ,
    ← COMB.PowerSeries.eq_lagrangeSolution (constantCoeff_weightSeries _) hT, weightSeries,
    coeff_mk]

end Weighted

section OutDegrees

open _root_.PowerSeries Finset

/-- `∏_{i ∈ m} Xⁱ = X^{∑ m}` in a power series ring. -/
private theorem prod_map_X_pow (m : Multiset ℕ) {R : Type*} [CommSemiring R] :
    (m.map fun i ↦ (X : R⟦X⟧) ^ i).prod = X ^ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.sum_cons, pow_add]

/-- The product of the variables `xᵢ`, `i ∈ m`, is the monomial with exponents `count i m`. -/
private theorem prod_map_mvX (m : Multiset ℕ) :
    (m.map (MvPolynomial.X (R := ℤ))).prod = MvPolynomial.monomial (Multiset.toFinsupp m) 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- The product of `g` over a sum of multisets is the product of the partial products. -/
private theorem prod_map_sum_list (L : List (Multiset ℕ)) {M : Type*} [CommMonoid M]
    (g : ℕ → M) :
    (L.sum.map g).prod = (L.map fun m ↦ (m.map g).prod).prod := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.sum_cons, Multiset.map_add, Multiset.prod_add, ih, List.map_cons,
      List.prod_cons]

/-- The weight of a plane tree is the product of `w (deg⁺ v)` over its multiset of
out-degrees. -/
theorem weight_eq_prod_map {M : Type*} [CommMonoid M] (g : ℕ → M) :
    ∀ t : PlaneTree, t.weight g = (t.outDegrees.map g).prod
  | node cs => by
    rw [weight_node, outDegrees_node, Multiset.map_cons, Multiset.prod_cons, prod_map_sum_list,
      List.map_map]
    congr 1
    exact congrArg List.prod (List.map_congr_left fun c _ ↦ weight_eq_prod_map g c)

/-- `∑_{i ∈ s} (1 - i) = |s| - ∑ s` in `ℤ`. -/
private theorem sum_map_one_sub (s : Multiset ℕ) :
    (s.map fun i : ℕ ↦ (1 : ℤ) - i).sum = s.card - s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons, Multiset.sum_cons]
    push_cast
    ring

/-- **Plane trees with given out-degrees** (Stanley EC2, Theorem 5.3.10, p. 36, at `k = 1`).
Let `s` be a multiset of natural numbers with `n` elements such that `∑_{i ∈ s} (1 - i) = 1`.
The number of plane trees whose multiset of out-degrees is `s` (so that `nᵢ = count i s`
vertices have `i` children) is `(1/n) (n; n₀, n₁, …)`. -/
theorem natCast_mul_card_filter_outDegrees_eq (s : Multiset ℕ)
    (hs : (s.map fun i : ℕ ↦ (1 : ℤ) - i).sum = 1) :
    s.card * ((ofNumVertices s.card).filter fun t ↦ t.outDegrees = s).card =
      Nat.multinomial s.toFinset s.count := by
  rw [sum_map_one_sub] at hs
  have hsn : s.sum + 1 = s.card := by omega
  set n := s.card with hn
  have hn1 : 1 ≤ n := by omega
  have hlt : ∀ i ∈ s, i < n := fun i hi ↦ by
    have := Multiset.le_sum_of_mem hi
    omega
  set w : ℕ → MvPolynomial ℕ ℤ := MvPolynomial.X
  have h := COMB.PowerSeries.natCast_mul_coeff_pow_of_eq_X_mul_subst
    (constantCoeff_weightSeries w) (weightSeries_eq w) le_rfl hn1
  set P : (MvPolynomial ℕ ℤ)⟦X⟧ := ∑ i ∈ range n, C (w i) * X ^ i
  have htr : trunc n (mk w) = trunc n P := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
    rw [coeff_trunc, coeff_trunc]
    simp only [P, map_sum, coeff_C_mul_X_pow, coeff_mk]
    split_ifs with hj
    · rw [sum_ite_eq, ite_eq_left (mem_range.mpr hj)]
    · rfl
  have hφ : coeff (n - 1) (mk w ^ n) = coeff (n - 1) (P ^ n) := by
    have := congrArg (fun p : Polynomial (MvPolynomial ℕ ℤ) ↦ p.coeff (n - 1))
      (COMB.PowerSeries.trunc_pow_eq_of_trunc_eq htr n)
    simpa [coeff_trunc, show n - 1 < n by omega] using this
  rw [pow_one, Nat.cast_one, one_mul, hφ, Finset.sum_pow] at h
  have hC : ∀ m : Multiset ℕ, (m.map fun i ↦ C (w i)).prod = C ((m.map w).prod) := fun m ↦ by
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  have h2 := congrArg (fun p : MvPolynomial ℕ ℤ ↦ p.coeff (Multiset.toFinsupp s)) h
  simp only [weightSeries, coeff_mk, mul_sum, map_sum, Multiset.prod_map_mul, prod_map_X_pow, hC,
    weight_eq_prod_map, w, prod_map_mvX, MvPolynomial.coeff_sum, ← map_natCast C, ← mul_assoc,
    ← map_mul, coeff_C_mul_X_pow, ← map_natCast MvPolynomial.C, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_monomial,
    EmbeddingLike.apply_eq_iff_eq, mul_ite, mul_one, mul_zero] at h2
  rw [← sum_filter, sum_const, nsmul_eq_mul] at h2
  have hsym : Sym.mk s hn.symm ∈ (range n).sym n :=
    mem_sym_iff.mpr fun i hi ↦ mem_range.mpr (hlt i hi)
  rw [sum_eq_single_of_mem _ hsym fun x _ hx ↦ ?_] at h2
  · dsimp only [Sym.mk] at h2
    simp only [show n - 1 = s.sum by omega, ↓reduceIte, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial, mul_one] at h2
    rw [mul_comm] at h2
    rw [Multiset.countPerms, Finsupp.multinomial_eq, Multiset.toFinsupp_support] at h2
    exact_mod_cast h2
  · split_ifs
    · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      split_ifs with hh
      · exact absurd (Sym.ext (Multiset.toFinsupp.injective hh)) hx
      · rw [mul_zero]
    · simp

end OutDegrees

end PlaneTree

end COMB
