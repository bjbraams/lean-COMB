🤖 AI review (claude, fable) of b3ed5334bca0c94fd45808d067dade4e7e5a3849

Verdict: CHANGES NEEDED

Reviewed head: b3ed5334bca0c94fd45808d067dade4e7e5a3849

Roadmap folder: `TauCetiRoadmap/PartitionFunctionAsymptotics/`

**Summary.** Changes are needed for one reason: the Frobenius coordinates of a Young diagram, with their strict decrease, size formula, injectivity and behaviour under transposition, are already a target of SymmetricFunctions §2.3 on main, and 2.2 states them again as owned here. Every formula, constant and numerical Check I recomputed is correct, and `Suggested.lean` elaborates with only the 38 `sorry` warnings. There are four small corrections and five format notes, none blocking. The human reviewers are asked to look at the overlap with Tau Ceti's post-pin Durfee file, the reuse of the author's own formalisation, and the two books that could not be read.

## Findings

1. **F01** (P2) The Frobenius coordinates of 2.2 are already owned by SymmetricFunctions §2.3 on main

   Section 2.2 defines the arms and legs of the diagonal hooks and lists as its own targets that the arms strictly decrease, that `|μ| = ∑ aᵢ + ∑ bᵢ + r`, that the coordinates determine the diagram, and that transposition swaps them. Scope says "the Frobenius coordinates of 2.2 are owned here" (line 755), and the description says no roadmap on main owns "Durfee squares and Frobenius coordinates of Young diagrams". An implementer following both roadmaps would build the same object twice.

   SymmetricFunctions §2.3 ("Determinantal formulas", README lines 401–404 on main, and in this branch's own tree) defines the Frobenius coordinates of a diagram `λ` with `r` the number of cells `(i, i)`, `a_i = YoungDiagram.armLength λ (i, i)` and `b_i = YoungDiagram.legLength λ (i, i)`, and asks for exactly these four facts. The numbers are the same: Tau Ceti's `armLength μ c` is `μ.rowLen c.1 - c.2 - 1` (`TauCeti/Combinatorics/Young/HookLength/Basic.lean`), which at `c = (i, i)` is the `rowLen i − i − 1` of `frobeniusArms`. SymmetricFunctions is on main, so it is the earlier owner.

   The smallest change: in 2.2 cite SymmetricFunctions §2.3 for the coordinates, the strict decrease, the size formula, injectivity and the transposition law, and keep as this roadmap's own what that section does not have, namely the finite-set form of the coordinates, surjectivity (`YoungDiagram.exists_frobenius_eq`), and the Durfee size as a named function with the API of 2.1. Say in one clause how the set form differs from the sequences of §2.3. Then `card_frobeniusArms`, `card_eq_sum_frobenius` and `frobenius_injective` are either dropped from `Suggested.lean` or described as the set-form restatements of §2.3. Add SymmetricFunctions §2.3 to the *Needs* of 2.2, to the supplier contracts and to the Scope list, and replace the ownership sentence at line 755.

## Small corrections (non-blocking)

1. **C01** The Euler-function identity of 3.1 is the complex realization of QSeriesPartitionsAndMockModularForms 3.5, but its route proves it again

   Scope lists "`∑ p(n) qⁿ = 1/P(q; q)` for `|q| < 1`" under "Consumed, not restated". The proof route of 3.1 nevertheless derives `P(q) · eulerFunction q = 1` from the formal identity by a Cauchy product of two absolutely convergent series, which is how that supplier statement would itself be proved. With Mathlib's `hasProd_eulerFunction` identifying `eulerFunction q` with `∏ (1 − q^{n+1})`, the bullet is the supplier's fourth public law in Mathlib's vocabulary.

   Would the route say so: "by the complex realization of QSeriesPartitionsAndMockModularForms 3.5 and `hasProd_eulerFunction`", with the bullet described as the adapter to `eulerFunction`? The Cauchy-product argument is still needed in 5.2 and 5.3, where the product is new.

2. **C02** The hook Check of 2.2 labels a row of length `m + 1` as `(m, 1^k)`

   In the second Check of 2.2 (line 253), "the hook `(m, 1^k)`, i.e. a row of length `m + 1` and `k` further rows of length `1`" gives two different diagrams: `(m, 1^k)` has first row `m` and coordinates `({m − 1}, {k})`. The coordinates `({m}, {k})` stated are those of `(m + 1, 1^k)`; write that.

3. **C03** The Check "so `sc(2) = 0`" in 2.3 does not follow from what precedes it

   Line 297 reads "`(2, 1)` is self-conjugate and `(2)` is not, so `sc(2) = 0`". The partition `(2, 1)` is a partition of `3`, and the partitions of `2` are `(2)` and `(1, 1)`. The conclusion is true because these two are conjugate to each other; say that, and keep `(2, 1)` as the separate example for `sc(3) = 1`.

4. **C04** The description's ownership paragraph and supplier list omit SymmetricFunctions

   The description says "No roadmap on main or in an open PR owns … Durfee squares and Frobenius coordinates of Young diagrams". SymmetricFunctions §2.3 on main defines the Frobenius coordinates (R01). After the repair the paragraph would read that SymmetricFunctions §2.3 owns the coordinates with their size formula and injectivity, that this roadmap adds the set form, surjectivity and the Durfee size, and the "Suppliers. On main" list would gain SymmetricFunctions §2.3.

## Format notes (non-blocking)

1. **N01** `Suggested.lean` imports 22 Mathlib submodules

   The file opens with `module`, 22 lines `public import Mathlib.…`, and `@[expose] public section`. The house form is the single line `import Mathlib` followed by the two `TauCeti.*` modules.

2. **N02** The closing block of 61 `#check` lines is a catalogue under a heading with no declaration

   The section "Supplier declarations used in the routes" at the end of `Suggested.lean` repeats the names of the README's supplier contracts. The contracts already carry them; the block could go, or shrink to the few declarations whose exact form a statement depends on.

3. **N03** One formula in "Prior formalization" is TeX-like text outside a code span

   Line 860: `COMB.eulerProd z = ∏' n, (1 − e^{−z(n+1)})` stands in running text. Put it in a code span.

4. **N04** Scope refers to an open roadmap without its name

   "The roadmap on singularity analysis and saddle points (Layer 6 there)" at lines 745–746 is AnalyticCombinatoricsSingularityAnalysis, Layer 6; name it, as the other roadmaps are named.

5. **N05** Several of the 38 Lean statements are intermediate lemmas

   The two counts of 1.1, the four Durfee-size facts of 2.1, and the comparison and explicit minor-arc bounds of 3.5, 5.2 and 5.3 are steps of routes. None closes by one tactic, so nothing here is padding; but the file would read as an acceptance test more clearly if these stayed README targets and the Lean kept the results the Summary names.

## For the human reviewers

- **Licence.** `selfConjugates`, `card_selfConjugates_eq_card_oddDistincts`, `hasProd_selfConjugates` and `isEquivalent_card_partition` agree in name and statement with the author's own `bjbraams/lean-COMB` at 8341dcc (`COMB/Partitions/SelfConjugate.lean`, `COMB/Asymptotics/HardyRamanujan.lean`; Apache-2.0 header), as the README says.
- **Scope.** Tau Ceti's main branch, later than the pin, has `YoungDiagram.durfeeSize` and `mk_mem_iff_lt_durfeeSize` in `TauCeti/Combinatorics/Young/Durfee.lean` with another definition; 2.1 becomes a duplicate when the pin moves. The description says so.
- **Not tested.** Charalambides and Aigner were not read; wording and locators of 2.3's second citation and of 1.2's exercise were not compared.

## Source issues

- **Misprint** in Stanley EC1 (author's version of 15 July 2011) at the solution of Exercise 1.76: the source says the two pieces left by the Durfee square, a partition and its conjugate, both have largest part at most k; it should be that one has largest part at most k and the other at most k parts; affects nothing.

<details><summary>What was checked</summary>

At `b3ed533`: the build succeeded with `sorry` as the only warning; every name the README gives in code font as this roadmap's own is declared in Suggested.lean; every supplier comes earlier in the merge order; 5 automatic checks flagged something.

**Not verified.**

- Charalambides, *Enumerative Combinatorics*, Theorem 10.8 and Remark 10.4, pp. 387–388: no legal copy found.
- Aigner, *A Course in Enumeration*, Exercise 3.77, p. 134: the publisher's page is paywalled.
- Stanley EC1, printed pages 63, 65, 115, 116, 161, 163 of the 2012 edition: only the author's version of 15 July 2011 was read, where the same numbered items are on other pages; the numbers (Proposition 1.8.4, (1.80), Figures 1.16, 1.18, 1.33, Exercises 1.70 and 1.76, (1.129)) agree.
- DLMF printed pages 627, 628, 646, and the remark that 27.14.7 prints `σ₁(n)` for `σ₁(k)`: only the online DLMF was read, and it has `σ₁(k)`.
- Ownership against the board's packages was not checked beyond the open pull requests and main.

</details>

<!-- tauceti-roadmap-prreview {"agent": "claude", "head": "b3ed5334bca0c94fd45808d067dade4e7e5a3849", "job": "PRREVIEW-PartitionFunctionAsymptotics~1", "mode": "full", "model": "fable", "verdict": "needs_changes", "worker": "chris-x26"} -->
