🤖 AI review (claude, fable) of 4a7d67d688e746d2abbc8394f94dc2d13810c5e4

Verdict: CHANGES NEEDED

Reviewed head: 4a7d67d688e746d2abbc8394f94dc2d13810c5e4

Roadmap folder: `TauCetiRoadmap/SymbolicMethodAndCombinatorialClasses/`

**Summary.** Needs changes, for two findings. The divisor poset of 1.5 is a second copy of a structure the pinned Tau Ceti already has (`TauCeti.RamificationIndex`), and the Summary's headline `SET(A) = exp A` is statable at the pins but is not in `Suggested.lean`. No stated result was found false: every identity and every numerical Check was recomputed and agrees. There are two small corrections and three format notes; the humans who approve have three points to read (unread sources, the prior formalization, the level of Layers 1 and 6).

## Findings

1. **F01** (P2) The divisor poset of 1.5 is the structure `TauCeti.RamificationIndex` of the pinned Tau Ceti under another name

   An implementer following 1.5 would add to the library a second wrapper of `ℕ+` ordered by divisibility, and every later user would have to choose between two copies with no map between them. The Scope says the divisor poset is "Owned here", and the description says no roadmap owns it; neither mentions the library.

   At the pinned Tau Ceti, `TauCeti/RingTheory/LaurentSeries/RamificationIndex.lean` declares `structure RamificationIndex` with the single field `toPNat : ℕ+`, the instance `PartialOrder RamificationIndex` with `n ≤ m ↔ n.toPNat ∣ m.toPNat` (`le_iff_dvd`), and `OrderBot` with `⊥ = ⟨1⟩` (`toPNat_bot`). `DivisorPoset` in `Suggested.lean` (the structure, `PartialOrder` and `OrderBot`, lines 159–206) is the same object, field name included. On main, FormalLaurentPuiseux (Conventions, item 9) already uses it as "positive integers ordered by divisibility". What the pin lacks, and 1.5 really adds, is `DecidableEq`, `DecidableLE`, the `LocallyFiniteOrder` instance and the Möbius function `mu_apply`.

   The smallest change: cite `TauCeti.RamificationIndex` in "From Tau Ceti" and state 1.5 on it (the `LocallyFiniteOrder` instance and `mu_apply` only). If a neutral name is wanted for combinatorics, say in 1.5 that the target is to rename or alias the existing structure, not to build a second one; and change "Owned here … the divisor poset" and the description's ownership sentence to match.

2. **F02** (P2) The headline `SET(A) = exp A` of the Summary is statable at the pins and is not in `Suggested.lean`

   The Summary lists, for labelled classes with no object on the empty label set, "`SEQ(A) = 1/(1 − A)`, `SET(A) = exp A` and `CYC(A) = log (1/(1 − A))`". The first and third are `egf_seq` and `egf_cyc`; for the second the file has only `count_set`, the count by block products, and its docstring lists the exponential form among the results "stated there in prose". So the acceptance test never asks for the one labelled translation that needs the exponential formula.

   It is statable with what the file already declares. This elaborates against the pins, next to `egf_cyc`:

   ```lean
   theorem egf_set (R : Type*) [CommRing R] [Algebra ℚ R] (hA : A.FiniteSizes)
       (h0 : A.count 0 = 0) :
       A.set.FiniteSizes ∧ A.set.egf R = (PowerSeries.exp R).subst (A.egf R) := by
     sorry
   ```

   The smallest change is to add it (its route is the one 4.3 gives: `count_set`, then ExponentialFormulaAndLabelledStructures 1.1 with `c = A.count`, `c(0) = 0`). `count_set` can stay; it is not a consequence of unfolding (one `simp` with the definitions does not close it, the finiteness of the fibres has to be supplied). The other prose corollaries are corollaries and are not asked for.

## Small corrections (non-blocking)

1. **C01** The compositional formula of 4.5 is the Faà di Bruno formula that the open roadmap BellPolynomialsAndRiordanArrays states as its 5.1, and neither text names the other

   4.5 gives `h(n) = ∑_π f(#π) ∏_{B ∈ π} g(#B)` with `egf h = (egf f).subst (egf g)`. BellPolynomialsAndRiordanArrays 5.1 (`TauCetiRoadmap/BellPolynomialsAndRiordanArrays/README.md`, line 533 at its head) states `n! [tⁿ] f(g) = ∑_k k! [tᵏ] f · B_{n,k}(g)` over every commutative ring, with `B_{n,k}` defined (its 4.1) as the sum over the partitions of `Fin n` into `k` blocks of the product of the variables indexed by the block sizes. Summing over `k` gives 4.5. This roadmap is the earlier of the two, so nothing has to move; a line under "Nearby owners" saying that 4.5 is the set-partition form of that statement, and which of the two is the owner, would keep one owner.

2. **C02** The description lists ExponentialFormulaAndLabelledStructures as an open pull request this one depends on, and it is on main

   "Open PRs: - ExponentialFormulaAndLabelledStructures (#3561), 1.1 … - depends on: #3561" describes an earlier state: the roadmap is on main, with `egf`, `blockProductSum` and `exponential_formula` in its 1.1 as cited (the two copied definitions agree with it verbatim). The text that would be right: list it under "On main" with the other three suppliers and drop the dependency line. The README could then link it as it links the other suppliers.

## Format notes (non-blocking)

1. **N01** `Suggested.lean` opens with `module` and 25 `public import Mathlib.<submodule>` lines; the house form is the single line `import Mathlib`, then the `TauCeti.*` modules used.

2. **N02** The last section of `Suggested.lean`, "Route tools from the pinned libraries", is a header over 49 `#check` lines and no declaration; the pins could stand without a section header, or go with the layer that uses them.

3. **N03** The necklace count carries one locator in the README (Flajolet–Sedgewick, (64)–(65), p. 64) and another in the docstring of `card_cycle_length_mul` (Theorem I.1, p. 27); (64)–(65) is the one that states the count. Likewise the displayed formula for `MSET₂` is on p. 83, just before Theorem I.3.

## For the human reviewers

- Not tested: wording and page numbers against Stanley's *Enumerative Combinatorics 1* and *2* and *Catalan Numbers*, Bergeron–Labelle–Leroux, Aigner, Graham–Knuth–Patashnik, Kauers–Paule (37 of 57 locators); no legal copy was readable. Flajolet–Sedgewick, the largest share, was read.
- Licence: the README's "Prior formalization" section says most headlines are proved in the author's lean-COMB (Apache-2.0, commit 8341dcc) under matching names (`sum_choose_eq_iff`, `standardCount_rect_two`, …); that repository was not opened in this review.
- Scope: Layer 6 cites items 1, 116, 168 and A46 of the problem lists of Stanley's *Catalan Numbers*; Layers 1 and 2 are textbook material of *Enumerative Combinatorics 1*, Chapters 2–4. Layers 3–5 follow refereed monographs.

## Source issues

- **Misprint** in flajolet-sedgewick at Note VII.26, (59), printed p. 481: the source says vertex-pointed plus edge-pointed trees correspond to unrooted trees plus ordered pairs of unrooted trees; it should be unrooted trees plus ordered pairs of rooted trees (sizes 4: 7 against 5); affects nothing.
- **Misprint** in flajolet-sedgewick at Note VII.26, printed p. 481: the source says edge-pointed unlabelled trees are sets of two rooted trees; it should be multisets of two, the halves may be isomorphic, as (57) requires; affects nothing.

<details><summary>What was checked</summary>

At `4a7d67d`: the build succeeded with `sorry` as the only warning; 1 name the README gives in code font as this roadmap's own is not declared in Suggested.lean; every supplier comes earlier in the merge order; 5 automatic checks flagged something.

Automatic checks set aside as false positives: a Mathlib declaration whose name ends in an apostrophe (`PowerSeries.coeff_subst'`, cited in 4.4 and pinned in the Lean file) was read as a name of this roadmap's own that the Lean file fails to declare.

**Not verified.**

- Stanley, *Enumerative Combinatorics 1* (Example 3.8.4; Theorem 4.1.1; Example 4.1.3; Corollary 4.3.1 and the remark after it; all of Layer 1): no legal copy found (publisher paywalled; the copy on the author's host was refused because its address names no author).
- Stanley, *Enumerative Combinatorics 2*, 2nd ed. (Proposition 5.1.1, Theorem 5.1.4): no legal copy found.
- Stanley, *Catalan Numbers* (Theorem 1.5.1; items 1, 116, 168; A46): publisher page only.
- Bergeron–Labelle–Leroux §4.1 ((3b), (5), Theorem 1): publisher page only.
- Kauers–Paule, Theorem 4.3: paywalled, uncertified.
- Aigner; Graham–Knuth–Patashnik (7.75): not in the sample, not fetched.

</details>

<!-- tauceti-roadmap-prreview {"agent": "claude", "head": "4a7d67d688e746d2abbc8394f94dc2d13810c5e4", "job": "PRREVIEW-SymbolicMethodAndCombinatorialClasses~1", "mode": "full", "model": "fable", "verdict": "needs_changes", "worker": "chris-p2"} -->
