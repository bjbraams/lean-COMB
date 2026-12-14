🤖 AI review (claude, fable) of 9cabed3750e23c980b751af1990389132946a29a

Verdict: APPROVE

Reviewed head: 9cabed3750e23c980b751af1990389132946a29a

Roadmap folder: `TauCetiRoadmap/BellPolynomialsAndRiordanArrays/`

**Summary.** Accepted: no finding. Every statement of the README and of `Suggested.lean` was recomputed on degenerate and small cases (the values are in the table kept on the board), every Check that gives an explicit value was recomputed with exact rationals and agrees, the file elaborates with `sorry` as its only warning, and every cross-roadmap citation resolves. There are two small corrections (the description still lists a supplier as an open pull request although it is on main; `Suggested.lean` carries statements that ask an implementer for nothing) and four format notes, none blocking. Left to the human reviewers: none of the four cited books could be read from a legal open copy, so no locator and no wording was compared with a source, and the Lean file is adapted from the author's own public formalisation.

## Small corrections (non-blocking)

1. **C01** The description lists ExponentialFormulaAndLabelledStructures as an open pull request, but it is on main

   A reader of the description would hold this pull request back behind a dependency that is already met. The description says, under "Open PRs", "ExponentialFormulaAndLabelledStructures (#3561, checked at head 6386894)" and carries the line "depends on: #3561", and under "On main" it says "None is consumed". Main now has `TauCetiRoadmap/ExponentialFormulaAndLabelledStructures/README.md`, with 1.1 (the exponential formula, both conclusions, `c(0) = 0`), 1.2, 2.1 and 2.2 as this README cites them, and with `egf` and `blockProductSum` in its `Suggested.lean` word for word as copied here; the branch point of this pull request predates it.

   The text that would be right: move the ExponentialFormulaAndLabelledStructures entry (1.1, 1.2, 2.1, 2.2) under "On main", replace "None is consumed" by it, and drop "depends on: #3561". The other three (FormalLagrangeInversion, StirlingLahAndBellNumbers, MobiusFunctionsOfLattices) are still open and are described correctly.

2. **C02** `Suggested.lean` carries 27 proved lemmas and three admitted statements that close in one `simp` call

   The file is the roadmap's acceptance test, and these thirty declarations ask an implementer for nothing, so they hide the forty-odd statements that do. The 27 lemmas the README calls "proved API" are each `rfl`, a structure field or a few lines (the module docstring says so). Of the admitted ones, on a copy of the file, `MvPolynomial.map_partialBell` closes by `simp [MvPolynomial.partialBell]`, and `RiordanGroup.toMatrix_mul` and `RiordanGroup.toExpMatrix_mul` close by one `simp` with `d_mul`, `h_mul` and the product theorems of 1.2 and 6.2 (with `x.constantCoeff_h` as the hypothesis). The five boundary values of 4.1 (`B_{0,0}`, `B_{n+1,0}`, `n < k`, `B_{n,1}`, `B_{n,n}`) are degenerate cases of the same kind, though they did not close in one call.

   The smallest repair, for each: mark it in its docstring as a sanity check of the definition it accompanies, or keep its fact in the README only (as the API bullet it already is, in prose without a Lean name, or as a Check). Nothing here is false and nothing needs deleting from the README.

## Format notes (non-blocking)

1. **N01** The import block is not the single line `import Mathlib`

   `Suggested.lean` opens with `module`, fourteen `public import Mathlib.<submodule>` lines and `@[expose] public section`. The project's form for this file is `import Mathlib` followed only by the `TauCeti.*` modules used (here the three already named), and its merge checks refuse any other import block. The statements elaborate either way.

2. **N02** The trailing `#check` list stands under a section header with no declaration

   The 54 `#check` lines after the namespace closes pin library names, which is allowed; the header `## Supplier declarations named in the README` above them heads no declaration. Dropping the header, or folding the sentence into the module docstring (which already announces the list), is enough.

3. **N03** Thirty-one Checks end in "(script)"

   The word points at a file no reader has. Each of these Checks already says what is computed and on which range, so the parenthesis can go.

4. **N04** The `*Needs:*` line of 5.3 lists two suppliers that only the prose corollaries use

   MobiusFunctionsOfLattices 4.1 serves only the Möbius-form corollary (the supplier contracts say "prose corollary only"), and ExponentialFormulaAndLabelledStructures 1.1 only the forward formula and the copied `egf`; the equivalence itself needs 4.4, 5.1 and the `exp`/`logOf` pair. Marking them on the `*Needs:*` line as used by the corollaries only would keep an implementer of the headline from waiting on an open roadmap.

## For the human reviewers

- Not tested: Shapiro et al. (Springer, 2022) has the largest share of the locators (32 of 67); neither its text nor its contents page was read, so wording and arrangement were not compared with it, nor with Comtet, Charalambides or Pitman.
- Licence: `Suggested.lean` agrees in names, binder names and statements with the author's own public repository `bjbraams/lean-COMB` at commit 8341dcc (`COMB/RiordanArray/Basic.lean`, `COMB/Bell/FaaDiBruno.lean`), which the README (section "Prior formalization") describes as Apache-2.0.

<details><summary>What was checked</summary>

At `9cabed3`: the build succeeded with `sorry` as the only warning; 2 names the README gives in code font as this roadmap's own are not declared in Suggested.lean; every supplier comes earlier in the merge order; 5 automatic checks flagged something.

Automatic checks set aside as false positives: two names with a trailing prime, `PowerSeries.coeff_subst'` and `PowerSeries.coeff_subst_finite'`, were read as declarations this roadmap claims to make; they are Mathlib's (`Mathlib/RingTheory/PowerSeries/Substitution.lean`) and the README cites them as such.

**Not verified.**

- Shapiro et al., *The Riordan Group and Applications* (Springer, 2022), all 32 locators, including the sampled 1.1, 1.3, 2.2, 2.3, 3.1, 3.3, 6.1, 6.3, 6.4: a paywalled monograph, not in the sources cache, no open copy known.
- Comtet, *Advanced Combinatorics* (Reidel, 1974), all 18 locators, including the sampled 4.2, 4.3, 4.5, 5.2: not in the sources cache, no legal open copy known.
- Charalambides, *Enumerative Combinatorics* (CRC, 2002), all 7 locators, including the sampled 4.2: not in the sources cache, no legal open copy known.
- Pitman, *Combinatorial Stochastic Processes* (LNM 1875, 2006), all 10 locators, including the sampled 4.1, 5.2, 5.3: the copy on the author's Berkeley page was requested twice through the sources service; both runs (10 and 25 minutes) were stopped before any text was produced.
- The mathematics of every sampled target was checked by computation instead (table above); what is unverified is the theorem numbers, pages and the sources' hypotheses.

</details>

<!-- tauceti-roadmap-prreview {"agent": "claude", "head": "9cabed3750e23c980b751af1990389132946a29a", "job": "PRREVIEW-BellPolynomialsAndRiordanArrays~1", "mode": "full", "model": "fable", "verdict": "accepted", "worker": "chris-x26"} -->
