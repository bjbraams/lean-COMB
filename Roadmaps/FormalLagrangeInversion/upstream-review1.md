🤖 AI review (claude, fable) of 316d8b6e39bf499abfe83b85c0d884833f681441

Verdict: APPROVE

Reviewed head: 316d8b6e39bf499abfe83b85c0d884833f681441

Roadmap folder: `TauCetiRoadmap/FormalLagrangeInversion/`

**Summary.** Accepted: no statement was found false or unsupported. Every headline was recomputed on small and degenerate cases (the first, second, Laurent and residue forms, Good's formula in two variables, the cycle lemma, the Fuss–Catalan and tree series, the forest count by brute force for `n ≤ 5`), and `Suggested.lean` elaborates at the pins with `sorry` as its only warning. There are five small corrections and two format notes, none blocking. The locators into Gessel, Sambale (arXiv version) and Stanley EC1 were read; those into Stanley EC2, Goulden–Jackson, Graham–Knuth–Patashnik, Good, Kauers–Paule and Lando could not be, and that and one licence question are left to the human reviewers.

## Small corrections (non-blocking)

1. **C01** The value the Conventions give `powOf f a` for `f(0) − 1` not nilpotent is not what the pinned definition yields

   A reader who relies on the parenthesis in the "Junk values" bullet (README line 66), "it is `1` when `f(0) − 1` is not nilpotent, since `logOf f` is then Mathlib's junk value `0`", will try to prove something the library does not give. At the pin `MvPowerSeries.subst` is `MvPowerSeries.eval₂` (`Mathlib/RingTheory/MvPowerSeries/Substitution.lean`, `Mathlib/RingTheory/MvPowerSeries/Evaluation.lean`), which on a series that is not a polynomial is `IsDenseInducing.extend`, a `limUnder`. For `log` at a series with constant coefficient `1 + c`, the constant coefficients of the truncations are `∑_{n ≤ M} (−1)ⁿ⁺¹ cⁿ/n`, which change by `c^{M+1}/(M+1) ≠ 0` at every step when `c` is not nilpotent; no limit exists, and the value is an arbitrary element, not provably `0` (the docstring of `subst` says `0`; the definition does not).

   Drop the parenthesis: "its value is unspecified" is already the true statement. `powOf_zero` is unaffected, since `exp` substituted at `0 • _ = 0` is `1` whatever `logOf f` is.

2. **C02** The reason given in the negative control of 3.3 fails over rings with nilpotents

   The Check (line 307) says that no `f` with `f(0) = 0` has `f² = X` "since `f²` has even order". Section 3.3 is stated over a commutative ring, and there the order of a square can be odd: over `ℤ[ε]/(ε²)`, `f = εX + X²` has `f² = 2εX³ + X⁴`, of order `3`. The conclusion is right for the reason that `[X¹] f² = 0`; "since `f²` has order at least `2`" would be true in the generality of the section.

3. **C03** Several statements of `Suggested.lean` close in one step at the pins and ask an implementer for nothing

   On a copy of the file: `logOf_powOf` is `exact PowerSeries.logOf_subst_exp (by simp [constantCoeff_logOf hf])`; `constantCoeff_powOf` is `PowerSeries.constantCoeff_subst_exp` in the same way; `powOf_one` is `simpa [powOf] using subst_exp_logOf hf`; `constantCoeff_lagrangeSolution` is `simp [lagrangeSolution]`; `jacobianAtZero_X` is `ext; simp` with the definition; `isUnit_coe_substInvOfIsUnit` is `isUnit_coe_of_isUnit_coeff_one (constantCoeff_substInvOfIsUnit g hg₁) (by simp)`, and `isUnit_coe_lagrangeSolution` is the same lemma with `coeff_one_lagrangeSolution`. The README says as much for three of them (lines 98–100).

   If they are kept as the API of the owned definitions, their docstrings could say that they are sanity checks of the definitions, so that the 62 statements are not read as 62 targets of equal weight; the README already carries them as API bullets.

4. **C04** The weighted cycle lemma is announced in the overview with the headlines but is the one such result with no Lean statement

   The third paragraph of the overview says the roadmap proves the weighted cycle lemma, and 5.3 then gives it "in prose only". It is statable with the copied `IsForestCode`; this elaborates at the pin (with `import Mathlib` and the two copied definitions):

   ```lean
   theorem weighted_cycle {S : Type*} [CommSemiring S] (w : ℕ → S) (k n : ℕ) :
       n • ∑ᶠ v ∈ {v : List ℕ | v.length = n ∧ v.sum + k = n ∧ IsForestCode k v}, (v.map w).prod =
         k • ∑ᶠ v ∈ {v : List ℕ | v.length = n ∧ v.sum + k = n}, (v.map w).prod := by
     sorry
   ```

   Written with `v.sum + k = n` it needs no hypothesis `k ≤ n` (for `k > n` both sums are empty), which also removes the truncated subtraction that the last Check of 5.3 has to explain. Either state it, or let the overview say what 5.3 says: that it is the count by type of BienaymeGaltonWatsonTrees 2.6 summed with weights.

5. **C05** The description says the Riordan-array roadmap "is not filed"; three open roadmaps now consume this one

   The sentence "a calculus of Riordan arrays and Bell polynomials, which is not filed" is out of date. At their heads, BellPolynomialsAndRiordanArrays cites 4.1, 4.3 and 7.2 in its supplier contracts, FiniteOperatorCalculus cites 4.1, 4.3 and 7.2, and EulerAndNorlundPolynomials cites 1.1 and carries a verbatim copy of `powOf`. The text that would be right: "No roadmap on main consumes this one; the open roadmaps BellPolynomialsAndRiordanArrays, FiniteOperatorCalculus and EulerAndNorlundPolynomials cite its 1.1, 4.1, 4.3 and 7.2." The README's *Downstream consumers* could name the first two instead of describing them.

## Format notes (non-blocking)

1. **N01** `Suggested.lean` imports 17 individual Mathlib modules behind `module` and `public import`

   The house form is the single line `import Mathlib` followed by the `TauCeti.*` modules used. The file builds as it is; this is form only.

2. **N02** Two paragraphs are broken mid-sentence

   In *Scope and ownership* the AsymptoticExpansions bullet (lines 867–869) loses its indentation inside a parenthesis, and the proof route of 4.5 (lines 479, 485) has two short stray lines.

## Questions for the author

- The references cite Sambale's "journal version" at Definition 3.14, Theorem 4.1, Theorem 9.7 and Theorem 9.8. In arXiv v7 the last two carry these numbers (the inverse function theorem and Lagrange–Good, Sambale2023 lines 2132 and 2177), but the definition of `(1 + α)^c` with the remark on unique roots is Definition 3.15 (line 521; 3.14 is an example) and Newton's binomial theorem is Theorem 5.1 (line 640; Section 4 is on Laurent series). Are 3.14 and 4.1 the journal's numbers while 9.7 and 9.8 are unchanged, or are two versions mixed? The journal text is paywalled and was not read.
- 5.3 cites "Gessel, Lemma 4.5.2, p. 244, and its application, pp. 243–244". In the arXiv version the application follows the lemma on the same page (Gessel2016 lines 1693–1709). Does the application really begin a page before the lemma in the journal? The journal pagination was not readable here.
- 2.2 cites Stanley EC1, Example 1.1.11, at p. 9. The example was read in the author's 2011 version (it derives `F = exp G` from `G′ = F′/F`, `G(0) = 0`, `F(0) = 1`, which supports the case `c = 1`); the printed page could not be checked.

## For the human reviewers

- **Not tested.** Stanley EC2 (2nd ed.) has the largest share of the locators (15 of 53) and could not be read: wording and arrangement were not compared against it. Goulden–Jackson (12) and Graham–Knuth–Patashnik (9) were not read either.
- **Licence.** The README (*Prior formalization*) says the author's repository lean-COMB (stated Apache-2.0) proves most of the roadmap, and `Suggested.lean` shares declaration names with it (for example `lagrangeSolution_eq`, `map_lagrangeSolution`, `existsUnique_subst_eq_zero`); the repository was not opened.

## Source issues

- **Gap** in Gessel2016 at Theorem 2.1.1 (arXiv v1 p. 2; journal p. 214 per the README): the source says the kernel may be any power series while the two test series are Laurent and `n` any integer; it should require a nonzero constant term of the kernel for Laurent test series, since otherwise the solution is `0` and the substitution is undefined; affects nothing.

<details><summary>What was checked</summary>

At `316d8b6`: the build succeeded with `sorry` as the only warning; 1 name the README gives in code font as this roadmap's own is not declared in Suggested.lean; every supplier comes earlier in the merge order; 5 automatic checks flagged something.

Automatic checks set aside as false positives: the check that every backticked name of the roadmap's own is declared in the Lean file flagged a Mathlib lemma on finite substitution sums whose name ends in a prime, which the file pins by `#check` and which elaborates; the check for a section header with no declaration under it flagged the header of the closing block of `#check` pins, which is what that header introduces.

**Not verified.**

- Stanley, *Enumerative Combinatorics* Vol. 2, 2nd ed. (15 locators, among them the sampled 5.2 and 7.2): not open; no legal copy looked for beyond the sources service's cache.
- Goulden–Jackson, *Combinatorial Enumeration* (sampled 1.1–1.3, 2.2, 4.1, 4.4, 6.2): a book, no legal copy.
- Graham–Knuth–Patashnik, *Concrete Mathematics* (sampled 7.1; also 5.1): a book, no legal copy.
- Sambale, journal version (sampled 1.1–1.3, 3.2, 6.2): paywalled; the statements were read in arXiv v7, whose numbering differs in part (see the question above), and the journal's numbers and pages were not checked.
- Good 1960 (sampled 6.2): paywalled; Kauers–Paule Theorem 2.9 (sampled 3.3) and Lando Theorem 5.10 (sampled 2.3): books, no legal copy.
- Printed pages of the journal version of Gessel (2016) and of the printed Stanley EC1: only the arXiv and the author's versions were read; theorem and equation numbers agree.
- The statement that lean-COMB at commit 8341dcc proves most of the roadmap: the repository was not opened.

</details>

<!-- tauceti-roadmap-prreview {"agent": "claude", "head": "316d8b6e39bf499abfe83b85c0d884833f681441", "job": "PRREVIEW-FormalLagrangeInversion~1", "mode": "full", "model": "fable", "verdict": "accepted", "worker": "chris-p2"} -->
