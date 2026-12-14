🤖 AI review (claude, fable) of 3b00eb62918855a3e444a6332d9ecabe3a99aa11

Verdict: APPROVE

Reviewed head: 3b00eb62918855a3e444a6332d9ecabe3a99aa11

Roadmap folder: `TauCetiRoadmap/FiniteOperatorCalculus/`

**Summary.** Accepted: no statement, Check or route was found false, and every cross-roadmap citation and library name resolves. Each theorem was instantiated at its degenerate cases (zero ring, `ℚ × ℚ`, `n = 0, 1, 2`, `φ′(0) = 0`, `z = 0`) and the Checks recomputed by hand. There are three small corrections and five format notes, none blocking. None of the five cited texts could be read from a legal place, so no source locator was verified; that and the declared overlap of names with the author's own formalisation are left to the human reviewers.

## Small corrections (non-blocking)

1. **C01** The summary says the map from the Riordan group to Sheffer sequences is injective, but `Suggested.lean` states only the product law and the image

   The fifth bullet of the Summary calls `(d, h) ↦ d(t) e^{x h(t)}` "an injective homomorphism onto the Sheffer sequences". The Lean file has `RiordanGroup.toSheffer_mul`, `toSheffer_one` and `range_toSheffer`; injectivity appears only as a prose corollary of 6.3, and the third prose corollary there (the group structure transported along `toSheffer`) rests on it. So one clause of a headline is outside the acceptance test.

   It is statable at the pins: on a scratch copy of the file,
   `theorem toSheffer_injective : Function.Injective (RiordanGroup.toSheffer : RiordanGroup A → ℕ → A[X])`
   elaborates with no further hypothesis. Adding it (with the route already given in 6.3) would close the gap; alternatively the Summary could say "homomorphism onto" and leave injectivity to the layer.

2. **C02** Thirteen declarations of `Suggested.lean` are already proved, and the README says the file "is not an exhaustive acceptance test"

   The eight "proved API" lemmas (`mem_shiftInvariant`, `eq_zero_of_eval_natCast_eq_zero`, `mk_shefferPoly`, `shefferPoly_one_X`, `shefferPoly_X_mul`, `umbralLinearMap_monomial`, `umbralComp_assoc`, `RiordanGroup.toSheffer_one`) close in a few lines from Mathlib, and the five "proved corollaries" are a few lines from other admitted targets. As targets they ask an implementer for nothing, and the five corollaries will read as proved while depending on `sorry`. The file is meant to hold the headline theorems the finished roadmap is tested against; the sentence in *Scope and ownership* (line 906–908) describes it as something else.

   They are clearly labelled, so no statement is wrong. The smallest repair would be one of: keep them and say in the module docstring that they are sanity checks of the definitions, not targets; or move the eight API facts to the README as API bullets (where they already are) and drop them from the Lean file. The sentence in *Scope* would then read that the file states the headlines, and the prose corollaries are README targets.

3. **C03** The tree-function coefficient formula in 5.4 is quoted without `n ≥ 1`

   The first prose corollary of 5.4 (line 705–706) writes `[tⁿ] e^{aT} = a (a + n)ⁿ⁻¹/n!` with no range for `n`. FormalLagrangeInversion 7.2, which owns it, states it for `n ≥ 1`; at `n = 0` the right side is `a · a⁻¹`, which is not defined for `a = −x/z`. For `n ≥ 1` the substitution gives `(−z)ⁿ (−x/z)(−x/z + n)ⁿ⁻¹ = x (x − nz)ⁿ⁻¹`, as claimed. Add "for `n ≥ 1`"; `A₀ = 1` is the constant term.

## Format notes (non-blocking)

1. **N01** `Suggested.lean` opens with `module` and sixteen `public import` lines

   The house form is the single line `import Mathlib` followed by the individual `TauCeti.*` modules. Replace the thirteen `Mathlib.<submodule>` imports by `import Mathlib` (the three Tau Ceti imports stay).

2. **N02** Fifty-five Checks end in "(script)"

   The script is not in the folder, so the word tells a reader nothing they can act on, and it is process narrative. Drop it, or say what was computed ("recomputed in exact arithmetic for `n ≤ 6`").

3. **N03** `IsDeltaOperator` and `IsBasicSequence` elaborate over any commutative ring

   Their bodies do not mention `[Algebra ℚ A]`, so the elaborated types have only `[CommRing A]`, while 3.1 and 3.2 present them over a `ℚ`-algebra. No statement changes (every theorem about them carries the instance); declaring them with `{R : Type*} [CommRing R]`, as `IsBinomialType` and `IsAppell` are, would make the Lean and the prose agree.

4. **N04** In the Summary, Abel's identity writes the `k = 0` term as `x(x − kz)ᵏ⁻¹`

   At `k = 0` this reads `x · x⁻¹`. Section 5.4 states the identity with `Aₖ(x; z)` and `A₀ = 1`; the Summary could do the same.

5. **N05** Three layer comments in `Suggested.lean` carry titles different from the README's

   Layer 2 ("the Sheffer polynomials of a pair of series"), Layer 3 (adds "and binomial type") and Layer 5 (omits the Pincherle derivative) differ from the README headings. Use the README's titles.

## For the human reviewers

- **Not tested.** Rota–Kahaner–Odlyzko (1973) has 33 of the 69 locators; neither it nor the other four sources could be read, so wording and arrangement were not compared with any source text.
- **Licence.** The README (*Prior formalization*) says the author's lean-COMB (Apache-2.0) proves most of the roadmap; several `Suggested.lean` names coincide with names it lists (for example `isBasicSequence_descPochhammer`, `umbralComp_shefferPoly`, `IsBasicSequence.eq_sum_connection`).
- **Suppliers in open pull requests.** Three suppliers (BellPolynomialsAndRiordanArrays, FormalLagrangeInversion, StirlingLahAndBellNumbers) are new roadmaps still in open pull requests by the same author; this one cannot merge before the first two.

<details><summary>What was checked</summary>

At `3b00eb6`: the build succeeded with `sorry` as the only warning; every name the README gives in code font as this roadmap's own is declared in Suggested.lean; every supplier comes earlier in the merge order; 4 automatic checks flagged something.

Automatic checks set aside as false positives: the section comment "Supplier declarations named in the README" was flagged as having no declaration under it, but it heads the block of `#check` lines that pin library declarations, which is allowed.

**Not verified.**

- Rota–Kahaner–Odlyzko 1973: the publisher's host is treated as paywalled by the sources service and a co-author's page failed on a certificate error; all 33 locators unread.
- Roman 1984, Kung–Rota–Yan 2009, Shapiro et al. 2022, Comtet 1974: books with no legal open copy found; all locators unread. This covers every target of the seeded sample (1.1–1.3, 2.3, 3.1, 3.3, 3.4, 5.1, 5.2, 5.4, 6.1–6.5): their mathematics was checked, their locators were not.
- lean-COMB at commit 8341dcc: the repository was not opened; the README's list of what it contains is unchecked.

</details>

<!-- tauceti-roadmap-prreview {"agent": "claude", "head": "3b00eb62918855a3e444a6332d9ecabe3a99aa11", "job": "PRREVIEW-FiniteOperatorCalculus~1", "mode": "full", "model": "fable", "verdict": "accepted", "worker": "chris-x30"} -->
