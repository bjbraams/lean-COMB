🤖 AI review (claude, fable) of a96f487c1e709a8f3fa7b27e5e80943a09952ade

Verdict: CHANGES NEEDED

Reviewed head: a96f487c1e709a8f3fa7b27e5e80943a09952ade

Roadmap folder: `TauCetiRoadmap/StirlingLahAndBellNumbers/`

**Summary.** Changes are needed, for one reason: the number of cycles of a permutation (fixed points counted), its invariance lemmas and the sign formula of 3.1 are already in the pinned Tau Ceti as `TauCeti.orbitCount`, the realisation of BelyiMaps 0.5 on main, and the roadmap defines and states them again without citing either. Every identity, Check and negative control was recomputed and none is false; `Suggested.lean` elaborates with `sorry` as its only warning. There are three small corrections and four format notes, none blocking. None of the six cited books could be read from a legal place, so no source locator was checked against its text; that, and the textbook scope, are left to the human reviewers.

## Findings

1. **F01** (P2) The number of cycles of 3.1, its API and the sign formula are already in the pinned Tau Ceti as `TauCeti.orbitCount` (BelyiMaps 0.5), and are defined and stated again here without a citation

   An implementer of 3.1 would build a second definition of the same number, with a second copy of five lemmas, beside the one the library and a roadmap on main already have; and a reader of 3.1 is told the opposite of the facts ("the statement for `numCycles` is owned here as API", README line 282; "Layer 3 uses Layer 1 … and Mathlib", line 350).

   At the pinned Tau Ceti (2fd255d), `TauCeti/GroupTheory/Perm/OrbitCount/Basic.lean` declares `TauCeti.orbitCount σ`, the number of classes of `Equiv.Perm.SameCycle σ`, and proves `Equiv.Perm.orbitCount_eq_card_parts_partition` (`orbitCount σ = σ.partition.parts.card`, which is word for word the body of `Equiv.Perm.numCycles`), `TauCeti.orbitCount_one`, `TauCeti.orbitCount_conj`, `Equiv.Perm.orbitCount_le_card`, `Equiv.orbitCount_permCongr` and `Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount` (`sign σ = (-1)^(card α - orbitCount σ)`). These are `numCycles_one`, `numCycles_conj`, `numCycles_le_card`, `numCycles_permCongr` (the lemma `Suggested.lean` proves) and `sign_eq_neg_one_pow_numCycles`. BelyiMaps on main, 0.5 "Cycle data", states the cycle count with fixed points and the sign identity and names these declarations on its `*Tau Ceti:*` line. The README mentions neither `orbitCount` nor BelyiMaps.

   The smallest change: in 3.1 cite BelyiMaps 0.5 and the Tau Ceti declarations for the definition, the identity, conjugation, the bound, relabelling and the sign (a `### From Tau Ceti` entry and a line under "Consumed, not restated"), drop `Equiv.Perm.numCycles` and those five statements from `Suggested.lean`, and state the count, which nobody has, on the library's carrier. This elaborates at the pins with `import TauCeti.GroupTheory.Perm.OrbitCount.Basic`:

   ```lean
   theorem card_orbitCount_eq_stirlingFirst {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) :
       Nat.card {σ : Equiv.Perm α // TauCeti.orbitCount σ = k} =
         Nat.stirlingFirst (Fintype.card α) k := by
     sorry
   ```

   The route of the count then transports along `Fintype.equivFin` by `Equiv.orbitCount_permCongr`; the Checks of 3.1 stand as they are. The pull request's "Ownership" paragraph needs the same sentence.

## Small corrections (non-blocking)

1. **C01** The description calls ExponentialFormulaAndLabelledStructures an open pull request that must merge first; it is on main

   The description lists it under "Open PRs" ("ExponentialFormulaAndLabelledStructures (#3561, checked at head 6386894)"), has the line "depends on: #3561", and the generated `depends-on` block repeats it. Main now carries that roadmap, with the sections 1.1, 2.1, 2.2 and 2.3 as the README cites them (I resolved each). The text that would be right: list it under "On main" with the two other suppliers and drop the dependency; the `depends-on` block then has nothing to list.

2. **C02** Eleven statements of `Suggested.lean` hold by `rfl` or one `simp`, so they ask an implementer for nothing

   On a copy of the file, `rfl` or `simp` with the definition unfolded closes `signedStirlingFirst_zero`, `signedStirlingFirst_zero_succ`, `signedStirlingFirst_succ_zero`, `signedStirlingFirst_eq_zero_of_lt`, `Nat.lah_zero`, `Nat.lah_zero_succ`, `Nat.lah_succ_zero`, `Nat.lah_succ_succ` (the four defining equations of `Nat.lah` are its equation lemmas), and `Equiv.Perm.numCycles_eq_card_cycleType_add`, `numCycles_one`, `numCycles_conj` (these three leave with R01 or become one-line consequences of `Equiv.Perm.orbitCount_eq_card_parts_partition`). The other 38 admitted statements stay open under the same probe. If the boundary values are kept as sanity checks of the definitions, say so in their docstrings; otherwise the README items of 1.1 and 6.1 already carry them and the Lean copies can go.

3. **C03** The Summary lists the expansion of powers in rising factorials among the results proved, but it is stated nowhere in `Suggested.lean`

   The Summary (line 12) gives `Xⁿ = ∑ₖ (-1)^(n-k) S(n, k) X^(k↑)` over every ring beside the falling form; 1.3 then calls it a prose corollary, and "Scope and ownership" says the Lean file "is not an exhaustive acceptance test". A reader matching the Summary to the Lean file finds one of its statements missing. It is statable at the pins in four lines (this elaborates):

   ```lean
   theorem X_pow_eq_sum_stirlingSecond_mul_ascPochhammer {R : Type*} [Ring R] (n : ℕ) :
       (Polynomial.X ^ n : Polynomial R) = ∑ k ∈ Finset.range (n + 1),
         ((-1) ^ (n - k) * (Nat.stirlingSecond n k : Polynomial R)) * ascPochhammer R k := by
     sorry
   ```

   Either state it, or take it out of the Summary's list and leave it with the corollaries of 1.3. The sentence about the acceptance test would then read that the file states every headline of the Summary.

## Format notes (non-blocking)

1. **N01** `Suggested.lean` opens with `module` and 24 `public import Mathlib.<submodule>` lines; the house form is the single line `import Mathlib` followed by the `TauCeti.*` modules used. `TauCeti.NumberTheory.Padics.MahlerBasis.Polynomial` and `TauCeti.Probability.Distributions.Poisson.Basic` are imported only for a `#check`.

2. **N02** The last section of `Suggested.lean` ("Supplier contracts: declarations named in the README") holds some eighty `#check` lines and no declaration: it is a catalogue of names, which the README's supplier contracts already are.

3. **N03** The counting forms after 3.1 (`∑_σ y^(numCycles σ) = y^(n↑)`) are derived from 1.2, which the `*Needs:*` line of 3.1 does not list (it lists 1.1 only).

4. **N04** The README names its first supplier only as "the roadmap on the exponential formula and labelled structures"; now that it is on main it can be cited by name and link, as the other two suppliers are.

## Questions for the author

- GKP's table of generating functions for special numbers: is it Table 351 on p. 351 rather than "Table 352 … p. 352" (4.1, 4.2, 4.3, References)? I recall 351 but had no legal copy to check.
- Stanley's Proposition 1.4.4 with (1.37) is cited here at p. 33 (4.5) and by ClassicalArithmeticCompletion 2.39 on main at p. 40. Are these the printed second edition and the author's online version? If so, would you say in References which pagination the page numbers follow? I could not open either.

## For the human reviewers

- **Not tested.** GKP has the largest share of the locators (16 of 48); neither its text nor its table of contents was read, and no other cited book was either, so wording and arrangement were compared with no source.
- **Scope.** All six sources are textbooks (README, References); the headline theorems are classical identities of the Stirling, Bell and Lah numbers, and the README names no research article that uses them.
- **Licence.** The README ("Prior formalization") says the author's lean-COMB (Apache-2.0, commit 8341dcc) proves most targets and lists declarations there with the names used in `Suggested.lean` (`coeff_ascPochhammer`, `X_pow_eq_sum_stirlingSecond_mul_descPochhammer`, …); the repository was not opened.
- **Pin.** The description says Tau Ceti after the pin already has `Nat.lah` with most of 6.1, the evaluated form of 1.3, the Lah expansions over every ring and the Eulerian numbers; at the pin none exists, so these become citations at the next pin bump.

<details><summary>What was checked</summary>

At `a96f487`: the build succeeded with `sorry` as the only warning; every name the README gives in code font as this roadmap's own is declared in Suggested.lean; every supplier comes earlier in the merge order; 4 automatic checks flagged something.

Automatic checks set aside as false positives: the list of 23 Lean names "found nowhere" in the pinned libraries consists of this roadmap's own declarations (`Nat.lah`, `Equiv.Perm.numCycles` and their lemmas), which `Suggested.lean` declares.

**Not verified.**

- [GKP] Graham–Knuth–Patashnik, all 16 locators (1.2, 1.3, 1.4, 2.1, 2.2, 3.1, 3.2, 4.1, 4.2, 4.3, 4.5, 6.1): no legal copy found by the sources service.
- [St] Stanley, EC1, all 11 locators (1.2, 1.3, 1.4, 3.1, 3.2, 4.3, 4.4, 4.5): the service found no legal copy and did not accept the author's page from the URL alone.
- [Ch] Charalambides, all 9 locators (1.1, 4.2, 4.4, 6.1, 6.3, 6.4): no legal copy found.
- [Co] Comtet, all 7 locators (4.1, 4.3, 4.4, 5.1, 5.2, 5.3, 6.3), including the exercise cited for Touchard's congruence for prime powers: resolves only to a paywalled page.
- [MS] Mansour–Schork, both locators (5.2): publisher page in no licence class.
- [Ai] Aigner, all 3 locators (6.1, 6.2, 6.3): no legal copy found.
- So for each target of the sample (1.1, 1.2, 1.4, 2.2, 3.1, 3.2, 4.1, 4.2, 4.4, 4.5, 5.1, 5.2, 5.3, 6.2, 6.3) the mathematics was recomputed, and the theorem number, page and hypotheses in the source were not checked.
- The description's statements about Tau Ceti after the pin, lean-COMB and atlas-lean: not opened.

</details>

<!-- tauceti-roadmap-prreview {"agent": "claude", "head": "a96f487c1e709a8f3fa7b27e5e80943a09952ade", "job": "PRREVIEW-StirlingLahAndBellNumbers~1", "mode": "full", "model": "fable", "verdict": "needs_changes", "worker": "chris-x55"} -->
