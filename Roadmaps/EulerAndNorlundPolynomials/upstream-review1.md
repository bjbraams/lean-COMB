🤖 AI review (claude, fable) of a5f2344b9a8177ad6b860213891968fa2bc0fa87

Verdict: CHANGES NEEDED

Reviewed head: a5f2344b9a8177ad6b860213891968fa2bc0fa87

Roadmap folder: `TauCetiRoadmap/EulerAndNorlundPolynomials/`

**Summary.** Needs changes, for two points. Every identity, definition and Check of Layers 1–7 was recomputed and holds, and all 40 DLMF equation locators agree with the text; but the Dirichlet beta evaluation, which the overview, the title of Layer 4 and the scope list name as a result of the roadmap, is statable at the pins and is not in `Suggested.lean`, and the proof route for the closed form `B_n^{(n+1)}(x) = (x − 1) ⋯ (x − n)` does not prove it as written. There are also two small corrections and four format notes, none blocking. For the human reviewers: Roman and Comtet could not be read, and the scope and the licence of one prior formalization are theirs to judge.

## Findings

1. **F01** (P2) The Dirichlet beta evaluation is a headline of the roadmap, is statable at the pins, and is absent from `Suggested.lean`

   The overview lists, with its hypotheses, "for `n ≥ 1`, the Dirichlet beta values `∑_{k≥0} (−1)^k/(2k+1)^{2n+1} = (−1)ⁿ E_{2n} π^{2n+1}/(4^{n+1} (2n)!)`"; Layer 4 is named after it, and the scope section lists "the Euler-number form of the Dirichlet beta values" as owned. In `Suggested.lean` Layer 4 states only 4.1 and 4.3, and the README's paragraph on the Lean file (line 48) says the file "is not an exhaustive acceptance test: the other headlines are targets of the same standing". An implementer who closes every `sorry` has then not been asked for the one result of Layer 4 that a reader would look for by name; the growth theorem 4.3 is stated although its route passes through this very evaluation.

   It is statable: appended to the file, the following elaborates at the pins with `sorry` as the only warning.

   ```lean
   theorem hasSum_neg_one_pow_div_odd_pow_eq_eulerNumber {n : ℕ} (hn : n ≠ 0) :
       HasSum (fun k : ℕ => (-1 : ℝ) ^ k / (2 * k + 1) ^ (2 * n + 1))
         ((-1) ^ n * eulerNumber (2 * n) * π ^ (2 * n + 1) / (4 ^ (n + 1) * (2 * n)!)) := by
     sorry
   ```

   Values: `n = 1` gives `π³/32 = 0.968946…`, `n = 2` gives `5π⁵/1536 = 0.996157…`, both equal to the series to 12 digits. The smallest change is to state it in Layer 4 of the Lean file, give it its name in 4.2, and reword line 48 accordingly. The same applies, with less weight, to the harmonic-number value of 5.3, which the overview also names ("at `n + 1` … harmonic numbers"): `harmonic n = (-1) ^ (n - 1) / (n - 1)! * (higherOrderBernoulli ℚ ((n + 1 : ℕ) : ℚ) (n - 1)).eval 0` for `n ≠ 0` elaborates as well (checked for `n ≤ 8`).

2. **F02** (P2) Neither route given for the closed form `B_n^{(n+1)}(x) = (x − 1) ⋯ (x − n)` proves it

   In the proof route of 5.2 (lines 588–590): "The closed form is the recurrence with `a = n + 1` read downwards, or the difference equation of `(x − 1)_n` together with the complementary argument". An implementer who follows either sentence is stuck.

   First route. The recurrence `a B_n^{(a+1)} = (a − n) B_n^{(a)} + n(x − a) B_{n−1}^{(a)}` at `a = n + 1` reads `(n + 1) B_n^{(n+2)} = B_n^{(n+1)} + n(x − n − 1) B_{n−1}^{(n+1)}`, which relates three polynomials none of which the induction knows. The step that works is `a = n`, where the coefficient `a − n` vanishes: `n B_n^{(n+1)}(x) = n (x − n) B_{n−1}^{(n)}(x)`, and `n` is invertible in a `ℚ`-algebra. At `n = 2`: `2 B_2^{(3)} = 2(x − 2)(x − 1)`.

   Second route. The difference equation determines `B_n^{(n+1)}` up to a constant, and the complementary argument `p(−x) = (−1)ⁿ p(x + n + 1)` fixes that constant only for odd `n`. At `n = 2`, `q(x) = (x − 1)(x − 2) + 1` satisfies both: `q(x + 1) − q(x) = 2(x − 1) = 2 B_1^{(2)}(x)` and `q(−x) = (x + 1)(x + 2) + 1 = q(x + 3)`; yet `B_2^{(3)}(x) = (x − 1)(x − 2)`.

   The smallest change: write "the recurrence at `a = n`, where it reads `n B_n^{(n+1)} = n(x − n) B_{n−1}^{(n)}`, and induction on `n`", and either drop the second alternative or add the value that fixes the constant for even `n`.

## Small corrections (non-blocking)

1. **C01** The description lists ExponentialFormulaAndLabelledStructures as an open pull request and a dependency; it is on main

   The description's supplier list has, under "Open PRs", "ExponentialFormulaAndLabelledStructures (#3561, checked at head 6386894)" and the line "depends on: #3561". That roadmap is on the base branch of this pull request (its folder is there, and its §2.2 states `k! ∑ₙ S(n, k) Xⁿ/n! = (eˣ − 1)^k` over `ℚ`, as the supplier contract says). The right text moves it to the list "On main" and drops the dependency line; the two remaining dependencies, FormalLagrangeInversion and StirlingLahAndBellNumbers, are correctly open.

2. **C02** `Eₙ(0)` is stated for all `n ≥ 0` with a locator that prints `n > 0`

   In 3.2 (line 371) the value `Eₙ(0) = −2(2^{n+1} − 1) B_{n+1}/(n+1)` is given "for all `n ≥ 0` (DLMF 24.4.26, p. 590)". DLMF 24.4.26 is printed for `n > 0`. The case `n = 0` is true with `B₁ = −1/2` (`1 = −2 · 1 · (−1/2)`), so the statement stands; say that the source prints `n > 0` and that `n = 0` holds as `1 = 1`, as 1.1 does for 24.5.2 and the neighbouring bullet does for 24.4.31.

## Format notes (non-blocking)

1. **N01** `Suggested.lean` opens with `module` and thirteen `public import Mathlib.<…>` lines; the house form is the single line `import Mathlib` followed by the Tau Ceti modules used.

2. **N02** The section comment `## Supplier contracts` at the end of `Suggested.lean` has only `#check` lines under it; a plain comment would do.

3. **N03** `bernoulliFun_ratCast` and `bernoulli_eval_inv_two` are proved in `Suggested.lean`. The file states targets; two helper lemmas with proofs would sit more naturally in the README's route of 3.1–3.2 alone. The author's choice.

4. **N04** In 5.3 the two Stirling-number bullets (negative integer order, order `n`) are read under "Throughout, `K` is a commutative `ℚ`-algebra", while the Lean statements are over `ℚ`. They agree through the specialization theorem; "over `ℚ`" in the two bullets would make the prose match. In the Checks of 5.2, "Order `1` holds … with symbolic `a`" has no symbolic `a`.

## For the human reviewers

- **Scope.** The README's sources are a handbook chapter (DLMF 24) and two monographs (Roman 1984, Comtet 1974); it names no research article, and its "Downstream consumers" section says no roadmap on main consumes it.
- **Licence.** The README's "Prior formalization" section lists lean-DLMF, by the author of the pull request, with no licence stated; several `Suggested.lean` names coincide with names it lists (for example `bernoulli_eq_sum_stirlingSecond`, `sum_stirlingFirst_mul_bernoulli`). The repositories were not opened.
- **Not tested.** Roman's text could not be read: Layers 5 and 6 carry 22 locators into its §4.2.2 and §4.2.3, and neither their wording nor their arrangement was compared with it.

<details><summary>What was checked</summary>

At `a5f2344`: the build succeeded with `sorry` as the only warning; every name the README gives in code font as this roadmap's own is declared in Suggested.lean; every supplier comes earlier in the merge order; 4 automatic checks flagged something.

**Not verified.**

- Roman, *The Umbral Calculus*, §4.2.2–4.2.3, pp. 93–106 (22 locators, among them (4.2.4), (4.2.6), (4.2.7), (4.2.11) and the Stirling formulas of p. 99): no legal copy found; the sources service found none and the publisher's page is paywalled.
- Comtet, *Advanced Combinatorics*, §1.14 p. 48, Exercise 1.37 p. 89, Exercise 5.4 p. 220, Exercise 5.18 pp. 227–228 (5 locators): resolves only to a paywalled page.
- The printed page numbers of the NIST Handbook (pp. 588–597): the equations were read in the online DLMF, which carries the same numbering and no page numbers.

</details>

<!-- tauceti-roadmap-prreview {"agent": "claude", "head": "a5f2344b9a8177ad6b860213891968fa2bc0fa87", "job": "PRREVIEW-EulerAndNorlundPolynomials~1", "mode": "full", "model": "fable", "verdict": "needs_changes", "worker": "chris-x55"} -->
