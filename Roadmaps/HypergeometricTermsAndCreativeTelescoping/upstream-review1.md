🤖 AI review (claude, fable) of 008fa3a3e1cfe313030a35bdc40923d6ab058ebb

Verdict: APPROVE

Reviewed head: 008fa3a3e1cfe313030a35bdc40923d6ab058ebb

Roadmap folder: `TauCetiRoadmap/HypergeometricTermsAndCreativeTelescoping/`

**Summary.** Accepted: every theorem, definition and Check was recomputed and none is false, vacuous or unowned; the Lean file elaborates at the pins and states all three headline groups (Gosper, Sister Celine–Zeilberger with specialization, Wilf–Zeilberger). There are four small corrections (one about what "realizes the data" excludes, one about four statements that close in one tactic) and two format notes, none blocking. Neither cited book could be read legally, so no locator was checked against its text and the wording and arrangement were not compared with the sources: that is left to the human reviewers.

## Small corrections (non-blocking)

1. **C01** Every function that realizes the data of `(n + k)!` vanishes where `n + k ≥ 0`, so "realizes" excludes the classical term; no Check says so

   A reader of 4.3 ("A function `F : ℕ → ℤ → K` realizes the data when …", line 571) will expect the usual proper term to realize its own data, and will then try to apply 5.4 to it. For numerator `(1, 1, 0)`, no denominator, `P = 1`, `z = 1`, the shift ratios are `ρ(1, 0) = ρ(0, 1) = n + k + 1`, already reduced, so the relations are `F(n, k + 1) = (n + k + 1) F(n, k)` and `F(n + 1, k) = (n + k + 1) F(n, k)` at every `(n, k) ∈ ℕ × ℤ`. At `k = −n − 1` the first gives `F(n, −n) = 0`, and then `F(n, k) = 0` for all `k ≥ −n`. The function equal to `(n + k)!` for `n + k ≥ 0` and `0` elsewhere fails the relation at `k = −n − 1` (`1 ≠ 0 · 0`). By contrast `(n + k)!/(n! k!)` extended by zero does realize its data (the `1/k!` forces the zero at `k = −1`), as the binomial Check shows for `C(n, k)`.

   Nothing stated is false; the definition is narrower than its name suggests whenever a numerator factorial has a boundary that no denominator factorial cancels. A negative-control Check in 4.3 with this computation, and one clause saying that for such terms the value identity of 5.5 is supplied directly (as that section already allows), would tell the reader where the boundary is.

2. **C02** Four admitted statements of `Suggested.lean` close in one tactic and ask an implementer for nothing

   On a scratch copy elaborated at the pins: `gosperOp_apply` closes by `simp [gosperOp, taylor_apply]`; `isHypergeometricTerm_pow` by `exact ⟨1, C z, one_ne_zero, fun k => by simp [pow_succ, mul_comm]⟩`; `isHypergeometricTerm_factorial` by `exact ⟨1, X + 1, one_ne_zero, fun k => by simp [Nat.factorial_succ]⟩`; `isHypergeometricTerm_ascPochhammer_eval` by the same shape with `ascPochhammer_succ_eval`. (`RatFunc₂.shift_zero_zero` and `factorialRatio_ne_zero` did not close under one `simp`.) If these four are kept as sanity checks of `gosperOp` and `IsHypergeometricTerm`, the docstring would say so; otherwise they stay in the README as the API bullets of 1.3 and 3.3 and leave the Lean file.

3. **C03** The `*Needs:*` lines of 6.1 and 6.2 put Layer 6 behind Layer 5, but its definition and theorems use none of it

   6.1 lists "5.3, 5.4" (line 722), 6.2 lists "5.5" (line 743), the layer's Dependencies say "Layer 5", and the guide says "Layer 6 uses 5". `IsWZPair` is a definition on functions into an additive commutative group; the symmetric, unconditional and one-sided forms and the companion identity are proved by telescoping and uniqueness of limits in a Hausdorff topological additive group (I checked each route: the partial sums telescope to `G(n, N + 1) − G(n, −N)`, to `G(n, N) − G(n, 0)`, and to `g(k) − g(−L)`). Only the remark after the definition in 6.1 and the sentence "this is the case `J = 1` of 5.5" use Layer 5. An implementer reading the lines would wait for Zeilberger's theorem before starting on WZ pairs. Mark the Layer 5 entries as used by those remarks only, as 5.5 already does for its own paragraph ("for the paragraph after the theorem").

4. **C04** The scope paragraph and the module docstring call the unstated one-step corollaries "the other headlines"

   "… the other headlines are targets of the same standing, stated in prose" (Scope and ownership, line 808; the same phrase in the module docstring of `Suggested.lean`, lines 26–28). Every headline of the Summary is stated in the Lean file; what is left in prose is the list the docstring then gives (scalar multiples and quotients, invariance under eventual equality, the resultant form, the additive group of WZ pairs, and so on), each one step from a stated declaration. As written, a reader concludes that some deep result is missing from the acceptance test. "The other targets" would be accurate.

## Format notes (non-blocking)

1. **N01** `Suggested.lean` opens with `module` and sixteen `public import Mathlib.<submodule>` lines

   The house form is the single line `import Mathlib` (then `TauCeti.*` modules, of which none is needed here). The file elaborates as it stands.

2. **N02** "P-recursive sequences in general" are listed as not owned without an owner

   Scope and ownership, line 836. The open roadmap HadamardProductsAndDFiniteSeries defines P-recursive sequences in its 5.1 and, in its own scope section, leaves hypergeometric terms and the Gosper, Zeilberger and WZ theory to another roadmap; the two could name each other there. Nothing is consumed either way.

## For the human reviewers

- **Not tested.** Neither cited book could be read, so no page or theorem number was checked against the text, and wording and arrangement were not compared with Petkovšek–Wilf–Zeilberger (31 of 52 citations).
- **Licence.** Several `Suggested.lean` names coincide with the author's own Apache-2.0 project lean-COMB (`COMB/Hypergeometric/`), which the README's "Prior formalization" section lists, for example `exists_telescoper_of_annihilator`, `shiftRatio_add`, `IsWZPair.hasSum_symmetricIcc_eq`.
- **Scope.** The README cites two books and no primary papers (Gosper, Zeilberger, Wilf–Zeilberger); whether textbook locators suffice for these headline theorems is for you to decide.

<details><summary>What was checked</summary>

At `008fa3a`: the build succeeded with `sorry` as the only warning; every name the README gives in code font as this roadmap's own is declared in Suggested.lean; every supplier comes earlier in the merge order; 4 automatic checks flagged something.

Automatic checks set aside as false positives: the report of a section comment in `Suggested.lean` with no declaration under it — the comment heads the `#check` lines that pin the Mathlib names the README uses, which the form rules allow.

**Not verified.**

- Petkovšek–Wilf–Zeilberger, *A = B* (all 31 citations, including the sampled 2.1, 2.3, 3.2, 3.3, 4.3, 5.1, 5.2, 5.5, 6.1, 6.2): the copy on one author's university page answered HTTP 403 and no other legal copy was found; a request for the text is filed.
- Kauers–Paule, *The Concrete Tetrahedron* (all 21 citations, including the sampled 1.2, 1.3, 1.4, 4.1–4.3): the publisher's page is paywalled; cited by locator only.
- Seeded targets 4.1 and 5.4 carry no source locator (their routes are the roadmap's own); checked mathematically.

</details>

<!-- tauceti-roadmap-prreview {"agent": "claude", "head": "008fa3a3e1cfe313030a35bdc40923d6ab058ebb", "job": "PRREVIEW-HypergeometricTermsAndCreativeTelescoping~1", "mode": "full", "model": "fable", "verdict": "accepted", "worker": "chris-x29"} -->
