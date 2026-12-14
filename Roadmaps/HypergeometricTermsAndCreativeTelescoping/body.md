Roadmap: HypergeometricTermsAndCreativeTelescoping (Combinatorics: Hypergeometric Terms and Creative Telescoping)
This PR adds the roadmap `HypergeometricTermsAndCreativeTelescoping` (topic `math.CO`): the theory of hypergeometric terms of one and two variables and the existence, decision and certification theorems of symbolic summation. Its headlines are Gosper's theorem (over a field of characteristic `0`, a hypergeometric term with infinitely many nonzero values has a hypergeometric antidifference if and only if Gosper's equation has a polynomial solution, of degree at most an explicit bound, so the question is a finite linear system), Sister Celine's and Zeilberger's theorems (every proper hypergeometric term has a nonzero `k`-free annihilator and a telescoper), a specialization theorem tying the rational telescoping identity to the values off an algebraic curve, the recurrence of a definite sum, and the Wilf–Zeilberger certification theorem in symmetric, unconditional and one-sided forms with the companion identity.

The organization follows the structure of the subject, not any one text. The content is drawn from Petkovšek–Wilf–Zeilberger (*A = B*, Chs. 4–7: proper terms and Sister Celine, Gosper's algorithm and the Gosper–Petkovšek form, Zeilberger's theorem, WZ pairs) and Kauers–Paule (*The Concrete Tetrahedron*, Ch. 5: hypergeometric terms, closure properties, similarity, solution spaces of first-order recurrences, bivariate terms). Headlines that restate a source result cite it with its printed page; adaptations (the definition at every `k` with characteristic `0`, the bivariate definition in cleared form with reduced representations, the dimension of first-order solution spaces, the pointwise soundness statement, the explicit bounds of the counting proof of Sister Celine's theorem, the specialization theorem, the one-sided WZ form) carry proof routes. Locators were checked against the printed books.

There are six layers:
1. Hypergeometric terms: eventual behaviour, dichotomy, uniqueness of the shift quotient, closure, similarity, standard terms, first-order recurrence spaces.
2. Shifts of polynomials, Gosper and Gosper–Petkovšek forms: existence (over every field), divisibility, uniqueness.
3. Gosper's algorithm: Gosper-summability, rationality of antidifferences, Gosper's equation, soundness and completeness, degree bounds, the decision theorem.
4. Rational functions of two variables, bivariate and proper hypergeometric terms, factorial and shift ratios.
5. Sister Celine's theorem, telescopers, Zeilberger's theorem, specialization to values, recurrences of definite sums.
6. WZ pairs, the certification theorem and the companion identity. Its definition and theorems use no other layer; only its remarks refer to Layer 5.

**Roadmaps on main named in the README.**

- [SpecialFunctionsHypergeometric](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/SpecialFunctionsHypergeometric) 4.2 (the only supplier contract): the Chu–Vandermonde sum, of which the closed form in the Vandermonde Check of 5.5 is a case (no route uses it).
- [SpecialFunctionsGeneralizedHypergeometric](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/SpecialFunctionsGeneralizedHypergeometric) 4.3–4.5, 5.1 and 6.4: a border and potential consumer, not a supplier. It proves named terminating sums and transformations by WZ pairs and by recurrences of Zeilberger type, and Watson's and Whipple's sums by WZ pairs in a parameter, carrying out those steps itself; this roadmap owns the general theorems behind them (5.4, 5.5, 6.2) and none of the named sums.
- [ClassicalArithmeticCompletion](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/ClassicalArithmeticCompletion) 2.59 is named in Scope as the owner of rational generating functions of constant-coefficient recurrences; nothing is consumed.

Mathlib only otherwise (polynomials, `nextCoeff`, coprimality and relative primality, resultants, `ascPochhammer`, `fwdDiff`, fraction fields, `finsum`, `SummationFilter.symmetricIcc`); no Tau Ceti declaration is used.

Open PRs: none consumed. #4334 (HadamardProductsAndDFiniteSeries) is a neighbour, not a supplier: the README names it in Scope as the owner of P-recursive sequences (its 5.1), and its own Scope leaves hypergeometric terms and the Gosper, Zeilberger and WZ theory out.

**Counts.** 50 Lean-named theorems: 45 targets (headlines and the API lemmas the README names), all admitted (45 `sorry`), and 5 proved API lemmas (`RatFunc₂.polyShift_injective`, which makes the shift of rational functions well defined, and `gosperOp_apply`, `isHypergeometricTerm_pow`, `isHypergeometricTerm_factorial`, `isHypergeometricTerm_ascPochhammer_eval`, which hold by unfolding a definition); 21 owned definitions, no local copies.

**Compilation.** `Suggested.lean` compiles at the roadmap-submission pins, Mathlib `1b1ccf4` (2026-11-02) and Tau Ceti `2fd255d` (2026-11-04), with `autoImplicit false` and only `sorry` warnings. It imports `Mathlib` and no Tau Ceti module. Compilation checks that the interfaces elaborate; it does not establish the admitted targets.

**Ownership.** No roadmap on main or open PR owns hypergeometric terms, Gosper's algorithm, Sister Celine's or Zeilberger's theorem or WZ pairs (searched main and the open PRs for Gosper, Zeilberger, telescoping, WZ, Wilf, holonomic, P-recursive). The special-function roadmaps own the named sums, and #4334 owns P-recursive sequences in general. Zeilberger's algorithm, Petkovšek's Hyper, the multivariate and `q`-analogues and the further WZ spinoffs are listed beyond the roadmap.

**Prior formalization.** My project [lean-COMB](https://github.com/bjbraams/lean-COMB) (Apache 2.0), at commit 8341dcc, proves without `sorry` the core of Layers 3–6 (`COMB/Hypergeometric/`: Gosper, ProperHypergeometric, ShiftRatio, ShiftInvariant, SisterCeline, Telescoper, Zeilberger, WilfZeilberger). The roadmap is written to the mathematics, not to that code: it adds the characteristic-`0` definition, Gosper-summability with an iff and the decision theorem, uniqueness of the Gosper–Petkovšek form, bivariate terms of functions, the specialization theorem, the one-sided WZ form and the companion identity.

**Related Tau Ceti work after the pin.** Later Tau Ceti revisions contain the Chu–Vandermonde identity with denominators cleared, `TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer` (`TauCeti/RingTheory/Polynomial/Pochhammer.lean`), and its `₂F₁` form `TauCeti.ordinaryHypergeometric_neg_nat_one` (`TauCeti/Analysis/SpecialFunctions/Hypergeometric/ChuVandermonde.lean`). Neither is in the pinned Tau Ceti; the README does not use them. Later Tau Ceti has no Gosper, Zeilberger or WZ material.

The README is the roadmap; `Suggested.lean` gives suggested forms only.

**Review and AI assistance.** :robot: I chose the scope and the sources, and I reviewed the roadmap. Claude Opus 5.5 (Claude Code) did the following:
- surveyed Mathlib, Tau Ceti, lean-COMB and the neighbouring roadmaps;
- located the source results in local copies of the cited texts and checked the locators against the printed pages;
- drafted the README and `Suggested.lean`, which compiles against the pinned Mathlib and Tau Ceti and states every headline that has a Lean name, each with all the conclusions the README attaches to it, and proves the five API lemmas;
- checked each statement at small cases (characteristic `5` controls, indicator sequences, `P = 0`, `z = 0`, junk values at `x / 0`) and recomputed every number in the Checks with sympy.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
