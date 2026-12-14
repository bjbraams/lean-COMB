<!-- independent pre-review, 2026-12-06, of ~/lean-COMB/Roadmaps/EulerAndNorlundPolynomials (README.md, Suggested.lean, metadata.toml, body.md) at the submission pins Mathlib 1b1ccf4, Tau Ceti 2fd255d -->

Verdict: CHANGES NEEDED

**Summary.** Every Lean-named statement I tested holds. I computed both sides exactly at small and
degenerate cases: Layers 1–3 for `n ≤ 12`, Layers 5–7 with a symbolic order for `n ≤ 7`, and the
Layer 4 series and asymptotics with mpmath at 50 digits. The file compiles at the pins with exactly
56 `sorry` warnings. The two API lemmas of 3.2 are really proved: `#print axioms` shows only
`propext`, `Classical.choice` and `Quot.sound`. Every DLMF, Roman and Comtet locator matches its
equation number and printed page. Changes are needed for three reasons:
- the Prior formalization section credits a closed Mathlib PR with an Appell/Sheffer framework
  that it does not contain;
- a prose route in 3.1 credits a Mathlib lemma that cannot do the step;
- one Lean-named headline in 5.3 is a one-step corollary of another headline combined with a
  result of the open StirlingLahAndBellNumbers PR.
There are also 10 small corrections and 3 format notes.

## Findings

1. **F01** (P2) The Mathlib PR #39498 is not prior art for anything in this roadmap. Remove the
   bullet (README lines 984–986).

   The README says the PR "sketches a general Appell and Sheffer framework of which 1.5 and Layers
   5–6 are instances". I read the PR through the GitHub API (head `5a4e38f`, closed 2026-08-16,
   unmerged). It adds four files, about 2,100 lines in all, under
   `Mathlib/RingTheory/HopfAlgebra/`: `BinomialType`, `DeltaOperator`, `Polynomial` and
   `UmbralOperator`. Its content is:
   - delta operators;
   - basic sequences, that is sequences of binomial type;
   - the umbral operator `Xⁿ ↦ pₙ` with the lowering property `Q pₙ₊₁ = (n+1) pₙ`, together with
     coalgebra and Hopf structure.

   The words "Appell", "Sheffer", "Bernoulli", "Euler" and "Nörlund" occur nowhere in its patch.
   Appell sequences are Sheffer sequences whose delta operator is `D` itself, so the binomial-type
   theory of the PR says nothing about them. Neither 1.5 nor Layers 5–6 is an instance of it.
   SpecialFunctionsOrthogonalPolynomialsGeneral cites the PR in its own context (README line 1263
   on main), and that citation does not carry over. The bullet also puts a PR number in the
   README.

   Fix: delete the bullet. If a pointer to umbral calculus is wanted, the Sheffer vocabulary of
   SpecialFunctionsOrthogonalPolynomialsGeneral §10.3 is already cited.

2. **F02** (P2) The route for the prose corollaries of 3.1 (DLMF 24.4.22 and 24.4.14) cites the
   wrong Mathlib lemma.

   README lines 324–327 and the module docstring (`Suggested.lean` line 32) call these "prose
   corollaries of `euler_eq_bernoulli` and Mathlib's `Polynomial.bernoulli_comp_one_add_X`". That
   lemma says `B_n(1 + x) = B_n(x) + n x^{n−1}`, and it cannot turn
   `B_{n+1}((x+1)/2) − B_{n+1}(x/2)` into `B_{n+1}(x) − 2^{n+1} B_{n+1}(x/2)`.

   The step is Raabe's formula at `m = 2`, `B_{n+1}(x) = 2ⁿ (B_{n+1}(x/2) + B_{n+1}((x+1)/2))`.
   Mathlib has it only for the real function, as `bernoulliFun_mul`. Transferring it needs
   `bernoulliFun_ratCast` together with equality of polynomials that agree at infinitely many
   points. The expansion 24.4.14 then follows from Mathlib's sum form `Polynomial.bernoulli_def`
   applied to `B_{n+1}(x)` and `B_{n+1}(x/2)`. I checked both target identities exactly for
   `n ≤ 9`.

   Fix: in the README and in the docstring, replace the lemma with "Raabe's formula at `m = 2`
   (Mathlib's `bernoulliFun_mul`, transferred by `bernoulliFun_ratCast`) and
   `Polynomial.bernoulli_def`". Add `#check @Polynomial.bernoulli_def`.

   The "shorter route" for `euler_eq_bernoulli` itself (README lines 343–345) does use
   `bernoulli_comp_one_add_X` correctly, composed with `X/2`.

3. **F03** (P2) `harmonic_eq_higherOrderBernoulli` (5.3) is a one-step corollary of
   `neg_one_pow_mul_stirlingFirst` combined with a headline of StirlingLahAndBellNumbers.

   Take `neg_one_pow_mul_stirlingFirst` at `(n + 1, 2)`:
   `(−1)^{n−1} [n + 1, 2] = n · B_{n−1}^{(n+1)}(0)`. StirlingLahAndBellNumbers §2.2
   (`Nat.stirlingFirst_succ_two`, open PR, filed text) gives `[n + 1, 2] = n! Hₙ`. Together they
   give `Hₙ = (−1)^{n−1}/(n − 1)! · B_{n−1}^{(n+1)}(0)`, which is exactly the target. I checked it
   for `n ≤ 7`.

   By ROADMAP-LESSONS ("a one-step corollary of another headline has no Lean name") the bot is
   likely to flag this. The README's own route reproves `[n + 1, 2] = n! Hₙ` through
   `Polynomial.derivative_prod`, which overlaps the open PR.

   Fix, either of:
   - demote the target to a prose corollary with this two-line route, and name
     StirlingLahAndBellNumbers §2.2 in *Needs*, in Scope and in the supplier contracts;
   - keep the Lean name, but say in Scope why it has standing (Roman, p. 100, states it as a
     result) and still route it through §2.2.

## Small corrections (non-blocking)

1. **C01** Roman's numbering is finer than "§4.2". On p. 93 the book has the heading "2.2. The
   Bernoulli Polynomials", and on p. 100 "2.3. The Euler Polynomials", both inside Chapter 4,
   §2 "Appell Sequences". The equation numbers (4.2.4)–(4.2.11) refer to Chapter 4, §2. Citing
   "Roman, §4.2.2" (pp. 93–100) and "§4.2.3" (pp. 100–106) would let a reader find the pages
   directly. The References entry already names the two subsections.

2. **C02** The generating-function locators of 5.2 and 6.2 claim more generality than the sources
   state:
   - DLMF 24.16.1–24.16.2 (p. 596) define the polynomials only for integer order `ℓ = 0, 1, 2, …`;
   - Comtet, Chapter 5, Exercise 18 (pp. 227–228) defines only the numbers `B_n^{(r)}` (`x = 0`),
     though for every complex `r`.

   Only Roman (p. 94 and p. 102) has general order and general `x`. Add "(integer order)" to the
   DLMF locator and "(numbers, `x = 0`)" to the Comtet locator, in README lines 531 and 671 and in
   the docstrings.

3. **C03** body.md line 13 writes the 2.30 identity as `(∑ Eₙ Xⁿ/n!) cos X = 1 + sin X`. In this
   roadmap `Eₙ` is the signed Euler number (README, Conventions), and with signed numbers the
   identity is false: the coefficient of `X²` is `−1/2 − 1/2 = −1`, not `0`. Write `zigzag(n)`,
   as README line 269 does.

4. **C04** The supplier contract for SpecialFunctionsOrthogonalPolynomialsGeneral §2.3 (README
   line 861) lists only the definition `IsOrthogonal`. The non-orthogonality route of 1.5 needs
   §2.3's `isOrthogonal_iff`: an orthogonal system is `c · monic μ n`, so the monic `Eₙ` equals
   `monic μ n`. Add it to the contract.

   In the same route (line 230), "the relations through `E₃` force … `β₃ = 3/4`" is inexact: `α₃`
   and `β₃` come from the top coefficients of the `E₄` relation. I recomputed the values:
   `αₙ = 1/2`, `β₁, β₂, β₃ = 1/4, 1/2, 3/4`, residual `(x − ½)E₃ − ¾E₂ − E₄ = −1/8`.

5. **C05** StirlingLahAndBellNumbers §1.2 states the falling-factorial coefficient as `s(n, k)`,
   its §1.1 definition `signedStirlingFirst`. The contract (README lines 884–886) unfolds this to
   `(−1)^{n−k} [n, k]`. Name §1.1 as the source of that form.

   That PR's Downstream consumers line says "Euler and Nörlund polynomials: values … in Checks",
   but this roadmap uses §1.2 and §1.3 in the routes of 5.3, 7.1 and 7.3. body.md line 31 says
   that roadmap "lists this roadmap among its consumers". Align the two: update the consumer line
   of #4336 in its next revision, or soften the sentence in body.md.

6. **C06** Four Lean names do not name the object they are about:
   - `Polynomial.sum_range_neg_one_pow_mul_pow`;
   - `hasSum_sin_div_odd_pow`;
   - `hasSum_cos_div_odd_pow`;
   - `neg_one_pow_mul_stirlingFirst`, in the root namespace of the file.

   They read as generic lemmas about sums or Stirling numbers. Suggested names:
   - `two_mul_sum_range_neg_one_pow_mul_pow_eq_euler`;
   - `hasSum_sin_div_odd_pow_eq_euler` and `hasSum_cos_div_odd_pow_eq_euler`;
   - `neg_one_pow_mul_stirlingFirst_eq_higherOrderBernoulli`.

7. **C07** Some routes use Mathlib lemmas without naming them. All of the following exist at
   1b1ccf4:
   - the 5.1 route uses "`log eᵗ = t`" (line 511), which is `PowerSeries.logOf_exp`
     (`Mathlib/RingTheory/PowerSeries/Log.lean:157`);
   - the 5.1 route treats `rescale (−1)` as a substitution, which is `PowerSeries.rescale_eq_subst`;
   - the naturality route of 5.3 (line 600) can use `PowerSeries.map_exp`, `PowerSeries.map_log`
     and `PowerSeries.map_subst`.

   Name them in the routes and *Needs* lines, and add `#check`s.

8. **C08** Scope names ClassicalArithmeticCompletion §§2.29, 2.30, 2.44, 2.49. Its other Bernoulli
   material, §2.25 and §2.48 (the Bernoulli generating function off and on its disc), should be
   named as well. Mathlib's `Polynomial.bernoulli_three_eval_one_quarter` (`B₃(1/4) = 3/64`) is the
   case `n = 3` of `bernoulli_eval_inv_four`. Say so at the 3.2 Check that uses this value.

9. **C09** The 5.2 Check "All eight identities" (line 570) is ambiguous: 5.2 has nine Lean-named
   items plus the Appell expansion. List the ones checked. I checked all of them with symbolic
   `a`, `x`: the addition formula for `n ≤ 3` with symbolic `b`, `y`, the others for `n ≤ 5`.

10. **C10** Several other Lean-named items are one-step corollaries:
    - `hasSum_dirichletBeta` is `hasSum_sin_div_odd_pow` at `x = 1/2` together with 2.2;
    - `eulerZeroPowerSeries_mul_exp_add_one` is `euler_generating_function` at `t = 0`.

    The README justifies the second one as the defining API of an owned series. Give the first a
    sentence of justification as well (Comtet, Chapter 1, Exercise 37 states it as a result), or
    demote it, to forestall the same objection as F03.

## Format notes (non-blocking)

1. **N01** The code span `Nat.choose` (README line 135) does not occur in `Suggested.lean`. Add a
   `#check` or write it in prose.
2. **N02** Several Checks hold more than one fact per bullet:
   - 1.2 is one paragraph with four facts;
   - 2.1, first bullet;
   - 1.4, third bullet;
   - 3.1, third bullet;
   - 5.3, first bullet (values and a negative control);
   - 6.1, last bullet;
   - the paragraphs of 7.1–7.3.

   Split them.
3. **N03** The README uses the code spans `powOf` and `PowerSeries.powOf` for the definition owned
   by the open FormalLagrangeInversion PR. The span resolves to the verbatim local copy in
   `Suggested.lean`, so the "every code span occurs in `Suggested.lean`" rule is met. The lesson
   "open PRs in prose, no Lean names" points the other way. Decide which rule governs, and follow
   what wave 1 does for local copies of open-PR definitions.

## Questions for the author

- F03 and C10: do you want headlines with a source locator (Roman p. 100, Comtet Exercise 1.37)
  to keep their Lean names when they are one-step corollaries? If so, say so once in the README
  ("Lean names are kept for source results") so that the bot sees a policy, not an oversight.

## Source issues

None found. DLMF prints 24.15.8 with `(−1)^{n+k} s(n + 1, k + 1)`; with
`s = (−1)^{n−k}[·]` that is the unsigned form used in 7.3. The README's negative control (signed
`s`, no sign factor, gives `−3/2` at `n = 1`) is correct.

## The brief's specific questions

- **(a) Consumed open PRs.**
  - FormalLagrangeInversion (#4333, head `316d8b6`, identical to `dlmf`): the body of
    `PowerSeries.powOf` matches the filed `Suggested.lean` character for character. The
    docstring adds only "Verbatim copy of". Every law in the contract matches a filed §1.1 lemma
    with the same hypotheses: `powOf_zero`, `powOf_one`, `powOf_natCast`, `powOf_add`,
    `powOf_neg_mul_powOf`, `mul_powOf`, `derivative_powOf` and `subst_powOf`. `subst_powOf`
    needs `g(0) = 0`. `powOf_zero` holds for every `f`.
  - StirlingLahAndBellNumbers (#4336, head `a96f487`, identical to `dlmf`): §1.2 (rising factorial
    over semirings, falling factorial over rings) and §1.3 (`X_pow_eq_sum_stirlingSecond_mul_descPochhammer`,
    over rings) exist with the stated content. The contract matches, up to the `s(n, k)` point of
    C05. The prose names are correct.
  - ExponentialFormulaAndLabelledStructures (#3561, head `6386894`, re-read through the API):
    §2.2 `egf_stirlingSecond_and_bell` states, for every `k`, `k! ∑ S(n, k) Xⁿ/n! = (eˣ − 1)^k`
    over `ℚ`. The contract and its use in 5.3, where the statement is over `ℚ`, match.
  - All three are in prose without links or code spans, and all three are in the depends-on block.
- **(b) ClassicalArithmeticCompletion §2.4.** Main's `Suggested.lean` for that roadmap has no
  `zigzag`, `eulerNumber` or `zigzagPowerSeries` declaration; grep found nothing. A copy "written
  from its prose definition" is therefore correct, and there is no Lean text to copy verbatim.
  - The copy's recursion `zigzag (n+2) = ∑_{j odd ≤ n+1} (n+1 choose j) zigzag j zigzag (n+1−j)`
    is the prose `E_{m+1} = ∑_{1≤j≤m, j odd} C(m, j) E_j E_{m−j}` with `m = n + 1`.
  - `eulerNumber` matches "`(−1)^{n/2} E_n` for `n` even, `0` for `n` odd".
- **(c) API lemmas.** `bernoulliFun_ratCast` and `bernoulli_eval_inv_two` compile without
  `sorry`. Their lines (308, 315) are absent from the 56 warnings, and `#print axioms` lists only
  `propext`, `Classical.choice` and `Quot.sound`.
- **(d) Mathlib PR #39498.** It is not prior art for this roadmap; see F01. Remove it.
- **(e) Borders.**
  - SpecialFunctionsOrthogonalPolynomialsGeneral 10.3: the copies of `IsOrthogonalityMeasure`,
    `pairing`, `IsOrthogonal` and `IsSheffer` are verbatim with main. `isSheffer_euler` and
    `not_isOrthogonal_euler` have the same shape as main's `isSheffer_bernoulli` and
    `not_isOrthogonal_bernoulli`. Its Beyond list (README line 1237) names this item.
  - SpecialFunctionsGamma 4.3 owns the complex Pochhammer duplication and the Lah expansions,
    with `Complex.lah`; no overlap.
  - AsymptoticExpansions §1.4 owns `formalCpow` (complex powers via the binomial series) and §13
    owns Euler–Maclaurin. It has no Euler polynomials or numbers. The Scope wording is accurate.
  - ClassicalArithmeticCompletion on main: §§2.4, 2.29, 2.30, 2.44 and 2.49 are correctly
    consumed or excluded; §§2.25 and 2.48 should be named (C08).
  - A keyword search of all READMEs on main for Nörlund, Genocchi, Dirichlet beta, higher-order
    Bernoulli and secant numbers found no other owner. SpecialFunctionsGeneralizedHypergeometric's
    `hasSum_norlund` is Nörlund's hypergeometric series, an unrelated result.

## What was checked

- **Compilation.** `scratch_comb/compile.sh` at Mathlib 1b1ccf4 and Tau Ceti 2fd255d: only
  `sorry` warnings (56), and 58 theorems in all. The key statements were elaborated with
  `pp.numericTypes true`: `hasSum_dirichletBeta`, `bernoulli_eval_inv_four`, `euler_eval_zero`,
  `isSheffer_euler`, `sum_range_neg_one_pow_mul_pow`, `harmonic_eq_higherOrderBernoulli`,
  `isEquivalent_eulerNumber_two_mul`, `eulerNumber_two_mul_eq_sum_bernoulli`,
  `bernoulli_eq_sum_stirlingSecond_div_choose` and `euler_comp_mul_of_even`. There are no binder
  traps, no ℕ-truncation surprises (`n − 1` at `n = 0` is multiplied by `n`) and no division by
  zero (`m ≠ 0` in the even case, odd `m ≥ 1`).
- **Exact computations (sympy).** Scripts `c1.py`, `c2.py` and `c3.py` in
  `scratch_comb/work/prereview/EulerAndNorlundPolynomials/py/`. Every Lean-named identity of
  Layers 1–3 and 7 and every prose corollary of Layers 1–3 holds for `n ≤ 9` to `12`, including
  the cases `n = 0`. Every number in those Checks was recomputed: Table 24.2.2,
  `E₀(0), …, E₉(0)`, Genocchi `G₁, …, G₈`, tangent numbers, `E₀, …, E₁₀`, the sums of products,
  `B_n(1/4)`, 7.1–7.3 for `n ≤ 10` to `12`, and all negative controls.
- **Layers 5–6.** Powers computed as `exp(a log F)` with symbolic `a`:
  - difference, complementary argument, recurrence in the order (including `n = 0`), closed form
    for `n ≤ 4`, Nörlund values and leading coefficients for `n ≤ 6`, the negative-order formula
    (`n ≤ 5`, `k ≤ 4`), the order-`n` formula (`n ≤ 6`) and the harmonic formula (`n ≤ 7`);
  - all of 6.1–6.2, including `sech²` for `n ≤ 7`;
  - the coefficient Checks of `F^{−1}`, `F²`, `F(−t)`, `G^{−1}`, `G²` and `G(−t)`.
- **Layer 4 (mpmath, 50 digits).** For both 4.1 series at `n = 1, 2, 3` and six points each, the
  largest error is `2.7 × 10⁻⁵¹`. Also checked: the negative control at `x = 3/2`, `β(1)`–`β(9)`,
  the partial sum at `N = 10⁴`, and the ratios at `n = 1, 2, 5` against `1 − 3^{−(2n+1)}`.
- **Sources.**
  - DLMF (printed page = PDF page − 16): every cited equation number found on its printed page.
    The content was compared for 24.2.6–10, 24.4.8, 24.4.14, 24.4.15, 24.4.17, 24.4.19–20,
    24.4.22–23, 24.4.26, 24.4.28, 24.4.31, 24.4.35, 24.5.2/4/5, 24.8.4–5, 24.11.3, 24.14.3–4,
    24.15.2, 24.15.6–8, Table 24.15.1, 24.16.1–2 and 24.16.9, and for §24.12(iv) (`E₅`, p. 594)
    and §24.17(i) (Boole summation, p. 597).
  - Roman (printed page = PDF page − 10), from the text layer plus the page image of p. 99: p. 94
    (generating function, addition, (4.2.4)), p. 95 ((4.2.6)), p. 96 ((4.2.7) for `a ≠ 0`,
    closed form), p. 98 (complementary argument), p. 99 (Stirling numbers of both kinds, checked
    on the image), p. 100 (harmonic numbers), p. 101 (order 1), p. 102 (generating function,
    expansion at `a/2`, Appell identity), p. 103 (derivative, (4.2.11)), p. 105 (multiplication
    theorems), p. 106 (complementary argument).
  - Comtet (printed page = PDF page − 10): p. 48 (§1.14, [14b]–[14d]), p. 89 (Exercise 37:
    `β(2k+1) = (π/2)^{2k+1}|E_{2k}|/(2(2k)!)`), p. 220 (Exercise 4), pp. 227–228 (Exercise 18).
- **Pins.**
  - The Tau Ceti theorem `DirichletCharacter.gaussSum_mul_tsum_inv_pow_eq_generalizedBernoulli`
    and its path exist at 2fd255d, with `2 ≤ k` and a primitive character. Its `χ₄` reduction to
    `2β(k)` for odd `k` checks out.
  - Nothing at 2fd255d or 1b1ccf4 defines Euler polynomials, zigzag numbers or Nörlund
    polynomials.
  - The post-pin names in body.md exist at Tau Ceti `9704c2d`, and none of them is in the README.
- **Prior formalization.** lean-COMB 8341dcc is on `origin/main`, and all the cited modules and
  declarations exist. lean-DLMF 0d91fdb has all the cited paths and declarations, and only the
  zero files contain `sorry`.
- **Form.**
  - No README or `Suggested.lean` line exceeds 100 characters, no code span is broken, and every
    README code span is in `Suggested.lean` except `Nat.choose` (N01).
  - `metadata.toml` holds only `topic`, and the title line matches the family form.
  - In body.md the counts (58 / 56 / 6 / 7), the depends-on block and the PR heads are correct.

## Response to pre-review (2026-12-06)

- **F01** fixed: the #39498 bullet is deleted from Prior formalization (owner decision).
- **F02** fixed (verified: `bernoulli_comp_one_add_X` cannot do the step). The 3.1 prose
  corollaries now route through Raabe at `m = 2` (`bernoulliFun_mul`, transferred by
  `bernoulliFun_ratCast`) and `Polynomial.bernoulli_def`, in README, *Needs*, supplier contract
  and docstring; `#check @Polynomial.bernoulli_def` added. Recomputed for `n ≤ 9`
  (`notes/checks_fix.py`).
- **F03** fixed: `harmonic_eq_higherOrderBernoulli` is a prose corollary (the order-`n` formula
  at `(n + 1, 2)` plus StirlingLahAndBellNumbers §2.2); §2.2 added to *Needs*, Dependencies,
  Scope, supplier contracts and body.md. The step is one lemma plus a cancellation, so no name.
- **C01** fixed: Roman cited as §4.2.2 (pp. 93–100) and §4.2.3 (pp. 101–106) throughout; p. 100
  (harmonic numbers) checked to precede the heading 2.3; References explains the numbering.
- **C02** fixed: "integer order" on DLMF 24.16.1–2, "the numbers at `x = 0`" on Comtet Ex. 5.18.
- **C03** fixed in body.md (`zigzag(n)`).
- **C04** fixed: §2.3's characterization of orthogonal systems added to the contract and route
  (in prose; it is not copied); the `α`, `β` derivation now says which relations force which
  values (recomputed: `α₀..α₃ = 1/2`, `β = 1/4, 1/2, 3/4`, residual `−1/8`).
- **C05** fixed on this side: contract names §1.1 as the source of `s(n, k) = (−1)^{n−k}[n, k]`;
  body.md no longer says #4336 lists this roadmap among its consumers. #4336 untouched.
- **C06** fixed: the four renames suggested.
- **C07** fixed: `PowerSeries.logOf_exp`, `rescale_eq_subst`, `map_exp`, `map_log`, `map_subst`
  named in routes, *Needs*, contracts, with `#check`s.
- **C08** fixed: §§2.25 and 2.48 named in Scope; `bernoulli_three_eval_one_quarter` noted at the
  3.2 Check.
- **C09** fixed: the identities checked are listed; rechecked with symbolic `a`, `x` for `n ≤ 5`
  and the addition formula with symbolic `b`, `y` for `n ≤ 3`.
- **C10** fixed: `hasSum_dirichletBeta` demoted to a prose corollary with its route (the 4.1
  series at `x = 1/2`, `sin((2k+1)π/2) = (−1)^k`, 2.2); 4.3 route updated.
  `eulerZeroPowerSeries_mul_exp_add_one` keeps its name (justified as owned-series API).
- **N01** fixed: `#check @Nat.choose`.
- **N02** fixed: the listed Checks (and those of 3.3, 4.3) split, one fact per bullet.
- **N03** kept as is (owner decision): `powOf` stays a code span for the verbatim local copy;
  Conventions says once that it is a verbatim copy of FormalLagrangeInversion §1.1.
- Question for the author: resolved by the owner decisions above (one-step corollaries lose
  their Lean names).
- Compile: only `sorry` warnings, 54; 56 theorems.
