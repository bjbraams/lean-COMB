<!-- second independent pre-review, 2026-12-06, of ~/lean-COMB/Roadmaps/EulerAndNorlundPolynomials (README.md, Suggested.lean, metadata.toml, body.md) after the fixes for prereview.md; pins Mathlib 1b1ccf4, Tau Ceti 2fd255d -->

Verdict: APPROVE (with small corrections)

**Summary.** No P1 or P2 defect found. The changed material holds:
- the 3.1 route through Raabe at `m = 2`, with the Mathlib names and hypotheses checked at 1b1ccf4;
- the two demoted prose corollaries (harmonic numbers, Dirichlet beta) and their routes;
- the 1.5 values `α`, `β` and the residual;
- the Roman locators on pp. 94–106, checked on page images;
- the four renamed theorems;
- the counts 56 / 54 / 6 / 7 in body.md.

`Suggested.lean` compiles at the pins with exactly 54 `sorry` warnings and no other warning or
error. Every first-round item is fixed in the head. What remains is five small corrections (one
supplier contract overstates where it is used, one contract line is incomplete, and two locators
and one Mathlib lemma are missing from the new 3.1 route) and three format notes.

## Findings

None.

## Small corrections (non-blocking)

1. **C01** The ClassicalArithmeticCompletion §2.4 contract says "Used in every layer" (README line
   887), and body.md line 13 says "used in every layer" as well. That is false:
   - Layer 1 Dependencies (line 251) reads "Mathlib only, except for 1.5";
   - Layers 5, 6 and 7 use neither `zigzag` nor `eulerNumber`. `eulerZeroPowerSeries` is built
     from `(euler n).eval 0`, not from `eulerNumber`.

   Fix: "Used in Layers 2–4, and in 3.2 for the tangent numbers", in both files.

2. **C02** The Mathlib contract groups `bernoulliFun` and `bernoulliFun_mul` under "Used in 3.2
   and Layer 4" (README lines 933–937). The new 3.1 route also uses them (README lines 333–336
   and 355–357). Fix: "Used in 3.1, 3.2 and Layer 4".

3. **C03** The 3.1 route transfers Raabe's formula "to `ℚ[X]` by … agreement at every rational
   point" (README line 335). It names no lemma for the last step, and the step is not
   `bernoulliFun_ratCast` alone. Mathlib's `Polynomial.eq_of_infinite_eval_eq` does it.
   StirlingLahAndBellNumbers §1.3 uses the same lemma for the same kind of transfer.

   Fix: name it in the route and in the *Needs* line of 3.1, and add a `#check`. (The 3.2 route
   applies Raabe only at the rational points `1/4` and `3/4`, so it needs `bernoulliFun_ratCast`
   alone.)

4. **C04** Raabe's formula at `m = 2` has a printed locator that the README does not use. DLMF
   **24.4.21**, p. 590, is exactly `Bₙ(x) = 2^{n−1}(Bₙ(x/2) + Bₙ(x/2 + 1/2))`; I checked it on
   the page image, where it is the line directly above 24.4.22. Roman, §4.2.3, pp. 105–106, also
   derives both 3.1 forms from it:
   - p. 105 (bottom) gives `Eₙ(2x) = −2^{n+1}/(n+1) [B_{n+1}(x) − B_{n+1}(x + ½)]`, which is
     `euler_eq_bernoulli` at `2x`;
   - p. 106 (top) gives "By the multiplication theorem for Bernoulli polynomials
     `B_{n+1}(x + ½) = 2^{−n} B_{n+1}(2x) − B_{n+1}(x)`, and so
     `Eₙ(2x) = 2/(n+1) [B_{n+1}(2x) − 2^{n+1} B_{n+1}(x)]`", which is DLMF 24.4.22, the second
     form.

   Fix: add "(DLMF 24.4.21, p. 590)" after the Raabe formula in 3.1 (line 333) and in the 3.2
   route (line 383). Add "Roman, §4.2.3, pp. 105–106" to the `euler_eq_bernoulli` bullet and to
   the second-form bullet. Add 24.4.21 to the DLMF "Used" list in References (line 1039).

5. **C05** The module docstring (`Suggested.lean` line 29) gives the route of "the negative
   argument and the value at `1`" as "the difference equation combined with the reflection". The
   value at `1` needs only the difference equation at `x = 0` (README line 171). Fix: "(1.3, the
   difference equation, combined with the reflection for the negative argument)".

## Format notes (non-blocking)

1. **N01** A few Checks still hold two facts in one bullet (first-round N02):
   - 2.2, first bullet (line 313): a value, then "the identity holds for `n ≤ 12`";
   - 3.1, second bullet (line 351): two DLMF equations;
   - 3.2, first bullet (lines 391–392): the values `E₀(0), …, E₉(0)`, then agreement for
     `n ≤ 12`;
   - 5.2, second bullet (lines 589–591): eight identities;
   - 6.2, first bullet (lines 715–716): three values and the leading coefficient.

   Split them, or accept them as table-style bullets. The bot has flagged this form in earlier
   reviews of the family.

2. **N02** The 3.1 *Needs* line (line 357) depends on `bernoulliFun_ratCast` "(3.2)", a forward
   reference. Neither the 3.2 route nor the API lemma depends on 3.1, so there is no cycle. Moving
   the *API* paragraph from 3.2 to the end of 3.1, or to the head of Layer 3, would make the build
   order linear.

3. **N03** The first-round response says Roman §4.2.3 is "pp. 101–106". The README (line 1047)
   correctly says pp. 100–106, because the heading "2.3. The Euler Polynomials" is on p. 100
   (checked on the image). Nothing in the draft needs to change. If the response text is reused
   in the PR conversation, correct it there.

## Questions for the author

- None blocking. C04 is optional, but it gives the two 3.1 forms a source with the same route as
  the README.

## Source issues

- Roman, p. 100, defines the Euler polynomials of order `a` for `g(t) = ((eᵗ + 1)/2)^a` with
  "`(a ≠ 0)`". Similarly, (4.2.7) on p. 96 is stated "for `a ≠ 0`", and the README already handles
  that by multiplying by `a`. The README's order `0` items (`higherOrderBernoulli_zero`,
  `higherOrderEuler_zero`) are therefore not covered by the Roman locators. They are trivial
  (`F⁰ = 1`), carry no locator, and are correct.
- Roman's `s(n, m)` on p. 99 is the signed Stirling number (`(x)ₙ = ∑ s(n, k) xᵏ`, the line
  "Thus" on the same page). The README's form `(−1)^{n−m} [n, m] = (n−1 choose m−1) B^{(n)}_{n−m}(0)`
  for `1 ≤ m ≤ n` matches Roman's "for `m ≥ 1`". The negative-order form matches Roman's
  `S(n, k) = (n choose k) B^{(−k)}_{n−k}(0)` after the shift `n ↦ n + k`.

## Status of the first-round items

- **F01** fixed: no "39498" in README, `Suggested.lean` or body.md.
- **F02** fixed. README lines 330–336, *Needs* line 357 and docstring lines 32–33 route through
  `bernoulliFun_mul`, `bernoulliFun_ratCast` and `Polynomial.bernoulli_def`, and
  `#check @Polynomial.bernoulli_def` is present.
  - `bernoulliFun_mul` at 1b1ccf4 is
    `∀ k {m}, m ≠ 0 → ∀ x, bernoulliFun k (m x) = m^k/m · ∑_{i<m} bernoulliFun k (x + i/m)`. At
    `k = n + 1`, `m = 2`, `x ↦ x/2` it gives exactly
    `B_{n+1}(x) = 2ⁿ (B_{n+1}(x/2) + B_{n+1}((x+1)/2))`, and the hypothesis `2 ≠ 0` is trivial.
  - `Polynomial.bernoulli_def` is `Bₙ = ∑_{i ≤ n} monomial i (B_{n−i} (n choose i))`.
  - Both identities (24.4.22 and 24.4.14 with `n + 1`) and Raabe at `m = 2` were recomputed exactly
    for `n ≤ 9`. The only gaps are the unnamed polynomial-equality lemma (C03) and the contract's
    "Used in" line (C02).
- **F03** fixed. The harmonic-number item is prose (lines 619–622), with §2.2 in *Needs*,
  Dependencies, Scope, the contract and body.md.
  - The filed StirlingLahAndBellNumbers §2.2 on `dlmf` (identical to `~/lean-COMB`, PR head
    `a96f487` still current) states "**`[n + 1, 2]`** (`Nat.stirlingFirst_succ_two`). In `ℚ`,
    `[n + 1, 2] = n! Hₙ`".
  - The order-`n` headline at `(n + 1, 2)` needs `1 ≤ 2 ≤ n + 1`, that is `n ≥ 1`, which matches
    the stated range. It gives `(−1)^{n−1}[n+1, 2] = n B^{(n+1)}_{n−1}(0)`, hence
    `Hₙ = (−1)^{n−1}/(n−1)! · B^{(n+1)}_{n−1}(0)`. I recomputed this for `n ≤ 6` (`H₂ = 3/2`, …,
    `H₆ = 49/20`).
  - Roman, p. 100 (image) prints exactly `1 + ½ + ⋯ + 1/n = (−1)^{n−1}/(n−1)! B^{(n+1)}_{n−1}(0)`.
- **C01** fixed: §4.2.2 / §4.2.3 throughout. Every Roman locator was checked on the page images of
  pp. 94, 96, 98–103, 105 and 106 (printed page = PDF page − 10):
  - (4.2.4), the generating function and the addition formula on p. 94;
  - (4.2.7) and the closed form on p. 96;
  - the complementary argument on p. 98;
  - the Stirling formulas on p. 99 and the harmonic numbers on p. 100;
  - order 1 on p. 101;
  - the generating function, translation and addition on p. 102;
  - the derivative and (4.2.11) on p. 103;
  - odd and even multiplication on p. 105;
  - the complementary argument on p. 106.
- **C02** fixed (lines 550–551, 695; docstrings 407–408, 540–541).
- **C03** fixed (body.md line 13 has `zigzag(n)`).
- **C04** fixed. The contract (lines 895–896) has §2.3's characterization, which main's
  SpecialFunctionsOrthogonalPolynomialsGeneral §2.3 states as `isOrthogonal_iff`; §3.3 states
  `β_n > 0` for `n ≥ 1`. The route (lines 235–239) says which relations force which values. I
  recomputed:
  - `α₀ = α₁ = α₂ = α₃ = 1/2`, `β₁, β₂, β₃ = 1/4, 1/2, 3/4`;
  - the constant check of the `n = 2` relation is satisfied (`1/4 − β₂/2 = 0`);
  - the residual `(x − ½)E₃ − ¾E₂ − E₄ = −1/8`;
  - the Bernoulli residual `(x − ½)B₃ − ¼B₂ − B₄ = −1/120`, which agrees with main's §10.3 Check
    (`−1/24` against `B₄(0) = −1/30`).
- **C05** fixed (contract line 921–922 names §1.1; body.md no longer claims the consumer line).
- **C06** fixed: the four new names are in `Suggested.lean` and the README. The old names occur
  nowhere, except `hasSum_dirichletBeta_two_mul_add_one`, which is a lean-COMB declaration named
  in prose under Prior formalization and is correct there.
- **C07** fixed: `PowerSeries.logOf_exp`, `PowerSeries.rescale_eq_subst`, `PowerSeries.map_exp`,
  `PowerSeries.map_log` and `PowerSeries.map_subst` exist at 1b1ccf4 in Mathlib (not Tau Ceti),
  and have `#check`s.
- **C08** fixed (Scope line 848; 3.2 Check line 397).
- **C09** fixed (5.2 Checks list the identities).
- **C10** fixed. The Dirichlet beta value is prose (lines 460–463). Its route is checked:
  - `sin((2k+1)π/2) = (−1)^k` and `E_{2n}(1/2) = 2^{−2n}E_{2n}` turn
    `(−1)ⁿ π^{2n+1} E_{2n}(1/2)/(4(2n)!)` into `(−1)ⁿ E_{2n} π^{2n+1}/(4^{n+1}(2n)!)`;
  - this equals Comtet's `(π/2)^{2n+1}|E_{2n}|/(2(2n)!)`;
  - `n = 1` gives `π³/32`;
  - the `n = 0` case through `Real.tendsto_sum_pi_div_four` with `E₀ = 1` gives `π/4`.

  The 4.3 route now cites "the absolutely convergent case of 4.2", which is consistent.
- **N01–N03**: N01 fixed (`#check @Nat.choose`); N02 mostly fixed (see N01 above); N03 kept by
  owner decision.

## What was checked

- **Compilation.** `scratch_comb/compile.sh` at Mathlib 1b1ccf4 and Tau Ceti 2fd255d (rc 0): 54
  `sorry` warnings and nothing else. The file has 56 theorems, 54 of them `sorry` bodies; the
  proved ones are `bernoulliFun_ratCast` and `bernoulli_eval_inv_two`. It has 13 definitions and
  structures: 6 owned and 7 copies. These match body.md lines 8 and 29.
- **Elaboration** with `pp.numericTypes true` of `hasSum_sin_div_odd_pow_eq_euler`,
  `bernoulli_eval_inv_four`, `isEquivalent_eulerNumber_two_mul`,
  `neg_one_pow_mul_eulerNumber_two_mul_pos`, `isSheffer_euler`,
  `two_mul_sum_range_neg_one_pow_mul_pow_eq_euler`, `eulerNumber_two_mul_eq_sum_bernoulli` and
  `euler_generating_function`. I found no casts in the wrong type, no truncated subtraction that
  matters (`n * eulerNumber (n − 1)` vanishes at `n = 0`) and no binder traps.
- **Exact computations (sympy; scripts `chk.py` and `chk2.py` in
  `scratch_comb/work/prereview/EulerAndNorlundPolynomials2/`).**
  - Table 24.2.2 and the factorization of `E₅`.
  - `zigzag 0..10` and `E₀..E₁₀`; the midpoint value for `n ≤ 13`; `euler_eval_zero` for
    `n ≤ 12`; `bernoulli_eval_inv_four` for `n ≤ 12`, including `n = 0`.
  - Genocchi `G₁..G₈`, the tangent numbers for `k ≤ 3`, both 3.3 formulas for `n ≤ 6`,
    DLMF 24.14.4 with its second form, the alternating sums for `n, m ≤ 7`, and 24.5.5.
  - 7.1 (`n ≤ 12`), 7.2 (`n ≤ 10`) and 7.3 (`n ≤ 10`).
  - Layers 5–6 with symbolic order `a` (`exp(a log F)`): `B₁^{(a)}`, `B₂^{(a)}`, the Nörlund
    values and leading coefficients, the recurrence in the order, the closed form, the
    complementary argument and the difference (`n ≤ 5`); the negative-order formula (`n ≤ 5`,
    `k ≤ 4`) and the order-`n` formula (`n ≤ 6`); `E^{(a)}_n(0)`, `E^{(2)}_n(0)`, order `−1`, the
    Euler difference, complementary argument and order 1, and `sech²` (`n ≤ 6`); the coefficient
    Checks of `F^{−1}`, `F²`, `F(−t)`, `G^{−1}`, `G²` and `G(−t)`.
  - Every value I recomputed matches the README.
- **Fourier constants** of 4.1 rederived by hand from `hasSum_one_div_nat_pow_mul_sin` at `x/2` and
  `(x+1)/2`; both points lie in `[0, 1]` for `x ∈ [0, 1]`.
- **Sources.**
  - DLMF p. 590 (PDF 606, image): 24.4.21, 24.4.22, 24.4.23, 24.4.26 and 24.4.28.
  - DLMF p. 590 (text layer): 24.4.13–24.4.20.
  - Roman pp. 94–106 as listed above.
- **Suppliers.**
  - FormalLagrangeInversion §1.1 on `dlmf`: the body of `powOf` is verbatim, and every law in the
    contract is there with `f(0) = 1` (`g(0) = 0` for substitution).
  - StirlingLahAndBellNumbers §§1.1, 1.2, 1.3 and 2.2 on `dlmf` match the contract.
  - SpecialFunctionsOrthogonalPolynomialsGeneral §§2.3, 3.3 and 10.3 on `upstream/main` match.
  - ClassicalArithmeticCompletion §2.4 on main states the odd-index Bernoulli formula used for the
    tangent numbers.
  - The PR heads through the API: #4333 `316d8b6`, #3561 `6386894` and #4336 `a96f487`, all
    open, as in body.md.
- **Pins.** Every Mathlib name the changed routes cite exists in Mathlib at 1b1ccf4:
  `bernoulliFun_mul`, `bernoulliFun_eval_half`, `Polynomial.bernoulli_def`,
  `PowerSeries.logOf_exp`, `PowerSeries.rescale_eq_subst`, `PowerSeries.map_exp`,
  `PowerSeries.map_log`, `PowerSeries.map_subst`, `Real.tendsto_sum_pi_div_four`,
  `Polynomial.fwdDiff_iter_eq_zero_of_degree_lt` and `fwdDiff_iter_eq_sum_shift`.
- **Form.**
  - No line over 100 characters and no code span broken across lines.
  - Every README code span with `.` or `_` occurs in `Suggested.lean`.
  - No status words or PR numbers in the README.
  - `metadata.toml` is `topic = "math.NT"` only, and the title line has the family form.

## Response to second pre-review

All items verified and applied; `Suggested.lean` compiles at Mathlib 1b1ccf4 and Tau Ceti 2fd255d
with exactly 54 `sorry` warnings and nothing else; no line over 100 characters.

- **C01** fixed. Layers 2–4 use `zigzag`/`eulerNumber` (checked by grep); the contract and body.md
  now say "Used in Layers 2–4, and in 3.2 for the tangent numbers".
- **C02** fixed: the Mathlib Fourier/zeta contract line says "Used in 3.1, 3.2 and Layer 4".
- **C03** fixed. `Polynomial.eq_of_infinite_eval_eq` exists at 1b1ccf4
  (`Mathlib/Algebra/Polynomial/Roots.lean:180`, `(p q : R[X]) (h : Set.Infinite {x | eval x p =
  eval x q}) : p = q`, `R` a commutative domain). It is named in the 3.1 route and *Needs* line,
  in the module docstring, in a new Mathlib contract bullet ("Used in 3.1"), in body.md's Mathlib
  list, and has a `#check`.
- **C04** fixed after reading the sources. DLMF p. 590 (PDF 606): 24.4.21 is
  `Bₙ(x) = 2^{n−1}(Bₙ(x/2) + Bₙ(x/2 + 1/2))`. Roman p. 105 (bottom) gives
  `Eₙ(2x) = −2^{n+1}/(n+1)[B_{n+1}(x) − B_{n+1}(x + ½)]`; p. 106 (top, page image) gives the
  second form. Added "(DLMF 24.4.21, p. 590)" to the Raabe formula in 3.1 and the 3.2 route,
  24.4.21 to the DLMF "Used" list, "Roman, §4.2.3, p. 105, at `2x`" to `euler_eq_bernoulli` and
  "Roman, §4.2.3, p. 106, at `2x`" to the second form. These are single pages, not "pp. 105–106"
  as suggested, because each formula is on one page.
- **C05** fixed: the docstring says "(1.3, the difference equation, combined with the reflection
  for the negative argument)".
- **N01** fixed: the five bullets are split one fact per bullet (2.2, 3.1, 3.2, 5.2 into nine
  bullets, 6.2 into four). Values recomputed in `notes/chk_pr2.py` (`E₄(1/2) = 5/16`,
  `E₀(0), …, E₉(0)`, the `Eₙ(0)` formula for `n ≤ 12` with `B₁ = −1/2`, `B₁^{(a)}`, `B₂^{(a)}`,
  `E₁^{(a)}(0)`–`E₃^{(a)}(0)`).
- **N02** fixed: the *API* paragraph and the two proved lemmas moved to the head of Layer 3
  (README and `Suggested.lean`, docstrings "Layer 3 API"); the 3.1 *Needs* line has no forward
  reference. body.md and the README coverage paragraph say "at the head of Layer 3".
- **N03** noted: Roman §4.2.3 is pp. 100–106 (the README is right); the first response's
  "pp. 101–106" is not reused.
