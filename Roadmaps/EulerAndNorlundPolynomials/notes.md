# EulerAndNorlundPolynomials: working notes

Draft of the EulerAndNorlundPolynomials roadmap of `ROADMAP_PLANS.md` §2. Not submitted. Not part
of the roadmap. `Suggested.lean` compiles at the submission pins, Mathlib 1b1ccf4 and Tau Ceti 2fd255d, with
56 `sorry` warnings only (`scratch_comb/compile.sh`; see "Retarget" below). The pre-retarget
sections of these notes refer to the earlier pins fc4f59e5 / d91980bd.

Size: 7 layers, 21 subsections, 68 bold headlines (53 with a Lean name), 6 owned definitions
(`Polynomial.euler`, `eulerPowerSeries`, `higherOrderBernoulli`, `norlundPolynomial`,
`eulerZeroPowerSeries`, `higherOrderEuler`).

## GAPS entry → README target

- 13.6 (Bernoulli through `S(n, k)`): 7.1 `bernoulli_eq_sum_stirlingSecond`. Companions 7.2
  (DLMF 24.15.7) and 7.3 (24.15.8) are added because they share the umbral functional and Layer 5.
- 13.7 (higher-order Bernoulli): powers `F^a` through FormalLagrangeInversion §1.1 `powOf`
  (its `powOf_add` is the exponent law of GAPS 13.7); 5.1 the facts specific to `F`; 5.2
  `higherOrderBernoulli`, `eval_add_higherOrderBernoulli_add` (addition formula),
  `higherOrderBernoulli_natCast_succ_self` (closed form). Library API: derivative, difference,
  complementary argument, order recurrence, Nörlund polynomial (5.3) and special orders.
- 14.1 (Euler polynomials): 1.1 `Polynomial.euler`, `euler_generating_function`; the Euler-number
  half (`sech`, `Eₙ = 2ⁿ Eₙ(1/2)`, integrality, `E₀, E₂, E₄`) is 2.1–2.2, on top of CAC §2.4's
  `eulerNumber` (integral by definition; the GAPS integrality argument is replaced by the
  definition through zigzag numbers plus the `sech` identity).
- 14.2: 1.2 `derivative_euler`, 1.3 `euler_comp_X_add_one_add`, `euler_comp_one_sub_X`, 2.2
  `euler_eq_sum_eulerNumber`.
- 14.3 and 14.5 (not selected in GAPS): included as library API, 1.4
  `sum_range_neg_one_pow_mul_pow` and `euler_comp_mul_of_odd`.
- 14.4: 3.1 `euler_eq_bernoulli`, 3.2 `euler_eval_zero`.
- 14.6: ClassicalArithmeticCompletion §§2.29–2.30 (not here).
- 14.7: 4.2 `hasSum_dirichletBeta` (`n ≥ 1`); all `n ≥ 0` as a prose corollary with Leibniz.

## Decisions

- `Polynomial.euler` is defined by the recurrence DLMF 24.5.2 (as lean-DLMF), not by the expansion
  about `1/2` (as lean-COMB): the recurrence does not need the Euler numbers, so Layer 1 does not
  depend on CAC, and 2.2 becomes a theorem.
- The Euler numbers are CAC §2.4's signed `eulerNumber` (local verbatim copies of `zigzag` and
  `eulerNumber`, transcribed from CAC's prose, since CAC's `Suggested.lean` on main does not
  declare them). The copies were checked in Lean: `zigzag 0..6 = 1, 1, 1, 2, 5, 16, 61` and
  `eulerNumber 6 = −61` (by `rw`/`simp`/`decide` in a scratch copy).
- The `sech` identity is owned here (CAC states only `sec + tan`); its route takes the even part
  of CAC 2.30 and multiplies the coefficient of `X^{2n}` by `(−1)ⁿ`, without complex numbers. The survey
  listed the "14.1 sech link" as a prose corollary; it is a headline here because no supplier
  states it.
- `eulerPowerSeries` is named after Mathlib's `bernoulliPowerSeries`; CAC's `zigzagPowerSeries` is
  the unsigned one.
- Powers of series are FormalLagrangeInversion §1.1's `powOf f a = exp(a log f)` (coordinator
  decision, pre-review F04): a verbatim local copy sits in `Suggested.lean`, the exponent laws
  are consumed from that roadmap, and 5.1/6.1 keep only the facts specific to `t/(eᵗ − 1)` and
  `2/(eᵗ + 1)` (order `−1`, reflection `F(−t)^a = e^{at} F^a`). The definitions
  `bernoulliPowerSeriesPow` and `eulerPowerSeriesPow` were dropped; lean-COMB's binomial-series
  construction (with `TauCeti.moduleNNRat`) is FormalLagrangeInversion §1.2's
  `powOf_eq_subst_binomialSeries`.
- The order recurrence (Roman (4.2.7)) is stated multiplied by `a`, so that it needs no `a ≠ 0` and
  no division in `K`.
- Statements avoid `n ≥ 1` hypotheses where the `n = 0` case is true (24.5.2, alternating sums from
  `k = 0`, 24.4.31 at `n = 0`); they keep them where `n = 0` fails (24.4.26 first equality, 24.5.4,
  Fourier series, absolutely convergent beta).
- Euler's non-orthogonality: SOPG's Beyond list on main explicitly names "the Euler polynomials as
  a Sheffer system that is not orthogonal"; taken here as 1.5.
- 7.1's main route is Mathlib-only (umbral functional, as lean-COMB); open PR #3561 §2.2 is an
  alternative route and the shortest route for 5.3 negative orders.

## Ownership evidence

- CAC on main (`ClassicalArithmeticCompletion/README.md`), §2.4: zigzag, signed `eulerNumber`,
  tangent–Bernoulli formula; §2.24 formal sin/cos; §2.25 Bernoulli divergence; §2.29 André;
  §2.30 formal `sec + tan`; §2.44, §2.49 analytic `sec + tan`. None states Euler polynomials,
  `sech`, Dirichlet beta or Fourier series. CAC's Euler material is unimplemented in Tau Ceti.
- SOPG on main, §10.3: `IsSheffer`, `isSheffer_bernoulli`, `not_isOrthogonal_bernoulli`; Beyond
  lists Euler. No Euler or higher-order Bernoulli statements.
- Open PR #3561 (ExponentialFormulaAndLabelledStructures) §2.2: `egf_stirlingSecond_and_bell`,
  `(k! : ℚ) • egf (fun n => (Nat.stirlingSecond n k : ℚ)) = (exp ℚ - 1) ^ k`, over `ℚ` only.
- Open PR #3472 (AnalyticCombinatoricsSingularityAnalysis) §2.1: `gammaRatioLogCoeff`,
  `standardScaleCoeff`; polynomial coefficients in `α`, related to Nörlund polynomials but
  neither uses the other (named in Scope only).
- Mathlib at the pin: no Euler polynomials, no higher-order Bernoulli, no Bernoulli–Stirling link
  (grep of `Mathlib/` for `euler` in `NumberTheory`, `stirling` near `bernoulli`).

## Numerical checks

All scripts and outputs are in `notes/`:
- `checks.py` → `checks.out` (sympy, exact): Layer 1–3 and 7 identities, Euler numbers, `sech`,
  negative controls (`B₁ = +1/2`, `n = 0` cases, `m = 2` in the odd formula), the three-term
  residual `−1/8`, the `E₅` factorization. "ALL OK".
- `checks2.py` → `checks2.out` (sympy, exact, symbolic `a, b, x, y`): Layers 5–6 (addition,
  derivative, difference, complementary argument, order recurrence, closed form, Nörlund degree
  and leading coefficient, negative orders vs `S(n + k, k)`, first kind, harmonic numbers,
  `E^{(−1)}`, order 2 vs `sech²`), printed coefficients used in the Checks. "ALL OK".
- `checks3.py` → `checks3.out` (mpmath, 50 digits): Fourier series 24.8.4–24.8.5 at 6 points for
  `n = 1, 2, 3` (max error `6.7e-51`), the `x = 3/2` negative control, `β(1), …, β(9)`, the odd
  zeta sums, partial sum of Leibniz at `10⁴`, the ratio of 24.11.3.

## For the PR description

- Depends on (open PRs, prose only in the README): ExponentialFormulaAndLabelledStructures (#3561)
  §2.2, used on alternative routes only. AnalyticCombinatoricsSingularityAnalysis (#3472) is named
  as a border in Scope.
- Depends on the family roadmap FormalLagrangeInversion §1.1 (`powOf` and its laws), consumed in
  prose with a verbatim local copy; to be filed before or together with this one.
- Related Tau Ceti work after the pin: `TauCeti/RingTheory/PowerSeries/Binomial.lean`
  (`subst_exp_smul_log`, `subst_binomialSeries_sub_one`, `binomialPow`,
  `binomialPow_binomialPow`, `logOf_binomialPow`) covers the formal powers used in 5.1 and 6.1.
  No post-pin work on Euler polynomials, zigzag numbers, Dirichlet beta or
  Nörlund/Bernoulli–Stirling.
- Prior formalization: lean-COMB 8341dcc (`COMB/Euler/*`, `COMB/Bernoulli/{Stirling,HigherOrder}`)
  and lean-DLMF 0d91fdb.

## Open questions

- 14.3 and 14.5 were not selected in GAPS but are included as library API (1.4). Drop them if
  the family plan wants strictly the selected entries.

## Pre-review round 1

Review: `rm/review-EulerAndNorlundPolynomials.md` (18 findings). Each was verified; all hold.
- F01 accepted: 24.2.6 is already `sech t`; locator now "multiplied by `(e^{2t} + 1)/eᵗ`" in
  README 2.1 and the Suggested docstring.
- F02 accepted: Raabe at `m = 2` gives `2^{n−1}`, and `euler_eq_bernoulli` at `x = 1/2` gives
  `/2ⁿ` (checked at `n = 1, 2`); both exponents fixed.
- F03 accepted: `ZMod.hasSum_mul_zpow_neg_bernoulli` and
  `DirichletCharacter.gaussSum_mul_tsum_inv_pow_eq_generalizedBernoulli` exist at d91980bd
  (grep). Named in 4.2 (alternative route), Scope and the Tau Ceti contract. Deviation: their
  modules (`LSeries/ZMod`, `DirichletCharacter/LValues`) have no `.olean` in the shared cache and
  `lake build` is not allowed, so they are not imported or `#check`ed; the README names them in
  plain text, not code spans.
- F04 accepted with the coordinator's decision: consume FormalLagrangeInversion §1.1 `powOf`
  (local copy), drop the generic exponent-law headlines and the two `…PowerSeriesPow`
  definitions; post-pin `Binomial.lean` recorded above.
- F05 accepted: CAC §2.4 added to the *Needs:* of 2.2, 3.2, 3.3, 4.2, 4.3.
- F06 accepted: route of 24.14.4 now uses the value at `1` (1.3), not reflection.
- F07 accepted: the Bernoulli residual is `−1/120` (recomputed).
- F08 accepted: "with `n + 1` in place of `n`" added to 24.4.22 and 24.4.14.
- F09 accepted: §24.17(i) p. 597; Comtet [14b]–[14d] p. 48.
- F10 accepted: module docstring now lists exactly the README's prose targets.
- F11 accepted for `euler_eval_one`, `euler_comp_neg_X`, `tendsto_sum_dirichletBeta` (now prose
  corollaries); `eulerZeroPowerSeries_mul_exp_add_one` keeps its name as the defining property
  of an owned definition, as 6.1 now says.
- F12 accepted: separate prose bullet "Odd index at `1/4`".
- F13 accepted: Summary carries hypotheses (`n ≥ 1`, `0 ≤ x ≤ 1`, conditional convergence at
  `n = 0`), no section lists, and no "follows" sentence.
- F14 accepted: "Subsections 7.1 and 7.3 use the umbral functional".
- F15 accepted: Conventions state the three generating-series forms actually used.
- F16 accepted: Scope names AsymptoticExpansions §1.4 (complex powers) and draws the `sech`/CAC
  §2.30 boundary.
- F17 accepted: 6.1 Checks add `G² = 1, −1, 1/4, 1/12` (ordinary square), the reflection with
  symbolic `a`, and the negative control `G^{−1} ≠ G(−t)` (quadratic `1/4` vs `0`); recomputed in
  `checks2.py`.
- F18 accepted: "open" dropped everywhere in the README.

## Retarget to the submission pins (2026-12-06)

- Removed: `TauCeti.NumberTheory.BernoulliPolynomials` / `.ZetaValues` imports (absent at 2fd255d)
  and the names `TauCeti.bernoulli_eval_inv_two`, `TauCeti.bernoulliFun_ratCast`,
  `TauCeti.mk_aeval_bernoulli_eq_bernoulliPowerSeries_mul_rescale_exp`,
  `ZMod.hasSum_mul_zpow_neg_bernoulli` (all post-pin; listed in body.md).
- Own instead: proved API lemmas `bernoulliFun_ratCast`, `bernoulli_eval_inv_two` (3.2) from
  Mathlib's `bernoulliFun_eval_half`; 5.2 order 1 routed through Mathlib's
  `Polynomial.bernoulli_generating_function`; the 4.2 ZMod alternative route dropped.
- `DirichletCharacter.gaussSum_mul_tsum_inv_pow_eq_generalizedBernoulli` is at the pin
  (`DirichletCharacter/LValues.lean`); overlay built, imported, `#check`ed, Scope boundary only.
- New supplier StirlingLahAndBellNumbers (#4336) §1.2 (5.3, 7.3) and §1.3 (7.1): these own the
  factorial-power coefficients and the polynomial Newton expansion that the routes used.
- ExponentialFormulaAndLabelledStructures §2.2 is now the single route of 5.3 negative orders;
  the 7.1 alternative and the Mathlib-only alternative of 5.3 were dropped.
- Copies made textually verbatim (SOPG with `ℝ[X]`/`R[X]`, FLI `powOf` with `A⟦X⟧`).
- Locator fix: DLMF Table 24.15.1 is on p. 596; Roman p. 99 negative-order formula carries the
  index shift `n + k ↦ n`. All DLMF, Roman and Comtet locators re-read (work dir dlmf.txt,
  roman.txt, comtet.txt).
- Check scripts rerun: checks.py, checks2.py ALL OK.
