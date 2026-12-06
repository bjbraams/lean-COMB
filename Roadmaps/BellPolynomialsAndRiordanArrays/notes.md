# Working notes: BellPolynomialsAndRiordanArrays (not part of the roadmap)

Pins: Mathlib fc4f59e5, Tau Ceti d91980bd (checkouts under `/ufs/braams/lean-COMB/.lake/packages/`).
Compile: `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false
Roadmaps/BellPolynomialsAndRiordanArrays/Suggested.lean`: 67 `declaration uses 'sorry'`
warnings and nothing else.

## GAPS entry → README target

- 8.3 (partial Bell polynomials):
  - 4.1: definition by set partitions, boundary values, variables, map.
  - 4.2: Multiset.bell count, multinomial form.
  - 4.3: homogeneity, weight, scaling.
  - 4.4: recurrence and powers `PowerSeries.factorial_mul_coeff_pow` (every commutative ring);
    the column egf is prose.
- 8.5 (Faà di Bruno, Bell matrix): 5.1 `PowerSeries.factorial_mul_coeff_subst`; 5.2
  `PowerSeries.eval_partialBell_subst`, with the inverse as a prose corollary; 6.4 the Bell matrix
  as `[1, g]` (prose).
- 8.6 (complete Bell polynomials, cumulants):
  - 4.5: `completeBell`, `eval_completeBell`, `eval_completeBell_add`; the egf and the recurrence
    are prose.
  - 5.3: `egf_eq_subst_exp_iff`, the inverse formula as an equivalence. The forward formula
    `μ = Y(κ)` is EF 1.1 (prose).
- 8.4 (special values; not a selected GAPS entry): 5.4 prose, because StirlingLahAndBellNumbers
  lists it as expected from this roadmap.
- 12.1 (Riordan arrays): Layer 1 (1.1–1.3).
- 12.2 (Riordan group): Layer 2 (2.1–2.3).
- 12.3 (A- and Z-sequences): Layer 3 (3.1–3.3).
- 12.5 (exponential Riordan arrays without Sheffer): Layer 6 (6.1–6.4). The Sheffer
  correspondence goes to FiniteOperatorCalculus.
- 12.6 (Lagrange inversion through the Riordan group): only a prose corollary in 3.1 (FLI 4.3).

## Decisions

- **Riordan group.** The group is the semidirect product
  `R⟦X⟧ˣ ⋊[riordanAction R] (FormalCoordinate R)ᵐᵒᵖ`, as in lean-COMB. The opposite is needed
  because Tau Ceti's product is `φ * ψ = φ(ψ)`. The action body is copied from lean-COMB, where it
  compiles without `sorry`.
- **Infinite matrices.** They are `Matrix ℕ ℕ R`, with products written as explicit finite sums.
  Truncations are stated with `Matrix.submatrix` over `Fin N` instead of a `MonoidHom` into
  `Matrix (Fin N) (Fin N) R`, because a `MonoidHom` definition would need proofs, and definitions
  may not depend on `sorry`.
- **Rogers' theorem.** It is stated without `Nontrivial R` and without `a₀ ≠ 0`. With a unit
  diagonal, `a₀` is forced to be a unit (`M_{n+1,n+1} = a₀ M_{n,n}`). The statement is stronger
  than GAPS 12.3 and lean-COMB's, and it is true over the zero ring.
- **A-series.** `RiordanGroup.aSeries` is defined as `(h/t)(h̄)`, a choice-free definition, with
  `A h̄ = t`, `h = t A(h)` and uniqueness. FLI's `lagrangeSolution` enters only in prose (h is the
  solution) and in the route of 3.2, so no local copy is needed in `Suggested.lean`. For the same
  reason there are no copies of `signedStirlingFirst` or `Nat.lah`: the Stirling and Lah arrays
  are prose targets.
- **Partial Bell polynomials.** They are defined by set partitions, matching EF 1.1's
  `blockProductSum` (Pitman (1.7)). lean-COMB defines them by the recurrence instead. The
  definition takes a `CommSemiring`.
- **Powers, Faà di Bruno and Bell matrices over every commutative ring** (coordinator decision,
  round 1).
  - 4.4 gains the Lean-named headline `PowerSeries.factorial_mul_coeff_pow`. Its route is the
    universal case, as in FLI 4.3: over `ℚ[y]` it is EF 1.1, then it descends to `ℤ[y]` by
    injectivity and specializes to `R`.
  - 5.1 then follows by summing over `k`.
  - 5.2 multiplies both sides by `k!` after replacing `f` by `f − f(0)`. It cancels `k!` in the
    universal domain `ℤ[x; y]` and specializes with `PowerSeries.map_subst`.
  - 5.1 keeps its Lean name.
  - The Universality item is removed from Beyond.
- **Cumulants.** The inverse formula is stated as an iff with `μ₀ = 1`, `κ₀ = 0`. Its forward
  direction (egf equation ⇒ formula) is the GAPS inverse formula. The backward direction makes
  the formula a characterization. Both hypotheses are probed:
  - `μ₀ = 2` makes the left side false while the formula still holds.
  - `κ₀ ≠ 0` makes the substitution junk.
- **Special values.** They are prose: each is one supplier generating function plus the power
  formula of 4.4.
- **Bell matrix multiplicativity.** The route goes through 5.1 and 4.4 rather than through
  exponential Riordan arrays, to avoid a Layer 5 → Layer 6 dependency. The exponential Lagrange
  product is a prose remark in 6.4.
- **Lean names of the Bell results.** `MvPolynomial.partialBell` lives in `COMB.MvPolynomial`.
  Faà di Bruno and the Bell-matrix theorem are `COMB.PowerSeries.*`.

## Ownership evidence

- Survey-B §8:
  - 8.3 is partly EF 1.1 in another form. Unowned: the multinomial form, the link to
    `Multiset.bell`, homogeneity and scaling.
  - 8.5 is unowned.
  - In 8.6 the forward direction is EF 1.1–1.2. Unowned: the inverse formula.
  - Borders:
    - MobiusFunctionsOfLattices 4.1;
    - MathematicalStatisticsHigherOrderAndResampling 4.1, where `cumulant P k` is defined by
      recurrence for laws on ℝ (checked on main, README line 480);
    - FreeProbability (free cumulants only);
    - ShotNoiseAndCampbellTheorem §2.3 (#3204, cumulants of shot noise: probabilistic, not
      consumed);
    - BorelSummability (#3489, Faà di Bruno only in a route).
- Survey-B §12:
  - 12.1–12.3 and 12.5 are unowned.
  - 12.5 borders EF 1.1 and 2.2, SFG 4.3 (`Complex.lah`, consumed via SLB), and OPG 10.3
    (Sheffer, named in Scope).
  - #3337 (total nonnegativity) mentions an external BellRiordanTotalPositivity file in its prior
    formalization only.
- Mathlib at the pin:
  - Present: `Multiset.bell` (closed form, with a TODO that it counts partitions),
    `Nat.bell_eq_sum_partition`, `SemidirectProduct`, analytic Faà di Bruno
    (`FormalMultilinearSeries.taylorComp`, `iteratedDeriv_comp_eq_sum_orderedFinpartition`),
    `ProbabilityTheory.mgf` and `ProbabilityTheory.cgf`.
  - Absent: Riordan arrays, Bell polynomials, formal Faà di Bruno, higher cumulants.
- Tau Ceti at the pin:
  - `TauCeti.FormalCoordinate` (group under composition, `toPowerSeries_mul`, `toPowerSeries_inv`,
    `substAlgEquiv`, `subst_subst`) in `TauCeti/RingTheory/PowerSeries/Coordinate/Basic.lean`;
  - `subst_exp_logOf` and `logOf_subst_exp` in `TauCeti/RingTheory/PowerSeries/Log.lean`;
  - `subst_eq_iff_eq_subst_substInvOfIsUnit` in `SubstInv.lean`.
  - Absent: anything on Riordan arrays or Bell polynomials.
- Every cited Mathlib/Tau Ceti declaration is checked by `#check` in `Suggested.lean`.
- Locators were checked in the text extractions of Shapiro et al. 2022, Comtet 1974 (PDF index =
  printed page + 9), Pitman 2006 and Charalambides 2002. Shapiro:
  - Definition 3.1 p. 47; Examples 3.2 and 3.4 pp. 49–50;
  - Theorems 3.1 p. 50, 3.2 p. 52, 3.6 p. 58, 3.7 p. 59, 3.8 p. 60;
  - Theorems 4.1 p. 70, 4.3 p. 72, 4.4 p. 74, 4.5 p. 75;
  - (6.1.1) p. 124; Theorem 6.6 p. 134; Corollary 6.2 (6.2.16) p. 137.

  Comtet:
  - Theorem 3.3A [3d]–[3e] p. 134;
  - Theorem 3.3B [3g], [3h], [3i], [3i'] p. 135; [3n'] p. 136;
  - Theorem 3.4A [4c] p. 137.

  Pitman:
  - (1.7) and Table 1.1 p. 16; (1.10)–(1.11) p. 17;
  - Exercise 1.2.4 p. 19; Exercise 1.3.1 (1.30) p. 21; (1.56) p. 29.

  Charalambides:
  - Theorem 11.2 (11.10)–(11.11) p. 415; Theorem 11.4 (11.18) p. 420;
  - (11.22) p. 424; Example 11.4 p. 426.

## Numerical checks (notes/)

`notes/checks.py` (output in `notes/checks.out`) recomputes every Check number in exact rational
arithmetic and sympy, with truncation `N = 9`. It covers:
- Layer 1: the Pascal and Catalan arrays, the fundamental theorem and the product law on random
  data, and the wrong-order negative control.
- Layer 2: the inverse, its negative control `1/d`, truncation, the Appell Toeplitz form and Bell
  subgroup closure.
- Layer 3: the A- and Z-sequences of Pascal and Catalan, `d(1 − tZ(h)) = d(0)`, and Lagrange
  entries via `n [tⁿ] hᵏ = k [tⁿ⁻ᵏ] Aⁿ`.
- Layer 4:
  - the B table, which agrees with Pitman Table 1.1;
  - the set-partition definition = the recurrence;
  - the `Multiset.bell` count for every block-size multiset with sum ≤ 7, and the `{0}` control;
  - degree and weight, scaling, Comtet [3n'], Y₀–Y₄, the binomial convolution, the recurrence and
    the Bell numbers.
- Layer 5:
  - Faà di Bruno and Bell-matrix multiplicativity, with the wrong-order control (24 vs 36);
  - Stirling orthogonality via Bell matrices;
  - cumulants of the normal, exponential, Poisson and two-point laws, with the controls;
  - the special values for `n, k ≤ 7`, and the tree value for `1 ≤ k ≤ n`.
- Layer 6:
  - the Pascal, Stirling (both kinds, signed) and Lah exponential arrays for `n, k ≤ 8`;
  - orthogonality, the exponential product law and the conjugation;
  - the exponential fundamental theorem, `[1, g]` = Bell matrix, and the Touchard rows;
  - the exponential A-recurrence (6.2.16), with the negative control.

## For the PR description

- Depends-on: #3561 (ExponentialFormulaAndLabelledStructures; 1.1 definitions copied verbatim,
  1.1–1.2, 2.1–2.2 consumed) and #3906 (MobiusFunctionsOfLattices 4.1, prose corollary of 5.3).
  Family suppliers, to be filed first: FormalLagrangeInversion (4.1, 4.3, 7.2) and
  StirlingLahAndBellNumbers (1.1, 1.4, 4.2, 6.4).
- Related Tau Ceti work after the pin: survey-B finds nothing post-pin on Bell polynomials,
  cumulants, Riordan arrays or Sheffer sequences. Post-pin `TauCeti/Combinatorics/Enumerative/
  Lah.lean` (`lah`, `lah_succ_succ`, `cast_lah_eq_choose_mul_factorial_div`) borders the Lah
  array of 6.4 through StirlingLahAndBellNumbers.
- Counts:
  - 6 layers, 43 Lean-named headline bullets and 9 definition bullets;
  - 22 prose targets;
  - 67 sorried theorems;
  - 15 owned definitions (`riordanArray`, `riordanAction`, `RiordanGroup`, `RiordanGroup.d`,
    `RiordanGroup.h`, `RiordanGroup.mk`, `RiordanGroup.toMatrix`,
    `RiordanGroup.appellSubgroup`, `RiordanGroup.lagrangeSubgroup`, `RiordanGroup.lagrangeHom`,
    `RiordanGroup.aSeries`, `MvPolynomial.partialBell`, `MvPolynomial.completeBell`,
    `expRiordanArray`, `RiordanGroup.toExpMatrix`), plus 2 verbatim local copies (`egf`,
    `blockProductSum`).

## Coordinator decisions (formerly open questions)

- The special values of partial Bell polynomials (GAPS 8.4) stay here as prose targets (5.4).
- FiniteOperatorCalculus is described but not named in the README until it is filed; it is named
  from then on.

## Pre-review round 1

All 14 findings were verified and accepted. No Lean names were renamed; one theorem was added
(`PowerSeries.factorial_mul_coeff_pow`).
- F01: the 5.2 route now first replaces `f` by `f − f(0)`. Control in the script: for
  `f = 1 + t`, `1! [t¹] f²/2! = 1`, while `B_{1,2}(f) = 0`.
- F02: the false Downstream bullet on StirlingLahAndBellNumbers is deleted. Scope says that its
  downstream list names 5.4 and 6.4, and that it consumes nothing from here.
- F03: 4.4 powers, 5.1 and 5.2 are restated over every commutative ring, with the
  universal-coefficient route; see Decisions. Script check over `ℤ`, including `f(0) = 5`.
- F04: the Scope wording on FLI is corrected: FLI 4.3 is the formula, and its Riordan form is
  prose here.
- F05: FLI 4.1's `[t¹] f = φ(0)` and SLB 6.1 are added to the contracts, and SLB 6.1 to the
  *Needs:* of 5.4 and 6.4 and to the Dependencies.
- F06: Scope names SLB 4.1 (column to bivariate) and EF 1.2 (the multiplied form of the 4.5
  recurrence), the latter also in 4.5.
- F07: `subst_eq_iff_eq_subst_substInvOfIsUnit` moves to a Tau Ceti clause in 3.1.
- F08: `eq_substInvOfIsUnit_of_subst_eq_X` and `Nat.bell` are dropped from the contract and
  `Suggested.lean`. `PowerSeries.subst` is added to the *Needs:* of 1.2, and the map lemmas of
  the universal route to the *Needs:* and the contract.
- F09: docstring section numbers are corrected (4.5 for complete Bell, 2.2 for `toMatrix`).
- F10: `hh` is dropped from `riordanArray_succ_succ` (implied by `hA`), and lower triangularity
  from `existsUnique_zSequence` (row `n` is solved by the unit `M n n`). The README bullets are
  adjusted.
- F11: the Conventions say that `egf` names the verbatim local copy, and `blockProductSum` is no
  longer a README code span.
- F12: Prior formalization records the entrywise `toArray_one`, the group-element form of
  `RiordanGroup.existsUnique_zSequence`, the `ℚ`-algebra setting of FaaDiBruno.lean, and adds
  Sheffer.lean `egf_rowPolynomial_expRiordanArray`.
- F13: Charalambides Theorem 11.2 is cited as pp. 414–415.
- F14: the MathematicalStatisticsHigherOrderAndResampling bullet becomes a Scope boundary
  without an assigned step.
