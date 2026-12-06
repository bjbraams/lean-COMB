# Working notes: FiniteOperatorCalculus (not part of the roadmap)

These notes record how the roadmap was assembled. They are not part of the roadmap and are not
meant for the pull request except where marked.

## GAPS entry → README target

- 11.1 (shift-invariant operators ≅ `K⟦t⟧`, indicator, representation): 1.1–1.3, all Lean-named;
  Boole's formula and `Δ = e^D − 1` are prose in 1.2 (Tau Ceti owns `Eᵃ = e^{aD}`).
- 11.2 (delta operators for general `f′(0)`, basic sequences, named pairs): 3.1, 3.2, 3.4; the
  Abel pair `D Eᶻ` is 5.4; `D ↔ xⁿ` is prose in 3.4.
- 11.3 (binomial type and its egf): 3.3; the egf form is a prose corollary of 3.2 and 3.3.
- 11.4 (expansion theorem): 5.1, both the operator form on each polynomial and the series form;
  the isomorphism theorem relative to `Q` is prose.
- 11.5 (Pincherle derivative, transfer formulas): 5.2, 5.3.
- 11.6 (Sheffer identity, `sₙ = S⁻¹pₙ`): 4.1; the lowering criterion for general `f′(0)` and
  `s₀` is a prose corollary of OPG 10.3.
- 11.7 (binomial form, Appell group): 4.2 (binomial form), 6.4 (Appell subgroup); the
  isomorphism with the units and commutativity are prose from BPRA 2.3.
- 11.8 (connection constants): 6.5, with Stirling and Lah instances in prose and Checks.
- 11.9 (Abel identities): 5.4, over every commutative ring.
- 11.11 (umbral composition): 6.1, 6.2.
- 12.5, the Sheffer correspondence: 2.2 (row polynomials) and 6.3 (group isomorphism); the
  arrays themselves are BPRA 6.1–6.4.
- 11.10 (classical umbral calculus) is outside ROADMAP_PLANS §2.1 for this roadmap and is listed
  in Beyond.

## Decisions

- **Ring.** A commutative `ℚ`-algebra `A`, with units in place of nonzero constants. The
  representation theorem works over `A` because shift invariance gives agreement at all natural
  numbers, and Tau Ceti's `Polynomial.eq_zero_of_eval_natCast_eq_zero` with Mathlib's
  `HasUniqueDiv.of_module_rat` closes it. `isBinomialType_iff` is over `A` with the extra
  hypotheses `p 0 = 1` and `IsUnit ((p 1).coeff 1)` (coordinator decision on F06); the field
  statement is a prose corollary. Abel's identity is over every commutative ring by the
  universal `ℚ[x, y, z]` argument.
- **Action.** OPG's `derivativeAction` is a function `R[X] → R[X]`. The roadmap owns the linear
  map `derivativeActionₗ` (defined by `Polynomial.lsum` on monomials) and proves agreement,
  so the algebra structure lives on `Module.End`. OPG places `derivativeAction` and `IsSheffer`
  in namespace `Polynomial`; its Suggested.lean declares them at the top level of its file, and
  the copies here are verbatim in namespace `COMB`.
- **`shefferPoly` defined by the generating function** rather than as the row polynomial of
  `expRiordanArray` (lean-COMB's choice). This matches OPG's `IsSheffer` and makes 2.3's operator
  rules definitional; the row-polynomial form is `coeff_shefferPoly`.
- **`IsShefferSequence` by the generating function** (`g`, `φ` with `f(φ) = t`), with the
  lowering characterization left as a prose corollary of OPG 10.3 so that `isSheffer_iff` is not
  re-owned. The basic-sequence existence and uniqueness (3.2) is owned for every delta operator,
  by a route through 2.3 that does not use OPG.
- **`pincherleDeriv`**, not `pincherle`: SpecialFunctionsEiLiErfIncompleteGamma on main uses
  `pincherle` for Pincherle's continued-fraction theorem.
- **Touchard coefficients** come from Tau Ceti's `TauCeti.fwdDiff_iter_pow_apply_zero` rather than
  from ExponentialFormulaAndLabelledStructures 2.2 (#3561), keeping the depends-on block empty
  outside the family, as ROADMAP_PLANS §3 requires.
- **Transfer formulas** use FormalLagrangeInversion 4.1 and the power corollary of 4.3; the
  coefficient match is `n!/k! · k/n = (n − 1)!/(k − 1)!`. The second formula and the recurrence
  follow from the first with the Pincherle definition (RKO's own order of proof).
- **Abel's Sheffer sequence** `(x − nz)ⁿ` uses OPG's lowering criterion directly: `f = t e^{zt}`
  has `f′(0) = 1` and `s₀ = 1`, so the normalized form applies without rescaling.
- **Junk values.** `shefferPoly g φ` with `φ(0)` not nilpotent is `0` for every `n` (the
  substitution is junk); with `φ(0)` nilpotent but nonzero it is a genuine substitution. Every
  theorem that needs `φ(0) = 0` carries it. `mk_shefferPoly` and `shefferPoly_X_mul` hold
  without it.
- **Combined headlines.** Following ROADMAP-LESSONS ("every conclusion is a conjunct"),
  `derivativeActionₗ_algebra`, `taylor_mem_shiftInvariant`, `mem_shiftInvariant_iff`,
  `natDegree_shefferPoly`, `IsDeltaOperator.apply_eq_zero_iff`, the named pairs,
  `IsBasicSequence.transfer` and `umbralComp_assoc` state all their conclusions as
  conjunctions. `RiordanGroup.toSheffer_mul`, `_one`, `_injective` and `range_toSheffer` are
  separate headlines (coordinator decision).
- **Degenerate cases tested.** Trivial ring: `IsBasicSequence` is unsatisfiable (degrees), so the
  headlines with `[Nontrivial A]` are exactly those whose conclusion asserts existence or a
  degree; the others hold vacuously or trivially. `z = 0` in 5.4 gives the binomial theorem;
  `f = h` in 6.5 gives the identity; `g = 1`, `φ = t` in 2.1 gives `xⁿ`; `n = 0` in every
  recurrence.

## Ownership evidence

- OPG 10.3 (main, `TauCetiRoadmap/SpecialFunctionsOrthogonalPolynomialsGeneral/README.md`
  lines 1127–1160): `isSheffer_iff` for `u(0) = 0`, `u′(0) = 1`, Ismail Theorem 10.1.4; the
  remark that `v(D)` commutes with translations and is a delta operator; `isSheffer_bernoulli`;
  Hermite. Its Suggested.lean supplies the verbatim `derivativeAction` and `IsSheffer`. Its 10.1
  owns `bwdDiff` on functions. Its Prior formalization cites Mathlib PR #39498 by title.
- BPRA (family, pre-review): 2.1 `riordanAction`, `RiordanGroup`, `d`, `h`, product law; 2.3
  `appellSubgroup`, `lagrangeSubgroup`, membership; 6.1 `expRiordanArray`; 6.2 product with
  row-polynomial corollary; 6.3 `toExpMatrix` with `_mul`, `_one`, `_injective`. Its Downstream
  and Scope name this roadmap for the Sheffer correspondence and umbral composition. Copies
  checked verbatim against `Roadmaps/BellPolynomialsAndRiordanArrays/Suggested.lean`.
- FLI (family): 4.1 `lagrangeSolution`, 4.3 power corollary, 7.2 tree function; its Downstream
  names this roadmap.
- SLB (family): 1.1, 4.2, 6.1, 6.4; its Downstream expects connection constants here.
- ENP (family): 1.2, 1.5 Euler polynomials Appell and Sheffer.
- ClassicalArithmeticCompletion 3.38 (main): Gregory–Newton expansion in binomial polynomials.
- Tau Ceti at the pin (`d91980bd`), verified by `#check` in Suggested.lean:
  `Polynomial.taylorExp_smul_derivative'`, `Derivation.taylorExp_apply_eq_sum`,
  `Polynomial.eq_zero_of_eval_natCast_eq_zero`, `TauCeti.fwdDiff_descPochhammer_succ_eval`,
  `TauCeti.monic_descPochhammer`, `TauCeti.fwdDiff_iter_pow_apply_zero`,
  `TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval`, `TauCeti.FormalCoordinate`.
- survey-B §11: 11.1, 11.3–11.5, 11.8, 11.9, 11.11 unowned; 11.2, 11.6, 11.7 partly OPG; 12.5
  unowned.

## Locators

Spot-checked in the PDFs (pdftotext): RKO printed page = PDF index + 683 (pp. 687–747,
including p. 688 basic polynomials and Proposition 3, p. 696 Rodrigues formula (4) and
invertibility of `Q′`, p. 698 Sheffer definition and Proposition 1, p. 699 Theorem 6, p. 702
Propositions 4–5, p. 703 Proposition 6 and Section 6, pp. 742–747 examples). Roman printed page
= index − 10 (Theorems 2.2.7–2.5.x, 3.4.6, 3.5.5, 3.7.1, 3.8.1, §4.1.3, §4.1.5, (4.1.9), Ch. 5
§1). Kung–Rota–Yan printed page = index − 12 (4.3.1–4.3.10, 4.4.1, 4.5.3, pp. 197, 209, 214).
Shapiro et al. Theorems 6.12–6.14 on pp. 140–142. Comtet Theorem B p. 128, [1f] p. 129,
Theorem C p. 130. Roman (2.2.2), (2.2.3) are from SYNOPSIS and not re-read.

## Numerical checks (notes/)

`notes/checks.py` (sympy, exact) recomputes every Check number of the README; `notes/checks.out`
is its output: 91 lines, all PASS, including the negative controls (marked "(negative)", each
asserting that the property fails).

## For the PR description

- Depends-on: none outside the family. Family suppliers, to be filed first:
  BellPolynomialsAndRiordanArrays (2.1, 2.3, 6.1–6.3; definitions copied verbatim),
  FormalLagrangeInversion (4.1, 4.3, 7.2), StirlingLahAndBellNumbers (1.1, 4.2, 6.1, 6.4),
  EulerAndNorlundPolynomials (1.2, 1.5, prose only). On main:
  SpecialFunctionsOrthogonalPolynomialsGeneral 10.3 (definitions copied verbatim) and
  ClassicalArithmeticCompletion 3.38 (border only).
- Related Tau Ceti work after the pin: `TauCeti/Algebra/Group/BackwardDiff.lean` (`bwdDiff` and
  iterates) and `bwdDiff_iter_ascPochhammer_eval` in `TauCeti/RingTheory/Polynomial/Pochhammer.lean`,
  the function form of the backward-difference pair of 3.4. survey-B finds nothing post-pin on
  Sheffer sequences, umbral calculus or Abel identities.
- Mathlib PRs #39410 (Hopf algebra structure on polynomials), #39465 (delta operators and Rota's
  classification) and #39498 (umbral operators via generating functions), each depending on the
  previous, were all closed without merge on 2026-08-16 (verified read-only with
  `gh api repos/leanprover-community/mathlib4/pulls/<n>`). The README cites them in Prior
  formalization.
- Counts: 6 layers, 21 subsections; 55 headline bullets carrying a Lean name, of which 53
  sorried theorems; 15 owned definitions (`derivativeActionₗ`, `shiftInvariant`, `indicator`,
  `shefferPoly`, `IsDeltaOperator`, `IsBasicSequence`, `IsBinomialType`, `touchard`,
  `IsShefferSequence`, `IsAppell`, `pincherleDeriv`, `abelPolynomial`, `umbralLinearMap`,
  `umbralComp`, `RiordanGroup.toSheffer`), plus 10 verbatim local copies (`derivativeAction`,
  `IsSheffer`, `riordanAction`, `RiordanGroup`, `RiordanGroup.d`, `RiordanGroup.h`,
  `RiordanGroup.appellSubgroup`, `RiordanGroup.lagrangeSubgroup`, `expRiordanArray`,
  `RiordanGroup.toExpMatrix`); about 22 prose targets; 78 Check bullets, 27 negative controls.

## Open questions

- `isShefferSequence_X_sub_C_pow` relies on OPG's lowering criterion as a route step. If OPG
  restates it, the route changes but not the statement.

## Pre-review round 1

Review: `rm/review-FiniteOperatorCalculus.md`, 14 findings (P2–P3). Each was verified.
- F01 (accepted): Conventions bullet "Sheffer pairs" states the row-polynomial convention and the
  translation to Roman's `(1/g(φ̄), φ̄)` (Shapiro et al. Theorem 6.12); Roman 2.3.4 dropped from
  `mk_shefferPoly`; "in Roman's convention" added at 4.1, 6.2, 6.3 in both files.
- F02 (accepted): SLB 1.2 and SpecialFunctionsGamma 4.3 (linked, on main) named as owners of the
  `(x)ₙ` and Lah expansions, with SLB 6.3 as the prose corollary over every commutative ring.
- F03 (accepted): #39410, #39465, #39498 cited by title and content; closure verified via the
  GitHub API and stated.
- F04 (accepted): lean-COMB lacks the decomposition delta ⇒ `D P`, not the converse.
- F05 (accepted): junk value occurs when `φ(0)` is not nilpotent; notes corrected.
- F06 (accepted, ℚ-algebra form): route by the polynomial identity in `A[x, y]`, `∂ₓF = uF`
  and `F e^{−xu}` constant; the two counterexamples are Checks; the field statement is prose.
- F07 (accepted): `[Nontrivial A]` dropped from `IsDeltaOperator.apply_eq_zero_iff`,
  `isShefferSequence_iff_exists_unit`, `IsBasicSequence.eq_sum_connection` (trivial ring checked).
- F08 (accepted, verified in the PDF): umbral composition is Roman §3.4, (3.4.4), p. 41.
- F09 (accepted, verified): Roman Example 2 is pp. 28–29.
- F10 (accepted): docstring locators synchronized with the README.
- F11 (accepted): docstring names fixed; `isSheffer_iff` written in prose.
- F12 (accepted, verified): Comtet [1e], p. 129, for polynomials; Theorem C moved to Beyond.
- F13 (accepted): Newton check uses `a = 5/2`.
- F14 (accepted): `Subalgebra.mem_centralizer_iff` added to 1.2 Needs and the Mathlib contract.
- Coordinator: 3.1 credits OPG 10.3 for the `v′(0) = 1` case; `toSheffer_mul` split into four
  headlines; BPRA names unchanged.
No finding was rejected.
