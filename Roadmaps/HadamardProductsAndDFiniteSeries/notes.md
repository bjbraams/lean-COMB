# HadamardProductsAndDFiniteSeries: working notes

## GAPS → README target map

- GAPS 2.5, algebraic series form a subring containing the rational series: Mathlib's
  `Subalgebra.algebraicClosure K[X] K⟦X⟧` plus `Sequences.IsRational.isAlgebraic` (3.1).
- GAPS 2.5, Hadamard product of two rational series is rational:
  `Sequences.IsRational.hadamard` (2.2), over every field.
- GAPS 2.5, rational ⊙ algebraic is algebraic in characteristic 0:
  `Sequences.IsRational.isAlgebraic_hadamard` (4.1).
- GAPS 2.5, diagonal of a bivariate rational series is algebraic:
  `MvPowerSeries.IsRational.isAlgebraic_diagonal` (4.2), over every field.
- GAPS 2.5 definitions: `PowerSeries.hadamard` (1.1), `MvPowerSeries.diagonal` (1.2),
  `MvPowerSeries.IsRational` (2.3); one-variable rationality consumed from CAC 2.26.
- GAPS 2.6, D-finite ⇔ P-recursive: Tau Ceti's `PowerSeries.isDFinite_iff_pRecursive`
  (consumed); its right-hand side is the body of the owned `IsPRecursive` (5.1).
- GAPS 2.6, closure under sums and products: Tau Ceti (consumed); subalgebra
  `dfiniteSubalgebra` (5.2).
- GAPS 2.6, closure under Hadamard products: `PowerSeries.IsDFinite.hadamard` (6.1).
- GAPS 2.6, algebraic ⇒ D-finite: `PowerSeries.isDFinite_of_isAlgebraic` (6.2), with the order
  bound `dfiniteOrder_le_natDegree` in characteristic 0.
- GAPS 2.6, algebraic substitution: `PowerSeries.IsDFinite.subst` (6.3).
- Basic API added for a library: Layer 1 lemmas, 2.1, 2.3 API, 3.1, 5.1 closure items, 5.2.

## Decisions

- Characteristic. GAPS 2.6 assumes characteristic 0. Over a field of characteristic `p` every
  series is D-finite (`(d⁄dX)^[p] = 0`, Stanley EC2 Note p. 206), so 6.1–6.3 are stated over
  every field and proved by cases; lean-COMB assumes `CharZero` for 6.2 and 6.3. The order bound
  of 6.2 and the derivative of 3.1 keep `[CharZero K]` (both fail in characteristic `p`:
  `X^p` has derivative 0 and `y^p − X` has `P_Y = 0`).
- One-variable rationality is the verbatim CAC 2.26 predicate (`Q.coeff 0 ≠ 0`); 2.1 proves the
  equivalence with an arbitrary nonzero denominator, which lean-COMB uses as its definition.
- `MvPowerSeries.IsRational` is owned (CAC has only one variable), with `Q ≠ 0`; its link to CAC
  is `isRational_toMvPowerSeries_iff`.
- `IsPRecursive` is owned with exactly the form of Tau Ceti's P-recursive condition, so that
  `isDFinite_iff_isPRecursive` is an unfolding; owning the predicate gives a home for the
  sequence-side closure lemmas (products, shifts, tails, partial sums) used by 6.1.
- The diagonal is defined for any `[Fintype σ]`; 4.2 is stated for `Fin 2`. Diagonals in three
  or more variables are Beyond (not algebraic in general).
- `isAlgebraic_rescale` needs no `a ≠ 0` (lean-COMB's version has it); `rescale 0 g` is constant.
- `factorial_smul_hadamard_mk_choose` is stated over every commutative ring by multiplying by
  `m!` instead of dividing (lean-COMB's `hadamard_mk_choose_eq` needs `CharZero`).
- 6.1 is stated at Tau Ceti's generality `[Field k] [CommRing K] [Algebra k K]`; 6.2 and 6.3
  over a field `K` with `k = K` (algebraicity is over `K[X]`).
- Junk values: `PowerSeries.inv` and `MvPowerSeries.inv` are `0` off units and the inversion
  statements hold with that value; substitution statements carry `constantCoeff g = 0`;
  `dfiniteOrder` statements carry D-finiteness hypotheses (6.2's bound needs none since the
  series is then D-finite).
- Prior-formalization names (lean-COMB 8341dcc) are plain text in the README, per the brief's
  addendum; they are not declarations of `Suggested.lean`.

## Ownership evidence

- Main roadmaps (scratch `rm/mainlist.txt`), case-sensitive search for Hadamard, diagonal,
  D-finite, holonomic, P-recursive: only DiophantineApproximationAndTranscendence §5.1 (consumes
  `IsDFinite`, owns minimal equations and singular points), DAT PartII §0.4 (Eisenstein
  denominators) and §4.1 (ℚ̄ → ℚ descent of annihilators), CAC §§2.26, 2.34, 2.59, 2.67–2.68.
- Open PRs (scratch `rm/openprs.txt`, `rm/prs*.json`): AnalyticCombinatoricsSingularityAnalysis
  lists analytic Hadamard closure as Beyond; TransferMatrixMethod owns transfer-matrix rational
  GFs. No other owner of Hadamard products, diagonals or D-finite closure.
- Family siblings (ROADMAP_PLANS §2): HypergeometricTermsAndCreativeTelescoping (unfiled) owns
  hypergeometric terms and Gosper/Zeilberger; described in Scope without its name.
- Tau Ceti at the pin d91980bd: `DFinite/Basic.lean`, `DFinite/Order.lean`; no Hadamard product,
  no diagonal, no algebraic ⇒ D-finite, no substitution closure. Mathlib fc4f59e5: none either.

## Numerical checks

`notes/checks.py` (sympy, exact arithmetic) recomputes every identity and number of the README
Checks; its output is `notes/checks.out` (all OK). `notes/codespans.py` lists README code spans
that look like Lean names and are absent from `Suggested.lean` (only prior-formalization names
and formula letters remain) and lines over 100 characters (none).

## For the PR description

- Depends on: none (consumes ClassicalArithmeticCompletion §2.26 on main and Tau Ceti at the pin).
- Counts: 6 layers; 57 Lean-named headlines (50 theorems, 7 owned definitions: `hadamard`,
  `hadamardBilin`, `diagonal`, `diagonalLinearMap`, `MvPowerSeries.IsRational`, `IsPRecursive`,
  `dfiniteSubalgebra`), 50 `sorry`; one verbatim local copy (`Sequences.IsRational`, CAC 2.26).
- Related Tau Ceti work after the pin (origin/main 221e0a93): `isDFinite_derivative_iff`
  (D-finiteness reflected by differentiation, i.e. 5.2's integration item),
  `isDFinite_mk_coeff_add_one_iff`, `isDFinite_mk_coeff_add_iff` (shifts),
  `isDFinite_polynomial_smul_iff`, `isDFinite_algebraMap_mul_iff`, `isDFinite_one_sub_X_mul_iff`
  in `TauCeti/RingTheory/PowerSeries/DFinite/Basic.lean`; and new files
  `DFinite/Algebraic.lean` (coefficients in a number field), `DFinite/Borel.lean`,
  `DFinite/Singular.lean`. None gives Hadamard closure, diagonals, algebraic ⇒ D-finite or
  substitution. If the pin moves, 5.2's `IsDFinite.of_derivative` becomes a consumed result.
- Locators checked against the printed books (EC1, EC2 2nd ed., FS, KP, Lando, Melczer).

## Open questions

- Should `IsPRecursive` live in Tau Ceti next to `isDFinite_iff_pRecursive` (so that the
  P-recursive equivalence is stated once), or stay owned here?
- 4.1 in characteristic `p` (Stanley Ex. 6.11: algebraic ⊙ algebraic is algebraic) is Beyond;
  it may belong with the Christol material of CAC §§2.67–2.68.
- Whether to state 4.2 for `[Fintype σ]` with two variables via `Fin 2` only, or to add the
  `Unit`/one-variable degenerate case of algebraicity as a separate lemma.

## Pre-review round 1

All twelve findings were checked against the sources and accepted; none was rejected.
- F01: `isDFinite_iff_isPRecursive` and `IsPRecursive.add` removed; the equivalence and sums are
  prose in 5.1 and Scope, consuming `PowerSeries.isDFinite_iff_pRecursive`; Summary attributes the
  equivalence to Tau Ceti.
- F02: 2.1 route normalises the last (highest-index) nonzero coefficient.
- F03: 4.2 route adds the reduction to `y ∤ Q` (cancel `y` from `Q` and `P`), giving
  `R(s, 0) = sᵈ Q(s, 0) ≠ 0`.
- F04: EC2 p. 230 attributes only Theorem 6.3.3 to Furstenberg (checked); the converse is now cited
  by title only (Furstenberg, "Algebraic functions over finite fields").
- F05: Exercise 6.3 is on printed p. 233 (the pdftotext page marker "233" is a footer); fixed in
  Beyond and References.
- F06: the sec negative control is stated over `K = ℂ` directly, without `tower_top`;
  `tower_top` removed from the 6.3 Needs, the contract and the `#check`s. New checks: `1 − cos`
  satisfies `y‴ + y′ = 0`, and `(1 − X)⁻¹` composed with `1 − cos X` is sec.
- F07: Prior formalization in plain text with the given opening sentence.
- F08: broken code span and split roadmap name rejoined.
- F09: `#check`s and Needs/contract entries for `Polynomial.compRingHom`, `Polynomial.derivative`.
- F10: `isPRecursive_factorial` removed; `n!` stays a Check with its EC2 locator.
- F11: Checks added for `dfiniteSubalgebra` (negative control `∑ X^(2ⁿ)` over `ℚ` versus `ZMod 2`;
  a product member), `hadamardBilin` (a bilinear instance) and `diagonalLinearMap` (a linear
  instance), all recomputed in `notes/checks.py`.
- F12: the copied definition sits under "Copied from ClassicalArithmeticCompletion §2.26".

## Retarget to the submission pins (2026-12-06)

- Pins: Mathlib 1b1ccf4, Tau Ceti 2fd255d. At 2fd255d `PowerSeries.IsDFinite` exists, in the single
  module `TauCeti/RingTheory/PowerSeries/DFinite.lean` (add, neg, sub, mul, derivative,
  iterate_derivative, tower_top, polynomial, algebraMap, zero, one, exp, the two criteria); it is
  consumed, not redefined. Absent at the pin: `isDFinite_iff_pRecursive`, `isDFinite_mk_pow`,
  `dfiniteOrder`, `dfiniteOrder_le`, `IsDFinite.exists_minimal_equation` (all in the later
  `DFinite/Basic.lean`, `DFinite/Order.lean`); Mathlib `Transcendental.of_not_isUnit` is absent at
  1b1ccf4 (replaced by `IsAlgebraic.isIntegral` + `IsIntegral.isUnit`).
- Owned now: `PowerSeries.isDFinite_iff_isPRecursive` (5.1, EC2 Prop. 6.4.3 p. 204; Stanley's proof
  works over every field and every k-algebra K: the top coefficient is a sum of c_ij times monic
  polynomials of distinct degrees; the converse uses the falling-factorial basis and the
  differentiation trick of EC2 Prop. 6.4.1 (iii)⇒(i), p. 203).
- `dfiniteOrder` is owned by DAT §5.1 on main ("Define dfiniteOrder k f as the least order"), so it
  is not defined here; the order bounds are restated as existence of an equation of order at most
  `r + s`, `r s`, `P.natDegree` (`exists_equation_add_le`, `exists_equation_mul_le`,
  `exists_equation_le_natDegree`), which is Melczer Prop. 2.15(1)(2) p. 61 verbatim in form.
- `isDFinite_mk_pow` dropped: partial sums now by a direct recurrence; rescaling via 5.1.
- Namespace `TauCetiRoadmap.HadamardProductsAndDFiniteSeries`; 51 sorry; 7 owned definitions plus
  the copy of CAC §2.26.
