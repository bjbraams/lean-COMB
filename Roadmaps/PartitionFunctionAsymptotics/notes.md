# PartitionFunctionAsymptotics: working notes

Draft of the PartitionFunctionAsymptotics roadmap of `ROADMAP_PLANS.md` §2. Not submitted. Not
part of the roadmap. Retargeted 2026-12-06 to the submission pins Mathlib 1b1ccf4 and Tau Ceti
2fd255d (namespace TauCetiRoadmap.PartitionFunctionAsymptotics); compiled there with
`scratch_comb/compile.sh`. Earlier: `Suggested.lean` compiled against Mathlib (fc4f59e5) and Tau Ceti
(d91980bd) with `declaration uses 'sorry'` warnings only (38 of them, no other diagnostics):
`lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false
Roadmaps/PartitionFunctionAsymptotics/Suggested.lean`.

Size: 5 layers, 16 numbered subsections, 49 bold headline bullets (37 with a Lean name), 6 owned
definitions (`YoungDiagram.durfeeSize`, `YoungDiagram.frobeniusArms`,
`YoungDiagram.frobeniusLegs`, `Nat.Partition.selfConjugates`, `partitionGenFun`, `saddleCone`).

## GAPS entry → README target

- 10.8 (divisor sums, `n p(n) = ∑ σ(k) p(n − k)`): 1.2, as the case `S = ⊤` (prose) of the
  Lean-named restricted recurrence `Nat.Partition.mul_card_restricted_eq_sum` (DLMF 26.10.11), with
  1.1 for the multiplicity count and 1.3 `PowerSeries.X_mul_derivative_pentagonalSeries` for the
  formal logarithmic derivative `qE′/E = −∑ σ(n) qⁿ` named in survey-C.
- 10.9, self-conjugate part: 2.3 `card_selfConjugates_eq_card_oddDistincts` and
  `hasProd_selfConjugates`; 2.4 `card_selfConjugates_durfeeSize` with the series identity in prose.
  The Durfee identity `1/(q; q)_∞ = ∑ q^{k²}/(q; q)_k²` stays with QS 4.3 (named, prose). The
  Frobenius layer 2.1–2.2 is library API that the self-conjugate results need.
- 16.6 (Hardy–Ramanujan): 5.1 `isEquivalent_card_partition`, through the layered route requested
  in the brief: modular estimate of `log P(e^{−t})` (3.4), minor-arc bound (3.5), major-arc
  approximation (4.2), general coefficient theorem (4.3).
- Added, same machinery: distinct parts (5.2, FS Note VIII.24, DLMF 26.10.16) and self-conjugate
  partitions (5.3, adaptation; no read source states the constant, which is checked numerically).

## Decisions

- **Analytic identities through Mathlib's `eulerFunction`.** 3.1
  `partitionGenFun_mul_eulerFunction` (Cauchy product of `Π` and the pentagonal series) gives
  nonvanishing and the product form; 5.2–5.3 obtain their eta quotients as Cauchy products of
  `Π`, `expand 4 Π` and `expand 2 E`, so ClassicalArithmeticCompletion 2.31 is not a supplier.
- **One analytic function.** `partitionGenFun q = ∑' p(n) qⁿ` (junk `0` off the disc) rather
  than lean-COMB's `eulerProd z = ∏' (1 − e^{−z(n+1)})` in the half-plane variable: the counting
  statements (5.2, 5.3) are naturally in `q`, and the coefficient theorem 4.3 is stated for
  `F(z) = ∑ aₙ e^{−nz}` so that `F = partitionGenFun ∘ (e^{−·})` and its quotients plug in.
- **General coefficient theorem.** 4.3 takes `(A, β, C)` and two hypotheses (cone limit, minor-arc
  bound with a saving `e^{−c/t}`), so that the three applications share one major arc (4.2).
  The cone `|Im z| ≤ Re z` matches the major arc `|θ| ≤ tₙ`; with it `Re(1/(1 + iv)) ≥ 1/2`
  gives the Gaussian domination.
- **Exact log estimate.** 3.4 is a two-sided bound valid for all `t > 0` (error
  `log P(e^{−4π²/t}) ∈ [0, e^{−s}/(1 − e^{−s})²]`), stronger than FS (67)'s `O(t²)`; it is the
  modular estimate the brief asks to expose.
- **Explicit minor arcs** for `0 < t ≤ 1/20`, `t ≤ |θ| ≤ π`, with savings `1/(11t)`, `1/(22t)`,
  `1/(132t)` for `P`, `D`, `S`; the comparison forms (`norm_partitionGenFun_le_mul_exp` and
  siblings) are the reusable pieces.
- **Distinct-parts count written `Q(n)`** (Flajolet–Sedgewick's `Qₙ`), to keep `q` for the
  variable.
- **Restricted recurrence as the Lean headline.** GAPS 10.8 is the case `S = ⊤`; the
  restricted form costs nothing extra in the combinatorial route and gives DLMF 26.10.6 and 26.9.9.
- **Frobenius coordinates owned here.** No roadmap on main owns Durfee size or Frobenius
  coordinates (survey-C: Tau Ceti `durfeeSize` exists only post-pin). The definitions are kept
  minimal (`durfeeSize` as a card of diagonal cells; arms as an image `Finset`).
- **Namespaces in Suggested.lean.** Extensions of Mathlib namespaces are written
  `COMB.Nat.Partition` and `COMB.YoungDiagram`; inside them Mathlib's names are reached with
  `_root_`, and the `durfeeSize`/`frobeniusArms` functions are applied as functions, not with
  dot notation (dot notation on `_root_.YoungDiagram` does not see `COMB.YoungDiagram`).

## Ownership evidence

- survey-C: 10.8 and 16.6 UNOWNED on main and in open PRs; 10.9(b) UNOWNED, 10.9(a) owned in
  another form by QS 4.3. Borders checked: QS 3.5/4.1/4.3, ModularForms 0.1–0.2,
  SpecialFunctionsTheta 5.1, ASPIV 3.3, AE Layer 5, CAC 2.31, and the open singularity-analysis
  roadmap (Layer 6 Hayman; Beyond: Tauberian transfers), cited in prose only.
- ModularForms 0.2 is not a supplier: only `γ = S` is used, which is Mathlib's
  `ModularForm.eta_comp_eq_csqrt_I_inv` at the pin. AE Layer 5 is not a supplier: its Laplace
  method has a fixed phase, and the major arc here has an `n`-dependent amplitude.

## Numerical checks

- `notes/check_combinatorics.py` → `notes/check_combinatorics.out`: Layer 1 identities
  (multiplicity counts, restricted recurrences for five predicates, distinct parts, pentagonal
  logarithmic derivative to `k = 30`), Layer 2 (Durfee size and Frobenius coordinates of the
  Stanley examples, Frobenius bijection and size formula for `n ≤ 20`, `sc(n) =
  #oddDistincts(n)` and the product for `n ≤ 40`, Charalambides/Stanley hook examples, Durfee
  decomposition for `n ≤ 40`, `k < 7`), Layer 5 eta quotients to degree 60, negative controls.
- `notes/check_analytic.py` → `notes/check_analytic.out` (mpmath, 50 digits; minor arcs in
  double precision from the logarithmic series): DLMF values of `p(100)`, `p(200)`; 3.1–3.2
  bounds; eta relation and modular law at three points (40 digits); the log estimate at
  `t = 0.01, 0.1, 1, 10`; explicit minor-arc bounds on 3000-point grids at
  `t = 0.05, 0.02, 0.01` (max excess `−15.5`, `−37.4`, `−74.0` for `P`); constants of 4.3; ratios
  at `n = 100, 1000, 10000`; normalized major-arc integral `1.6950`, `1.7477`, `1.7646` against
  `√π = 1.7725`.

## Pre-review round 1

All 14 findings were checked and accepted.
- F01: explicit D and S minor-arc bounds are separate Lean theorems
  (`norm_partitionGenFun_div_exp_neg_le_of_le_abs`,
  `norm_selfConjugates_genFun_exp_neg_le_of_le_abs`).
- F02: verified at the pin (`Mathlib/Combinatorics/Enumerative/Pentagonal/EulerFunction.lean`:
  `eulerFunction`, `hasSum_eulerFunction_pentagonalSeries`, `hasProd_eulerFunction`, root
  namespace, complete normed commutative ring with `‖x‖ < 1`). 3.1 now has
  `partitionGenFun_mul_eulerFunction`; 3.3 identifies the eta product through
  `hasProd_eulerFunction`; 5.2–5.3 use Cauchy products with `PowerSeries.expand` instead of
  CAC 2.31 (dropped from suppliers, Summary and contracts); the uniqueness-of-Taylor-coefficients
  step is avoided altogether. `ModularForm.multipliableLocallyUniformlyOn_one_sub_pow` stays only
  in 3.3's contract (holomorphy of the product).
- F03: FS (63) re-quoted as the upper bound `log P(x) < (x/(1 − x)) π²/6`, adapted by
  `1/(e^t − 1) ≤ 1/t`.
- F04: DLMF 26.10.2 is p. 627 (route and References).
- F05: file references removed from Checks; ranges stated inline.
- F06: the `(2π)^{−1/2}` is `C`, not part of the integral (the listed values are without it).
- F07: `β = ½`, `C = π^{−1/2}` stated.
- F08: three quotations paraphrased.
- F09: `#check @Asymptotics.IsEquivalent` added.
- F10: renamed `PowerSeries.X_mul_derivative_pentagonalSeries` (in `COMB.PowerSeries`).
- F11: `partitionGenFun_ne_zero` replaced by the Euler-function identity with nonvanishing as a
  prose corollary; `norm_partitionGenFun_le` holds for every `q` (hypothesis dropped); `hC`
  dropped from 4.3 (forced by the major-arc hypothesis, stated in prose).
- F12: reference-style links for SpecialFunctionsTheta and ArithmeticStatisticsPartIV (directory
  names verified in the local TauCetiRoadmap clone).
- F13: Mathlib contract completed; `card_odds_eq_card_distincts` dropped from 5.2 *Needs*.
- F14: one sentence per layer added to the Summary; distinct-parts count renamed `Q(n)`.

## For the PR description

- Depends on open PRs: none. The singularity-analysis roadmap (open PR) is mentioned in prose
  in Scope only.
- Post-pin Tau Ceti (present on Tau Ceti main 6231a9d8, absent at d91980bd), relevant to 10.9:
  `TauCeti/Combinatorics/Young/Durfee.lean` (`durfeeSize`, `durfeeDissection`,
  `card_cells_eq_durfeeDissection`),
  `TauCeti/Combinatorics/Enumerative/Partition/RankGenFunDurfee.lean` (`rankGenFun_eq_durfee`),
  `TauCeti/Combinatorics/Enumerative/Partition/BoundedGenFun.lean`,
  `TauCeti/RingTheory/QCalculus/EulerSquare.lean` (`eulerSqSeries_eq_eulerOddProd`, the q-series
  side of 2.4's series identity, without the self-conjugate count). An implementation should reuse
  the post-pin `durfeeSize` rather than add a second one. No post-pin hits for the divisor-sum
  recurrence or partition asymptotics.

## Open questions

- Whether 1.1–1.3 should move to a general partitions roadmap if one is planned for §10.
- Whether the post-pin Tau Ceti `durfeeSize` (on Young diagrams or partitions; its exact
  signature was not inspected) should replace `YoungDiagram.durfeeSize` here once the pin moves.
