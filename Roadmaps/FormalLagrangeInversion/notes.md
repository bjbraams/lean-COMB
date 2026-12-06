# Working notes: FormalLagrangeInversion

These notes are not part of the roadmap.

## GAPS entry → README target

- 1.7 (powers and roots): 1.1 `powOf` and its API; 1.2 `coeff_powOf_one_add_X`,
  `powOf_one_add_X_eq_binomialSeries`, `powOf_eq_subst_binomialSeries`; 1.3
  `existsUnique_pow_eq`. The rule `((1+x)^a)^b = (1+x)^(ab)` is `powOf_mul`.
- 1.8 (formal ODEs): 2.1 `integral`; 2.2 `derivative_eq_mul_iff`; 2.3
  `existsUnique_derivative_eq_subst` (the GAPS form) and `existsUnique_derivative_eq_eval`
  (Lando's form, any initial value).
- 1.9 (several variables): 3.1 `jacobianAtZero`, chain rule; 3.2
  `existsUnique_subst_inverse_iff` (both directions, over a commutative ring).
- 1.10 (implicit function theorem): 3.3 `existsUnique_subst_eq_zero`.
- 3.1: 4.1 `lagrangeSolution` (existence and uniqueness for arbitrary `φ`), 4.3
  `natCast_mul_coeff_subst_lagrangeSolution` (commutative ring), powers as prose; Laurent `H` and
  integer `k` with `φ(0)` a unit: 4.5.
- 3.2: 4.4 `coeff_subst_lagrangeSolution_mul_invOfUnit`.
- 3.3: 4.2 `zsmul_coeff_substAlgHom_substInvOfIsUnit` (field, Tau Ceti's substitution) and 4.6
  `zsmul_coeff_substOfIsUnit_substInvOfIsUnit` (commutative ring; GAPS had a field of
  characteristic 0 and `n ≠ 0`; the `n = 0` case holds trivially, characteristic is not used).
- 3.4: 6.1 `MvPowerSeries.lagrangeSolution`, 6.2 `MvPowerSeries.coeff_subst_lagrangeSolution`.
- 3.5: 5.1 `List.card_filter_sum_take_rotate_pos` (integers, sum 1); the entries-≤-1 form is
  BGW 2.4 (prose corollary); weighted consequence 5.3 in prose (BGW 2.6 summed over types).
- 15.4: 7.1 `fussCatalan`, `fussCatalanSeries` (all `s ≥ 0`, GAPS had `s ≥ 1`), powers
  `natCast_mul_coeff_powOf_fussCatalanSeries` (`ℚ`-algebra with `BinomialRing`, covering GAPS's
  real `r`); `s`-ary tree count as prose
  corollary of BGW 2.6.
- 15.5: 5.2 `coeff_lagrangeSolution_eq_finsum`, `coeff_pow_lagrangeSolution_eq_finsum`; the
  degree-sequence count is BGW 2.6 (count by type, `r = 1`).
- 15.6: 7.2 `treeFunction`, `treeFunction_eq`, `natCast_mul_coeff_treeFunction_pow`; 7.3
  `mul_card_rootedForests_top` (`k n^(n−k−1)` in division-free form, any root set);
  `n^(n−1)` and `C(n−1,k−1) n^(n−k)` prose; Cayley and degree counts external
  (SpanningTreesAndShortestPaths 5.2).

## Decisions

- Commutative ring wherever possible, with `n * _` / `n • _` instead of `1/n`. Lagrange inversion
  for arbitrary `φ` (no unit hypothesis) through the universal case; Laurent and residue forms over
  a commutative ring (prior lean-COMB had a field / `ℚ`-algebra).
- `lagrangeSolution` is a single definition by `Nat.iterate` (no auxiliary iterate def).
- `lagrangeGoodMatrix` uses `Ring.inverse` to avoid a proof argument; Good's formula assumes unit
  constants.
- `LaurentSeries.substOfIsUnit` takes an `IsUnit (f : R⸨X⸩)` proof; agreement with Tau Ceti's
  field-only `substAlgHom` is an API theorem.
- `fussCatalan s n = C(sn+1, n)/(sn+1)` (valid at `s = 0`, where `C(sn,n)/((s−1)n+1)` is wrong).
- Rooted forests: verbatim local copy of LaplacianSpectraAndSpanningTrees 2.1 `rootedForests`
  (edge sets), statement for every root set, route through its 2.2 at unit weights.
- Plane trees: verbatim local copies of BGW 1.1/2.1 definitions.
- Composition-only results made prose (lessons): `exp(f+g) = exp f exp g` (route step of 1.1),
  root `= f^(1/m)`, kernel of `D`, powers `fᵏ`, integer powers, etc.
- Downstream consumers are described by content, not by name: BellPolynomialsAndRiordanArrays and
  FiniteOperatorCalculus are neither on main nor in open PRs (lesson: never name such roadmaps).
  When they are filed, the README's Downstream consumers section should link them.
- Ownership of the `s`-ary tree count: ROADMAP_PLANS §2 gives 15.4 to this roadmap; survey-A
  item 3 had suggested a Catalan-families roadmap. Kept here as a prose corollary of BGW 2.6.
- Raney for arbitrary integer entries is owned (BGW 2.4 needs entries ≤ 1); the generalized form
  is BGW 2.4 read backwards with `wᵢ = 1 − aᵢ` (checked: prefix sums of the reversed list positive
  ⇔ Łukasiewicz path of `w` above `−k` before the end).

## Ownership evidence

- Survey-A (FormalLagrangeInversion entry): no roadmap on main or open PR owns Lagrange inversion,
  formal ODEs, the formal inverse/implicit function theorems, or formal powers over `ℚ`-algebras.
- Borders checked on main (`repo.git` main 2dcbb5be9): BienaymeGaltonWatsonTrees 1.1, 2.1, 2.4,
  2.6 (plane trees, codes, cycle lemma on ℕ-words, counts, count by type; its weighted forms are
  probabilistic); SpanningTreesAndShortestPaths 5.1–5.2 (Prüfer, Cayley, degrees);
  LaplacianSpectraAndSpanningTrees 2.1–2.2 (rooted forests and determinant over ℝ);
  AsymptoticExpansions 1.4 (`formalCpow` over ℂ), 2.3 (analytic reversion);
  ReducibilityIdealsAndUltrafilterPatching 4.8 (graded formal IFT as a route step);
  SpecialFunctionsStruve 6.2–6.3, RungeKuttaOrderTheoryAndBSeries 2.4, ColemanPowerSeries 2.16,
  DiophantineApproximationAndTranscendence 5.1 (uses only).
- Open PR: AnalyticCombinatoricsSingularityAnalysis 5.2 (analytic tree functions) — named in
  prose only; not consumed.
- Pinned libraries: every Mathlib and Tau Ceti name in the README is `#check`ed in
  `Suggested.lean` (compiles at the pins).

## Numerical checks (notes/)

- `checks_series.py` → `checks_series.out` (33 OK): binomial series, exponent laws, roots,
  `exp(f+g)`, linear and Riccati ODEs, IFT/Catalan, Lagrange first and second forms for
  `φ = (1+x)², 2+x, x+3x², 0`, the power form with the Motzkin kernel.
- `checks_laurent.py` → `checks_laurent.out` (9 OK): Laurent `H` and integer powers for all
  `n ∈ [−4, 6]`, residue form for `g = x − x², 3x + x²`, `n = 0`.
- `checks_comb.py` → `checks_comb.out` (23 OK): Raney (GKP example, random, negative controls,
  index counting), plane-tree counts, tree and forest expansions with symbolic weights, BGW codes,
  weighted cycle lemma, count by type, `s`-ary trees, `fussCatalan` values and negative control.
- `checks_several.py` → `checks_several.out`: the numbers quoted in Layers 1–3 and the examples
  of Layers 4–6 (definition Checks and negative controls).
- `checks_trees.py` → `checks_trees.out`: Good's formula (two variables) with negative control,
  Fuss–Catalan powers, tree function and its powers, `e^(aT)`, brute-force rooted forests on
  `K_n` (`n ≤ 5`).

## For the PR description

- Depends-on open PRs: none.
- Related Tau Ceti work after the pin (not in the README): `TauCeti/RingTheory/PowerSeries/
  LagrangeBurmann.lean` (Lagrange–Bürmann, at ba2873bb), `TauCeti/RingTheory/PowerSeries/
  Binomial.lean` (`subst_exp_smul_log`, `binomialPow`), `TauCeti/RingTheory/PowerSeries/
  AutonomousODE.lean`, `TauCeti/RingTheory/MvPowerSeries/ImplicitFunction.lean`. Before filing,
  recheck these against the targets of 1.1–1.2, 2.3, 3.3 and 4.5 and draw the boundary.
- Counts: 7 layers, 53 headline bullets (including definition bullets; two prose ones in 5.3),
  64 sorried theorems,
  10 owned definitions (`powOf`, `integral`, `jacobianAtZero`, `lagrangeSolution`,
  `LaurentSeries.substOfIsUnit`, `MvPowerSeries.lagrangeSolution`, `lagrangeGoodMatrix`,
  `fussCatalan`, `fussCatalanSeries`, `treeFunction`), plus 9 verbatim local copies.

## Open questions

- Should Good's formula (6.2) be weakened to `φᵢ(0) = 1`, as in lean-COMB's universal route, or
  kept with unit constants (the README form, which follows Goulden–Jackson)?
- The forms over a commutative ring of 4.4–4.5 rest on the universal-case specialization; if a
  reviewer prefers, they can be stated over `ℚ`-algebras with the field case as the main target.

## Pre-review round 1

Accepted (all findings were verified):
- F01: the weighted cycle lemma is the weighted sum over types of BGW 2.6 with its 2.1; 5.3 is now
  a prose target routed through BGW 2.6, `nsmul_sum_filter_isForestCode` is removed, and the
  Scope sentence is corrected.
- F02: RK 2.4, Coleman 2.16 and DAT 5.1 are described as nearby owners by their content.
- F03: the field case is the new target 4.2 (`substInvOfIsUnit_ne_zero`,
  `zsmul_coeff_substAlgHom_substInvOfIsUnit`, in Tau Ceti's `substAlgHom` form); old 4.2–4.5 are
  now 4.3–4.6 and consume 4.2 by number; Dependencies rewritten without a cycle.
- F04: locator now "Lemma 5.3.7, p. 33, and the remark after Example 5.3.8, p. 34".
- F05: Prior formalization lists zsmul_coeff_substAlgHom_of_eq_X_mul_subst and
  coeff_zpow_of_eq_X_mul_subst.
- F06: Layer 1 docstrings renumbered, header aligned.
- F07: renamed (see below).
- F08: "mapped to `ℤ`".
- F09: the unit claim of 4.6 is stated without `g(0) = 0`.
- F10: Summary corrected (existence for arbitrary `φᵢ`; `k ≤ n`).
- F11: junk value described as unspecified (`1` when `f(0) − 1` is not nilpotent).
- F12: Fuss–Catalan powers stated over a `ℚ`-algebra with `BinomialRing`, division-free.
- F13: BranchingProcessesAndRandomGraphs 1.1 and BGW 3.5 named in Scope, with contracts.
- F14: moot after F01; the `k = 0` sentence now reads "`IsForestCode 0 w` would need `0 < W₀ = 0`".

Rejected:
- F15 (optional): `[Finite σ]` is kept on `MvPowerSeries.lagrangeSolution_eq` and
  `eq_lagrangeSolution`; the README already states 6.1 for finitely many variables, Good's
  formula needs `Fintype`, and dropping it would require a `HasSubst` argument for infinite `σ`
  that no consumer needs.

Renames (old → new) for drafts that consume this roadmap:
- `natCast_mul_card_rootedForests_top` → `mul_card_rootedForests_top`.
- `PowerSeries.coeff_powOf_fussCatalanSeries` →
  `PowerSeries.natCast_mul_coeff_powOf_fussCatalanSeries` (now over a
  `ℚ`-algebra with `BinomialRing`, in the form `n * coeff = r * Ring.choose …`).
- Removed: `nsmul_sum_filter_isForestCode` (now prose, 5.3).
- Section numbers: old 4.2, 4.3, 4.4, 4.5 are now 4.3, 4.4, 4.5, 4.6; new 4.2 is the field
  residue form. `powOf`, `lagrangeSolution` and all other names are unchanged.
