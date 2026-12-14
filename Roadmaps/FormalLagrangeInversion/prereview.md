# Pre-review: FormalLagrangeInversion (draft retargeted to Mathlib 1b1ccf4, Tau Ceti 2fd255d)

Verdict: CHANGES NEEDED

**Summary.** I found no false statement. All 61 Lean-named headlines held at the small and
degenerate cases I computed: `n = 0, 1`, `k = 0`, `k = n`, `s = 0, 1`, `φ = 0`, `φ(0) = 0`,
non-unit `φ(0)` over `ℤ`, `R = ∅` and `R = Fin n`. I also ran random tests of the first and
second forms, the Laurent form, Raney's lemma and its corollary, and the rooted-forest count by
brute force for `n ≤ 5`. `Suggested.lean` compiles at the pins with only the 61 `sorry` warnings.
Neither Mathlib at 1b1ccf4 nor Tau Ceti at 2fd255d proves any Lean-named target: there is no
Lagrange inversion, Lagrange–Bürmann, formal inverse or implicit function theorem, cycle lemma,
Fuss–Catalan series or tree function. Mathlib has only the compositional inverse
`substInvOfIsUnit`, and Tau Ceti has its naturality.

Changes are needed for three reasons:
- *Scope and ownership* describes two roadmaps on main wrongly.
- It omits nearby owners on main, among them a filed owner of Rota's finite operator calculus,
  which *Downstream consumers* treats as unfiled.
- The specialization steps of 4.5 and 4.6 rest on naturality statements that no target and no
  supplier contract provides.

The verbatim copies agree with BienaymeGaltonWatsonTrees 1.1 and 2.1 and with
LaplacianSpectraAndSpanningTrees 2.1 on main. The consumed sections exist and say what is
claimed.

## Findings

1. **F01** (P2) Two roadmaps on main are described wrongly in *Scope and ownership*

   - README lines 802–804 say ReducibilityIdealsAndUltrafilterPatching 4.8 uses a graded formal
     implicit function theorem "as a route step, without stating" it. On main, 4.8 has
     "Prove: … (4) (*graded formal implicit function theorem*) if `φ : A → E[[t_i]]` is a chart …
     then there is a graded map `φ′` … with `φ′(Z_l) = 0`". So it is a stated target, over `E` of
     characteristic `0`, graded and multivariate. It does not collide with 3.3, which is
     ungraded, has one equation and works over a commutative ring. But the sentence is false.
   - README lines 809–811 cite DiophantineApproximationAndTranscendence 5.1 as "the analytic
     theory of linear differential systems". On main, 5.1 is "D-finite series and minimal
     equations"; the differential systems are its 5.3, "Differential systems and Galochkin
     denominators".

   Fix: move ReducibilityIdealsAndUltrafilterPatching 4.8 out of the "without stating them"
   item and say it owns a graded formal implicit function theorem over a field of
   characteristic `0`, next to 3.3. Cite DiophantineApproximationAndTranscendence 5.3, or
   describe 5.1 as D-finite series. Make the same changes to the Ownership paragraph of body.md.

2. **F02** (P2) Nearby owners on main are missing from *Scope*

   - SpecialFunctionsOrthogonalPolynomialsGeneral 10.3, "Sheffer sequences and delta operators",
     owns `derivativeAction v`, `IsSheffer` and `isSheffer_iff` over a `ℚ`-algebra. There `v` is
     Mathlib's compositional inverse `PowerSeries.substInvOfIsUnit u`, and `v(D)` is shown to be
     a delta operator. This is the finite operator calculus of Rota. The README's *Downstream
     consumers* (lines 765–767) instead describes "a roadmap of the finite operator calculus of
     Rota" as if none existed, and body.md says "neither is filed".
   - AsymptoticExpansions 2.3 defines `reversionCoeff` by the Lagrange formula
     `s F_s = [X^{s+1}] (1 + f₀X + f₁X² + ⋯)^s`. Its 1.4 states the inversion through
     `PowerSeries.substInvOfIsUnit`. Identifying the two is a formal Lagrange–Bürmann identity,
     4.5 or 4.6 here. The README names AsymptoticExpansions 2.3 only as "analytic reversion".
   - AsymptoticExpansions 1.4 defines `formalCpow ℓ r P`, the formal complex power through
     `binomialSeries ℂ r`. At `ℓ = 0` and `P(0) = 1` this is `powOf P r` over `ℂ`, by
     `powOf_eq_subst_binomialSeries`. The README calls Layer 1 the "algebraic counterpart"
     without saying that the two definitions agree.
   - STSP (SpanningTreesAndShortestPaths) 5.2 `card_isTree` is the case `|R| = 1` of 7.3 in
     another form: forests rooted at `{q}` are spanning trees, by LaplacianSpectraAndSpanningTrees
     2.1 `rootedForests_singleton`. Line 751 cites STSP 5.2 only as a Check.

   Fix: in *Scope*, name SpecialFunctionsOrthogonalPolynomialsGeneral 10.3 as the owner of
   Sheffer sequences and delta operators. Reword the second consumer in *Downstream consumers*
   as a possible extension of that roadmap (transfer formulas, Abel polynomials), or drop it.
   State the agreement `powOf P r = formalCpow 0 r P` over `ℂ` as a prose remark. Say that the
   `|R| = 1` case of 7.3 is Cayley's formula of STSP 5.2 read through `rootedForests_singleton`.
   Update body.md to match ("No roadmap on main consumes this one" can stay).

3. **F03** (P2) The specialization steps of 4.5 and 4.6 need naturality results that no target
   or supplier provides

   The route of 4.5 (lines 460–465) proves the Laurent formula in the fraction field of
   `ℤ[a₀, a₀⁻¹, a₁, …]` and carries it to `R` "by specialization". The route of 4.6
   (lines 489–493) does the same with `ℤ[b₁, b₁⁻¹, b₂, …]`. Both need the following:
   - (a) `LaurentSeries.substOfIsUnit` commutes with a ring homomorphism of coefficients, applied
     to the Laurent series by `HahnSeries.map`. This is used both for the embedding of the
     universal domain in its fraction field and for the specialization. No such statement
     appears: the API bullet of 4.5 lists only `_coe`, `_single`, `_add`, `_mul` and
     `_eq_substAlgHom`.
   - (b) For 4.6, the compositional inverse commutes with ring homomorphisms. Tau Ceti has this
     at the pin as `PowerSeries.map_substInvOfIsUnit`
     (`TauCeti/RingTheory/PowerSeries/SubstInv.lean`), but neither the README nor the supplier
     contracts cite it.

   4.3 and 4.4 are covered by `map_lagrangeSolution` and Mathlib's `map_subst`. Fix: add
   `LaurentSeries.map_substOfIsUnit` to the API bullet of 4.5, as a Lean name with a statement
   in `Suggested.lean`. Cite `PowerSeries.map_substInvOfIsUnit` in the *Needs:* line of 4.6, in
   *From Tau Ceti* and in a `#check`.

## Small corrections (non-blocking)

1. **C01** Source hypotheses narrower than the cited statement. Several headlines cite sources
   for a generality the sources do not state:
   - Goulden–Jackson Theorem 1.2.4, p. 17, assumes `φ ∈ R[[λ]]₁`, i.e. `φ(0)` invertible, and
     divides by `n`, which needs `ℚ ⊆ R`, their standing assumption of 1.1.6.
   - Gessel works over an integral domain containing `ℚ` (p. 213).
   - Stanley EC2 Theorem 5.4.2 and Corollary 5.4.3 are over a field of characteristic `0`.
   - Sambale Theorem 9.8 assumes characteristic `0` and `βᵢ/Xᵢ` with constant term `1`, and
     states the Jacobian form.
   - Good (1960) is analytic.
   - Goulden–Jackson 1.1.9 (roots) assumes no zero divisors.

   The README's forms over a commutative ring, for every `φ` (4.3, 4.4, 6.2), are adaptations.
   Their routes are given, but the parenthetical locators read as restatements. Fix: add a
   phrase such as "(… for `φ(0)` invertible over a `ℚ`-algebra; the general case by the route
   below)".

2. **C02** Locator page. Goulden–Jackson 1.1.6 starts on p. 4, which carries the standing
   hypotheses and the `exp`/`log` definitions, so "1.1.6, pp. 5–6" (lines 87, 95) should read
   "pp. 4–6". Goulden–Jackson also define `(1 + x)^y` as the binomial series, not as
   `exp(y log(1 + x))`. GKP (5.59), p. 200, is printed as `B_t^{1−t} − B_t^{−t} = z`, which is
   equivalent to, not literally, `C_s = 1 + X C_sˢ` (line 669); say "in the equivalent form".

3. **C03** Scope, line 789: "do not give the ring-valued 5.2" should be 5.3, the weighted cycle
   lemma. Also, BienaymeGaltonWatsonTrees 4.1 states the case `r = 1` of the weighted cycle
   lemma for weights in `ℝ≥0∞`: `n Z_n(w) = ∑_{∑ x + 1 = n} ∏ w(x_i)`. Name it as the
   nonnegative case of 5.3.

4. **C04** Checks that sample unnamed cases:
   - 4.2, line 375: "`H` a Laurent polynomial", unnamed.
   - 4.5, line 469: "`H = X⁻¹ + 2X⁻²` and similar".
   - 6.2, line 644: the negative control "the formula without the determinant fails" names no
     `(n₁, n₂)`.

   Name the cases. Lessons: "A Check that samples cases names them."

5. **C05** Some Lean names are one supplier lemma restated, which the README's own route says
   of them:
   - `logOf_powOf` is `PowerSeries.logOf_subst_exp`.
   - `powOf_one` is `PowerSeries.subst_exp_logOf`.
   - `powOf_zero` is `subst` at `0`.
   - `substInvOfIsUnit_ne_zero` is `coeff_one_substInvOfIsUnit`.

   They are defensible as API of an owned definition, or as proof terms for later statements.
   Either say so in one clause, or fold them into a single API bullet, to pre-empt the
   "headline that is one existing lemma" objection.

6. **C06** 1.3, line 157: the comparison with Tau Ceti's
   `PowerSeries.exists_pow_eq_of_constantCoeff_eq_pow` is accurate. Its signature is over a
   field `K` with `(n : K) ≠ 0` and `c ≠ 0`. But `Suggested.lean` imports
   `TauCeti.RingTheory.PowerSeries.Hensel` only for that `#check`. Consider dropping the import
   and the comparison, or keep it and list it as "comparison only", as the contracts already do.

## Format notes (non-blocking)

1. **N01** Checks with more than one fact per bullet:
   - 1.1, line 114: coefficients, and the square.
   - 2.3, line 233: two initial values.
   - 4.5, line 472: `0 ↦ 0`, and power series.
   - 7.1, lines 693 and 697–698.
   - 7.2, line 724.
   - 7.3, lines 748 and 750–751.

   Split them.
2. **N02** `LaurentSeries.substOfIsUnit` has two dedicated Checks (lines 472–474). The other 4.5
   Checks test the Laurent formula. Add a third dedicated one, for example
   `substOfIsUnit hf (X⁻²) = f⁻²` for `f = X/(1 − X)`, which is `X⁻² − 2X⁻¹ + 1`.
3. **N03** 4.5's *Needs:* line omits 3.x and 4.4, and is fine. But 4.6's *Needs:* line should
   list `LaurentSeries.isUnit_coe_of_isUnit_coeff_one` and `substOfIsUnit_eq_substAlgHom` (4.5),
   which its route uses. It lists 4.5 by section, which suffices if the naturality of F03 is
   added there.

## Questions for the author

- 6.2's route cites "Goulden–Jackson, proof of Theorem 1.2.9 through Theorem 1.2.8". 1.2.8 is
  multivariate residue composition, a different argument from the Piola identity route the
  README then gives. Is the Piola route the author's (lean-COMB), and should the citation say
  "a different route from Goulden–Jackson's, which goes through their Theorem 1.2.8"?

## Source issues

- None found that affect a stated result. Gessel's Lemma 4.5.2, p. 244, is unweighted (entries
  `≥ −1`, sum `−k`, negative partial sums). The weights enter only in the application on p. 244,
  which the README's wording "and its application" already covers.

## What was checked

- Compilation: `scratch_comb/compile.sh` (autoImplicit off). Only the 61 `sorry` warnings, one per
  Lean-named theorem; the 9 owned definitions and 9 copies carry no `sorry`. I elaborated with
  `pp.numericTypes` and inspected the binders of `natCast_mul_coeff_powOf_fussCatalanSeries`,
  `natCast_mul_coeff_treeFunction_pow`, `coeff_powOf_one_add_X`, `mul_card_rootedForests_top`
  and `zsmul_coeff_substOfIsUnit_lagrangeSolution`. The exponents are `ℕ`, the coefficient
  equalities are in the intended ring, and there are no `∃ x > 0` binders.
- Junk values: `powOf` at `f(0) ≠ 1` gives `exp.subst 0 = 1` when `f(0) − 1` is not nilpotent,
  as the Conventions say. `powOf_zero` holds for every `f`. `HahnSeries.order 0 = 0` makes
  `substOfIsUnit _ 0 = 0`. `Ring.inverse` is used only under the unit hypothesis. The negative
  control `φ = X` (`f = 0`, identity matrix, `0 ≠ 1`) is correct. `fussCatalan` at `s = 0` gives
  `1, 1, 0, …`. `n − k` truncation is guarded by `k ≤ n` and `1 ≤ n`.
- Statements recomputed (exact rationals; scripts and outputs in
  `scratch_comb/work/prereview/FormalLagrangeInversion/`):
  - `check1.py`: `n · #rootedForests(K_n, R) = |R| n^{n−|R|}` for every `R ⊆ Fin n`, `n ≤ 5`, with
    no failure (`1, 3, 2, 1` at `n = 3`; `125, 50, 15, 4, 1` at `n = 5`). Raney: the GKP list
    gives only index `4`; 20000 random lists of sum `1` and length `≤ 8` have exactly one index.
    The corollary with entries `≤ 1` gives `k` indices. `[1, −1]` has none and `[3, −1]` has one.
  - `check2.py`: 40 random `φ, H` over `ℚ`, including `φ(0) = 0` and `φ(0) = 2`. The first form
    holds for `1 ≤ n ≤ 10` and the second for `0 ≤ n ≤ 10`, with no failure. The 4.1 Checks
    (`(1 + X)²` gives `1, 2, 5, 14, 42, 132`; `2 + X` gives all `2`; `X + 3X²` gives `0`; `5`
    gives `5X`; `1 + X` gives all `1`), the 4.4 Check (`6 = 6`, `0` without the factor) and the
    Motzkin powers for `1 ≤ k ≤ n ≤ 8` all hold.
  - By hand: the Laurent Check of 4.5 at `n = −1`, both sides `−1`; 4.2 at `g = X − X²`, `n = 3`,
    `6 = 6`; Good's formula in one variable, `φ = 1 + X` (`1`, `2`, `0`); `fussCatalan 3` gives
    `1, 1, 3, 12, 55, 273`; the powers `[Xⁿ] C₂² = 2, 5, 14` against `r·choose(sn + r − 1, n − 1)`;
    `s = 0` absorption; the tree-function coefficients and `[X³] T² = 2`; the binomial Checks
    `1/16` and `5/16`; the coefficients of `3e^{2X}`; the inverse over `ℚ` with `1/3` at `x₁`.
  - The two-variable Good check (`check3.py`) was too slow in sympy and had not finished when
    this was written; the 6.1 and 6.2 Checks with `φ₂ = eˣ(1 + y)²` are not independently
    recomputed.
- Pins: every `#check` name exists at 1b1ccf4 or 2fd255d (compiled). No post-pin Tau Ceti name is
  in the README; the post-pin names are only in body.md. No status words or PR numbers in the
  README. Lines ≤ 100. `metadata.toml` holds only `topic`.
- Owners: main at a529732 searched for Lagrange inversion, Bürmann, cycle lemma, Raney, Fuss,
  rooted forest, tree function, compositional inverse, `substInvOfIsUnit`, implicit and inverse
  function theorem, Cayley, binomial series, `powOf`, Riordan, Sheffer. Open PRs
  (`open-prs.tsv`) checked through the API: #3561 (exponential formula; defers Cayley to STSP
  and says Lagrange inversion is not treated), #3472 (ours; analytic `treeFunction_exists`,
  already named), #3833 (BGW wording; does not touch 1.1 or 2.1), #3461. None owns a target here.
- Verbatim copies compared with main: `PlaneTree`, `PlaneForest`, the `degrees` pair, `size` (in
  BGW inside `namespace PlaneTree`, which is equivalent), `lukasiewiczPath`, `IsForestCode` and
  `rootedForests` (with `open Classical in`). The bodies are identical.
- Supplier sections read on main: FormalLaurentPuiseux 1.3, 1.4, 2.1, 3.1, 3.2 (5.2 by heading
  only); BienaymeGaltonWatsonTrees 1.1, 2.1, 2.4, 2.6, 3.5, 4.1; LaplacianSpectraAndSpanningTrees
  2.1, 2.2; STSP 5.1, 5.2; BranchingProcessesAndRandomGraphs 1.1; AsymptoticExpansions 1.4, 2.3;
  ColemanPowerSeries 2.16; RungeKuttaOrderTheoryAndBSeries 2.4; SpecialFunctionsStruve 6.2–6.3
  (Lagrange–Bürmann used analytically, as stated); ReducibilityIdealsAndUltrafilterPatching 4.8;
  DiophantineApproximationAndTranscendence 5.1, 5.3.
- Locators: all 28 cited items were checked against the PDFs in `~/lean-COMB/References/` by
  printed page. The offsets were Sambale +2, GJ +32, Gessel −211, EC2 +16, EC1 +14, GKP +13, KP
  +10, Lando +17, Good −366. 27 are correct as used. The one wrong page is GJ 1.1.6 (C02). The
  hypothesis differences are in C01. Good's displayed formulas were checked from page images.
  The full table is in `scratch_comb/work/prereview/FormalLagrangeInversion/loc/report.txt`.

## Response to pre-review

- **F01** Fixed. ReducibilityIdealsAndUltrafilterPatching 4.8 now has its own Scope bullet: it
  states (part (4)) a graded formal implicit function theorem over a field `E` of characteristic
  `0`, several equations; 3.3 is ungraded, one equation, commutative ring. SpecialFunctionsStruve
  6.2–6.3 keeps the "route step" wording. DiophantineApproximationAndTranscendence cited as 5.1
  (D-finite series) and 5.3 (differential systems). body.md Ownership updated, including the
  sentence that no roadmap states the formal IFT (now "over a commutative ring").
- **F02** Fixed. Scope names SpecialFunctionsOrthogonalPolynomialsGeneral 10.3 with its hypotheses
  (ℚ-algebra, `u(0) = 0`, `u′(0) = 1`, `v = substInvOfIsUnit u`) and relates `v` to
  `lagrangeSolution` for `u = X/φ`. The Rota consumer is reworded as an extension of 10.3 (also in
  the Summary and body.md). AsymptoticExpansions 1.4/2.3: formalCpow at `ℓ = 0` is `powOf` over `ℂ`
  (binomial ring) by `powOf_eq_subst_binomialSeries`; reversionCoeff `F_s = −[Xˢ]
  (lagrangeSolution φ)⁻¹` for all `s ≥ 0`, `φ = 1 + f₀X + ⋯`, i.e. the case `k = −1` of the
  integer-power corollary of 4.5; their 1.4 inversion hypotheses (`P(0) = 0`, `[X¹] P ≠ 0`) are
  carried. Sibling names are prose, not code spans. Verified in `notes/checks_relations.py`
  (20 random `f`, `s ≤ 5`; formalCpow vs exp∘log at `r = 1/3`). STSP 5.2: 7.3 has a prose
  sentence that `|R| = 1` is Cayley's formula via LaplacianSpectraAndSpanningTrees 2.1.
- **F03** Fixed. Owned Lean-named `LaurentSeries.map_substOfIsUnit` (4.5 API; hypotheses
  `f(0) = 0`, `[X¹] f` a unit, `ψ : R →+* S`), with four Checks including a negative control
  (`c ↦ 2c`); the routes of 4.5 and 4.6 now name the naturality steps (`map_lagrangeSolution`,
  `map_substOfIsUnit`, `PowerSeries.map_subst`, and Tau Ceti's `PowerSeries.map_substInvOfIsUnit`,
  verified at 2fd255d in `TauCeti/RingTheory/PowerSeries/SubstInv.lean`, needing `P(0) = 0`).
  Added to *Needs:* of 4.6, *From Tau Ceti*, `#check`s and an import.
- **C01** Fixed: each adapted locator says the source's hypotheses (ℚ-algebra / char 0 field /
  integral domain ⊇ ℚ / `φ(0)` invertible / no zero divisors / analytic / Jacobian form) and "by
  the route below" (1.3, 4.1–4.4, 4.6, 6.1, 6.2).
- **C02** Fixed: GJ 1.1.6 pp. 4–6 with the binomial-series definition noted; GKP (5.59) "in the
  equivalent form".
- **C03** Fixed: "ring-valued 5.3"; BienaymeGaltonWatsonTrees 4.1 named as the nonnegative
  `k = 1` case.
- **C04** Fixed: 4.2 and 4.5 name `H = X⁻² + 3X⁻¹ + 1 − X + 5X³` and the exact ranges of the
  script (which also corrected the 4.5 integer-power range to `k ∈ [−3, 3]`, `n ∈ [−3, 5]` and
  the 4.2 range for `g = 3X + X²` to `n ∈ [−3, 5]`); 6.2 negative control at `n = (1, 0)`
  (`3` vs `4`).
- **C05** Fixed with one clause in 1.1 (named as API of the owned `powOf`).
  `substInvOfIsUnit_ne_zero` left as is (a separate headline with its own hypothesis).
- **C06** Not changed: already listed as "comparison only"; the import is needed for the `#check`.
- **N01** Fixed (1.1, 2.3, 4.5, 7.1, 7.2, 7.3 split). **N02** Fixed (`X⁻² ↦ X⁻² − 2X⁻¹ + 1`).
  **N03** Fixed.
- **Two-variable Good check** (not finished by the reviewer): `notes/checks_good2.py` (exact
  rationals, total degree ≤ 4). README example and a second example with `φ₁(0) = 2`,
  `φ₂(0) = 1/3`, cross terms: Good's formula holds for every `n` with `n₁ + n₂ ≤ 4`; without the
  determinant it fails at every such `n ≠ 0` except `(2, 0)` in the second example. The 6.1
  expansions `f₁ = x + x² + 2xy + x³ + ⋯`, `f₂ = y + xy + 2y² + ⋯` and the 6.1 negative control
  are confirmed.
- **Question for the author** (Piola route vs Goulden–Jackson 1.2.8): left for the owner.

Compile: 62 `sorry` warnings, one per Lean-named theorem, nothing else.
