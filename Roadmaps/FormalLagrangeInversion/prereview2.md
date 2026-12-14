# Second pre-review: FormalLagrangeInversion (head after the response to pre-review 1)

Verdict: CHANGES NEEDED (one P2; the rest are small)

**Summary.** The round-1 fixes hold. I recomputed the new and changed parts independently:
- `LaurentSeries.map_substOfIsUnit` and its four Checks;
- the corrected ranges in 4.2 and 4.5;
- the AsymptoticExpansions reversion identity;
- the two-variable Good check.

All are correct. Tau Ceti's `PowerSeries.map_substInvOfIsUnit` at 2fd255d has exactly the
hypotheses the README carries. The new *Scope* relations say what main says.
`Suggested.lean` compiles at the pins with exactly 62 `sorry` warnings.

The one blocking item is the 6.2 proof route. It is introduced as "Goulden–Jackson, proof of
Theorem 1.2.9 through Theorem 1.2.8", but its key step (the Piola identity and the factor `pₖ`
removed by torsion-freeness) is not Goulden–Jackson's argument.

## Findings

1. **F01** (P2) The 6.2 route is attributed to Goulden–Jackson but is a different proof

   README 6.2, *Proof route* (line ≈ 680) opens with "Goulden–Jackson, proof of Theorem 1.2.9
   through Theorem 1.2.8, p. 19:" and then gives the Piola-identity argument.

   Goulden–Jackson argue differently (PDF pp. 50–53 = printed pp. 18–21):
   - They prove 1.2.9(1) on p. 21 by applying the multivariate residue composition theorem 1.2.8
     to `tᵢ = wᵢ φᵢ⁻¹(w)`. 1.2.8 is stated for multivariate Laurent series `R((x))`.
   - Their proof of 1.2.8 (pp. 19–21) writes `gᵢ = βᵢ z^{pᵢ} hᵢ` and computes `gᵢ⁻¹ Dⱼ gᵢ` with
     the entries `(1/(kⱼ + 1)) Dⱼ z^{k+1}` and `log hᵢ`. It then expands the Jacobian by
     multilinearity in the rows and uses the Laplace expansion. This uses division by integers
     (a `ℚ`-algebra) and has no Piola identity and no torsion argument.

   Only the outer reduction is shared: by linearity, `H = F(g)`, and it suffices to treat one
   monomial `gᵐ`. The step that makes the result hold over every commutative ring is not in the
   source:

   > `pₖ φᵖ det M = ∑ⱼ (pⱼ − xⱼ∂ⱼ)(φᵖ adj(M)ⱼₖ)`

   I checked that this step is correct. `M_ij = θⱼ log gᵢ` with `θⱼ = xⱼ∂ⱼ`. Then
   `θₖ M_ij = θⱼ M_ik`, so Piola gives `∑ⱼ θⱼ adj(M)ⱼₖ = 0`, and `∑ⱼ M_ij adj(M)ⱼₖ = δᵢₖ det M`
   gives the identity. Lessons: a route that differs from the cited source must say so.

   Fix: write "*Proof route* (differs from Goulden–Jackson, who derive 1.2.9 from their
   multivariate residue composition theorem 1.2.8, pp. 19–21, over Laurent series and a
   `ℚ`-algebra): …". Keep the linearity reduction, and present the Piola step as this roadmap's
   own, or cite a source for the Piola identity. This also answers the round-1 question that
   was left for the owner.

## Small corrections

1. **C01** The round-1 C02 fix was applied in the body but not in *References*.

   Lines 88 and 97 cite "Goulden–Jackson, 1.1.6, pp. 4–6", but the reference list (line 1052)
   still reads "1.1.6, pp. 5–6". Checked in the PDF: 1.1.6 begins on printed p. 4 (PDF 36), and
   the binomial series, item 3, is on p. 5 (PDF 37), so line 132's "p. 5" is right. Fix: make
   line 1052 read "pp. 4–6".

2. **C02** *Needs:* lines lag behind the routes that were rewritten in round 1.
   - 4.5's route uses Mathlib `PowerSeries.map_subst`, which is not in 4.5's *Needs:*. The
     supplier contract does list it for 4.5.
   - 4.6's route uses `PowerSeries.constantCoeff_substInvOfIsUnit` and
     `PowerSeries.coeff_one_substInvOfIsUnit`, which are not in 4.6's *Needs:*. They are in the
     contracts and the `#check`s.
   - 4.5's route applies 4.2, a statement about `TauCeti.LaurentSeries.substAlgHom`, over the
     universal fraction field. It does not say that `LaurentSeries.substOfIsUnit_eq_substAlgHom`
     identifies that map with `substOfIsUnit`; 4.6's route says this.

   Add the names.

3. **C03** The *Scope* bullet on AsymptoticExpansions 2.3 is loose in one phrase: "In the
   variable `x⁻¹`, the inverse of `1/f` is `lagrangeSolution φ`".

   The identity behind it is correct; I verified it independently on 5 random `φ` over `ℚ`:
   - `F₀ = f₀`, `F₁ = f₁`, `F₂ = f₂ + f₀f₁`;
   - `s F_s = [X^{s+1}] φˢ` for `s ≤ 5`, with `F_s = −[Xˢ] (lagrangeSolution φ)⁻¹`.

   But the phrase does not say which function is inverted. Suggested wording: "with `t = x⁻¹`
   and `u = y⁻¹` the equation `y = f(x)` reads `u = t/φ(t)`, so `t = lagrangeSolution φ` at `u`
   (4.1), and `y − x(y) = u⁻¹ − (lagrangeSolution φ)⁻¹(u)`, the inverse taken in `ℂ⸨X⸩` (4.5)".
   Also, AsymptoticExpansions 1.4 works over a field `𝕜` (only `formalCpow` is over `ℂ`), so
   "which are analytic and over `ℂ`" overstates it slightly.

## Format notes

1. **N01** The negative control for `map_substOfIsUnit` (4.5, last Check) uses `c ↦ 2c` on `ℚ`.
   This map is not a ring homomorphism, so the statement's type `R →+* S` already excludes it,
   and the Check tests no plausible wrong statement. The arithmetic is right: `2X⁻¹ − 2` versus
   `X⁻¹ − 1`. Optional: replace it with a case where the order of `H` grows under `ψ`, which the
   route singles out. Example: `ℤ → ZMod 2`, `H = 2X⁻¹ + 1`, `f = X/(1 − X)`. Both sides are
   `1`; `H.map ψ = 1` has order `0`, not `−1`.

## Questions

- None beyond F01.

## Source issues

- None new. Goulden–Jackson 1.2.8 is stated for `f, gᵢ ∈ R((x))`. Its proof divides by
  `kⱼ + 1`, consistent with the round-1 reading that Goulden–Jackson's 1.2.9 is over a
  `ℚ`-algebra.

## Status of the round-1 items

- **F01 (round 1)**: fixed.
  - ReducibilityIdealsAndUltrafilterPatching 4.8, part (4), is on main (under
    RiemannHypothesisForDirichletLFunctions/) a graded formal implicit function theorem for
    charts `A → E[[tᵢ]]`. `E` has characteristic `0` and there are `m = n₀` equations. The
    README's description is accurate, and the two-line link reference resolves.
  - DiophantineApproximationAndTranscendence 5.1 ("D-finite series and minimal equations") and
    5.3 ("Differential systems and Galochkin denominators") are correctly described.
- **F02 (round 1)**: fixed.
  - SpecialFunctionsOrthogonalPolynomialsGeneral 10.3 on main matches. It works over a
    `ℚ`-algebra, with `u(0) = 0`, `u′(0) = 1`, `v` the compositional inverse (*Needs:*
    `PowerSeries.substInvOfIsUnit`), `isSheffer_iff`, and "`v(D)` is a delta operator".
  - The README's relation is correct: for `u = X/φ` with `φ(0) = 1`, `v = lagrangeSolution φ`
    by `lagrangeSolution_eq_substInvOfIsUnit` with `ψ = φ⁻¹`.
  - AsymptoticExpansions 1.4 defines `formalCpow ℓ r P = C(exp(rℓ)) · (binomialSeries ℂ r).subst
    (C(exp(−ℓ)) · P − 1)`. At `ℓ = 0` this is `(binomialSeries ℂ r).subst (P − 1)`.
    `BinomialRing ℂ` is synthesized at the pin through the `ℚ≥0`-module instance; I compiled
    `example : BinomialRing ℂ := inferInstance`. So `powOf_eq_subst_binomialSeries` applies.
    1.4's inversion uses `substInvOfIsUnit` under `constantCoeff P = 0` and `coeff 1 P ≠ 0`, as
    the README says.
  - The 2.3 claim is verified (C03).
  - The STSP 5.2 sentence in 7.3 is present.
- **F03 (round 1)**: fixed.
  - Tau Ceti 2fd255d, `TauCeti/RingTheory/PowerSeries/SubstInv.lean:75`, has
    `map_substInvOfIsUnit (f : R →+* S) {P} (hP : constantCoeff P = 0) (hP' : IsUnit (coeff 1
    P))`. These are exactly the hypotheses in 4.6's route ("for `g(0) = 0`") and in *From Tau
    Ceti*.
  - `LaurentSeries.map_substOfIsUnit` is stated with `f(0) = 0`, `[X¹] f` a unit and
    `φ : R →+* S`, and matches the README bullet both ways.
  - Checks recomputed:
    - `X⁻¹ − a + a²X − ⋯ ↦ X⁻¹ − 2 + 4X − ⋯ = (X + 2X²)⁻¹`;
    - over `ZMod 2`, `X⁻¹ − 1 ↦ X⁻¹ + 1 = (X/(1 − X))⁻¹`;
    - the negative control (N01).
- **C01–C06, N01–N03 (round 1)**: fixed as the response says, except that C02 is incomplete
  (C01 above). C06 was left as is by choice.
- **Round-1 question (6.2 route)**: unresolved; now F01.

## What was checked

- Compilation: `scratch_comb/compile.sh` on a copy of `Suggested.lean` gives 62
  "declaration uses `sorry`" warnings and nothing else. This matches body.md (62 headlines,
  9 owned definitions plus 9 copies).
- Recomputation, independent of the notes scripts. Script:
  `/tmp/claude-12096339/s/031747335803/scratchpad/fast.py`, exact rationals, truncated
  Laurent arithmetic.
  - 4.2, `g = X − X²` and `g = 3X + X²`, `H = X⁻² + 3X⁻¹ + 1 − X + 5X³`: holds for the stated
    ranges and also for `n ∈ [−7, 8]` and `[−6, 8]`.
  - 4.5, the three `φ`: holds for `n ∈ [−6, 8]`. The integer powers hold for `k ∈ [−5, 5]`,
    `n ∈ [−5, 7]`. The stated ranges are subsets of what the notes script tests, so they are
    correct.
  - Other Checks: `X⁻¹(f) = X⁻¹ − 1`, `X⁻²(f) = X⁻² − 2X⁻¹ + 1`, and `3[X³]ḡ = 6 = res`.
  - Reversion identity: C03.
- `notes/checks_good2.py` rerun:
  - README example and the second example: OK for all `n₁ + n₂ ≤ 4`.
  - Without the determinant the formula fails at `(1, 0)` (`3` vs `4`), `(0, 1)` (`−1` vs `1`)
    and `(1, 1)` (`5` vs `16`).
  - `f₁`, `f₂` expansions and the 6.1 negative control confirmed.
  - The script is sound: it iterates `D + 2` times at total degree `≤ 4`, and the inverse is
    truncated consistently.
- `notes/checks_laurent.py` and `notes/checks_relations.py` rerun: output identical to the
  stored `.out` files.
- Main at `5dd5f385b`, sections read: AsymptoticExpansions 1.4, 2.3;
  SpecialFunctionsOrthogonalPolynomialsGeneral 10.3; ReducibilityIdealsAndUltrafilterPatching
  4.8; DiophantineApproximationAndTranscendence 5.1, 5.3; ColemanPowerSeries 2.16;
  RungeKuttaOrderTheoryAndBSeries 2.4; SpecialFunctionsStruve 6.2–6.3 (Lagrange–Bürmann used in
  the route text, lines 904 and 954, not stated).
- Mathlib 1b1ccf4: `constantCoeff_substInvOfIsUnit` and `coeff_one_substInvOfIsUnit` need no
  `P(0) = 0`, so `isUnit_coe_substInvOfIsUnit` without `g(0) = 0` is true as stated.
  `LaurentSeries.coeff_neg_one_derivative` is Tau Ceti's
  (`TauCeti/RingTheory/LaurentSeries/Derivative.lean:174`, outside `namespace TauCeti`), as the
  README says.
- Goulden–Jackson PDF pp. 36–37 and 49–53: 1.1.6 on pp. 4–5; Theorems 1.2.4 (p. 17), 1.2.8
  (p. 19, proof to p. 21) and 1.2.9 (p. 21, proof via 1.2.8).
- Form: no line over 100 in README.md or Suggested.lean. Every new code span
  (`LaurentSeries.map_substOfIsUnit`, `PowerSeries.map_substInvOfIsUnit`, `HahnSeries.map`,
  `PowerSeries.map_subst`) occurs in `Suggested.lean`. Sibling names (`formalCpow`,
  `reversionCoeff`) are prose. body.md matches the head (62 headlines; the Tau Ceti supplier
  list includes `map_substInvOfIsUnit` for 4.6; Ownership names
  ReducibilityIdealsAndUltrafilterPatching 4.8 and AsymptoticExpansions 1.4/2.3).
- Not re-verified in this round: the locators unchanged since round 1, and the Layer 1–3, 5
  and 7 statements other than those touched by the fixes.

## Response to second pre-review

- **F01**: fixed. Goulden–Jackson pp. 19–21 (PDF 51–53) read: 1.2.8 is over `R((x))`, its proof
  expands `gᵢ⁻¹ Dⱼ gᵢ` with `1/(kⱼ + 1)` and uses multilinearity and the Laplace expansion; 1.2.9
  (p. 21) applies 1.2.8 to `tᵢ = wᵢ φᵢ⁻¹(w)`. The 6.2 *Proof route* now says it differs from
  Goulden–Jackson (1.2.8, pp. 19–21, Laurent series, `ℚ`-algebra), keeps only the reduction to
  monomials as shared, and presents the Piola step as the roadmap's own, spelled out
  (`Mᵢⱼ = θⱼ log gᵢ`, `θₖ Mᵢⱼ = θⱼ Mᵢₖ`, Piola, `M adj M = det M`). Goulden–Jackson 1.2.9(1),
  p. 21, stays the source of the statement. body.md item 6 says the same.
- **C01**: fixed; the reference list reads "1.1.6, pp. 4–6".
- **C02**: fixed. 4.5 *Needs:* adds `PowerSeries.map_subst`; 4.6 *Needs:* adds
  `PowerSeries.constantCoeff_substInvOfIsUnit` and `PowerSeries.coeff_one_substInvOfIsUnit`
  (all three in Mathlib 1b1ccf4, `Substitution.lean:333, 576, 583`, and `#check`ed); 4.5's route
  names `LaurentSeries.substOfIsUnit_eq_substAlgHom` where it applies 4.2 over the fraction field.
- **C03**: fixed with the suggested wording (`t = x⁻¹`, `u = y⁻¹`, `u = t/φ(t)`,
  `y − x(y) = u⁻¹ − (lagrangeSolution φ)⁻¹(u)` in `ℂ⸨X⸩`); "analytic and over `ℂ`" replaced by
  "analytic statements (1.4 over a normed field, its formal power over `ℂ`)", checked on main.
  body.md *Ownership* adjusted.
- **N01**: fixed. The `c ↦ 2c` control is replaced by the suggested `ℤ → ZMod 2`,
  `H = 2X⁻¹ + 1`, `f = X/(1 − X)`, split into two bullets: the order of `H` grows from `−1` to `0`
  under `ψ` (negative control for the order step), and both sides of `map_substOfIsUnit` are `1`
  (`2X⁻¹ − 1 ↦ 1`).
- Compile: 62 `sorry` warnings, nothing else; lines ≤ 100.
