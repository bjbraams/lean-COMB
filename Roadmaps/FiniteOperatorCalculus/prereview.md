# Pre-review: FiniteOperatorCalculus (independent, before filing)

Verdict: CHANGES NEEDED

Reviewed: `~/lean-COMB/Roadmaps/FiniteOperatorCalculus/` (README.md 1066 lines, Suggested.lean
809 lines, metadata.toml, body.md), 2026-12-06. Scratch (scripts, Lean copies, outputs):
`/ufs/braams/TauCetiRoadmap/scratch_comb/work/prereview/FiniteOperatorCalculus/`.

**Summary.** No Lean-named statement was found false: every one was recomputed at small cases
with exact arithmetic (`t1.py`, `t2.py`, all pass) and the file compiles at the pins with 48
`sorry` warnings and nothing else. Changes are needed for five reasons, all P2. (1) The hypothesis
`p 0 = 1` of `isBinomialType_iff` is implied by the other two conjuncts, and the Check that is
meant to show it is needed does not isolate it. (2) One locator cites the wrong result
(Kung–Rota–Yan Lemma 4.3.2). (3) Nine Lean names are one step from another headline or from a
supplier; one of them is literally a direction of another headline. (4) The depends-on block and
the supplier contracts list two open PRs (#4336, #4359) that no route rests on and nothing is
copied from. (5) The README and body.md say that three routes differ from the cited sources;
at least five more do, without saying so. There are ten small corrections and five format notes.
The five points the author left unverified: (a) the 5.3 sentence about Rota–Kahaner–Odlyzko's
proof is accurate; (b) the printed statements elaborate as intended; (c) #4336 is named only;
(d) `taylor_derivative` is correct but not needed as a named lemma, and it is the mirror image of
the later Mathlib lemma of the same name (C01); (e) all corrected locators are right.

## Findings

1. **F01** (P2) `isBinomialType_iff`: the conjunct `p 0 = 1` is redundant, and its negative
   control does not test it

   README 3.3 (lines 369–372, 375–377, 403–405), Summary (line 15), `Suggested.lean` 433–436.
   The left side is `IsBinomialType p ∧ p 0 = 1 ∧ IsUnit ((p 1).coeff 1)`. Write `p₀ = e`
   (degree `0`) and `p₁ = c x + d`. The identity at `n = 1` reads
   `p₁(x + y) = e p₁(y) + p₁(x) e`. At `(x, y) = (1, 0)` it gives `c + d = c e + 2 e d`, at
   `(0, 0)` it gives `d = 2 e d`; so `c = e c`, and `c` a unit gives `e = 1`. This holds over
   every commutative ring; I proved it in Lean against the draft's definitions
   (`S3.lean`, theorem `prereview_p0`, no `sorryAx`). So `p 0 = 1` follows from binomial type and
   the unit coefficient, and the README's "two extra conditions" are one.
   The Check "over `ℚ × ℚ`, `pₙ = (1, 0) xⁿ` is of binomial type with `p₀ ≠ 1`" (line 404–405)
   is presented as the control for this hypothesis, but that sequence also violates the unit
   condition (`(1, 0)` is not a unit), so it does not show that `p 0 = 1` is needed; nothing can.

   Smallest fix: drop `p 0 = 1` from the left side of `isBinomialType_iff` (README bullet,
   Summary, Lean statement), say in one prose sentence that `p₀ = 1` follows (coefficient
   comparison at `n = 1`), and reword the `ℚ × ℚ` Check as a second control for the unit
   condition (or delete it; the `ℚ[s]` control already covers it). The field corollary then has
   only the unit condition to derive.

2. **F02** (P2) Kung–Rota–Yan Lemma 4.3.2, p. 190, is not existence and uniqueness of basic
   sequences

   README 3.2 line 341, `Suggested.lean` line 402, References line 1054. Lemma 4.3.2 (printed
   p. 190, PDF index 202) reads: for a delta operator `Q` and `p` of degree `n`, `Q p` has degree
   exactly `n − 1`. That is the content of 3.1 "Kernel and degree"
   (`IsDeltaOperator.apply_eq_zero_iff`), not of
   `IsDeltaOperator.existsUnique_isBasicSequence`. Kung–Rota–Yan define basic sequences on p. 190
   after the lemma and state no existence or uniqueness result there.

   Smallest fix: move "Kung–Rota–Yan, Lemma 4.3.2, p. 190" to the Kernel-and-degree bullet of
   3.1 and its docstring (next to Rota–Kahaner–Odlyzko Propositions 1–2), and leave 3.2 with
   Rota–Kahaner–Odlyzko Proposition 3, p. 688. body.md says every locator was checked; this one
   has the right number and page but the wrong content.

3. **F03** (P2) Nine Lean names are one-step corollaries of other headlines or of suppliers

   The family lesson (wave 2) and ROADMAP-LESSONS "Ownership": a one-step corollary of another
   headline, or one or two existing results composed, has no Lean name.
   - `IsBasicSequence.isBinomialType` (Suggested 425) is exactly the reverse direction of
     `isBinomialType_iff` (433): `((isBinomialType_iff p).mpr ⟨Q, hQ, hp⟩).1`. Two Lean names
     own Theorem 1(a).
   - `derivativeActionₗ_injective` (283): `indicator` is a left inverse by
     `indicator_derivativeActionₗ`. The README route says so in four words.
   - `mem_shiftInvariant_iff`, second conjunct (291): one direction is
     `derivativeActionₗ_indicator`, the other `taylor_mem_shiftInvariant`.
   - `IsDeltaOperator.existsUnique_isBasicSequence` (403): `Q = f(D)` by
     `derivativeActionₗ_indicator`, `f` a delta series by
     `isDeltaOperator_derivativeActionₗ_iff`, and then
     `isBasicSequence_iff_eq_shefferPoly` is an iff with one fixed sequence, which is existence
     and uniqueness. The separate uniqueness argument in the route (lines 348–350) is not needed.
   - `IsDeltaOperator.isUnit_pincherleDeriv` (570): representation,
     `pincherleDeriv_derivativeActionₗ`, `isDeltaOperator_derivativeActionₗ_iff`,
     `isUnit_derivativeActionₗ_iff`; the README route is one sentence (line 586–587).
   - `IsBasicSequence.succ_eq_X_mul` (594): the README says it "inverts `Q′` in the second
     formula and substitutes into the first" (line 615–616), both conjuncts of
     `IsBasicSequence.transfer`.
   - `RiordanGroup.toSheffer_mul` (700): `umbralComp_shefferPoly` with the proved product law of
     BellPolynomialsAndRiordanArrays 2.1.
   - `RiordanGroup.toSheffer_one` (705): the prose corollary `shefferPoly 1 X n = xⁿ` of 2.2 with
     the proved `d_one`, `h_one` of 2.1. Here the premise is prose and the consequence has the
     Lean name.
   - `RiordanGroup.toSheffer_injective` (709): BellPolynomialsAndRiordanArrays 6.3 faithfulness
     read through the coefficients of 2.2 (README line 737–738).

   Smallest fix: make these prose corollaries with their one-line routes (keep
   `isBinomialType_iff`, `isBasicSequence_iff_eq_shefferPoly`, `IsBasicSequence.transfer`,
   `umbralComp_shefferPoly`, `range_toSheffer` and the two subgroup theorems as the Lean-named
   headlines), or fold `succ_eq_X_mul` into `transfer` as a third conjunct if the Rodrigues
   formula is wanted in Lean. Then update the module docstring's prose list and the counts in
   body.md (55/48/7 become 46/39/7 if all nine go; `mem_shiftInvariant_iff` stays with one
   conjunct).

4. **F04** (P2) #4336 and #4359 are in the depends-on block and have supplier contracts, but
   nothing rests on them and nothing is copied from them

   body.md lines 50–51 and 54–57; README "From StirlingLahAndBellNumbers" (951–955) and "From
   EulerAndNorlundPolynomials" (957–960).
   - StirlingLahAndBellNumbers (#4336): the README itself says "No proof here rests on them"
     (line 954–955). I checked every route: the Touchard coefficients of 3.4 go through
     BellPolynomialsAndRiordanArrays 6.4, the instances of 6.5 are declared "owned elsewhere and
     not targets here", and `Suggested.lean` copies nothing from that roadmap. It is named as
     the owner of three instances and of the inverse relations, nothing more.
   - EulerAndNorlundPolynomials (#4359): used only in the prose bullet of 4.2 (lines 520–523)
     that the Euler polynomials are Appell. But that bullet stands under "Corollaries in prose",
     and Scope (line 819–820) makes prose corollaries targets of the same standing. As a target
     it restates EulerAndNorlundPolynomials 1.2 (`Eₙ′ = n Eₙ₋₁`) and so has two owners; as an
     example it is not consumed.

   Smallest fix: in 4.2 relabel the Bernoulli, Hermite and Euler bullet as "Examples, owned
   elsewhere and not targets here" (the wording 6.5 uses). Rename the two contract sections to
   say what they are (owners of neighbouring statements, named for the boundary; not suppliers),
   or move them into "Not owned here", which already has the same content (lines 849, 858–862).
   Remove `- depends on: #4336` and `- depends on: #4359` from body.md and list the two roadmaps
   in the paragraph that already exists for SpecialFunctionsGamma and
   ClassicalArithmeticCompletion ("named as owners of neighbouring statements and not
   consumed"). The depends-on block is then #4333 and #4358. (If the owner prefers to keep a
   depends-on line for every open PR the README names, as the bodies of #4358 and #4359 do, say
   that in body.md; as written the block contradicts "No proof rests on them".)

5. **F05** (P2) More routes differ from the cited sources than the three that say so

   body.md line 13 ("Three routes differ from the cited source and the README says so") and the
   README flag 1.3, 3.3 and 5.3. The following headlines also cite a source theorem and prove
   it by another route, without saying so (family lesson of wave 1: follow the source's proof or
   say "route differs" and present the key step):
   - 3.1 Kernel and degree: Rota–Kahaner–Odlyzko Propositions 1–2 (pp. 687–688) argue from
     shift invariance and the binomial theorem; the route here writes `Q = f(D)` by 1.3.
   - 3.2 Existence, uniqueness and generating function: Proposition 3 (p. 688) is an induction
     on `n`; Corollary 3 (p. 693) comes from the first expansion theorem. The route here goes
     through the operator rule of 2.3.
   - 4.1 Sheffer identity: Proposition 2 (pp. 700–701) applies `S⁻¹` to the binomial identity;
     the route here multiplies generating functions.
   - 5.1 First expansion theorem: Theorem 2 (p. 691) is deduced from binomial type; the route
     here computes indicators with 2.2 and 2.3.
   - 6.2 Composition law: Roman 3.5.5 (p. 44) uses Sheffer operators and adjoints,
     Rota–Kahaner–Odlyzko Theorem 7 (pp. 708–709) and Kung–Rota–Yan 4.5.2 (p. 213) use umbral
     operators and the automorphism theorem; the route here is the product of exponential
     Riordan arrays, which is the point of view of Shapiro et al., p. 141, not cited at 6.2.

   Smallest fix: one sentence in Conventions (or at the head of Layer 2) saying that Layers 3–6
   are proved through the generating function `g(t) e^{x φ(t)}` and the operator rule of 2.3,
   whereas the cited sources argue with operators and the first expansion theorem, and naming
   the five places; add "Shapiro et al., Theorem 6.13, p. 141" to 6.2; and correct the count in
   body.md.

## Small corrections (non-blocking)

1. **C01** `taylor_derivative` (point (d)): correct, not needed as a named lemma, and the mirror
   image of the later Mathlib lemma with the same name

   `Suggested.lean` 229–231 proves `derivative (taylor a p) = taylor a (derivative p)`. Mathlib
   at the pin has no such lemma (checked: no `taylor_derivative` or `derivative_taylor` in
   `Mathlib/` at 1b1ccf4). Later Mathlib has `Polynomial.taylor_derivative (r) (p) :
   taylor r (derivative p) = derivative (taylor r p)`, the opposite orientation
   (`~/lean-COMB/.lake/packages/mathlib/Mathlib/Algebra/Polynomial/Taylor.lean:167`). So
   (i) body.md's "`Suggested.lean` proves the same statement locally" should say "the symmetric
   statement"; (ii) under Mathlib's naming the draft's orientation would be `derivative_taylor`,
   and the present name will collide with `Polynomial.taylor_derivative` under `open Polynomial`
   once Tau Ceti moves past the pin; (iii) no declaration of `Suggested.lean` uses it, and the
   route of 1.2 already cites `Polynomial.derivative_comp` for the same step. Smallest fix: drop
   the lemma and its README bullet (the route sentence at line 145–147 suffices), or keep it
   with Mathlib's orientation.

2. **C02** Three prose statements fail over the zero ring

   - 4.1 Lowering criterion (lines 482–487): "`s` is Sheffer for `f(D)` iff `deg sₙ = n` and
     …". Over the trivial ring the zero sequence is Sheffer and has no degrees. The supplier
     criterion (SpecialFunctionsOrthogonalPolynomialsGeneral 10.3) is over a nontrivial
     `ℚ`-algebra, as line 921 says. Add "over a nontrivial `A`".
   - 4.2 "Appell sequences with `s₀` a unit are the Sheffer sequences for `D`" (line 517): same.
   - Summary line 12: "Each has a unique basic sequence": add "over a nontrivial `A`", as the
     Lean statement has.
   The route of `isShefferSequence_X_sub_C_pow` (5.4) uses that criterion although the theorem
   has no `[Nontrivial A]`; the statement is true (trivial case separately), but the route
   should say so.

3. **C03** `*Needs:*` lines that omit what the subsection uses

   - 5.4 (line 628) omits 5.1 (Comtet's expansion, line 650–651) and FormalLagrangeInversion 7.2
     (line 647–649).
   - 4.2 (line 506) omits SpecialFunctionsOrthogonalPolynomialsGeneral 10.3 and
     EulerAndNorlundPolynomials 1.2, 1.5, which its corollaries name.
   - 1.2's corollary "shift-invariant operators commute" (line 142–143) is proved by 1.3, while
     1.3 needs 1.2: move that corollary to 1.3.

4. **C04** 3.4: the degree of the rising factorial needs `ascPochhammer_natDegree`

   Lines 436–438: monicity over `ℕ` with `ascPochhammer_map` and
   `Polynomial.Monic.natDegree_map` gives `natDegree (ascPochhammer A n) =
   natDegree (ascPochhammer ℕ n)`; the value `n` is Mathlib's `ascPochhammer_natDegree`
   (exists at the pin, `Mathlib/RingTheory/Polynomial/Pochhammer.lean:176`, for
   `[NoZeroDivisors S] [Nontrivial S]`). Add it to the route, the `*Needs:*` line, the Mathlib
   contract and the `#check` list.

5. **C05** Boole's formula is both a prose target and "owned by Tau Ceti"

   1.2 lists `Eᵃ = e^{aD}` under "Corollaries in prose" (line 138), and Scope says "Tau Ceti owns
   Boole's formula `Polynomial.taylorExp_smul_derivative'`" (line 864–865). Say once what is
   owned where: Tau Ceti owns the identification of the shift with the Taylor exponential of
   `aD`; the form `taylor a = derivativeActionₗ (e^{at})` is the prose corollary here.

6. **C06** `IsBasicSequence.eq_sum_connection`: `hf` is implied by `hp`, and the route does not
   say why `h` is a delta series

   `Suggested.lean` 738–744. A basic sequence `p` of `f(D)` has `p₁ = c x` with
   `c f₀ x + c f₁ = 1`, so `c` is a unit and `f₀ = 0`: `hf` follows from `hp` (`hf₁` is needed
   for the term). The same argument is what makes `h` a delta series, which the route of 6.5
   uses silently when it applies 3.2 to `q`. Either add that sentence to the route, or state
   the theorem with the two sequences given as `shefferPoly 1 f̄` and `shefferPoly 1 h̄` under
   symmetric hypotheses.

7. **C07** 5.3 rests a Lean-named headline on an open PR where the cited source does not

   The transfer formulas are proved through FormalLagrangeInversion 4.1 and 4.3 (#4333).
   Rota–Kahaner–Odlyzko's proof (pp. 695–696, read in full) uses only what this roadmap owns:
   the Leibniz rule for the Pincherle derivative (prose corollary of 5.2), `D′ = I`, and the
   uniqueness of basic sequences (3.2). The family rule is to consume from open PRs only where
   necessary. With the source's route, #4333 would be named only for the tree-function
   corollary of 5.4. See Questions.

8. **C08** body.md details

   - "I checked each locator against the printed pages": see F02.
   - The Touchard headline of 3.4 rests on BellPolynomialsAndRiordanArrays 6.4, whose Stirling
     array is a prose target "by ExponentialFormulaAndLabelledStructures 2.2" (#3561). "Nothing
     is consumed from it" is true directly but not transitively; say so in one clause.
   - "origin/main 9704c2d": the local `~/TauCeti` origin/main is now 742227b (9704c2d is an
     ancestor). The post-pin names listed all exist there; no change needed unless refreshed.

9. **C09** 4.1: the direction of the rescaling in the lowering criterion

   Line 486: "transported by `t ↦ t/f′(0)`". With `c = f′(0)`, the normalized data are
   `f/c` and `c^n sₙ/s₀`, whose generating function is the original one at `c t`. State the
   substitution on the sequence (`sₙ ↦ cⁿ sₙ/s₀`, `f ↦ f/c`) so that the reader need not guess
   which series is rescaled.

10. **C10** Scope, line 844–845: "Existence and uniqueness of basic sequences is there the case
    `f = 1` of its lowering criterion"

    `isSheffer_iff` of SpecialFunctionsOrthogonalPolynomialsGeneral 10.3 is
    `(∃ f, IsSheffer p f u) ↔ …`; it does not single out `f = 1` and states neither existence
    nor uniqueness of a sequence with `pₙ(0) = 0`. Say instead that 10.3 characterizes all
    Sheffer systems of `u` by lowering, and that 3.2 owns the existence and uniqueness of the
    one with `pₙ(0) = 0`. (Moot if F03 demotes the theorem.)

## Format notes (non-blocking)

1. **N01** Checks with more than one fact in a bullet: 1.2 second (line 152), 1.3 first (199),
   2.2 second (262–263), 3.1 first (325), 3.3 last (403–405, two controls), 3.4 second (447),
   4.1 first (498–499), 4.2 first (531–532), 5.4 first and third (663, 665–666), 6.5 first
   (801–802).

2. **N02** `umbralLinearMap` has no Check of its own; 6.1 has three Checks for the two
   definitions together, all about `umbralComp`. One bullet such as "`umbralLinearMap s` sends
   `3x² − x` to `3s₂ − s₁`" would do. `umbralLinearMap_monomial` (proved, Suggested 658) is not
   named in the README, though line 135 says the README names the proved API of 6.1.

3. **N03** Ragged lines inside paragraphs: 184–186 ("shift" alone on a line), 387–389,
   493–495.

4. **N04** Module docstring against README: line 33–34 says Boole's formula is read "through
   `indicator`", the README route (139–141) goes through `Derivation.taylorExp_apply_eq_sum`
   and 1.1; line 43–44 lists the binomial identity "for `xⁿ`, the falling and the rising
   factorials" under 3.3, the README has it under 3.4 for `(x)ₙ`, `x⁽ⁿ⁾` and `Tₙ`; line 46
   "the value `A = 1/σ(f̄)`" uses a letter the README does not.

5. **N05** `derivativeActionₗ_algebra`: the conjunct `derivativeActionₗ 1 = 1` is the case
   `c = 1` of the `algebraMap` conjunct. Harmless; the README bullet says "`R`-linear" where
   the Lean statement has "constants act as scalars".

## Questions for the author

- 5.3: is the route through Lagrange inversion wanted for its own sake (it gives the
  coefficient form `(n − 1)!/(k − 1)! [tⁿ⁻ᵏ] π⁻ⁿ` at once), or would the source's operator
  route, which needs no open PR, serve as well (C07)?
- `IsShefferSequence Q s` holds for a `Q` that is not shift-invariant whenever its indicator is
  a delta series (Conventions, line 78–80, admits this). Would a definition that carries
  `IsDeltaOperator Q` be preferable to a convention that every theorem assumes it?
- Prior formalization, lines 1026–1034: the three Mathlib pull requests are closed without
  merge (verified, GitHub API). Should a README that is meant to be timeless cite closed
  proposals at all, or should they stay in body.md only (where they already are)?

## Source issues

- Kung–Rota–Yan, p. 190, print the third condition of a basic sequence as
  `Q pₙ(x) = pₙ₋₁(x)`, without the factor `n` that their Theorem 4.3.3 on the same page uses.
  The draft does not rely on that line.
- Roman, Theorem 2.5.6, p. 27, as printed says "Appell for `g(t)`" where the condition
  `t sₙ = n sₙ₋₁` characterizes "Appell for some `g`". The draft cites it only for the
  derivative form, which is right.
- Rota–Kahaner–Odlyzko work over a field of characteristic `0`; all "unit" hypotheses of the
  draft are its own adaptation, tested here at the two counterexamples of 3.3.

## What was checked

- **Compile.** `scratch_comb/compile.sh` on a copy: 48 `declaration uses sorry` warnings, no
  other warning or error. `#print axioms` of the seven proved lemmas: no `sorryAx`.
- **Elaboration (point (b)).** All 55 theorems and 24 definitions printed with
  `set_option pp.numericTypes true` (`S1.out`). Literals are typed as intended (`(1 : A)`,
  `(-1 : A)`, `(1 : A⟦X⟧)`, `(0 : A[X])`, `(1 : A[X] →ₗ[A] A[X])`); every `∑ k ∈ range (n + 1)`
  body extends to the end of the statement as intended; the only bounded binder is
  `∀ m ≤ natDegree p` with `m : ℕ`; no `ℕ` subtraction other than `natDegree p - 1` (correct at
  constants) and `n - k` with `k ≤ n`.
- **Small cases (python3 -I, sympy, exact; `t1.py`, `t2.py`).** Algebra map, Leibniz rule,
  values at `0`, degree; shift invariance and the indicator for `E − I`, `Eᵃ + 3D²`;
  `shefferPoly` values, degree, leading coefficient, values at `0`, the operator rule and the
  index shift; basic sequences for `D`-type series `2t + t²`, `e^t − 1`, `1 − e^{−t}`,
  `log(1 + t)`, `t e^{zt}`, `t/(1 − t)`, `3t` against `shefferPoly 1 f̄`; falling and rising
  factorials, Touchard and Abel polynomials as basic sequences (and Abel with the wrong sign
  not); binomial type; Abel's identity symbolically to `n = 6` and the value `81`; the Sheffer
  sequence `(x − nz)ⁿ` and its identity; Appell binomial form for Bernoulli and `Heₙ`; the
  expansion theorem and its series form for `Δ`, `∇`, Abel and `2t + t²` with `T = Eᵃ + 3D²`;
  Pincherle derivative; the three transfer formulas for `P = 2 + D`, `Eᶻ`, `1/(1 − D)`, `I`
  including `n = 0`; the composition law and its order (differs at `n = 1`); connection
  constants in four cases; every number in the Checks (`36`, `25`, `−50`, the rows, the
  Bernoulli values, `(5/2)ₖ`). All negative controls fail as stated, except that the `ℚ × ℚ`
  control of 3.3 does not isolate its hypothesis (F01).
- **Hypotheses probed.** `[Nontrivial A]` is present exactly where a degree or an existence is
  asserted; the trivial ring was checked for the others. `p 0 = 1` in `isBinomialType_iff` is
  redundant (F01, Lean proof). `hf` in `eq_sum_connection` is implied (C06). `hQ` in
  `IsBasicSequence.isBinomialType`, `hφ` in the operator rule, `s 0 ≠ 0` in `isAppell_iff`
  are needed. `HasUniqueDiv` at this Mathlib is additive torsion-freeness
  (`Module.isTorsionFree_nat_iff_hasUniqueDiv`), so the vanishing lemma is not over-hypothesized.
- **Verbatim copies.** The nine copied definitions were compared character by character
  (signature and body) with `upstream/main:…/SpecialFunctionsOrthogonalPolynomialsGeneral/
  Suggested.lean` (`derivativeAction`, `IsSheffer`) and
  `dlmf:…/BellPolynomialsAndRiordanArrays/Suggested.lean` (`riordanAction`, `RiordanGroup`,
  `d`, `h`, `appellSubgroup`, `lagrangeSubgroup`, `expRiordanArray`): identical; only the
  docstrings carry the added "Verbatim copy of …".
- **Supplier sections, read in the filed text.** BellPolynomialsAndRiordanArrays 1.1
  (triangular, diagonal `d(0) h′(0)ⁿ`), 2.1 (product law, identity), 2.3 (subgroups, the two
  isomorphisms), 6.1, 6.2 (fundamental theorem and product under `f(0) = 0`, row-polynomial
  corollary in prose), 6.3 (multiplicative, faithful), 6.4 (three arrays, prose targets);
  FormalLagrangeInversion 4.1, 4.3 (power corollary for `1 ≤ k ≤ n`), 7.2 (`e^{aT}`
  coefficients for `n ≥ 1`); StirlingLahAndBellNumbers 1.2, 1.3, 1.4, 6.3;
  EulerAndNorlundPolynomials 1.2, 1.5; SpecialFunctionsOrthogonalPolynomialsGeneral 10.1, 10.3;
  SpecialFunctionsGamma 4.3; ClassicalArithmeticCompletion 3.38. All numbers and contents as
  cited.
- **Owners.** Keyword search of all roadmaps on main (`binomial type`, `delta operator`,
  `umbral`, `Sheffer`, `Abel polynomial`, `Pincherle`, `shift-invariant`, `Touchard`,
  `Appell sequence`, `Boole`, `Gregory`): only SpecialFunctionsOrthogonalPolynomialsGeneral
  10.3, which Scope handles. Open PRs by title (`open-prs.tsv`, 375 entries): no other owner;
  #3561 README read through the API (binomial type named as out of scope, line 546). Family
  overlaps resolved by the draft and confirmed: row-polynomial corollary (consumed from 6.2),
  Stirling and Lah expansions (instances), exponential Riordan group (copied, not owned),
  Lagrange inversion and tree function (consumed), Euler polynomials (see F04). Tau Ceti at
  2fd255d and at origin/main: no shift-invariant operators, delta operators, Sheffer sequences
  for a delta operator, umbral composition or Abel polynomials.
- **Pins.** The three Tau Ceti paths exist at 2fd255d and contain the four cited declarations;
  every Mathlib name in the `#check` list resolves at 1b1ccf4; every `#check` name occurs in
  the README and conversely; no duplicate `#check`. The post-pin names in body.md exist at
  origin/main.
- **Locators (point (e) and all others), read in the PDFs.** Rota–Kahaner–Odlyzko (printed =
  index + 683): Section 2 pp. 686–687, Propositions 1–3 pp. 687–688, Theorem 1 pp. 689–691,
  Theorem 2 p. 691, Theorem 3 and Corollary 1 p. 692, Corollaries 2–3 p. 693, Corollary 4,
  Section 4, Proposition 1 and the indicator p. 694, Propositions 2–4 and Theorem 4 p. 695,
  formula (4) and invertibility of `Q′` p. 696, p. 698, Proposition 1 pp. 698–699, Theorem 6
  p. 699, Proposition 2 pp. 700–701, Proposition 5 p. 702, Proposition 6 and Section 6 p. 703,
  Theorem 7 pp. 708–709, Corollary 2 p. 709, Corollary 4 p. 710, pp. 742, 744, 745, 747.
  Roman (printed = index − 10): (2.2.2) p. 12, (2.2.3) p. 13, 2.2.7 p. 15, 2.2.9 p. 17, 2.3.4
  p. 18, 2.3.7 p. 20, 2.3.9 p. 21, 2.4.1 and 2.4.3 p. 25 (page image), 2.4.7 p. 26, Section 2.5
  with 2.5.3, 2.5.4, 2.5.6 pp. 26–27 (page image), Examples 2–5 pp. 28–30, (3.4.4) and 3.4.6
  p. 41, 3.5.5 p. 44, Corollary 3.6.6(i) p. 48, (3.6.3) and 3.7.1 p. 49, 3.8.1 p. 50 (page
  image), p. 63, §4.1.3 pp. 63–64, §4.1.5 pp. 72–73 with (4.1.9), Chapter 5 §1 pp. 131–133.
  Kung–Rota–Yan (printed = index − 12): 4.3.1 p. 189, 4.3.2 p. 190 (wrong content, F02), 4.3.3
  pp. 190–191, 4.3.4 p. 193, 4.3.5 p. 194, 4.3.8 p. 195, 4.3.10 p. 196, p. 197, 4.4.1 p. 205,
  p. 209, 4.5.2 p. 213, 4.5.3 pp. 213–214, p. 214. Shapiro et al. 6.12 p. 140, 6.13 p. 141,
  6.14 p. 142. Comtet Theorem B [1b] p. 128, [1e] and [1f] p. 129, Theorem C [1g] p. 130.
  The translation to Roman's convention in Conventions and at 6.2 was checked against Roman
  3.5.5 by writing both laws in generating functions.
- **Point (a).** Rota–Kahaner–Odlyzko prove Theorem 4 by showing with Pincherle-derivative
  identities that the right sides of (1)–(3) agree, that `qₙ = Q′ P⁻ⁿ⁻¹ xⁿ` satisfies
  `Q qₙ = n qₙ₋₁` and `qₙ(0) = 0`, and concluding by uniqueness; (4) follows by inverting (1).
  The sentence at README 616–618 describes this correctly.
- **Prior formalization.** Commit 8341dcc is an ancestor of lean-COMB origin/main; the ten
  cited files exist there without `sorry`, and every declaration name listed in the README
  occurs in the file it is attributed to; the Abel identities there are over a field of
  characteristic `0`, as stated.
- **Form.** No line over 100 in README.md or Suggested.lean; no code span broken across lines;
  no status words or PR numbers in the README; `metadata.toml` has only `topic`; links only to
  roadmaps on main; counts in body.md (55 theorems, 48 `sorry`, 7 proved, 15 owned definitions,
  9 copies) agree with the file.

**Not verified.** Open PRs other than #3561 were searched by title only, not by content. The
Lean statements were tested numerically and at degenerate cases, not proved, apart from the
redundancy lemma of F01.

## Response to pre-review

Scripts and probes: `notes/checks3.py` with `notes/checks3.out` (37 checks, all pass), and
`scratch_comb/work/FiniteOperatorCalculus/fix/`. After the fixes `Suggested.lean` has 53
theorems: 40 `sorry` targets, 8 proved API lemmas without `sorryAx`, 5 proved corollaries
derived from targets; 15 owned definitions and 9 copies; it compiles with only `sorry` warnings.

- **F01.** Fixed. Verified by hand and with the Lean proof in `S3.lean`. `p 0 = 1` is dropped
  from `isBinomialType_iff` (Lean, bullet, Summary, corollaries); the route derives `p₀ = 1` from
  the identity at `n = 1`. The Check is now two bullets, both controls for the unit condition
  (`ℚ[s]` and `ℚ × ℚ`), each failing for the reason it states.
- **F02.** Fixed. Lemma 4.3.2, p. 190, read in the PDF; the locator moved to kernel and degree
  (3.1, bullet and docstring); 3.2 cites Proposition 3, p. 688, only.
- **F03.** Fixed, by the owner's rule (proved lemma where short, else prose).
  `IsBasicSequence.isBinomialType` is removed (it stays as a direction of the iff).
  `derivativeActionₗ_injective`, `IsDeltaOperator.existsUnique_isBasicSequence`,
  `IsDeltaOperator.isUnit_pincherleDeriv`, `IsBasicSequence.succ_eq_X_mul` and
  `RiordanGroup.toSheffer_mul` are proved in a few lines from targets ("proved corollary").
  `RiordanGroup.toSheffer_one` is proved without `sorry` from the added proved API lemma
  `shefferPoly_one_X` (the former prose corollary of 2.2). The second conjunct of
  `mem_shiftInvariant_iff` and `RiordanGroup.toSheffer_injective` are prose corollaries.
  Not accepted in one detail: the uniqueness argument in the route of 3.2 stays, because it is
  the forward direction of `isBasicSequence_iff_eq_shefferPoly`.
- **F04.** Fixed. Both contract sections are removed. The Euler polynomials are dropped from 4.2,
  from its dependencies and from *Scope*; the README no longer names
  EulerAndNorlundPolynomials, and `- depends on: #4359` is removed. StirlingLahAndBellNumbers is
  still named in 6.5 and *Scope* as owner of the instances; its depends-on line stays and
  body.md says that no route rests on it and nothing is copied.
- **F05.** Fixed. Rota–Kahaner–Odlyzko pp. 687–688, 691, 693, 700–701 read. A Conventions
  bullet names the eight routes, and 3.1, 3.2, 4.1, 5.1 and 6.2 each say how they differ; 6.2
  also cites Shapiro et al., Theorem 6.13, p. 141. body.md says eight.
- **C01.** Fixed: `taylor_derivative` removed (Lean, README, body.md).
- **C02.** Fixed: "over a nontrivial `A`" in the Summary, the lowering criterion of 4.1 and the
  Appell corollary of 4.2; the route of 5.4 treats the trivial ring.
- **C03.** Fixed: `*Needs:*` of 5.4 and 4.2 completed; the commutativity corollary moved to 1.3.
  Also added: 1.3 to 3.2, 3.3 to 3.4, 3.1 to 5.2, 2.1 to 6.3, 1.1 to 6.5.
- **C04.** Fixed: `ascPochhammer_natDegree` in the route, `*Needs:*`, contract and `#check`.
- **C05.** Fixed: *Scope* says what Tau Ceti owns and what the prose corollary of 1.2 is.
- **C06.** Fixed: `hf` dropped from `IsBasicSequence.eq_sum_connection`; the route derives
  `f(0) = 0` and the unit `f′(0)` for both series.
- **C07.** Not changed: owner question (below).
- **C08.** Fixed in body.md (transitive use of #3561 through BellPolynomialsAndRiordanArrays 6.4;
  origin/main 742227b, post-pin names rechecked there).
- **C09.** Fixed: the rescaling is stated on the sequence `cⁿ sₙ/s₀` and the series `f/c`
  (checked in `checks3.py`).
- **C10.** Fixed: *Scope* says what 10.3 states and what 3.2 gives.
- **N01.** Fixed: all listed bullets split, and two more (3.4 first, 4.2 Bernoulli).
- **N02.** Fixed: three Checks for `umbralLinearMap` with a negative control;
  `umbralLinearMap_monomial` named in 6.1.
- **N03.** Fixed: the three paragraphs reflowed.
- **N04.** Fixed: the docstring list follows the README (Boole's route, binomial identities under
  3.4, no letter `A`), with the changes of F03 and F04.
- **N05.** Fixed: the conjunct `derivativeActionₗ 1 = 1` is dropped; the bullet says that a
  constant acts as a scalar.

Owner questions, not decided: the three under "Questions for the author" (the route of 5.3
through Lagrange inversion, C07; whether `IsShefferSequence` should carry `IsDeltaOperator`;
whether the README should name the closed Mathlib pull requests).
