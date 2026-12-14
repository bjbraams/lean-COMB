# Second pre-review: FiniteOperatorCalculus (independent, after the fix round)

Verdict: CHANGES NEEDED

Reviewed: `~/lean-COMB/Roadmaps/FiniteOperatorCalculus/` at the head after the fix round
(README.md 1102 lines, Suggested.lean 830 lines, metadata.toml, body.md), 2026-12-06. Own findings
were formed from README.md, Suggested.lean and body.md before `prereview.md` was read. Scratch
(scripts, Lean probes, outputs, extracted source pages):
`/ufs/braams/TauCetiRoadmap/scratch_comb/work/prereview2/FiniteOperatorCalculus/`.

**Summary.** No Lean-named statement was found false. The statements changed by the fix round are
true: `isBinomialType_iff` without `p 0 = 1` and `IsBasicSequence.eq_sum_connection` without `hf`
were rechecked by hand, numerically and (the first) in Lean against the head. The counts in
body.md match the head exactly (53 = 40 + 8 + 5, 15 definitions, 9 copies, eight routes), the
copies are verbatim, and no reference to a removed section or to EulerAndNorlundPolynomials
remains. Changes are needed for three reasons, all P2. (1) Two prose corollaries of 6.4, which
Scope makes targets, are false as stated for the roadmap's own `IsAppell` and `IsBinomialType`:
over `ℚ × ℚ` two Appell sequences have umbral composition `0` (Lean probe). (2) Seven Lean-named
headlines carry `[Nontrivial A]` in `Suggested.lean` and not in the README, and each README
statement is false over the zero ring; two prose corollaries have the same defect. (3)
`IsShefferSequence Q s` holds for an operator that is not shift-invariant and does not lower `s`
(Lean probe), while the README presents the definition as the generating-function form of the
definition by lowering. There are nine small corrections and seven format notes. One external
change since the draft: ExponentialFormulaAndLabelledStructures (#3561) was merged to main on
2026-12-06 16:34 UTC, so body.md's description of it is out of date (C01).

## Findings

1. **F01** (P2) 6.4: the prose corollaries on Appell and binomial-type sequences are false
   without the unit conditions

   README 799–802; module docstring, `Suggested.lean` 67–69. The text reads: "the Appell
   sequences under umbral composition are isomorphic to the units of `A⟦t⟧`, and the
   binomial-type sequences to the formal coordinates … In particular the umbral composition of
   two Appell sequences is Appell …, and it is commutative." Scope (README 863–865) makes prose
   corollaries targets of the same standing.

   `IsAppell` (Suggested 522–523) asks only `deg sₙ = n` and `s′ₙ₊₁ = (n + 1) sₙ`; by
   `isAppell_iff` that is `s₀ ≠ 0`, not `s₀` a unit. Over `A = ℚ × ℚ` take `sₙ = (1, 0) xⁿ` and
   `rₙ = (0, 1) xⁿ`. Both are Appell, and `umbralComp s r n = (1, 0)(0, 1) xⁿ = 0`, which is not
   Appell. Proved in Lean against the head, without `sorryAx`: `probe_isAppell`,
   `probe_umbralComp`, `probe_not_isAppell` in `S4.lean`. So "the umbral composition of two
   Appell sequences is Appell" fails, and the set of all Appell sequences is not a group.
   Likewise `pₙ = (s x)ⁿ` over `ℚ[s]` is of binomial type (`probe_isBinomialType`, and the
   README's own Check at 424–426) but is not `toSheffer x` for any `x`, since
   `natDegree_shefferPoly` gives a unit leading coefficient; so "the binomial-type sequences"
   are not in bijection with the formal coordinates. The Lean headlines
   `RiordanGroup.isAppell_toSheffer_iff` and `RiordanGroup.isBinomialType_toSheffer_iff` are
   correct: they speak only of sequences in the image of `toSheffer`. Rota–Kahaner–Odlyzko,
   Theorem 7, Corollary 2, p. 709, is over a field, where the conditions are automatic.

   Smallest fix: write "the Appell sequences with `s₀` a unit" and "the sequences of binomial
   type with a unit coefficient of `x` in `p₁`" in the two places (as 4.2 line 548 and 3.3
   already do), and add the `ℚ × ℚ` pair as a negative control in 6.4.

2. **F02** (P2) `[Nontrivial A]` is in seven Lean statements and not in the README; two prose
   corollaries need it as well

   `Suggested.lean` has `[Nontrivial A]` on ten theorems. The README says "over a nontrivial
   `A`" for three of them (2.2 degree, line 262; 3.2, lines 356 and 361). It is missing for:
   - 2.3 Bridge, `isSheffer_iff_eq_shefferPoly` (README 293–294; Suggested 372);
   - 3.4 `isBasicSequence_descPochhammer`, `isBasicSequence_ascPochhammer`,
     `isBasicSequence_touchard` (README 442–449; Suggested 453, 460, 471);
   - 5.4 `isBasicSequence_abelPolynomial` (README 667–669; Suggested 632);
   - 6.4 `RiordanGroup.isBinomialType_toSheffer_iff`, `RiordanGroup.isAppell_toSheffer_iff`
     (README 793–797; Suggested 743, 749).

   Each README statement is false over the zero ring: there `natDegree (p 1) = 1` fails, so no
   sequence is basic, of binomial type, Appell or `IsSheffer`, while `p = shefferPoly g φ` and
   `x ∈ lagrangeSubgroup A` hold trivially (probe: `¬ IsBinomialType p` over a subsingleton
   ring, `S2.lean`). The first pre-review found this for three prose statements (C02); the fix
   round added the words there and not here. Two prose corollaries are also affected:
   - 3.3, second corollary (README 397–399): over the zero ring the right side holds (every
     generating function is `e^{x u}`) and the left side fails;
   - 3.4 "`D` has basic sequence `xⁿ`" (README 451).

   Smallest fix: add "over a nontrivial `A`" to the seven bullets and the two corollaries, or
   one Conventions sentence: every statement that asserts a degree, a basic sequence, binomial
   type, `IsAppell` or `IsSheffer` is over a nontrivial `A`, and `Suggested.lean` carries
   `[Nontrivial A]` exactly there.

3. **F03** (P2) `IsShefferSequence Q s` holds for a `Q` that is not shift-invariant and does not
   lower `s`

   README 492–495 and 76–80; Suggested 487–489. The definition reads `Q` only through
   `indicator Q`. Take `Q = D + x D²` over `ℚ`. Then `(Q xᵏ)(0)` is `1` for `k = 1` and `0`
   otherwise, so `indicator Q = t`, and `IsShefferSequence Q (xⁿ)` holds with `g = 1`, `φ = t`.
   But `Q` is not shift-invariant and `Q x² = 4x ≠ 2x`. All three facts are proved in Lean
   against the head without `sorryAx` (`junk_isShefferSequence`, `junkQ_not_shiftInvariant`,
   `junkQ_not_lowering` in `S2.lean`). The README calls the definition "the generating-function
   form … of the definition by lowering (Rota–Kahaner–Odlyzko, p. 698)"; that source defines a
   Sheffer set only relative to a delta operator (p. 698, read), and the two forms agree only
   then. The route of 5.4 itself records the symptom: "over the trivial ring every sequence is
   Sheffer for every operator" (line 690).

   Smallest fix: add the conjunct `IsDeltaOperator Q ∧` to `IsShefferSequence`. The file
   compiles unchanged with it (`S3.lean`: 40 `sorry` warnings, nothing else). Then drop the
   second half of the "Junk values" bullet (README 78–80); `hQ` in `IsShefferSequence.eval_add`
   becomes derivable and can go; `range_toSheffer` can read
   `{s | ∃ Q, IsShefferSequence Q s}`; `isShefferSequence_derivativeActionₗ_iff` and
   `isShefferSequence_X_sub_C_pow` stay true as stated, since `f(D)` and `D Eᶻ` are delta
   operators under their hypotheses (over the zero ring too). This is my answer to open
   question (ii); see Questions.

## Small corrections (non-blocking)

1. **C01** body.md: #3561 is merged; 3.4 can rest on main

   body.md line 62 names "ExponentialFormulaAndLabelledStructures (#3561)" among open PRs. The
   GitHub API reports it closed and merged at 2026-12-06T16:34:03Z, and
   `upstream/main:TauCetiRoadmap/ExponentialFormulaAndLabelledStructures/` exists (commit
   14cbec9fe). Say "on main" with a link. Its 2.2 (`egf_stirlingSecond_and_bell`, over `ℚ`,
   `k! ∑ₙ S(n, k) Xⁿ/n! = (eˣ − 1)ᵏ` with Mathlib's `Nat.stirlingSecond`) is the statement
   that BellPolynomialsAndRiordanArrays 6.4 turns into the Stirling array as a prose target.
   The Touchard headline of 3.4 could cite 2.2 on main directly together with the copied
   `expRiordanArray` (one line: the entry `n!/k! [tⁿ] (eᵗ − 1)ᵏ` is `S(n, k)`), so that a
   Lean-named headline does not rest on a supplier's prose target. Not required: #4358 is a
   dependency in any case.

2. **C02** README bullets that omit hypotheses the Lean statement carries

   - 6.5 `IsBasicSequence.eq_sum_connection` (README 824–827; Suggested 759): the Lean statement
     keeps `hf₁ : IsUnit (coeff 1 f)`, needed to write `f̄`. The bullet has no hypothesis on
     `f`. Add "for `f′(0)` a unit (which the existence of `p` forces; it is carried to name
     `f̄`)".
   - 4.1 Sheffer identity (README 503–505): the bullet does not say what `Q`, `p` and `s` are.
     Add "for a delta operator `Q` with basic sequence `p` and `s` Sheffer for `Q`".
   - 5.3 Recurrence (README 637–638): add "for a delta operator `Q` with basic sequence `p`".

3. **C03** `*Needs:*` lines against the routes

   - 4.1 (README 488–490) lists `PowerSeries.subst_substInvOfIsUnit_left`. The route uses
     `σ(f̄) = g⁻¹(f(f̄)) = g⁻¹` (line 520), which is `f(f̄) = t`: at the pin that is
     `PowerSeries.subst_substInvOfIsUnit_right` (`subst (P.substInvOfIsUnit _) P = X`), with
     `PowerSeries.subst_comp_subst_apply` for the composite. `_left` is `f̄(f) = t`, which 4.1
     does not use. Correct the line and the section list of the Mathlib contract (938–939:
     `_right` is used in 3.2 and 4.1; `_left` in 5.1 and 6.5).
   - 3.4 (README 433–440) omits `Polynomial.derivative_X_pow`, which its corollary names (451).
   - 6.4 (README 791) omits 3.1, used for "`h̄(D)` is a delta operator" in the converse.
   - 6.5 (README 821–822) omits 3.4 and BellPolynomialsAndRiordanArrays 6.4, which the
     "Instances" paragraph reads; say in the paragraph that they are named for the instances
     only, as the Dependencies line does.

4. **C04** FormalLagrangeInversion contract: carry the filed hypotheses

   README 992–995. The filed 4.3 states Lagrange inversion "for every `n ≥ 1`" and the power
   corollary "for `1 ≤ k ≤ n`". The contract and the route of 5.3 (642–645) omit both. Add
   them, and one clause in the route for the coefficient of `x⁰` (`pₙ(0) = 0` for `n ≥ 1`, from
   2.2 or the definition of a basic sequence), which the power corollary does not cover.

5. **C05** "Neither is a target" (README 84–86) reads as out of scope for headline theorems

   Existence and uniqueness of basic sequences (Rota–Kahaner–Odlyzko, Proposition 3) and the
   Rodrigues recurrence (Theorem 4, (4)) are stated in the Summary as results the roadmap
   proves, and Conventions then says they are not targets. The intent is that their proofs are
   already written. Say that: "Both kinds are part of the roadmap. A proved API lemma is
   complete; a proved corollary is complete once the targets it names are proved." See
   Questions for the presentation as such.

6. **C06** Prior formalization: cite the Mathlib pull requests by number

   README 1062–1070 names three Mathlib pull requests by title only. A title is not a locator.
   On main, 44 roadmaps cite Mathlib pull requests by number with a link (for example
   AffineLieAlgebras, "Mathlib design references"). Give `#39410`, `#39465`, `#39498` with
   reference-style links; no status word is needed. See Questions, (iii).

7. **C07** 5.4: the routes of the two identities differ from the first-cited sources

   README 672–676 and 691–693. Abel's identity is proved here by the Sheffer identity, which is
   Roman's argument (p. 73, read: "(4.1.9) is nothing but the Sheffer identity"). Comtet
   (first proof, pp. 128–129) derives [1b] from the expansion [1e], and Rota–Kahaner–Odlyzko
   (p. 745) call it "an instance of the first expansion theorem". The binomial identity [1f] is
   obtained by Comtet from [1e] and here from 3.3, as in Kung–Rota–Yan, p. 197. One clause in
   the route ("as in Roman, p. 73, and Kung–Rota–Yan, p. 197; Comtet and Rota–Kahaner–Odlyzko
   use the expansion [1e], which is 5.1") settles it; the universal-coefficient step is this
   roadmap's and is already described. If added, the Conventions bullet and body.md say nine.

8. **C08** Two negative controls do not test the definition they stand under

   - 4.1 (README 532): "`s` is not basic, since `s₁(0) = −1`" is a control for
     `IsBasicSequence`. A control for `IsShefferSequence` and its convention `f(φ) = t`: the
     Touchard polynomials `shefferPoly 1 (eᵗ − 1)` are not Sheffer for `E − I`
     (`(E − I) T₂ = 2x + 2 ≠ 2 T₁`); the pair with `φ = f` instead of `φ = f̄` is wrong.
   - 6.3 (README 787): `(0, t)` and `(0, 2t)` are not inputs of `RiordanGroup.toSheffer`. A
     control for the row-polynomial convention: `toSheffer (1, eᵗ − 1)` is the Touchard
     sequence, while Roman's Sheffer sequence for the pair `(1, eᵗ − 1)` is `(x)ₙ`.

9. **C09** Scope no longer names EulerAndNorlundPolynomials

   The fix round removed every mention (F04 of the first pre-review). That roadmap's 1.2 owns
   the Appell property of the Euler polynomials and, as a prose corollary, their expansion at
   `0`, `Eₙ(x) = ∑ₖ (n choose k) Eₖ(0) xⁿ⁻ᵏ`; its 5.2 owns the "Appell expansion" of the
   Bernoulli polynomials of general order. Both are instances of `isAppell_iff` (4.2). The
   lessons ask that Scope name every nearby owner. One sentence under "Not owned here" would
   do it, at the price of a `- depends on: #4359` line of the kind kept for #4336. Owner's
   choice; as written the README is consistent and nothing dangles.

## Format notes (non-blocking)

1. **N01** Checks with several facts in one bullet remain: 2.1 first (README 247, three values),
   3.2 first (374–375), 3.3 first (419–420, five sequences), 5.3 second (654–655).

2. **N02** `K` ("a field of characteristic `0`") is introduced in Conventions (README 50–51;
   Suggested 74–75) and used in no statement.

3. **N03** Ragged lines inside the route of 3.4, README 463–465.

4. **N04** README code spans `RiordanGroup.toSheffer_mul`, `RiordanGroup.toSheffer_one`,
   `RiordanGroup.range_toSheffer`, `RiordanGroup.isBinomialType_toSheffer_iff` and
   `RiordanGroup.isAppell_toSheffer_iff` do not occur literally in `Suggested.lean`, where the
   declarations are `toSheffer_mul` and so on inside `namespace RiordanGroup`. The full names
   are right, and the filed BellPolynomialsAndRiordanArrays does the same; a textual check
   would flag them.

5. **N05** `Suggested.lean` compiles without `Mathlib.RingTheory.Binomial`,
   `Mathlib.Data.Matrix.Mul` and `Mathlib.Algebra.Module.Torsion.Free` (each removed in turn,
   no error); they are imported transitively or not needed.

6. **N06** 3.1 "`deg Q p = deg p − 1`" (README 328) is truncated subtraction at constants
   (`natDegree p - 1` in Lean, correct). "for `deg p ≥ 1`" would avoid the question.

7. **N07** For the next revision of #4333, not this draft: its "Downstream consumers" says an
   extension of the finite operator calculus "would use the residue form 4.6 … the powers
   `powOf`"; this roadmap uses its 4.1, 4.3 and 7.2. The section headings in `Suggested.lean`
   for Layers 2 and 3 differ in wording from the README headings.

## Questions for the author, with recommendations on the three open points

- **(i) 5.3 through Lagrange inversion.** Recommendation: keep the route. It is sound: with
  `f = t π`, `f̄ = t (1/π)(f̄)` is the filed 4.1 reversion (`φ ψ = 1`, `ψ = π`), and the power
  corollary `n [tⁿ] f̄ᵏ = k [tⁿ⁻ᵏ] π⁻ⁿ` was checked for `π = 2 + t`, `e^{zt}`, `1/(1 − t)`,
  `1 + t + 3t²` and `1 ≤ k ≤ n ≤ 6`; both transfer formulas and the recurrence were checked for
  the same four cases including `n = 0` (`t.py`). The second formula's route
  (`Q(x w) = x Q w + Q′ w`) is correct and uses commutativity (1.3). The route is stated as
  differing in three places (Conventions 87–92, route 648–650, body.md). Switching to the
  source's operator route would not remove a dependency: #4358, which this roadmap needs
  anyway, itself lists FormalLagrangeInversion 4.1, 4.3 and 7.2 as suppliers, and the tree
  function corollary of 5.4 names 7.2. The operator route is available from this roadmap's own
  targets (product rule of 5.2, commutativity of 1.3, uniqueness of 3.2; I rederived it), so if
  the owner wants 5.3 independent of an open PR it can be swapped later without changing a
  statement. Apply C04 in either case.
- **(ii) Should `IsShefferSequence` carry `IsDeltaOperator`?** Recommendation: yes (F03).
  Evidence: the Lean counterexample `Q = D + x D²`; the source defines Sheffer sets only for
  delta operators; the variant compiles with no other change; it removes a Conventions caveat
  and one hypothesis.
- **(iii) Does the README name closed Mathlib PRs, and should it?** It does: lines 1062–1070
  name three by title. All three are closed without merge (GitHub API: #39410, #39465, #39498,
  created 2026-05-15/16/17, closed 2026-08-16, last author activity 2026-06-18; no open Mathlib
  PR on delta operators, binomial type, Sheffer or umbral calculus was found). Recommendation:
  keep the citation and add the numbers with links (C06). The repository README asks that
  existing work on the same mathematics be cited, and 44 roadmaps on main cite Mathlib PRs. No
  deference is owed to a closed PR, the README's descriptions agree with the PR files (read:
  `IsBinomialType` by the coproduct, `IsShiftEquivariant`, `IsDeltaOperator`, `forwardDiff`,
  `IsBasicSequence`, `IsBasicSequence.isBinomialType`, an `UmbralOperator` file), and "related
  work" carries no status. Keep "closed without merging" in body.md only.
- **Proved corollaries with a Lean name.** Appropriate, with the labels as they are. The family
  lesson allows a proved lemma in place of prose; the five are labelled "proved from …" in the
  docstrings and "proved corollary" in the README, body.md says they depend on the admitted
  targets, and `#print axioms` agrees (`sorryAx` in exactly these five, none in the eight
  proved API lemmas). No filed family roadmap has this category yet (they have "proved API"
  only), so a reviewer may ask; the answer is the sentence of C05.
- The coefficient formula of 2.2 (`coeff k (shefferPoly g φ n) = [g, φ]ₙₖ`) is used by the
  routes of 2.2, 3.4, 5.1, 5.3, 6.2, 6.3 and 6.5 and has a Lean name in neither roadmap: in
  BellPolynomialsAndRiordanArrays 6.2 it is a prose corollary about row polynomials, here it is
  that corollary read through `mk_shefferPoly`. Is prose enough for the statement on which
  seven routes rest? A Lean-named statement here would be a one-step corollary of a supplier's
  prose corollary, so the present form follows the family rule; I raise it because an
  implementer has to find the statement.

## Source issues

- Rota–Kahaner–Odlyzko, p. 690, derive `p₀ = 1` and `pₙ(0) = 0` from binomial type and the
  degrees, over a field. The README's derivation of `p₀ = 1` from the unit coefficient is the
  adaptation of that step to a `ℚ`-algebra; it is correct (Lean probe).
- Comtet states Theorem B "in a commutative ring, for instance" (p. 128), which supports the
  generality of `add_pow_eq_sum_abelPolynomial`.
- Roman, Example 1, p. 133, expresses the connection constants of `x⁽ⁿ⁾` with `(x)ₖ` through
  Laguerre polynomials `Lₙ(−x)`, not by the name Lah; the values agree.
- No locator was found wrong.

## First round: what is fixed, and what the fix round changed for the worse

- **F01** fixed and sound. `isBinomialType_iff` has `IsBinomialType p ∧ IsUnit ((p 1).coeff 1)`
  on the left. `prereview_p0` (the first round's Lean proof that `p 0 = 1` follows) compiles
  against the head without `sorryAx` (`S2.lean`). The rest of the converse was rechecked by
  hand: `pₙ(0) = 0` by induction at `x = y = 0`, `∂ₓF = u F`, `u′(0) = c`. Both sides are false
  over the zero ring, so no `[Nontrivial A]` is needed. The two controls at README 424–429 fail
  for the reasons stated.
- **F02** fixed: Kung–Rota–Yan, Lemma 4.3.2, p. 190, is at 3.1 (README 329) and its content
  (degree exactly `n − 1`) matches; 3.2 cites Proposition 3, p. 688, only.
- **F03** fixed as described; see Questions on the presentation. `IsBasicSequence.isBinomialType`
  and `RiordanGroup.toSheffer_injective` occur only in the lean-COMB list (README 1037, 1050).
- **F04** fixed: no "From StirlingLahAndBellNumbers" or "From EulerAndNorlundPolynomials"
  section, no occurrence of "Euler" outside the lean-COMB list, depends-on is #4333, #4336,
  #4358. Side effect: C09.
- **F05** fixed: Conventions names eight routes and each of 1.3, 3.1, 3.2, 3.3, 4.1, 5.1, 5.3,
  6.2 says how it differs; body.md says eight. One more candidate: C07.
- **C01, C04, C05, C06, C08 (except #3561, see C01 here), C09, C10, N02, N03 (except N03 here),
  N04, N05** fixed in the head. `hf` is gone from `eq_sum_connection` and the route derives
  `f(0) = 0` and the unit `f′(0)` for both series (README 838–840); side effect: C02.
- **C02** fixed for the three statements it listed; the same defect remains elsewhere (F02).
- **C03** fixed for the lines it listed; C03 here lists what remains.
- **N01** partly fixed (N01 here).
- **C07** and the three questions: answered above.
- Nothing in `Suggested.lean` was broken by the fix round: it compiles with 40 `sorry` warnings
  and nothing else, and every changed statement passes its small cases.

## What was checked

- **Compile.** `scratch_comb/compile.sh` on a copy of the head: 40 `declaration uses sorry`
  warnings, no other warning or error. 53 `theorem`, 24 `def`/`abbrev` (15 owned, 9 copies),
  59 `#check`, no duplicate; every `#check` name occurs in the README and every Lean-like
  README span is declared in the file (N04). No `set_option`, `lemma` or `letI`.
- **Axioms.** `#print axioms` for the 13 proved declarations (`S1.lean`): the eight proved API
  lemmas have no `sorryAx`; the five proved corollaries have it, as body.md says.
- **Elaboration.** All 53 statements printed with `pp.numericTypes` (`S1.out`): literals typed
  as intended, sums extend to the end of the statement, the only bounded binder is
  `∀ m ≤ natDegree p` over `ℕ`, `ℕ` subtraction only as `natDegree p - 1` and `n - k` with
  `k ≤ n`.
- **Small cases (`t.py`, sympy, exact; all pass).** Algebra map and Leibniz rule; the README
  values of 1.1, 1.3, 2.1, 2.2, 3.2; the operator rule of 2.3; basic sequences of `2t + t²`,
  `eᵗ − 1`, `1 − e⁻ᵗ`, `log(1 + t)`, `t e^{zt}`, `3t`, `t/(1 − t)` against `shefferPoly 1 f̄`;
  Abel polynomials as basic sequence; the Sheffer sequence `(x − 1)ₙ` and its identity; the
  expansion theorem with `T = Eᵃ + 3D²` for three delta operators; the power corollary, both
  transfer formulas and the recurrence for four `π`; Abel's identity and the binomial identity
  symbolically to `n = 6`; `(x − nz)ⁿ` lowered by `D Eᶻ`; the composition law of 6.2 and its
  order; connection constants in four cases; the controls of 6.4. The remaining numbers in the
  Checks (`36`, `25`, `−50`, `81`, rows, `(E − I)Eᵇx²`, `He₂`, `(x + 1)ⁿ`, the two orders in
  6.1) were recomputed by hand. The rescaling in the lowering criterion of 4.1 and the tree
  function corollary of 5.4 were rederived by hand; the route of 5.4 for Abel's identity
  (Sheffer identity with `y + nz` for `y`, the roles of `x` and `y` exchanged) gives the stated
  form.
- **Lean probes (against the head, no `sorryAx`).** `prereview_p0`; no binomial type over a
  subsingleton ring; `D + x D²` (F03); the `ℚ × ℚ` and `ℚ[s]` sequences (F01); the variant
  definition of F03 compiles.
- **Verbatim copies.** `derivativeAction`, `IsSheffer` against
  `upstream/main:…/SpecialFunctionsOrthogonalPolynomialsGeneral/Suggested.lean` 712–722;
  `riordanAction`, `RiordanGroup`, `d`, `h`, `appellSubgroup`, `lagrangeSubgroup`,
  `expRiordanArray` against `dlmf:…/BellPolynomialsAndRiordanArrays/Suggested.lean` 151–177,
  274–280, 599–600: signatures and bodies identical character by character; only docstrings
  differ. The `dlmf` files of FormalLagrangeInversion, StirlingLahAndBellNumbers and
  BellPolynomialsAndRiordanArrays are byte-identical to the heads of #4333 (316d8b6), #4336
  (a96f487) and #4358 (9cabed3), read through the API.
- **Supplier sections in the filed text.** BellPolynomialsAndRiordanArrays 1.1, 2.1, 2.3, 6.1,
  6.2 (fundamental theorem and product under `f(0) = 0`; row-polynomial corollary in prose),
  6.3, 6.4 (Stirling and Lah arrays as prose targets); FormalLagrangeInversion 4.1 (reversion
  for `φ ψ = 1`), 4.3 (`n ≥ 1`; power corollary for `1 ≤ k ≤ n`), 7.2;
  StirlingLahAndBellNumbers 1.2, 1.3, 1.4, 6.3; SpecialFunctionsOrthogonalPolynomialsGeneral
  10.1 (`fwdDiff_descPochhammer`, `bwdDiff_ascPochhammer` over a commutative ring), 10.3
  (`isSheffer_iff` with `[Nontrivial R]`); SpecialFunctionsGamma 4.3;
  ClassicalArithmeticCompletion 3.38. Numbers and contents as cited, apart from C04. Open PR
  #3510 changes SpecialFunctionsOrthogonalPolynomialsGeneral but not its Layer 10 numbering.
- **Owners.** Keyword search of the READMEs on `upstream/main` (6ae0122, fetched today) and of
  open PRs by title (`open-prs.tsv`) and by the GitHub search API (`Sheffer`, `umbral`,
  `binomial type`, `delta operator`, `Pincherle`, `Abel polynomial`, `Touchard`, `Appell
  sequence`): only the family PRs and SpecialFunctionsOrthogonalPolynomialsGeneral 10.3.
  Mathlib at the pin and at the later revision in `~/lean-COMB`, Tau Ceti at 2fd255d and at
  origin/main 742227b: no owner of any target (the hits for "binomial type", "delta operator"
  and "Appell" in later Tau Ceti are unrelated). The post-pin names in body.md exist at
  origin/main.
- **Pins.** The three Tau Ceti paths exist at 2fd255d; all cited Mathlib and Tau Ceti names
  resolve (`#check`). Signatures read for `substInvOfIsUnit`, `subst_substInvOfIsUnit_left`,
  `_right`, `eq_substInvOfIsUnit_of_subst_eq_X`, `subst_log_exp_sub_one`,
  `exp_mul_exp_eq_exp_add` (rescale form), `eq_X_mul_shift_add_const`,
  `taylorExp_smul_derivative'`, `Derivation.taylorExp_apply_eq_sum`; `PowerSeries.log` is
  `log(1 + X)`.
- **Locators, read in the PDFs independently of the first round.** Rota–Kahaner–Odlyzko
  (printed = index + 683): p. 686 (polynomial sequence, exact degree), p. 687 (shift-invariant,
  delta operator, binomial type, Propositions 1–2), p. 688 (basic polynomials, Proposition 3),
  Theorem 1 p. 689 with p. 690, Theorem 2 p. 691, Theorem 3 and Corollary 1 p. 692,
  Corollaries 2–3 p. 693, Corollary 4, Section 4, indicator and Proposition 1 p. 694,
  Propositions 2–3 and Theorem 4 with formulas (1)–(4) p. 695, p. 696, Sheffer sets and
  Proposition 1 p. 698, Theorem 6 p. 699, Proposition 2 p. 700, Proposition 5 p. 702,
  Proposition 6 and Section 6 p. 703, Theorem 7 p. 708, Corollary 2 p. 709, Corollary 4 p. 710,
  pp. 742, 744, 745, 747. Roman (printed = index − 10): (2.2.2), (2.2.3), 2.2.7, 2.2.9, 2.3.4,
  2.3.7, 2.3.9, 2.4.1, 2.4.3, 2.4.7, 2.5.3, 2.5.4, 2.5.6, Examples 2–5 pp. 28–30, (3.4.4) and
  3.4.6 p. 41, 3.5.5 p. 44, 3.6.6 p. 48, (3.6.3) and Theorem 3.7.1 p. 49, 3.8.1 p. 50, §1.3 pp. 63–64,
  pp. 72–73 with (4.1.9), pp. 131–133. Kung–Rota–Yan (printed = index − 12): 4.3.1, 4.3.2,
  4.3.3, 4.3.4, 4.3.5, 4.3.8, 4.3.10, p. 197, 4.4.1 p. 205, p. 209, 4.5.2, 4.5.3, p. 214.
  Shapiro et al.: 6.12 p. 140, 6.13 p. 141, 6.14 p. 142. Comtet (printed = index − 10):
  Theorem B [1b] p. 128, [1e] and [1f] p. 129, Theorem C [1g] p. 130. All numbers, pages and
  contents agree with the README. The translation to Roman's pairs in Conventions and at 6.2
  was rederived from Roman 3.5.5 and Shapiro et al. 6.12.
- **Prior formalization.** 8341dcc is an ancestor of lean-COMB origin/main; the ten files exist
  there with no `sorry`; names spot-checked in five files; the two "not there" statements
  (commuting with `D`, invertibility; the decomposition `Q = D P`) hold; the Abel identities
  there are over a field of characteristic `0`.
- **Form.** No line over 100 in README.md or Suggested.lean; no code span broken across lines;
  no status word or PR number in the README; `metadata.toml` has only `topic`; links only to
  roadmaps on main; body.md title line in the family form; counts and supplier lists in
  body.md agree with the head, apart from C01.

**Not verified.** The Lean statements were tested at small and degenerate cases, not proved,
apart from the probes listed. Roman's and Comtet's pages were read as extracted text, which is
garbled in displayed formulas; theorem numbers, pages and the surrounding sentences were read,
displayed formulas only where legible. `~/TauCeti` was not fetched; "origin/main" is the local
ref 742227b. I ran `git fetch upstream main` in `/ufs/braams/TauCetiRoadmap` to read main, which
updated the remote-tracking ref `upstream/main` and nothing else.

## Response to pre-review

Every item was verified before it was applied. Scripts and probes: `notes/checks4.py` with
`notes/checks4.out` (all pass), and
`/ufs/braams/TauCetiRoadmap/scratch_comb/work/FiniteOperatorCalculus/fix2/` (edit scripts and
`probe4.lean`). The head before this round is in `…/work/FiniteOperatorCalculus/prefix2/`.

- **F01.** Fixed. The 6.4 corollaries are three bullets over a nontrivial `A`: the Appell
  sequences with `s₀` a unit are the `toSheffer x` with `x` in the Appell subgroup and form a
  group isomorphic to the units; the sequences of binomial type with a unit coefficient of `x`
  in `p₁` are the `toSheffer x` with `x` in the Lagrange subgroup and form a group isomorphic to
  the formal coordinates; closure and commutativity are stated for Appell sequences with `s₀` a
  unit. Two negative controls were added to the 6.4 Checks (the `ℚ × ℚ` idempotents, composition
  `0`; `(s x)ⁿ` over `ℚ[s]`). The module docstring says the same.
- **F02.** Fixed. Conventions has a "Nontrivial rings" bullet; "over a nontrivial `A`" is at 2.3
  (bridge), 3.4 (one sentence before the three headlines), 5.4 (basic sequence), both headlines
  and the corollaries of 6.4, the second corollary of 3.3 and the corollaries of 3.4. The Summary
  lead says where `A` is nontrivial. `Suggested.lean` still has `[Nontrivial A]` on the same
  ten theorems.
- **F03 / (ii).** Fixed. `IsShefferSequence Q s` is `IsDeltaOperator Q ∧ ∃ g φ, …`. Consequences:
  `hQ` removed from `IsShefferSequence.eval_add`; `RiordanGroup.range_toSheffer` reads
  `{s | ∃ Q, IsShefferSequence Q s}`; the second half of the "Junk values" bullet is gone; the
  4.1 definition, route and `*Needs:*` (3.1) and the route of 5.4 (zero ring) are adapted. The
  `Q = D + x D²` example is a negative control in 4.1 (recomputed: `Q xᵏ = k² xᵏ⁻¹`,
  `Q x² = 4x`, `Q E¹ x² = 4x + 2`, `E¹ Q x² = 4x + 4`). `probe4.lean` proves
  `¬ IsShefferSequence (junkQ ℚ) s` against the head without `sorryAx`; the reviewer's
  `junk_isShefferSequence` no longer compiles, as intended.
- **C01.** Fixed. Verified on `upstream/main` (the directory exists; 2.2 is
  `egf_stirlingSecond_and_bell`; binomial type is listed as not treated). body.md says "on main",
  without `#3561` and without a depends-on line. The README names it once, in Scope, with a
  relative link, as the statement under the Stirling array of BellPolynomialsAndRiordanArrays
  6.4. The route of 3.4 still goes through that 6.4 (not rerouted: the direct route would add a
  base change from `ℚ` to `A`).
- **C02.** Fixed, all three bullets; the transfer bullet also names `P` invertible and
  shift-invariant, as in the Lean statement.
- **C03.** Fixed. 4.1 lists `_right` and `PowerSeries.subst_comp_subst_apply` (signatures read
  at the pin), 3.4 lists `Polynomial.derivative_X_pow`, 6.4 lists 3.1, 6.5 lists 3.4 and
  BellPolynomialsAndRiordanArrays 6.4 "for the instances only". The Mathlib contract gives the
  sections per lemma.
- **C04 / (i).** Fixed. Route kept; `1 ≤ k ≤ n` in the route, `n ≥ 1` and `1 ≤ k ≤ n` in the
  contract as in the filed 4.3, and the clause for the coefficient of `x⁰` and the degree bound.
- **C05.** Fixed, with the reviewer's wording, in Conventions, the module docstring and body.md.
- **C06 / (iii).** Not applied, by the owner's decision: the README names the three Mathlib pull
  requests by title only; body.md keeps the numbered form.
- **C07.** Fixed. The route of 5.4 says whom it follows and from whom it differs (Roman p. 73
  and Rota–Kahaner–Odlyzko p. 745 reread in the extracted text). Conventions and body.md count
  nine routes.
- **C08.** Fixed. 4.1: the Touchard polynomials are not Sheffer for `E − I`. 6.3: the
  row-polynomial convention against Roman's pair. Both recomputed.
- **C09.** Not applied: owner's choice (it costs a `- depends on: #4359` line). Listed as an
  open question.
- **N01.** Fixed: the four bullets are split, one fact each.
- **N02.** Fixed: `K` removed from both files.
- **N03.** Fixed.
- **N04.** Not applied: the full names are correct, the filed BellPolynomialsAndRiordanArrays
  does the same, and `final-check.sh` accepts them.
- **N05.** Fixed: the three imports are removed; the file compiles as before.
- **N06.** Fixed: "for nonconstant `p`".
- **N07.** Not for this draft; noted for the next revision of #4333.

Open questions left to the owner: C09 (name EulerAndNorlundPolynomials in Scope); whether the
coefficient formula of 2.2 should have a Lean name (it stays prose, following the family rule).

End state: `final-check.sh` clean (only the benign span `Suggested.lean`); 40 `sorry` warnings,
no error, no other warning. 53 theorems = 40 targets + 8 proved API + 5 proved corollaries; 15
owned definitions; 9 copies; 59 `#check`; nine routes that differ. Depends-on: #4333, #4336,
#4358.
