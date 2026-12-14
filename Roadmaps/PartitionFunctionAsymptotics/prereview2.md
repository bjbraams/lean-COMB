Second independent pre-review (bot format) of `~/lean-COMB/Roadmaps/PartitionFunctionAsymptotics/`
(README.md, Suggested.lean, metadata.toml, body.md as of 2026-12-06 14:16). It concentrates on
what changed since the first pre-review (`prereview.md`).

Verdict: CHANGES NEEDED (one P2, a one-sentence fix in README and body.md)

**Summary.** The changes from round 1 are correct. One statement about a sibling roadmap is still
wrong after the C01 fix. The README now says the `E₂` in Mathlib's `η′/η = (πi/12) E₂` is "the
corrected weight-two `E₂` of [ModularForms] 0.1". In ModularForms, the corrected `E₂` is the
level-`t` combination `E₂(z) − tE₂(tz)`. Mathlib's lemma uses its own quasimodular
`EisensteinSeries.E2`. Everything else I recomputed holds:
- The new 4.2 control values are right, and the 4.2 normalization is right. The two earlier
  agents differed in the third decimal only because they used different `h`; neither value
  appears in the README now.
- The 2.4 Remark matches QSeriesPartitionsAndMockModularForms 2.4 on main and Stanley's (1.129).
- The beta-number Check matches Tau Ceti's `YoungDiagram.betaNumber` at `2fd255d`.
- `YoungDiagram.mk_mem_iff_lt_durfeeSize` has exactly the statement of the post-pin Tau Ceti lemma.
- `Suggested.lean` compiles at the pins with 38 `sorry` warnings and nothing else.

There are four small corrections and three format notes.

## Findings

1. **F01** (P2) Wrong attribution of `E₂` to ModularForms 0.1 (C01 of round 1, half fixed)

   README lines 744–747: "The analytic logarithmic derivative of eta, `η′/η = (πi/12) E₂`, is
   Mathlib's `ModularForm.logDeriv_eta_eq_E2`, with the corrected weight-two `E₂` of
   [ModularForms] 0.1". There are two problems.
   - At the pin, `ModularForm.logDeriv_eta_eq_E2` (`Mathlib/NumberTheory/ModularForms/DedekindEta.lean:166`)
     is `logDeriv eta z = (π * I / 12) * E2 z`. Here `E2` is Mathlib's
     `EisensteinSeries.E2 = (1 / (2 ζ(2))) • G2`
     (`Mathlib/NumberTheory/ModularForms/EisensteinSeries/E2/Defs.lean:61`), the quasimodular
     `E₂` itself.
   - ModularForms 0.1 on main (line 128) says only "for k=2 exclude ψ=φ=1 … and use the corrected
     E₂ contract instead". Its prior-work list (line 1515) identifies that corrected `E₂` as
     `E₂(z) − tE₂(tz)`; Check line 156 is `E₂ − 2E₂(2z)`. That is a different object, modular of
     level `t`. ModularForms 0.1 owns neither the identity nor the `E₂` in it.

   body.md line 18 repeats this ("ModularForms 0.1 (the corrected weight-two `E₂`) … named at the
   borders").

   Smallest fix: "… is Mathlib's `ModularForm.logDeriv_eta_eq_E2`, with Mathlib's quasimodular
   `EisensteinSeries.E2`". Add `#check @EisensteinSeries.E2`, or drop the code span and write
   "Mathlib's `E₂`". Then drop ModularForms 0.1 from this sentence and from body.md line 18. If
   you want to keep a pointer, write "the corrected level-`t` combinations `E₂(z) − tE₂(tz)` belong
   to [ModularForms] 0.1".

## Small corrections (non-blocking)

1. **C01** "Consumed, not restated" lists sections that are not consumed

   README lines 720–728 put QSeriesPartitionsAndMockModularForms 2.4 and 4.3 ("not used by a
   route") and 4.1 ("not used") under the heading "Consumed, not restated". Of these only 3.5 is
   consumed. Section 4.1 (`rank(conjugate μ) = −rank μ`) appears nowhere else in the README: it is
   not in the supplier contract (lines 807–815), not in any route, and not in body.md. A reviewer
   reading the heading literally will ask what is consumed from 2.4, 4.1 and 4.3.

   Fix: keep 3.5 under "Consumed, not restated". Move 2.4 and 4.3 to the "Not owned here and
   owned elsewhere" paragraph, or under a heading "Named, not used". Drop 4.1, or move it there
   with a reason (it relates to the conjugation of 2.3).

2. **C02** The beta-number Check should say which indices it means

   README lines 257–259: "the arms are the beta numbers `≥ ℓ` decreased by `ℓ`".
   `YoungDiagram.betaNumber μ r i = μ.rowLen i + (r - 1 - i)` is defined for every `i`. For the
   empty diagram (`ℓ = 0`), `betaNumber μ 0 i = 0 ≥ 0` for every `i`, so the literal reading gives
   the arm set `{0}` instead of `∅`. Tau Ceti's own docstrings speak of "the beta-numbers of the
   indices `i < r`". With that restriction the claim is exact for every `μ`: for `i < ℓ`,
   `betaNumber μ ℓ i − ℓ = rowLen i − i − 1`, and `betaNumber μ ℓ i ≥ ℓ` iff `i < rowLen i` iff
   `i < durfeeSize μ` (2.1).

   Fix: "the arms are the numbers `betaNumber μ ℓ i − ℓ` for the rows `i < ℓ` with
   `betaNumber μ ℓ i ≥ ℓ`". Then put the `77421` instance in its own bullet (see N01).

3. **C03** 2.4 Remark: say which form of Euler's identity is meant

   QSeriesPartitionsAndMockModularForms 2.4 states `Σ q^(n(n−1)/2) zⁿ/Pₙ(q;q) = P(−z;q)` for every
   complex `z` and `|q| < 1`. Its formal adapter lives in `K[A]⟦Q⟧⟦Z⟧`, where `z = q` (base `q²`)
   is not a direct specialization: it is a substitution `Z ↦ Q`. The Remark (lines 314–316) writes
   `q` without saying analytic or formal. It is correct as an analytic identity. Fix: add "(for
   `|q| < 1`)" after the displayed identity, or "the analytic form of Euler's identity".

4. **C04** prereview.md response: wording on the major-arc values

   This concerns prereview.md, not the README, so it is informational. The "Response to
   pre-review" says the two sets of `|θ| ≤ 2tₙ` values "differ in the fourth digit". They differ
   in the third decimal (`1.6950` vs `1.7034`), for a reason. Round 1 used `h ≡ 1` (it says
   "with `h = 1`"). The fixer used the README's `h(z) = e^{−z/24} P(e^{−4π²/z})`. I recomputed
   both (mpmath, 30 digits); "normalized" means divided by `A^{β/2+1/4} e^{2√(An)} n^{−β/2−3/4}`:

   | arc | `h` | n = 100 | 1000 | 10000 |
   |---|---|---|---|---|
   | `θ ∈ [−tₙ, tₙ]` | README `h` | 1.6950463 | 1.7477194 | 1.7646081 |
   | `θ ∈ [−tₙ, tₙ]` | `1` | 1.7034392 | 1.7506029 | 1.7655440 |
   | `θ ∈ [−2tₙ, 2tₙ]` | README `h` | 1.6949896 | 1.7477194 | 1.7646081 |
   | `θ ∈ [−2tₙ, 2tₙ]` | `1` | 1.7033770 | 1.7506029 | 1.7655440 |

   Round 1's "`1.70338`, `1.75060`, `1.76554`" are the `h ≡ 1`, `2tₙ` row. Its parenthetical
   `|θ| ≤ tₙ` values (`1.69505`, …) are the README-`h` row, so it mixed two normalizations. The
   normalization in the README (4.2 Check 2: `h = e^{−z/24} P(e^{−4π²/z})`, `C = (2π)^{−1/2}`
   outside the integral) is the right one. It is exactly `h = F/(C z^β e^{A/z})` of 4.3's route,
   by 3.3. No README change is needed. If the response is kept for the record, correct "fourth
   digit".

## Format notes (non-blocking)

1. **N01** Remaining multi-fact Check bullets

   - 2.2, the beta-number bullet: a general relation and the `77421` instance.
   - 5.3, third bullet: "The comparison holds at the three points of 3.5, and the explicit bound
     on the grid of 3.5".
   - 2.3, first bullet: `sc(0..20)` together with two equalities up to `n = 40`.
   - 1.3, first bullet: three values of `k`, acceptable as a family.

   Split the first two.

2. **N02** The 4.2 negative control is a pure rescaling of the preceding Check

   Its values are the Check 2 values divided by `√n` (`1.6950463/10 = 0.16950463`, etc.). They are
   correct (`0.1695…`, `0.0553…`, `0.0176…`; `0.05527` rounds to `0.0553`), and a wrong exponent
   `β/2+1/4` is a plausible convention error, so the control is valid. A control that probes a
   hypothesis would carry more information. For example, on the full circle `|θ| ≤ π` the
   substitution has no uniform Gaussian bound. Or take `h` equal to `2` on the cone (dropping
   `h → 1`): the limit is `2√π`. Optional.

3. **N03** Lines 885–889 (reference-style link definitions) exceed 100 characters

   Unchanged from round 1 and unavoidable; noted only because the form rule has no exception.

## Questions for the author

- 2.1: The relation to Tau Ceti's later `durfeeSize` (by `Nat.find`) is in body.md
  only, as the owner's rule requires. Should body.md also say that the roadmap's counting
  definition `#{c ∈ μ.cells | c.1 = c.2}` and the later `Nat.find` definition are provably equal
  by `mk_mem_iff_lt_durfeeSize`, so that the swap is a one-line rewrite? It already says the
  lemma has "the same statement".

## Source issues

- None new. Round 1's DLMF 27.14.7 erratum (`σ₁(n)` for `σ₁(k)`) is noted in the README.

<details><summary>What was checked</summary>

- **Round-1 items against the head.** F01: the cone control is gone; the new exponent control is
  in 4.2 (lines 555–558). F02: "The series" is now a *Remark* (lines 310–316) naming
  QSeriesPartitionsAndMockModularForms 2.4; it is in the Layer 2 Dependencies, Scope, the
  supplier contract (line 813) and body.md. C01: half fixed; see F01. C02: the Summary
  (lines 37–40) takes only 3.5. C03: 4.1 now says "a short consequence of termwise integration,
  used only inside 4.3". C04: line 829 says "beyond the Mellin methods of AsymptoticExpansions
  Layer 8". C05: the contract (line 812) and body.md line 16 say "1.3, Layer 3, 5.2 and 5.3", and
  5.3's *Needs* is complete. N01: 3.1, 3.4 and 4.3 are split (rest in N01 above). N02: the
  Summary has no code-font Lean name and no section numbers; `[QSeries…]` is a link. N03: the
  three unused names are gone from the README and the `#check` list. Q2.1: renamed. Q2.2: the
  Check and the Scope sentence were added.
- **4.2, recomputed independently** (`scratch_comb/work/prereview2/PartitionFunctionAsymptotics/maj.py`,
  `maj2.py`; mpmath 30 digits, `P` by its product). `A = π²/6`, `β = ½`,
  `h(z) = e^{−z/24} P(e^{−4π²/z})`, normalized by `A^{β/2+1/4} e^{2√(An)} n^{−β/2−3/4}`:
  `1.6950463`, `1.7477194`, `1.7646081` against `√π = 1.7724539`. With exponent `−1/4`:
  `0.16950463`, `0.05526774`, `0.01764608`. All match the README. The substitution
  `A/z + nz = 2√(An) − u²/(1 + iv)`, the prefactor `tₙ^{β+1/2} n^{−1/2}`, and the principal-branch
  split `(tₙ(1 + iv))^β = tₙ^β (1 + iv)^β` (`tₙ > 0`) were checked by hand. So was 4.3's constant
  `(2π)^{−1} C √π = C/(2√π)`.
- **2.4 Remark** against QSeriesPartitionsAndMockModularForms 2.4 on main (`git show upstream/main`).
  The identity `Σ q^(n(n−1)/2) zⁿ/Pₙ(q;q) = P(−z;q) = ∏_{j≥0}(1 + zqʲ)` at base `q²`, `z = q` gives
  `Σ q^{n²}/(q²;q²)ₙ = ∏(1 + q^{2j+1})`, which is the Remark. Stanley EC1 (1.129) is on printed
  p. 116 (PDF 130): `∏(1 + qx^{2i−1}) = Σ x^{k²}qᵏ/((1−x²)⋯(1−x^{2k}))`, and "his `q` set to 1,
  his `x` written `q`" is right. The solution of 1.76 is on printed p. 163 (PDF 177) and counts
  self-conjugate partitions by rank (Durfee size), as the headline says. Summing the headline over
  `k` with `Σ_m p_{≤k}(m) q^{k²+2m} = q^{k²}/∏_{i≤k}(1 − q^{2i})` gives the Remark.
- **Beta numbers** at Tau Ceti `2fd255d`
  (`git show 2fd255d:TauCeti/Combinatorics/Young/BetaNumbers.lean`):
  `def betaNumber (μ : YoungDiagram) (r i : ℕ) : ℕ := μ.rowLen i + (r - 1 - i)`, rows from `0`.
  For `77421`, `ℓ = 5`: `7+4, 7+3, 4+2, 2+1, 1+0 = 11, 10, 6, 3, 1`. The ones `≥ 5` minus `5` are
  `6, 5, 1`, the arms. The general identity holds for `i < ℓ` (C02). The README contract (line 805)
  states the definition correctly.
- **`mk_mem_iff_lt_durfeeSize`.** Absent at `2fd255d` (`Durfee.lean` does not exist there).
  At Tau Ceti `9704c2d` it is `theorem mk_mem_iff_lt_durfeeSize (μ : YoungDiagram) (i : ℕ) :
  (i, i) ∈ μ ↔ i < μ.durfeeSize`, the same statement as `Suggested.lean` line 125, so body.md's
  claim is right. The README mentions no post-pin material.
- **Compilation.** `scratch_comb/compile.sh` (absolute path; a relative path fails with "no such
  file") gave 38 `declaration uses 'sorry'` warnings and nothing else: 38 theorems, 6 definitions,
  38 Lean-named README bullets, all as body.md says. `pp.numericTypes` on
  `card_partition_le_exp`, `isEquivalent_card_distincts`, `isEquivalent_integral_majorArc` and
  `card_selfConjugates_durfeeSize`: every `2 * n / 3` and `n / 3` is real, every rpow base is
  real, and the parity test is `Even (n - k ^ 2)` guarded by `k ^ 2 ≤ n`.
- **Statements at small cases** (by hand and python): 2.4 at `k = 0` (`n = 0`: 1; `n > 0`: 0 on
  both sides) and at `n = 2, k = 1`; 1.1 at `j = 0`; `frobeniusArms` has no truncation
  (`rowLen i > i` for `i < durfeeSize`); 4.3 with `C = 0` makes `hmajor` false (division by 0);
  and the minor-arc control `P(e^{−2z})` has `C = π^{−1/2}`, `A = π²/12`, `β = ½`.
- **Numbers re-verified** (`num.py`): `P(e^{−1}) = 1.98244090741287…`;
  `‖P(0.3+0.4i) − 1‖ = 0.68937808`; `|P(−0.9) − 1| = 8.0355771`; 3.4 at `t = 1` (`7.157166e−18`
  against the bound `7.157166e−18`), at `t = 10` (`0.0198646` / `0.0200631`), at `t = 2π`
  (`0.00187268` / `0.00187444`) and at `t = 0.1` (below working precision); `log √(2π)`;
  `p(100)`, `p(200)`; the 5.1, 5.2 and 5.3 ratios at `10², 10³, 10⁴` and the `√2` control
  (`0.81288`); the three constants of 4.3; `e^{1/12}`; `e^{π√(200/3)} = 1.38·10¹¹` against
  `e^{π√(100/3)} = 7.5·10⁷ < p(100)`.
- **Routes by hand.** 3.5 (`−1/(11t) − 1/2`), 5.2 (`½[1/(1−q) − 1/(1+q)]`,
  `Re(1/(1+q)) ≥ 0`), 5.3 (`(1+x)² − ‖1+w‖² = 2(x − Re w)`, `log 2/4 > 1/6`), the eta quotients
  for `D` and `S`, and `c = 1/12, 1/23, 1/133`.
- **Owners.** ModularForms 0.1 and 0.2 on main were re-read (F01). Open PRs #3512 (symmetric-group
  blocks; beta numbers for rim hooks, no Frobenius coordinates or Durfee squares) and #3550
  (differential posets) were read through the GitHub contents API. Neither owns a target. Links go
  only to roadmaps on main; the depends-on block is "none".
- **Form.** All lines are at most 100 characters except the link definitions. `metadata.toml`
  contains only `topic`. The README has no status words. Every Lean-like code span of the README
  occurs in `Suggested.lean`.

</details>

## Response to second pre-review

- **F01** fixed. Confirmed at the pin: `ModularForm.logDeriv_eta_eq_E2` (`DedekindEta.lean:166`)
  uses `EisensteinSeries.E2 = (1 / (2 ζ(2))) • G2` (`E2/Defs.lean:61`), not the level-`t`
  combination of ModularForms 0.1. The README now says "with Mathlib's quasimodular
  `EisensteinSeries.E2`", `Suggested.lean` has `#check @EisensteinSeries.E2`, and ModularForms 0.1
  is dropped from the README sentence and from body.md.
- **C01** fixed. "Consumed, not restated" keeps only QSeriesPartitionsAndMockModularForms 3.5;
  2.4 and 4.3 are under a new heading "Named, not used by a route"; 4.1 is dropped (used nowhere).
- **C02** fixed. The Check now reads "the numbers `betaNumber μ ℓ i − ℓ` for the rows `i < ℓ` with
  `betaNumber μ ℓ i ≥ ℓ`"; verified for the empty diagram (no rows, no arms) and for `77421`.
- **C03** fixed. "for `|q| < 1`" added after Euler's identity in the 2.4 Remark.
- **C04** fixed in prereview.md: "fourth digit" replaced by "third decimal", with the reason
  (`h ≡ 1` against the README's `h`). No README change, as the review says.
- **N01** fixed for the two named bullets: the beta-number bullet and 5.3's third bullet are each
  split in two. The 2.3 and 1.3 family bullets are kept.
- **N02** not changed (optional); the exponent control stays.
- **N03** not changed: the reference-style link definitions cannot be wrapped.
- **Question 2.1** left to the owner.

`Suggested.lean` compiles at the pins with 38 `declaration uses 'sorry'` warnings and nothing
else; every README line is at most 100 characters except the link definitions.
