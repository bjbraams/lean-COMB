Pre-review (independent, bot format) of `~/lean-COMB/Roadmaps/PartitionFunctionAsymptotics/`
(README.md, Suggested.lean, metadata.toml, body.md as of 2026-12-06 13:48).

Verdict: CHANGES NEEDED

**Summary.** Two things need changing. First, the negative control of 4.2 says something false:
widening the arc to the cone `|Im z| ≤ 2 Re z` does not lose the Gaussian bound. Second, the series
bullet of 2.4 restates, as a target of this roadmap, an identity that
QSeriesPartitionsAndMockModularForms 2.4 already owns (Euler's identity at base `q²` and `z = q`).
Every Lean-named statement I tested holds at small and degenerate cases, and its hypotheses match
the README in both directions. All numbers in the Checks reproduce (mpmath, 20 to 50 digits). Every
locator I read is correct, in number, printed page and content. `Suggested.lean` compiles at the
pins with only the 38 `sorry` warnings. There are five small corrections, four format notes and two
questions.

## Findings

1. **F01** (P2) The negative control of 4.2 is false: the wider cone keeps the Gaussian bound

   README line 550–551: "a cone of opening `|Im z| ≤ 2 Re z` loses the Gaussian bound, since
   `Re(1/(1 + iv)) = 1/5` at `v = 2`". On the arc `|θ| ≤ 2tₙ`, that is `|v| ≤ 2`,
   `Re(1/(1 + iv)) = 1/(1 + v²) ≥ 1/5`. So the integrand is still dominated by `C e^{−u²/5}`, and
   dominated convergence gives the same limit `√π`. Numerically, with `h = 1`, `A = π²/6` and
   `β = ½`, the normalized integral over `|θ| ≤ 2tₙ` is `1.70338`, `1.75060` and `1.76554` at
   `n = 100`, `1000` and `10000`, tending to `√π = 1.77245`, just as on `|θ| ≤ tₙ`
   (`1.69505`, `1.74772`, `1.76461`). The cone's opening matters only because the hypothesis on `h`
   is imposed there (`hcont`, `hlim`); 4.2 holds for every cone `|Im z| ≤ K Re z`. The draft's
   notes say the cone was chosen to give `Re(1/(1 + iv)) ≥ 1/2`; that is sufficient but not
   necessary. As written, the Check tests nothing, and the README asks that every Check be true.

   Smallest fix: replace the bullet with a control that does fail. Either use the exponent: with
   `n^{−β/2−1/4}` in place of `n^{−β/2−3/4}` the normalized value at `n = 100, 1000, 10000` grows
   like `n^{1/2}` and does not tend to `√π`. Or use the full circle: on `|θ| ≤ π`,
   `v = θ/tₙ` is unbounded and `Re(1/(1 + iv)) = 1/(1 + v²) → 0`, so there is no uniform Gaussian
   domination. If the cone is kept as the theme, say instead that the cone is where `h → 1` is
   assumed, so an arc leaving the cone leaves the hypothesis.

2. **F02** (P2) The series identity of 2.4 is QSeriesPartitionsAndMockModularForms 2.4 (Euler's
   identity) at base `q²`, `z = q`

   README lines 305–310 make
   `∏_{i ≥ 1} (1 + q^{2i−1}) = ∑_k q^{k²}/((1 − q²)⋯(1 − q^{2k}))` a prose target of this
   roadmap, as a formal identity over every commutative ring. QSeriesPartitionsAndMockModularForms
   2.4 (on main), `euler_qExponential`, owns
   `∑ q^{n(n−1)/2} zⁿ/Pₙ(q;q) = P(−z;q)` for every complex `z` with `|q| < 1`. It also owns a formal
   scalar-specialization adapter over every commutative ring, in `K[A]⟦Q⟧⟦Z⟧`. At base `q²` and
   `z = q` the left side is `∑ q^{n²}/(q²;q²)ₙ` and the right side is `∏_{j ≥ 0}(1 + q^{2j+1})`, which
   is exactly this bullet. By the ownership rules, the same result in another form counts as owned.
   Stanley's (1.129), which the bullet cites, is that same Euler identity with `q ↦ x²` and
   `z ↦ qx` (his solution of Exercise 1.76 says so: "substitution `x → x²`, `q → qx⁻¹` into
   (1.83)").

   Smallest fix: keep the Lean-named headline
   (`Nat.Partition.card_selfConjugates_durfeeSize`, the refined bijective count, which is new). Turn
   "The series" into a remark or a Check: "summed over `k`, with 2.3, this gives the case `z = q`,
   base `q²`, of Euler's identity, QSeriesPartitionsAndMockModularForms 2.4". Add that roadmap's 2.4
   to *Scope and ownership* ("Consumed, not restated" or the boundary paragraph), next to its 4.3.
   In body.md, add 2.4 to the QSeriesPartitionsAndMockModularForms line (named, not consumed).

## Small corrections (non-blocking)

1. **C01** ModularForms 0.1 does not own the analytic logarithmic derivative of eta

   README lines 732–734 say "The analytic logarithmic derivatives of eta and the theta functions
   (the quasimodular `E₂`) belong to [ModularForms] 0.1 and [SpecialFunctionsTheta] 5.1". ModularForms
   0.1 on main is about character Eisenstein series of weight 1 and 2, with a "corrected `E₂`
   contract"; it states nothing about `η′/η`. The identity `η′/η = (πi/12)E₂` is Mathlib's
   `ModularForm.logDeriv_eta_eq_E2` at the pin (`Mathlib/NumberTheory/ModularForms/DedekindEta.lean`
   line 166). SpecialFunctionsTheta 5.1 is correct for theta. Fix: credit Mathlib for eta (add a
   `#check`), and keep ModularForms only for `E₂` if 0.1's corrected-`E₂` contract is what is
   meant.

2. **C02** The Summary says the roadmap "takes" QSeriesPartitionsAndMockModularForms 4.3

   Line 37–39: "From [QSeriesPartitionsAndMockModularForms] it takes the partition series … (3.5)
   and the Durfee-square series of the rank generating function (4.3)". Everywhere else (2.4,
   Layer 2 Dependencies, Scope, the contract, body.md) 4.3 is "named, not used by a route". Fix:
   "it takes the partition series and its analytic realization (3.5); the Durfee identity for all
   partitions stays with its 4.3".

3. **C03** 4.1: the reason for having no Lean name does not match the route

   Lines 508–509 say "No Lean name: it is Mathlib's Cauchy coefficient formula reparametrized", but
   name no Mathlib declaration. The route (lines 511–514) proves the formula by termwise
   integration with dominated convergence, not from a Cauchy formula. Fix: either cite the Mathlib
   declaration that is reparametrized (with a `#check`), or give the reason as "a short consequence
   of termwise integration; used only inside 4.3".

4. **C04** Beyond: AsymptoticExpansions Layer 8 has no harmonic sums

   Line 811: Meinardus "needs Mellin transforms of harmonic sums (AsymptoticExpansions Layer 8)".
   Layer 8 on main ("Mellin-transform methods", 8.1–8.7) treats Parseval, shifting the line,
   continued transforms, Handelsman–Lew and the like. "Harmonic sum" occurs nowhere in that README.
   Fix: "needs the Mellin-transform asymptotics of harmonic sums, beyond the Mellin methods of
   AsymptoticExpansions Layer 8", or drop the pointer.

5. **C05** The QSeriesPartitionsAndMockModularForms 3.5 contract omits 5.2 and 5.3

   Line 796 says "Used in 1.3 and Layer 3", but 5.2's *Needs* (line 640) lists
   QSeriesPartitionsAndMockModularForms 3.5, and the route of 5.3 uses `Π` ("as in 5.2"). 5.3's
   *Needs* (line 677) also omits QSeriesPartitionsAndMockModularForms 3.5 and the Mathlib names its
   route uses (`PowerSeries.expand`, `hasSum_eulerFunction_pentagonalSeries`,
   `tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm`). body.md line 16 says "used in 1.3, Layer 3
   and 5.2". Fix: "Used in 1.3, Layer 3, 5.2 and 5.3" in the contract and in body.md, and complete
   5.3's *Needs*.

## Format notes (non-blocking)

1. **N01** Several Checks state more than one fact per bullet

   3.1: the first bullet has three facts (`P(0) = 1`, the junk value `P(1) = 0`, and the blow-up
   `P(x) → ∞`), and the second has two (`P(e^{−1})` and the near-zero bound). 3.4: the first bullet
   has four values of `t`, and the last has two separate negative controls. 4.3: one bullet holds
   all three constants. 5.1 and 5.2: each first bullet has three ratios (acceptable as one family).
   Split them, one fact per bullet.

2. **N02** The Summary has a Lean name, section numbers and odd line breaks

   The Summary contains `eulerFunction` in code font and "(3.5)", "(4.3)", "0.2" and "Layer 5"
   (lines 36–45). The layout guide says the overview needs none of these. Lines 41–45 also break
   before and after `[ModularForms]` and `[AsymptoticExpansions]`, leaving "0.2, and …" and
   "Layer 5; …" as line starts. The output renders correctly, but the source reads like a wrapping
   artifact. Fix: move the bookkeeping to Scope, and reflow.

3. **N03** Contract and *Needs* entries that no route uses

   `Nat.Partition.conjugate_conjugate` (line 749) and
   `ModularForm.multipliableLocallyUniformlyOn_one_sub_pow` (line 772) occur only in the Mathlib
   contract. `ModularForm.eta_ne_zero` is in 3.3's *Needs* (line 428), but the route of 3.3 does not
   use it (nonvanishing comes from 3.1). Either use them in a route or drop them, here and in the
   `#check` list.

4. **N04** Lines 867–871 exceed 100 characters

   These are the reference-style link definitions, and the URLs cannot wrap, so this is probably
   acceptable. I mention it because the form rule is stated without exceptions. Everything else in
   README.md and Suggested.lean is at most 100 characters.

## Questions for the author

- 2.1: Should the Durfee theorems take the names and shape of the later Tau Ceti development, so
  that the eventual swap is a deletion? body.md says an implementation should reuse that later
  `durfeeSize`, whose membership lemma is named `mk_mem_iff_lt_durfeeSize` (definition by
  `Nat.find`). Here the lemma is named `mem_iff_lt_durfeeSize`, with a counting definition. The
  README cannot mention the post-pin work, but it can use the same theorem names.
- 2.2: Tau Ceti at the pin has `TauCeti/Combinatorics/Young/BetaNumbers.lean`. Beta numbers
  `λⱼ + r − j` are a shifted form of Frobenius coordinates (the "modified Frobenius coordinates").
  Should *Scope* name this nearby API, and should a Check relate `frobeniusArms` to it?

## Source issues

- **Error** in DLMF at 27.14.7, §27.14(ii), p. 646: the source prints `σ₁(n)` inside
  `∑_{k=1}^{n}`; it should be `σ₁(k)`. This affects a stated result. The README already notes
  it (line 133), and I confirmed it in the printed text.
- **Gap** in DLMF at 26.9.9 and 26.10.11, pp. 627–628: the source states the recurrences with a
  factor `1/n` and no condition on `n`; they hold for `n ≥ 1`. This affects nothing here, because
  the README states the multiplied form `n p_S(n) = …`, valid at `n = 0`.

<details><summary>What was checked</summary>

- **Compilation.** `scratch_comb/compile.sh` at Mathlib `1b1ccf4` and Tau Ceti `2fd255d`, with
  `autoImplicit false`: 38 `declaration uses 'sorry'` warnings and no other diagnostics. A second
  run with `pp.numericTypes` checked the binders of `isEquivalent_coeff_of_saddleCone`
  (`∃ c > (0 : ℝ)`), `isEquivalent_integral_majorArc`, `log_partitionGenFun_exp_neg_bounds`,
  `card_partition_le_exp`, `isEquivalent_card_distincts`, `isEquivalent_card_selfConjugates` and
  `norm_partitionGenFun_exp_neg_le_of_le_abs`. No `ℕ` elaboration, no absorbed trailing terms,
  every rpow base is real.
- **Statements.** Recomputed (python3 -I; scripts in
  `scratch_comb/work/prereview/PartitionFunctionAsymptotics/`):
  - Layer 1: 1.1 at `n = 4`, `d = 1` and its odd/`d = 2` control; 1.2 at `n = 4`; the distinct
    parts at `n = 5`; the `σ₀` control (`12`); 1.3 for `k ≤ 30`.
  - Layer 2: Durfee sizes of `75332` and `77421`; the Frobenius data of `77421` (arms `{6,5,1}`,
    legs `{4,2,0}`, conjugate `5433222`); the bijection and its image for all `n ≤ 20`;
    `sc(0..20)`; the hook examples `665332` and `54431`; 2.4 for `n ≤ 40`, `k ≤ 7`, including
    the parity control.
  - Layer 3: `P(e^{−1})`; `‖P(0.3+0.4i) − 1‖`; `|P(−0.9) − 1|`; the modular identity at three
    points (error below `1e−49`); 3.4 at `t = 1, 10, 2π, 0.1, 0.01`; `p(100)`, `p(200)` and the
    `e^{π√(n/3)}` control.
  - Minor arcs: the grids at `t = 0.05, 0.02, 0.01` for `P`, `D`, `S` (maximum excess
    `−15.5/−8.3/−5.0`, `−37.4/−19.3/−10.9`, `−74.0/−37.6/−20.8`, at `θ = t`); the comparison
    bounds at the three points.
  - Asymptotics: the normalized major arc at `n = 10², 10³, 10⁴`; the constants of 4.3; the
    Hardy–Ramanujan, `Q` and `sc` ratios; the `√2` control.
- **Routes checked by hand.**
  - 4.2: the substitution `A/z + nz = 2√(An) − u²/(1 + iv)` and the prefactor
    `tₙ^{β+1/2} n^{−1/2}`.
  - 4.3: the minor-arc estimate, and the constants for all three applications.
  - The eta quotients for `D` and `S`: square roots cancel, exponents `π²/(12z) + z/24` and
    `π²/(24z) − z/24`.
  - 3.5: `‖1 − q‖ ≥ 1.1t`.
  - 5.2: `1/(2 sinh t) ≥ 1/(2t) − 1/100`.
  - 5.3: `log((1 + x)/‖1 + w‖) ≥ (x − Re w)/6` (the constant is `log 2/4 ≈ 0.173`).
  - The `c` values `1/12`, `1/23`, `1/133`.
  - 3.3: the identification `η(iz/2π) = e^{−z/24}/P(e^{−z})` and Mathlib's `S` law.
- **Locators read in the PDFs.**
  - Flajolet–Sedgewick: Example VIII.8 (pp. 574–578); (63), (66) (p. 575); (67) (p. 576);
    (70) (p. 577); Proposition VIII.6, (72) (p. 578); Notes VIII.21–24 (pp. 579–580); Notes
    VIII.25–27 (pp. 580–581).
  - DLMF: 26.9.9, 26.10.2 (p. 627); 26.10.6, 26.10.11, 26.10.16 (p. 628); 27.14.7–27.14.10,
    27.14.12–13 and §27.14(iii) with `p(100)`, `p(200)` (p. 646).
  - Stanley EC1: Proposition 1.8.4, (1.80), Figure 1.16 (p. 63); rank, Durfee square,
    Figure 1.18 (p. 65); Exercise 1.70(a) (p. 115); Exercise 1.76, (1.129) (p. 116); solutions
    1.70 with Figure 1.33 (p. 161) and 1.76 (p. 163).
  - Charalambides: Theorem 10.8 (p. 387); Remark 10.4 (pp. 387–388).
  - Aigner: Exercise 3.77 (p. 134).
  - All correct. No locator went unverified.
- **Pins.**
  - Every Mathlib and Tau Ceti name in the README and in the `#check` list resolves at the pins.
  - `YoungDiagram.ofPartition_conjugate` and `Nat.Partition.conjugate_parts` are in
    `TauCeti/Combinatorics/Enumerative/Partition/Conjugate.lean`, and
    `YoungDiagram.colLen_ofPartition` is in `TauCeti/Combinatorics/Young/Partitions.lean` (all at
    `2fd255d`).
  - `Durfee.lean` is absent at the pin. No Durfee, Frobenius, self-conjugate or partition
    asymptotics exist in Mathlib `1b1ccf4` or Tau Ceti `2fd255d`.
  - The README has no post-pin material. The post-pin files and names in body.md exist at Tau Ceti
    `9704c2d`.
- **Owners.**
  - Main: QSeriesPartitionsAndMockModularForms (2.4 is F02; 3.5, 4.1 and 4.3 match the README).
    ModularForms 0.1 (C01) and 0.2 (eta transformation; matches). SpecialFunctionsTheta 5.1.
    ArithmeticStatisticsPartIV 3.3 (Hall). AsymptoticExpansions Layers 5 and 8 (C04).
    ClassicalArithmeticCompletion 4.20.
  - Unrelated name matches: the Hardy–Ramanujan of ProbabilisticAndMetricNumberTheory and
    ArithmeticStatisticsPartVII is the theorem on `ω(n)`; the Meinardus of
    ChebyshevSeriesAndRationalApproximation is a different subject.
  - Open PRs: #3472 (Layer 6, Hayman; no partitions), #3550 (Young's lattice), #3512 (beta
    numbers, rim hooks), #3520 and #3508. None owns a target here.
  - Links go only to roadmaps on main. The open PR is named in prose. The depends-on block is
    "none", which is correct.
- **Form.** `metadata.toml` contains only `topic = "math.NT"`, as the family plan settles. No
  status words in the README. No code span broken across lines. Every Lean-like code span of the
  README occurs in `Suggested.lean`. Owned definitions have 3–5 Checks each, with a negative
  control. No `set_option`, no `lemma`, no `Prop` placeholders, real bodies throughout.
- **body.md.** Checked against the head: 38 Lean-named headlines = 38 `sorry` = 38 bulleted Lean
  names in the README; 6 owned definitions; the title line; the compile statement; lean-COMB
  `8341dcc` is on origin/main, and every module and declaration it cites exists there without
  `sorry`. The list of where 3.5 is used is out of step (C05).

</details>

## Response to pre-review

- **F01** fixed. Confirmed (`notes/check_majorarc_control.py`): over `|θ| ≤ 2tₙ` the normalized
  integral is `1.69499`, `1.74772`, `1.76461` at `n = 10², 10³, 10⁴`, still tending to `√π`
  (my values differ from the review's `1.70338…` in the third decimal, because the review used
  `h ≡ 1` and I used the README's `h`; both agree that the cone control is false). Replaced by the exponent control: dividing by
  `A^{β/2+1/4} e^{2√(An)} n^{−β/2−1/4}` gives `0.1695…`, `0.0553…`, `0.0176…`, tending to `0`
  like `√π n^{−1/2}`.
- **F02** fixed. Verified against QSeriesPartitionsAndMockModularForms 2.4 on main
  (`euler_qExponential`, `∑ q^{n(n−1)/2} zⁿ/(q;q)ₙ = P(−z;q)`; base `q²`, `z = q` gives the
  bullet). "The series" is now a *Remark* in 2.4 naming that section; 2.4 added to Layer 2
  Dependencies, Scope ("Consumed, not restated"), the supplier contract and body.md (suppliers,
  ownership, post-pin note). `hasProd_powerSeriesMk_card_restricted` dropped from 2.4's *Needs*.
- **C01** fixed: Scope credits Mathlib's `ModularForm.logDeriv_eta_eq_E2` (`#check` added) and
  ModularForms 0.1 only for the corrected `E₂`.
- **C02** fixed with N02 (Summary reworded: 3.5 taken; Durfee and Euler identities left there).
- **C03** fixed: "a short consequence of termwise integration, used only inside 4.3".
- **C04** fixed: "beyond the Mellin methods of AsymptoticExpansions Layer 8".
- **C05** fixed: contract and body.md say "1.3, Layer 3, 5.2 and 5.3"; 5.3's *Needs* completed.
- **N01** fixed for 3.1, 3.4 and 4.3 (one fact per bullet); 5.1/5.2 ratio families kept, as the
  review allows.
- **N02** fixed: no Lean name, section numbers or broken lines in the Summary.
- **N03** fixed: `Nat.Partition.conjugate_conjugate`,
  `ModularForm.multipliableLocallyUniformlyOn_one_sub_pow` and `ModularForm.eta_ne_zero` removed
  from README and `#check` list.
- **N04** not changed: only the reference-style link definitions exceed 100 characters.
- **Question 2.1**: the lemma is renamed `YoungDiagram.mk_mem_iff_lt_durfeeSize` (same statement
  as the post-pin lemma; fits the owned definition as is). The README does not mention post-pin
  work; body.md notes the shared name.
- **Question 2.2**: `TauCeti/Combinatorics/Young/BetaNumbers.lean` exists at `2fd255d`
  (`YoungDiagram.betaNumber μ r i = rowLen i + (r − 1 − i)`). Named in Scope and the Tau Ceti
  contract (Check only), imported, `#check` added; new Check in 2.2: with `ℓ = colLen 0` the arms
  are the beta numbers `≥ ℓ` minus `ℓ` (`77421`: `11, 10, 6, 3, 1` → `6, 5, 1`), verified for all
  partitions of `n ≤ 20` (`notes/check_beta.py`).
- Compile at the pins: 38 `sorry` warnings, nothing else.
