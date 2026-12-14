Second independent pre-review of `HadamardProductsAndDFiniteSeries` (after the fixes for
prereview.md), 2026-12-06, against Mathlib `1b1ccf4` and Tau Ceti `2fd255d`.

Verdict: APPROVE (with small corrections)

**Summary.** No P1 or P2 findings. The six definitional lemmas are real proofs: `#print axioms`
on each shows only `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`.
`Suggested.lean` compiles with exactly 45 `` declaration uses `sorry` `` warnings and nothing else.
The Furstenberg statement matches Melczer Prop. 3.8, p. 108, and its diagonal formula is right
at three small cases. The new 4.2 route through `φ : A⟦s⟧ → K⟦x, y⟧` is correct up to the
cancellation of `E`'s diagonal. Its last step, the algebraicity of `q(0, t)`, skips two facts that
need a sentence each (C01). Every first-round item was fixed. The remaining points are wording
and form.

## Findings

None at P1 or P2.

## Small corrections (non-blocking)

1. **C01** 4.2 proof route, last step (README lines 408–413): two unjustified claims.
   - "The coefficients of the monic factor `g` of `R` are integral over the algebraic series in
     `t` (Mathlib `Polynomial.Monic`, integral closure of a monic factor)". Weierstrass
     preparation gives `R = g h` with `h` a unit of `A⟦s⟧`, not a polynomial. Two facts are
     needed first:
     - `g ∣ R` in `A[s]`. Divide the polynomial `R` by the monic `g` in `A[s]`; uniqueness of
       Weierstrass division (Mathlib
       `PowerSeries.IsWeierstrassDivisorAt.eq_of_mul_add_eq_mul_add`) compares this with
       `R = g h + 0` and gives remainder `0`. So `h = R/g ∈ A[s]`.
     - `R` is not monic in `s` (its leading coefficient lies in `K[t]`). So "integral over"
       should be "algebraic over `K(t)`": the roots of `g` are roots of `R`. The coefficients of
       `g` lie in `A = K⟦t⟧`, so they are algebraic series.
   - "`g` and `h` are coprime over the fraction field". This needs a reason. One that stays inside
     Mathlib's Weierstrass API:
     - divide `h⁻¹` by `g`: `h⁻¹ = g q′ + r′`, so `h r′ − 1 = −g h q′`;
     - the left side is a polynomial, so by the same uniqueness `g ∣ h r′ − 1` in `A[s]`;
     - this gives a Bézout identity `h r′ + g v = 1`.

     The identification of the `A⟦s⟧` remainder `r` with the `F[s]` remainder also uses this
     coprimality. Smallest fix: add these two sentences and cite `eq_of_mul_add_eq_mul_add` in
     the route, in Needs and in the contract.
2. **C02** README lines 52–56 and the `Suggested.lean` docstring (lines 24–26) still say that
   `Suggested.lean` states the Lean-named headlines "each with `sorry`". Six of them are now
   proved, and the docstring says so three lines later, so the text contradicts itself. Say "with
   `sorry`, except six definitional API lemmas that are proved". body.md already has the right
   counts.
3. **C03** 5.1 bullet (line 447): "The case `k ⊂ ℂ`, `K = k` is an API item of
   DiophantineApproximationAndTranscendence §5.1". On main, that item concerns
   `f ∈ ℂ[[z]]` "with coefficients in `k`" (DAT README §5.1, the "Its API includes" paragraph),
   so the coefficient algebra is `K = ℂ`, not `K = k`. Scope (lines 734–736) words it correctly.
   Smallest fix: "the case of a subfield `k ⊂ ℂ` and coefficients in `k`". Either reading is
   contained in 5.1 here.
4. **C04** "Beyond this roadmap", Multivariate D-finiteness (line 833): "in Lipshitz's sense"
   has no locator. [Me, Proposition 2.15(6), p. 61] covers only the `1/H` clause. Cite
   [Me, Definition 3.13, pp. 105–106] (multivariate D-finite over a field of characteristic `0`)
   and add it to the Melczer References line, or drop "in Lipshitz's sense".
5. **C05** "Diagonals in more variables" (lines 826–828): the non-algebraic example
   `∑ (3n)!/(n!)³ Xⁿ` is cited only for its non-algebraicity [EC2, Exercise 6.3]. The README
   never says which rational series it is the diagonal of. Add "the diagonal of
   `(1 − x − y − z)⁻¹`". Its coefficient of `xⁿ yⁿ zⁿ` is the multinomial `(3n)!/(n!)³`; Melczer
   p. 105 (Example 3.6 and Problem 3.7) says the same.
6. **C06** "Algebraic series as diagonals" (lines 829–832): Melczer's remark "works for power
   series over any integral domain" (p. 109) is quoted faithfully. Over a domain that is not a
   field, however, `u(0, 0) = P_Y(0, 0) ≠ 0` need not be a unit, and `y² P_Y(x y, y)/P(x y, y)`
   then expands only over the fraction field. Since the roadmap works over a field `K`, say
   "over every field". Alternatively keep the quotation and add "(the rational series read over
   the fraction field)".

## Format notes (non-blocking)

1. **N01** 1.2 Checks (lines 171–176): the bullet "Negative control for `diagonalLinearMap` …
   `diagonalLinearMap x = 0` and `diagonalLinearMap y = 0`" carries two facts. The later bullet
   "the diagonal is not multiplicative. `diagonal x = 0` and `diagonal y = 0`, but
   `diagonal (x y) = X`" repeats the facts of the two bullets above it. Keep one fact per bullet:
   for example, the `x` case as the total-degree control, and the non-multiplicativity bullet
   citing the two Checks above it.
2. **N02** Lines 745 and 748: "The open roadmap AnalyticCombinatoricsSingularityAnalysis" and
   "The open roadmap TransferMatrixMethod". "Open" is a status word that goes stale on merge. The
   PR numbers are rightly kept out of the README. Write "The roadmap
   AnalyticCombinatoricsSingularityAnalysis (in review)" or just the name in prose, with the PR
   numbers kept in body.md.
3. **N03** 5.1 proof route, shifts backward: "form `∑ X qᵢ(X − 1)` at index shift one". The
   recurrence produced is `∑ᵢ m qᵢ(m − 1) a(m + i) = 0`, with no index shift. Write it out.

## Questions for the author

1. **Q1** Should 4.2 cite the Bézout and divisibility steps of C01 through a Mathlib lemma, or
   leave them as prose? Both are short consequences of
   `IsWeierstrassDivisorAt.eq_of_mul_add_eq_mul_add`, which exists at the pin.

## Source issues

- Melczer Prop. 3.8: printed p. 108 (PDF 123). Hypotheses `P ∈ ℚ[z, y]`, `P_y(0, 0) ≠ 0`,
  `F ∈ ℚ[[z]]` with no constant term, `P(z, F) = 0`. Formula `F = Δ(y² P_y(z y, y)/P(z y, y))`.
  Proof on p. 109, with "works for power series over any integral domain". The README matches.
- Melczer Prop. 3.7 p. 103 (over `ℚ`, analytic); Props. 2.14 p. 60 and 2.15 p. 61 match.
- EC2 Exercise 6.61(a): printed p. 267 (PDF 283), "rational power series over the field `K` …
  diag(F) is D-finite". Exercise 6.3 p. 233 (characteristic zero) and 6.11 p. 234
  (characteristic `p`) match. EC2 Theorem 6.3.3, p. 195: "We also assume that char K = 0, though
  the theorem in fact holds for any K", as the 4.2 route says.
- EC2 Theorem 6.4.12, p. 210: products of P-recursive sequences; the Note on p. 206
  (characteristic `p`) matches.
- Not verified: Lipshitz's paper (not cited, see C04).

## What was checked

- **First-round items.** I re-checked each against the head; all were really fixed.
  - F01: the Scope, 5.2 and docstring wording.
  - F02: "of degree one" is gone.
  - C01: characteristic `0` and EC2 Ex. 6.61(a), read.
  - C02: Melczer Prop. 3.8, read.
  - C03: the `φ` route; I checked it independently, with C01 here as the residue.
  - C04: the KP characteristic qualifiers.
  - C05: "lists as an API target", with a pointer at 5.1 (C03 here is a residual imprecision).
  - C06: `hadamardBilin` has 4 Checks with a negative control; `diagonalLinearMap` has 3 with a
    negative control.
  - N01–N05.
  - Q1: body.md.
- **Compile.** `scratch_comb/compile.sh` on a copy: 45 `sorry` warnings, no other message, no
  error, autoImplicit off.
- **Proofs and statements in a scratch extension.**
  - `#print axioms` on `coeff_hadamard`, `hadamardBilin_apply`, `coeff_diagonal`,
    `diagonalLinearMap_apply`, `diagonal_powerSeries`, `mem_dfiniteSubalgebra`, and on the
    definitions `hadamardBilin`, `diagonalLinearMap` and `dfiniteSubalgebra`: none uses `sorryAx`.
  - Proved in Lean: `hadamardBilin 1 X = 0` over `ℚ`; `diagonal (1 : MvPowerSeries Empty ℚ) =
    mk 1`; `diagonalLinearMap (X 0) = 0` on `Fin 2`.
  - `pp.numericTypes` on `factorial_smul_hadamard_mk_choose` and `IsPRecursive`: the casts are
    to `R` and `k` as intended.
- **Furstenberg formula.** Checked at small cases with python3 -I and sympy, script
  `scratch_comb/work/prereview/HadamardProductsAndDFiniteSeries2/furst.py`. The diagonal of
  `y² P_Y(x y, y)/P(x y, y)` through `n = 7` equals:
  - `C − 1` for `P = z(y + 1)² − y`, where the rational function reproduces Melczer's
    Example 3.10;
  - `z/(1 − z)` for `P = (1 − z) y − z`;
  - `√(1 + z) − 1` for `P = (y + 1)² − (1 + z)`, with `P_Y(0, 0) = 2`.

  The proof needs only a field (`u(0, 0)` a unit).
- **4.2 route, step by step.**
  - `φ(tʲ sᵐ) = xᵐ⁺ʲ yʲ` is injective and multiplicative.
  - `φ(sᴰ Q(s, t/s)) = xᴰ Q`, and `R(s, 0) = sᴰ Q(s, 0) ≠ 0` iff `y ∤ Q`.
  - `E φ(g) = φ(r)` follows since `φ(h)` is a unit.
  - Coefficient induction: monomials of `E` with negative `s`-exponent cannot reach
    `s^(d + k)`, and the base `j = 0` uses that the lower coefficients of `g` lie in `tA`.
  - `diagonal φ(q) = q(0, t)`.
  - Mathlib at the pin has the instance `IsAdicComplete (Ideal.span {X}) R⟦X⟧`
    (`AdicCompletion/Completeness.lean`, line 225), `maximalIdeal_eq_span_X`,
    `exists_isWeierstrassFactorization` and `eq_of_mul_add_eq_mul_add`.
- **Checks.** Recomputed by hand: the new `hadamardBilin` Checks (`2ⁿ/n! + 5·3ⁿ/n!`, `2X`, the
  scalar `3`) and the new `diagonalLinearMap` Checks (`2 C(2n, n) + 3`, kernel `x`, `y`,
  `x y ↦ X`).
- **Coverage and spans.** The README bullets carry 58 Lean names (51 theorems and 7 definitions),
  all declared in `Suggested.lean`. Every Lean-like README code span occurs in `Suggested.lean`.
  No README or Lean line exceeds 100 characters. No line has an odd backtick count.
- **Boundary.** DAT §5.1 on main (`upstream/main`) owns the minimal order, minimal equations,
  singular and apparent points, and holomorphic solution theory; §5.2 owns E- and G-functions;
  §5.3 owns differential systems. The README states this correctly, apart from C03. Open PRs
  #3472 and #3904 are in `open-prs.tsv`; they appear in prose only in the README, with numbers
  in body.md.

## Response to second pre-review

All items verified and applied; none rejected.

- **C01** fixed. `PowerSeries.IsWeierstrassDivisorAt.eq_of_mul_add_eq_mul_add` exists at Mathlib
  1b1ccf4 (`WeierstrassPreparation.lean`, line 361). The 4.2 route now derives from it, by comparing
  two divisions by the monic `g` in `A[s]`: `g ∣ R` (so `h = R/g ∈ A[s]`), and the Bézout identity
  `h r′ + g v = 1`. "Integral over" is replaced by "algebraic over `K(t)`", since every root of `g`
  is a root of `R ∈ K[t][s]`. `r` is identified as the remainder of `N r′` modulo `g`, and
  `α = q h` as a polynomial. The lemma is added to 4.2 Needs, to the From Mathlib Weierstrass entry
  and as a `#check` in `Suggested.lean`.
- **C02** fixed in the README coverage paragraph and in the `Suggested.lean` docstring ("with
  `sorry` except for six definitional API lemmas that are proved" / "except as noted next").
- **C03** fixed: "the case of a subfield `k ⊂ ℂ` and coefficients in `k`". Checked against the
  DAT README on upstream/main (the "Its API includes" paragraph after the `IsDFinite` entry).
- **C04** fixed. Read Melczer Def. 3.13 in the PDF: it starts on printed p. 105 and ends on p. 106,
  and it defines D-finite over a field of characteristic zero. "In Lipshitz's sense" is replaced by
  "over a field of characteristic `0` [Me, Definition 3.13, pp. 105–106]", and Def. 3.13 is added
  to the References line.
- **C05** fixed: "the diagonal of `(1 − x − y − z)⁻¹` is `∑ (3n)!/(n!)³ Xⁿ`", cited as
  [Me, Example 3.6, p. 105, and Problem 3.7, p. 137]. Example 3.6 is on p. 105 and refers to
  Problem 3.7. The problem itself is printed on p. 137 (end of chapter), not on p. 105. Both are
  added to the References line.
- **C06** fixed: "works over every field".
- **N01** fixed. The total-degree control now carries only `diagonalLinearMap x = 0`. The
  non-multiplicativity bullet cites the two Checks above it
  (`diagonal (x y) = X`, `diagonal x · diagonal y = 0`). `diagonalLinearMap` keeps three Checks
  with a negative control.
- **N02** fixed: "The roadmap … (in review)". The PR numbers stay in body.md.
- **N03** fixed: the recurrence is written out as `∑ᵢ m qᵢ(m − 1) a(m + i) = 0`. It holds at
  `m ≥ 1` by `n = m − 1`, and at `m = 0` by the factor `m`.
- **Q1**: left as prose plus a citation of the uniqueness lemma, as in C01. No separate Lean
  target was added. This is for the owner to decide if wanted.

After the fixes, `compile.sh` gives 45 `declaration uses 'sorry'` warnings and no other message.
All README and Lean lines are at most 100 characters, and no line has an odd backtick count.
body.md needed no change: counts, suppliers and depends-on are unchanged.
