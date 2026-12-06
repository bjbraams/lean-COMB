# Notes: hypergeometric terms and creative telescoping

## Scope

ROADMAP_PLANS.md §2 assigns GAPS 6.3, 6.4 and 6.5 (topic `math.CO`).
- GAPS 6.3 (Gosper's theorem) → Layers 1–3. The COMB correction is kept: the rationality of
  `z/t` (3.2) and Gosper's theorem (3.4) assume `t(k) ≠ 0` for infinitely many `k`; the
  negative control `t = 1_{0}`, `z = 1_{k ≥ 1}` is in notes/checks.out.
- GAPS 6.4 (Sister Celine, Zeilberger) → Layers 4–5.
- GAPS 6.5 (WZ pairs) → Layer 6, with the companion identity (7.1.8) and a one-sided form,
  neither of which is in GAPS or in lean-COMB.

The named sums of SpecialFunctionsHypergeometric 4.2 and SpecialFunctionsGeneralizedHypergeometric
4.3–4.5 and 6.4 are Checks only (Vandermonde in 5.5, the boundary form in 6.2).

## Design decisions

- Hypergeometric terms are defined by `p(k) t(k + 1) = q(k) t(k)` for all `k` with `p ≠ 0`
  (PWZ p. 77), not by a rational shift quotient "where defined" (KP p. 92). The eventual form
  is a theorem (1.1). Reciprocals use `0⁻¹ = 0` and need the dichotomy, hence `CharZero`.
- Gosper-summability is a property of `t` up to finitely many values (3.1); this makes the
  decision theorem an iff without exceptional sets. Soundness (3.4) is pointwise, with
  `p(k) c(k) c(k + 1) ≠ 0` at the point, which is weaker than lean-COMB's `c(k) ≠ 0` for all `k`.
- `IsGosperForm p q a b c` writes the ratio as `q/p`, matching `IsHypergeometricTerm`. The
  coprimality and monicity conditions of the Gosper–Petkovšek form are a separate predicate.
- The degree bound is a definition `gosperDegreeBound` (max of `deg c + 1` and the natural root
  of the Case 2 linear equation), and the decision theorem is stated through it. The
  finite-dimensionality is in the README prose (`degreeLT`), not a further Lean statement.
- Bivariate terms are `ℕ → ℤ → K` so that both finite support in `k` and `k → ±∞` make sense.
  Rational identities (5.3) are linked to values by `HasShiftQuotients.exists_telescoping`, a
  statement lean-COMB lacks; the exceptional curve `D = 0` is explicit, and the junk-value
  failure at `k = n, n + 1` for `C(n, k)` is the negative control.
- Compatibility (4.2) needs a density hypothesis on the support of `F`; without it, `F = 0` has
  every pair of shift quotients.
- Sister Celine's bounds are `I = 2α + 1`, `J = deg_k P + 2β(2α + 1)` with forward shifts, from
  the counting argument in lean-COMB; PWZ (4.4.3) uses backward shifts and other bounds. The
  PWZ bounds are listed under "Beyond".
- Characteristic `0`: `IsHypergeometricTerm`, `IsGosperSummable`, `HasShiftQuotients` and
  `IsHypergeometricTerm₂` carry `[CharZero K]`, since in characteristic `ℓ` the polynomial
  `X^ℓ − X` makes them hold for every sequence. Gosper–Petkovšek forms, `gosperOp`, soundness,
  factorial ratios and WZ pairs stay characteristic-free.
- Kernel statements (1.4, 3.5) are stated as `FiniteDimensional ∧ finrank ≤ …`.

## Source corrections

- KP p. 94 is correct: KP impose the recurrence only at `k` with `p(k) ≠ 0`, and then the
  dimension is `s + 1`. This roadmap imposes it at every `k` (PWZ p. 77), which gives `≤ s + 1`,
  with equality when `q` vanishes at the natural roots of `p` (sufficient, not necessary).
- PWZ Lemma 5.3.1: the source's quotient `c(n + 1)/c(n)` presupposes `c ≠ 0`; the cleared Lean
  form states it. Not a source error.
- PWZ Corollary 5.3.1 (uniqueness) needs only `p ≠ 0`; Theorem 5.3.1 (existence) holds over every
  field, though PWZ state it in characteristic `0`.
- PWZ (7.1.4), p. 124: the certificate is printed with a leading minus,
  `R = −k²(3n − 2k + 3)/(2(2n + 1)(n − k + 1)²)`; the check confirms the sign (OCR drops it).
- PWZ (G2) implicitly assumes `∑ₙ G(n, k)` converges; 6.3 states it.

## Ownership evidence

- `git grep -i -E "gosper|zeilberger|telescop|wilf"` over all `*.md` on main and all PR refs of
  TauCetiRoadmap: SpecialFunctionsGeneralizedHypergeometric (WZ pairs and Zeilberger recurrences
  as proof methods for named sums; Scope owns "first-order recurrences in c … (WZ pairs)" for
  Watson and Whipple as auxiliary results), ThousandTheoremsEuclideanGeometry and
  TransferMatrixMethod (one unrelated hit each). No roadmap owns hypergeometric terms, Gosper,
  Zeilberger or WZ theory.
- Pinned Tau Ceti d91980bd: no Gosper, WZ or telescoping material; it has
  `TauCeti.ordinaryHypergeometric_neg_nat_one` and
  `TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer` (Chu–Vandermonde), used in a Check.

## Numerical checks

`notes/checks.py` (sympy) prints to `notes/checks.out`; every Check of the README is there:
solution-space dimensions, bad shifts (with the characteristic-`5` control), PWZ Examples 5.2.1,
5.3.2, 5.4.1, 5.5.1, 5.5.2, KP p. 102, 400 random degree-case tests, the binomial shift
quotients and compatibility, Sister Celine's box for the binomial data, the telescoping relation
for `C(n, k)` with its junk-value failure, Vandermonde and Franel recurrences, PWZ Example 7.1.1
with the companion identity, and the one-sided WZ form.

## For the PR description

- No open PR is a supplier or a dependency.
- Tau Ceti after the pin adds Gauss's summation (GaussSummation.lean) and Pfaff–Saalschütz
  (Saalschutz.lean) but nothing on Gosper, Zeilberger or WZ; the roadmap uses only the pin.

## Open questions

- Should the decision theorem (3.5) carry an explicit finite-dimensional linear system as a
  Lean statement (a `Submodule` membership in `degreeLT`), or is the degree-bounded existence
  enough?
- Zeilberger's algorithm (parametrized Gosper) is under "Beyond"; a later roadmap could own it
  together with Hyper.

## Pre-review round 1

All 15 findings were verified; all are accepted.
- F01: `shiftRatio_ne_zero` takes `(hz : F.base ≠ 0 ∨ t = 0)`, as lean-COMB does; negative
  control `z = 0`, `ρ(0, 1) = 0` added (checks.out).
- F02 (coordinator decision): the KP p. 94 "source error" is withdrawn; 1.4 now says KP impose
  the recurrence off the singularities, cites KP as an adaptation for the bound, and adds the
  example `p = X − 2`, `q = X − 1` showing the condition on `q` is not necessary. Lemma 5.3.1's
  `c ≠ 0` is recast as a requirement of the cleared form.
- F03 (coordinator decision): the Summary, the paragraph after it, 5.3, 5.4, 5.5 and 6.1 now
  separate the rational identity, the value identity off `D = 0` and the hypothesis of 5.5 at
  every `k`; the binomial Check of 5.5 uses the corrected `G(n, k) = C(n, k − 1)`.
- F04 (coordinator decision): characteristic `0` in the four definitions and in Conventions;
  the `𝔽₅` Check reworded.
- F05: `[CharZero K]` dropped from `IsGosperForm.sub_eq`.
- F06: KP definition locator p. 90; references pp. 90–94.
- F07: `hq` dropped from `exists_isGosperPetkovsekForm` (`q = 0` has the form `(0, 1, 1)`).
- F08: negative control `t = 1_{0}` for Gosper's theorem; soundness control moved to `k = 4`.
- F09: Case 1 concludes `c ≠ 0` as well.
- F10: the linear-system rephrasing moved to prose outside the bullet; the bound described as a
  coarsening of Step 3.1.
- F11: Checks added for 3.1, 4.1, 4.2, 4.3, 5.1 and 6.1, each with a negative control.
- F12: Prior formalization says lean-COMB's annihilator has existential `I`, `J`.
- F13: 3.4 *Needs:* 1.2, 1.3, 3.1–3.3.
- F14: the Summary's Gosper bullet and 6.1 carry their exceptions.
- F15: SpecialFunctionsGeneralizedHypergeometric is described as a border that could consume
  6.2 and 5.4.
