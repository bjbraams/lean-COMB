# Notes: StirlingLahAndBellNumbers

Working notes for the draft; not part of the roadmap. Pins: Mathlib fc4f59e5, Tau Ceti d91980bd
(checkouts under `.lake/packages`). Post-pin Tau Ceti: `~/TauCeti` origin/main 221e0a93.

## GAPS entries and README targets

- 7.1 (first kind): 3.1 `card_numCycles_eq_stirlingFirst` with `Equiv.Perm.numCycles`. The
  second-kind count (set partitions by blocks) is ExponentialFormulaAndLabelledStructures (EF,
  #3561) 2.1; consumed in prose (3.2, 5.1).
- 7.2: 1.2 `coeff_ascPochhammer`, `coeff_descPochhammer` (expansions as prose corollaries); 1.3
  `X_pow_eq_sum_stirlingSecond_mul_ascPochhammer`. The falling-factorial expansion of powers is
  Tau Ceti at the pin, not restated.
- 7.3: 1.4 both orthogonality relations, coordinates, inversion; matrix form prose.
- 7.4: 3.2 `card_surjective`; the explicit formula is prose (Tau Ceti
  `fwdDiff_iter_pow_apply_zero` + Mathlib `fwdDiff_iter_eq_sum_shift`).
- 7.5 (first kind, bivariate, ordinary): 4.1 `egf_sum_mul_pow_eq_exp`, 4.2 `egf_stirlingFirst`,
  4.3 `mk_stirlingSecond_mul_prod`; first-kind and Lah bivariate forms prose (4.1 applied).
  Second-kind column egf (EF 2.2) and bivariate egf (EF 1.1 with weights `(0, y, y, …)` + 2.1) are
  EF's, consumed.
- 7.9 (rest): 4.5 `factorial_mul_stirlingSecond_eq_sum_eulerianNumber`; the series `∑ mᵈ Xᵐ` is a
  prose corollary of CAC 2.39(d). Eulerian numbers and Worpitzky are CAC 2.18, 2.39 (on main).
- 8.1 (Dobiński): 5.1 `bell_eq_sum_stirlingSecond` (needed for Dobiński; EF does not state it),
  5.2 `hasSum_pow_mul_pow_div_factorial`. Set-partition count and egf of Bell are EF 2.1/2.2.
- 8.7: 5.3 `bell_add_prime_pow_modEq` (generalized to `pᵐ`, Comtet Ex. V.11; Touchard is `m = 1`).
- 9.1 (rest): 6.1 `Nat.lah` + API + bridge `Complex.lah_eq_natCast`; 6.2
  `Finpartition.WithBlockOrders`, `card_withBlockOrders_eq_lah`. The closed form over `ℂ` is SFG
  4.3's definition; division form prose here.
- 9.2 (rest): 6.3 `sum_neg_one_pow_mul_lah_mul_lah`, `lah_eq_sum_stirlingFirst_mul_stirlingSecond`.
  The Lah expansions over `ℂ` are SFG 4.3; over every commutative ring prose via the bridge.
- Extra, within GAPS 7.6/7.7/7.8 neighbourhood but owned here per survey-B: 2.1 binomial
  recurrences, 2.2 special values, 2.3 power sums (prose), 4.4 symmetric-function forms,
  6.4 Lah egf.
  7.8 (duality) is in Beyond.

## Decisions

- Signed numbers `(-1)^(n-k) * Nat.stirlingFirst n k` in `ℤ` (ROADMAP_PLANS §4). lean-COMB used
  `(-1)^(n+k)`; same values, but `n - k` is the source convention and simplifies the recurrence.
- `Nat.lah` by recurrence (as in post-pin Tau Ceti's `Nat.lah`, same API names: `lah_zero`,
  `lah_zero_succ`, `lah_succ_zero`, `lah_succ_succ`, `lah_succ_left`, `lah_eq_zero_of_lt`,
  `lah_self`, `lah_one_right`, `lah_succ_self_left`). The closed form is stated multiplicatively
  (`Nat.lah_mul_factorial`, the post-pin name is `lah_succ_succ_mul_factorial`).
- `Equiv.Perm.numCycles` counts fixed points (parts of `Equiv.Perm.partition`), so that
  `[n k]` is the count without correction; `cycleType` would give a wrong count (negative
  control in 3.1).
- `Finpartition.WithBlockOrders s` is a Σ-type over `Finpartition s`; the count is `Nat.card` of
  the subtype with `k` parts (lean-COMB used a Σ over a subtype of partitions; same content).
- 4.1 needs no vanishing hypothesis on `a`: the column hypothesis forces `a(n, k) = 0` for `k > n`.
- The first-kind bivariate egf (earlier planned as `egf_sum_stirlingFirst_mul_pow`) was demoted to
  prose: it is 4.1 applied to 4.2 (lessons: composition of two lemmas gets no Lean name).
  `X_pow_eq_sum_stirlingSecond_mul_ascPochhammer` keeps its Lean name: it needs a transport from
  `R[X]`-valued Pochhammer polynomials back to `R` besides the two lemmas; downstream (finite
  operator calculus) uses it.
- Dobiński is stated for every real `r` (Touchard polynomials, Mansour–Schork 3.29(4)); the route
  avoids Tau Ceti's Poisson lemma, which is for `r : ℝ≥0` only.
- Touchard is generalized to prime powers (Comtet Ex. V.11, checked on the page image:
  `ϖ(p^v + h) ≡ v ϖ(h) + ϖ(h + 1)`), since the route gives it at no extra cost.
- Local copies: EF 1.1 `egf` (verbatim from refs/pr/3561), SFG 4.3 `Complex.lah` (verbatim from
  main), CAC 2.18 `descentCount` and `eulerianNumber` (CAC has no Lean names for these; written
  from its prose, which counts `i : Fin n` with `i + 1 < n` and `σ(i+1) < σ(i)`).

## Ownership evidence

- Mathlib at the pin: `Nat.stirlingFirst`/`stirlingSecond`/`bell` by recurrence; no signed
  numbers, no Lah numbers, no Stirling counting theorem, no generating function of Stirling
  numbers, no Bell congruence (grep `stirling`, `bell`, `lah` in Mathlib).
- Tau Ceti at the pin: `pow_eq_sum_stirlingSecond_mul_descPochhammer_eval`,
  `fwdDiff_iter_pow_apply_zero`, Poisson factorial moments, `mk_aeval_hsymm_eq_prod_mk_pow`,
  formal `logOf`; nothing on signed Stirling, Lah, cycles counts, Dobiński or Touchard.
- Roadmaps: EF (#3561) owns 2.1 (`card_finpartition_filter_card_parts`) and 2.2
  (`egf_stirlingSecond_and_bell`) and 2.3 (permutations by cycle lengths, an egf statement, not
  the count by number of cycles); SFG 4.3 owns `Complex.lah` and the Lah expansions over `ℂ`; CAC
  2.18/2.39 own Eulerian numbers and Worpitzky. No other roadmap on main or open PR (per
  ROADMAP_PLANS §2 and survey-B) states signed Stirling numbers, `Nat.lah`, Dobiński or Touchard.

## Numerical checks

`notes/checks.py` (sympy, mpmath at 60 digits, brute force over permutations, maps and set
partitions) recomputes every number in the README Checks; output in `notes/checks.out`. All
positive checks print `True`; the one `False` line is the `d = 0` negative control of 4.5, as
intended. Negative controls verified to fail: `(-1)^k` sign (−2 vs 2); unsigned orthogonality
(6); `cycleType` count `(1, 5, 0, 0)`; `0⁰ = 0` (explicit formula 0 vs 1; Dobiński `e − 1`);
`log(1+X)` with unsigned numbers (−1/2 vs 1/2); `d = 0`; `m > n` (0 vs 1); "pv + h" reading
(ϖ₆ ≡ 2 vs 0 mod 3); modulus 4 (3 vs 2); unordered blocks (3) and ordered blocks (12) vs 6;
unsigned Lah product (4); `S·c` (250 vs 240).

Locators were checked against the PDFs in `References/` (printed pages; PDF offsets: GKP +13 in
Ch. 6, +12 in Ch. 7; Stanley +14; Comtet +10; Charalambides +17; Aigner +10).

## For the PR description

- Depends on: #3561 (ExponentialFormulaAndLabelledStructures: 1.1 `egf` copied verbatim; 2.1 and
  2.2 consumed in prose corollaries). Consumes ClassicalArithmeticCompletion 2.18, 2.39 and
  SpecialFunctionsGamma 4.3 on main.
- Counts: 6 layers; 49 Lean-named theorems (49 `sorry`); 4 owned definitions
  (`signedStirlingFirst`, `Equiv.Perm.numCycles`, `Nat.lah`, `Finpartition.WithBlockOrders`);
  4 local copies (`egf`, `Complex.lah`, `descentCount`, `eulerianNumber`).
- Related Tau Ceti work after the pin (origin/main 221e0a93):
  `TauCeti/Combinatorics/Enumerative/Lah.lean` defines `Nat.lah` by the same recurrence with
  `lah_zero`, `lah_zero_succ`, `lah_succ_zero`, `lah_succ_succ`, `lah_succ_left`,
  `lah_succ_right`, `lah_eq_zero_of_lt`, `lah_self`, `lah_one_right`, `lah_succ_self_left`,
  `lah_succ_succ_mul_factorial`, `cast_lah_eq_choose_mul_factorial_div`;
  `TauCeti/RingTheory/Polynomial/Pochhammer.lean` adds `ascPochhammer_eq_sum_lah`,
  `ascPochhammer_eval_eq_sum_lah`, `descPochhammer_eq_sum_lah`, `descPochhammer_eval_eq_sum_lah`;
  `TauCeti/Combinatorics/Enumerative/Eulerian.lean` defines `descentCount` (recursively) and
  `eulerianNumber` and proves Worpitzky. These cover 6.1 and the prose Lah expansions of 6.3.
- Prior formalization: lean-COMB 8341dcc (`COMB/Stirling/*`, `COMB/Bell/Basic.lean`,
  `COMB/Lah/*`), sorry-free; atlas-lean f99a5a5dc `Finpartition.card_eq_bell`.

## Open questions

- SYNOPSIS 8.7's extension transcribes Comtet Ex. V.11 as `ϖ(pv + h)`; the page reads
  `ϖ(p^v + h) ≡ vϖ(h) + ϖ(h + 1)`, and the `pv` reading fails (ϖ₆ ≡ 2, not 0, mod 3). The owner
  may want to correct SYNOPSIS/GAPS.
- ClassicalArithmeticCompletion 2.39 cites Stanley Prop. 1.4.4 at "p. 40"; the printed page is
  33 (EC1, 2nd ed.). Worth a note to that roadmap's owner.
- Should 6.1's API be trimmed to what post-pin Tau Ceti already has, once the pin moves (6.1 would
  then be consumed and the bridge `Complex.lah_eq_natCast` remain)?
- `X_pow_eq_sum_stirlingSecond_mul_ascPochhammer` sits on the line of the "two lemmas composed"
  rule; a reviewer may ask for it to be prose.

## Pre-review round 1

All 13 findings were checked against the sources and accepted; none rejected. No Lean name was
renamed; `one_sub_X_pow_mul_mk_pow` was removed (now a prose corollary), so downstream drafts must
not cite it.
- F01: the `mᵈ` series is a prose corollary of CAC 2.39(d) (coefficient comparison against
  `PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one`; the symmetry is no longer used for it).
- F02: second-kind bivariate egf and Bell egf listed as EF's (1.1 with 2.1; 2.2), not owned.
- F03: checked refs/pr/3561: `egf_stirlingSecond_and_bell` is over `ℚ`; contract corrected, and
  the generalization to a `ℚ`-algebra noted via EF 1.1's first conjunct (any `ℚ`-algebra) and 2.1.
- F04: Layer 4 docstring numbers corrected. F05: EF 2.3 named in Scope. F06: Downstream consumers
  by content. F07: status phrase removed; EF's `egf` no longer appears as a code span in the README.
- F08: unused `#check`s and contract entries removed. F09: *Needs:* lines extended.
- F10: route of 4.4 now transports from `ℤ` to semirings (both sides are casts of naturals).
- F11: 6.3 route corrected (composition gives the second relation; the first by
  `mul_eq_one_comm`). F12: Prior formalization corrected against lean-COMB 8341dcc (no first-kind
  binomial recurrence, no `k = 2` values, ordinary gf of the second kind only). F13: locators
  aligned between README and docstrings.

## Retarget to the submission pins (2026-12-06)

- Pins: Mathlib 1b1ccf4, Tau Ceti 2fd255d. Namespace `TauCetiRoadmap.StirlingLahAndBellNumbers`.
- Not at the pin: `TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval`,
  `TauCeti.fwdDiff_iter_pow_apply_zero`. Now owned: 1.3 `X_pow_eq_sum_stirlingSecond_mul_descPochhammer`
  (route by evaluation over ℤ at naturals + `Polynomial.eq_of_infinite_eval_eq` + map); the
  evaluated form is a prose corollary used in routes. Explicit formula (3.2) rerouted through
  Mathlib `fwdDiff_iter_choose_zero`, `fwdDiff_iter_eq_sum_shift`, `Finset.sum_comm`.
- Locators: GKP (6.10) p. 262 and Stanley (1.94d) p. 74 added; Comtet [4a] is in §5.4 before
  Theorem 5.4A (Theorem A is [4b]–[4d]), corrected.
- #3561 checked at head 6386894: 1.1 `egf` verbatim, 2.1, 2.2 (over ℚ), 2.3 as cited.
- 50 Lean-named theorems, 50 `sorry`; compiles with only sorry warnings.
