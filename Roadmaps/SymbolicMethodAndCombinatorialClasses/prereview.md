# Pre-review: SymbolicMethodAndCombinatorialClasses (independent, bot format)

## Verdict

CHANGES NEEDED

## Summary

`Suggested.lean` compiles at the pins (Mathlib `1b1ccf4`, Tau Ceti `2fd255d`) with
`autoImplicit false`. The only warnings are the 30 `sorry` warnings, one per Lean-named
headline. Every headline was tested at small and degenerate cases (zero ring, `Q = 1`, `n = 0`,
`k = 0`, `k > n`, empty label set, objects of size `0`) and no false statement was found. Every
numerical Check was recomputed. All 31 source locators were read in the PDFs and are correct.

The owner decision of ROADMAP_PLANS §7 is respected in substance. 2.1 is stated over every
nontrivial commutative ring, which contains both the field case and the `ℂ` case of
ClassicalArithmeticCompletion 2.59. The statement is correct. The wording differs from the plan
record; see Q1.

The defects:
- a sign error in a route formula;
- two Summary statements that drop a hypothesis;
- a *Needs:* line that omits the open-PR supplier its route uses and lists tools the route does
  not use;
- a prose target that ExponentialFormulaAndLabelledStructures already states in another form.

## Findings

### F01 (P2) — Wrong sign in the route of 2.3

README 2.3, Route: "the coefficient of `x^{n+d+1}` in `(1 − x)^{d+1} ∑ f(n)xⁿ` is
`(−1)^{d+1} Δ^{d+1} f(n)`". The coefficient is `Δ^{d+1} f(n)`, with no sign:
- `∑_i C(d+1, i)(−1)^i f(n+d+1−i) = ∑_j (−1)^{d+1−j} C(d+1, j) f(n+j) = Δ^{d+1} f(n)`.
- Check with `d = 0`: `(1 − x) ∑ f(n)xⁿ` has `f(n+1) − f(n) = Δf(n)` at `x^{n+1}`. The README's
  formula gives `f(n) − f(n+1)`.
- Computed: `f(n) = n³`, coefficient of `x³` is `19 = f(3) − f(2)`.
- Stanley EC1, Corollary 4.3.1(ii), p. 472, writes the same sum as `Δ^{d+1} f(n)`.

The conclusion of the route still holds, because the vanishing of either expression is the same
condition. But the formula as written is false.

Fix: delete `(−1)^{d+1}`.

### F02 (P2) — The Summary drops hypotheses of 2.1 and 2.3

Two Summary statements are false as written:
- "over every commutative ring, `Q · ∑ f(n)xⁿ` is a polynomial of degree below `deg Q` if and only
  if …". This fails over the zero ring, where every `f` solves the recurrence but no `P` has
  `deg P < deg Q = ⊥`. That is the reason for `[Nontrivial R]` in
  `PowerSeries.exists_mul_mk_eq_iff`, and 2.1 has a Check for it.
- "with numerator `P(1) = d! · lead f`". This holds only when `deg f = d` exactly. Counterexample:
  `f ≡ 1` with `d = 1` gives `(1 − x)² ∑ xⁿ = 1 − x`, so `P(1) = 0 ≠ 1! · 1`.
  `eval_one_eq_factorial_mul_leadingCoeff` takes `d = p.natDegree`.

Fix: write "over every nontrivial commutative ring" and "with `P(1) = d! · lead f` when `f` has
degree exactly `d`". Optionally drop "with no object of size `0`" from the sum and product rules
in the first Summary bullet; `ogf_sum_and_ogf_prod` does not assume it.

### F03 (P2) — The *Needs:* line of 4.4 misses its supplier and lists unused items

The 4.4 Route counts cycles with `k` components as follows: a partition into `k` blocks carries
`(k − 1)!` cyclic orders, and the partitions with `k` blocks have series `A(x)^k/k!`. The second
step is the `k`-block conjunct of `exponential_formula` of ExponentialFormulaAndLabelledStructures
1.1, which is an open-PR supplier. `count_set` of 4.3 counts only all partitions.

The *Needs:* line reads "Tau Ceti `PowerSeries.logOf_mul`; 4.2, 4.3":
- It does not name ExponentialFormulaAndLabelledStructures 1.1.
- It names `logOf_mul` and 4.2, which the route does not use.

The last step is `−logOf(1 − A) = ∑_{k≥1} A^k/k`. That step needs the expansion of Mathlib's
`logOf` (`logOf f = (log A).subst (f − 1)`) with `PowerSeries.coeff_subst'`, or
`PowerSeries.logOf_one_sub_C_mul_X` followed by a substitution `X ↦ A`. It does not need the
logarithm of a product.

The Layer 4 *Dependencies* line ("needs ExponentialFormulaAndLabelledStructures 1.1 and Layer 1
(1.2)") also omits the Tau Ceti logarithm.

Fix:
- Change 4.4 *Needs:* to "ExponentialFormulaAndLabelledStructures 1.1 (the `k`-block form);
  Mathlib `PowerSeries.logOf`, `PowerSeries.coeff_subst'`; 4.3", plus the Tau Ceti lemma actually
  used, if any.
- Bring the Layer 4 Dependencies line, the "From Tau Ceti" contract ("used in 3.3, 4.4") and the
  body.md supplier line ("for 4.1, 4.3 and 4.5") into line.

### F04 (P2) — The derangement series is already owned by the supplier

The prose-target list (Scope; module docstring) includes "the derangement identities
`n! = ∑ C(n, k) D_k` and `(1 − x) D(x) = e^{−x}` (1.3)".

The open supplier ExponentialFormulaAndLabelledStructures 2.3 (`egf_card_perm_cycle_lengths`)
states the series of permutations with restricted cycle lengths and names derangements as a case
in its Summary. Its derangement Check reads "`1, 0, 1, 2, 9, 44, 265`, … from
`exp(−X)/(1 − X)`". The README's own Scope admits this is "the series of 1.3 in another form".

By the ownership rule (the same result in another form counts), the second identity has two
owners.

Fix:
- Keep `n! = ∑ C(n, k) D_k` as the prose target, from PoissonApproximation 4.2.
- Consume the series form from ExponentialFormulaAndLabelledStructures 2.3, with `p(m) ⇔ m ≥ 2`
  and `exp(∑_{m≥2} xᵐ/m) = e^{−x}/(1 − x)`. Name it on the 1.3 *Needs:* line, in "Consumed, not
  restated" and in body.md. Or demote the series to a Check of 1.3.
- In both cases remove it from the prose-target list in README and docstring.

## Small corrections

- **C01.** Scope, ClassicalArithmeticCompletion bullet: "2.26 owns the rationality predicate over
  a field, whose denominator is the reversal" is wrong as written. The 2.26 predicate has an
  arbitrary denominator `Q` with `Q(0) ≠ 0`. The reversal enters only in its coefficient
  characterization (generating polynomial `X^N · reverse(Q)`). Write "2.26 owns the rationality
  predicate over a field (`f · Q = P` with `Q(0) ≠ 0`, no degree bound); the quotient form of 2.1
  is that predicate with `Q(0) = 1` and the bound `deg P < deg Q`". The 2.1 quotient-form route
  ("multiply by the inverse of `Q`") does not use 2.26, so either drop 2.26 from the 2.1
  *Needs:* line or say what it supplies.
- **C02.** 5.3 Route: "Every oriented edge points either towards or away from the centre" does not
  cover the two orientations of a central edge. Those come from case 1 with `s` an endpoint of the
  central edge, where the neighbour towards the centre is the other endpoint
  (Bergeron–Labelle–Leroux, p. 280, 1st case, parenthesis). Add that clause.
- **C03.** 4.5 cites Stanley EC2, Theorem 5.1.4, p. 3. Stanley's normalisation differs:
  - Stanley has `f : P → K` inner, `g : N → K` outer with `g(0) = 1`, and `h(0) = 1`.
  - The README has an outer `f` with arbitrary `f(0)`, an inner `g` with `g(0) = 0`, and
    `h(0) = f(0)`.

  The README's form is a correct generalization. Per the normalisation lesson, say "in Stanley's
  normalisation `g(0) = 1`, with the roles of `f` and `g` exchanged".
- **C04.** Checks per owned definition. Several definitions have fewer than three Checks naming
  them, or only bullets that bundle several facts:
  - `CombinatorialClass.sum` and `CombinatorialClass.prod` (one each);
  - `CombinatorialClass.atom`;
  - `LabelledClass.sum` (one);
  - `LabelledClass.prod` and `LabelledClass.seq` (two each; the first `seq` bullet holds two
    facts);
  - `Polygon.Crosses` (none directly: e.g. `(0,2)` and `(1,3)` cross in the square, while
    `(0,2)` and `(0,3)` share an endpoint and do not);
  - `Polygon.IsDiagonal`;
  - `DyckWord.numPeaks` (one bullet with four facts);
  - the four tree relations (the first 5.1 bullet bundles four count sequences).

  Split the bullets and add one direct Check plus one negative control for each.
- **C05.** 1.4 Checks: the first bullet holds three facts (the `ℤ` failure, `μ` on `ℕ`, and the
  formula). Split it.
- **C06.** 6.3 defines `YoungDiagram.rect` although Mathlib has `YoungDiagram.ofRowLens`. The
  rectangle is `ofRowLens (List.replicate d m) _`. Either say why a separate definition is owned
  (no sortedness side condition), or add the Check `rect d m = ofRowLens (replicate d m) _`. This
  is the defer-to-Mathlib point.
- **C07.** "How to read the build": "Layers 1, 2 and 6 are independent of each other and of
  Layers 3–5" can be read as mutual independence, but Layer 4 uses 1.2. Write "Layers 1, 2 and 6
  use no other layer; Layer 4 uses 1.2".

## Format notes

- **N01.** Six bullets have two spaces after `-`: README lines 237, 467, 789, 858, 861, 990.
- **N02.** Code spans `SET_k`, `CYC_k`, `MSET_k`, `PSET_k` look like Lean names but occur in no
  declaration of `Suggested.lean`. Write them as SET_k etc. without code spans, or as
  `SETₖ`-style notation outside backticks.
- **N03.** The Mathlib contract and the `#check` block list `IncidenceAlgebra.moebius_inversion_top`,
  and the Tau Ceti contract lists `PowerSeries.logOf_eq_mk_iff`. Neither is used by any route or
  *Needs:* line. Drop them or name the route step that uses them.
- **N04.** Nearby owners not named in Scope:
  - MarkovRandomFieldsAndAutoModels 2.1 (on main), whose `canonicalPotential_spec` is Möbius
    inversion on the Boolean lattice inside a route, next to the AssociationSchemes mention for
    binomial inversion;
  - AnalyticCombinatoricsSingularityAnalysis (open PR, prose only), which treats the tree function
    and Catalan asymptotics; the "Asymptotics" item of Beyond describes its content without naming
    it.
- **N05.** `narayana_genFun` takes `{G} (hG : G = …)`. Stating the quadratic for the explicit
  series, or with a `let`-free local definition, reads more directly. This is optional.

## Questions

- **Q1.** ROADMAP_PLANS §7 records: "2.1 keeps the rational-generating-function theorem over every
  field; it contains ClassicalArithmeticCompletion 2.59 as the case `ℂ`". The draft states 2.1
  over every nontrivial commutative ring (`[CommRing R] [Nontrivial R]`, `Q.coeff 0 = 1`). That is
  a strict generalization and still contains the field and `ℂ` cases. It is consistent with the
  decision in substance, and the statement is correct:
  - (i) ⇔ (ii) is a coefficient comparison valid over any ring.
  - `Q.reverse` is monic of degree `natDegree Q` because `Q(0) = 1`.
  - The zero-ring counterexample justifies `Nontrivial`.
  - `Q = 1` gives `f = 0`, `P = 0`.

  Should the plan record be updated to "over every nontrivial commutative ring", or should 2.1 be
  restricted to a field to match it literally? The Scope already says 2.1 "adds only the
  generality of the ring (with `d = 0` allowed)" over 2.59. Upstream may still read the overlap
  with 2.59 (i) ⇔ (ii) as two owners; the Scope paragraph is the answer to that.

## Source issues

None in the draft. All locators were verified (see below). Separately, ClassicalArithmeticCompletion
on main cites Stanley EC1 Theorem 4.1.1 as p. 535–536. The printed pages are 464–465; 535 is the
PDF index (offset 14). This is already listed in ROADMAP_PLANS §7 "To report upstream".

## What was checked

- Compilation of `Suggested.lean` with `scratch_comb/compile.sh` (autoImplicit off): 30 `sorry`
  warnings, no other warnings or errors. A second run with `set_option pp.numericTypes true` on
  `sum_subset_eq_iff`, `sum_choose_eq_iff`, `ogf_cyc`, `exists_mul_mk_eq_iff` and
  `eval_one_eq_factorial_mul_leadingCoeff` showed no ℕ-defaulted binders and no absorbed trailing
  terms. All `#check`ed Mathlib and Tau Ceti names exist at the pins.
- Statements at small cases:
  - 2.1: zero ring, `Q = 1`, `Q = 2 − x`, Fibonacci, Pell, `(1 + x²)/(1 − x − x²)`.
  - 2.3: numerators of `nʳ` (`r ≤ 4`), `3n² − n + 5`, `n(n − 1)/2` and `2ⁿ`.
  - `card_cycle_length_mul` at `n = 0` and `k = 0`.
  - `narayana` at `(0, 0)`, `(n, 0)`, `(0, k)` and `(1, 0)`, with the truncated-subtraction
    control.
  - `LabelledClass.seq` and `LabelledClass.cyc` on the empty label set.
  - Tree classes at `n = 0, 1, 2`.
- Numbers recomputed (`checks.py` and `checks.out` in
  `scratch_comb/work/prereview/SymbolicMethodAndCombinatorialClasses/`):
  - Layer 1: 1.1 (`23` and `−23`).
  - Layer 2: the 2.3 numerators.
  - Layer 3: compositions, partitions, distinct parts, the `MSET₂` counts, binary and ternary
    necklaces, `CYC(one each)`, the `10/3` and `18` controls, `exp(polya)` and `exp(signed)`,
    and the multiset product agreeing with the exponential form through size 8.
  - Layer 4: `U ⋆ U`, `SEQ(U)` (Fubini numbers), `SET(U)` (Bell numbers), `CYC(U)`.
  - Layer 5: rooted trees through `n = 14`, free trees through `n = 14`, arc-rooted and
    edge-rooted trees through `n = 7`, and the dissymmetry sums.
  - Layer 6: avoidance counts for all six patterns of length 3 through `n = 7`, consecutive
    `231` (16), `2413 ⊇ 231`; Narayana numbers against Dyck-word enumeration through `n = 7`;
    the valley distribution; the quadratic vanishing through `x⁹`; the `1 − t` control.
- Locators read in `~/lean-COMB/References/`. Offsets: EC1 +14, FS +14, Aigner +10,
  Catalan +8.
  - Stanley EC1: Theorem 2.1.1 p. 195, (2.8) p. 197, (2.9)–(2.10) p. 198, Example 2.2.1
    pp. 198–199, Propositions 3.7.1 and 3.7.2 pp. 264–265, Example 3.8.4 pp. 267–268 (`μ(r, s) =
    μ(s/r)` on p. 268), Theorem 4.1.1 pp. 464–465 (over `ℂ`, `d ≥ 1`, `α_d ≠ 0`), Example 4.1.3
    p. 466, Corollary 4.3.1 with the `P(1)/d!` remark on p. 472.
  - Stanley EC2: Proposition 5.1.1 pp. 1–2, Theorem 5.1.4 p. 3.
  - Flajolet–Sedgewick: Theorem I.1 p. 27, (73) p. 71, Note I.44 (76) p. 72, Theorem I.3 p. 84,
    Theorem II.1 pp. 103–104, (57) p. 481, Note VII.26 (59) pp. 481–482.
  - Bergeron–Labelle–Leroux §4.1: (3b) p. 278, (5) and both series p. 279, Theorem 1 (7)
    p. 280.
  - Aigner: (12) and the derangement EGF pp. 64–65, Theorem 5.1 p. 184, Theorem 5.3 p. 185.
  - Graham–Knuth–Patashnik: (7.75) p. 366.
  - Kauers–Paule: Theorem 4.3 p. 74.
  - Stanley, *Catalan Numbers*: Theorem 1.5.1 p. 8, item 1 p. 15, item 116 p. 37 with the
    solution on p. 79, item 168 p. 44, A46(a) pp. 124–125, A46(b) (4.16) p. 125.
- Owners:
  - Main at `a529732`, searched by keyword (Otter, dissymmetry, Pólya, unlabelled, Narayana,
    triangulation, pattern avoidance, binomial and Möbius inversion, necklace, derangement,
    Theorem 4.1.1, Corollary 4.3.1, standard Young tableaux).
  - Open PRs #3561, #3906, #3904, #3453, #3472, #3550 and #3547, read through the API.
  - The other lean-COMB drafts.
  - Tau Ceti at `2fd255d`, where no class, tree, necklace, triangulation or pattern results
    exist, and Mathlib at `1b1ccf4`, where there are no peaks, Narayana numbers or necklace
    counts.
- Supplier copies:
  - `egf` and `blockProductSum` are verbatim against #3561 head `6386894`.
  - `LinearRecurrence.ofMonic` matches ClassicalArithmeticCompletion 2.27 (`⟨p.natDegree, fun i ↦
    −p.coeff i⟩`).
  - The section numbers cited for PoissonApproximation 4.2, RungeKuttaOrderTheoryAndBSeries 2.3,
    ClassicalArithmeticCompletion 2.26, 2.27, 2.39 and 2.59, and the nearby-owner sections, exist
    with the stated content.
- Every README link targets a roadmap on main.
- Every Lean-like README code span occurs in `Suggested.lean`, except those in N02.
- Lines ≤ 100 in both files. No status words or PR numbers in the README. `metadata.toml` has only
  `topic`.
- body.md:
  - The counts are exact: 30 headlines, 30 `sorry`, 2 helper lemmas, and 42 owned definitions
    without the 5 instances, plus 3 local copies.
  - Depends-on is #3561 only.
  - The post-pin names `YoungDiagram.rect`, `logOf_prod` and the Lyndon files are absent at
    `2fd255d`.
- Prior-formalization names were checked against lean-COMB `8341dcc`, which is on origin/main.
  The stated differences match: the hypotheses of `card_filter_numPeaks_eq_narayana`, the bare
  `narayana`, and `exists_mul_mk_eq_iff` with no `Q(0)` hypothesis.

## Response to pre-review

- **F01.** Fixed. Verified: the coefficient of `x^{n+d+1}` is `Δ^{d+1} f(n)` with no sign
  (checked for `d = 0, …, 3` in `notes/checks_prereview_fix.py`); `(−1)^{d+1}` deleted.
- **F02.** Fixed. Summary now says "over every nontrivial commutative ring" and "with
  `P(1) = d! · lead f` when `f` has degree exactly `d`" (counterexample `f ≡ 1`, `d = 1`
  recomputed). Also took the optional part: the sum and product rules and `MSET₂` are stated for
  all unlabelled classes, and likewise the labelled sum/product rules and `count_set` for all
  labelled classes; only `SEQ`, `MSET`, `PSET`, `CYC` (and `exp A`, labelled `CYC`) carry the
  hypothesis on size `0`.
- **F03.** Fixed. 4.4 *Needs:* is now ExponentialFormulaAndLabelledStructures 1.1 (`k`-block
  form); Mathlib `PowerSeries.logOf_eq`, `PowerSeries.coeff_log`, `PowerSeries.coeff_subst'`; 4.3
  (all three exist at `1b1ccf4`, `#check`ed). The `CYC_k` corollary names the `k`-block form, and
  a route for `egf_cyc` spells out `−logOf (1 − A) = −(log).subst (−A) = ∑ A^k/k`. Layer 4
  Dependencies, the Mathlib and Tau Ceti contracts (`logOf_mul` etc. now "used in 3.3") and the
  ExponentialFormulaAndLabelledStructures contract ("4.1, 4.3, 4.4, 4.5") and body.md updated.
- **F04.** Fixed by demotion (owner's preference): `(1 − x) · egf D = e^{−x}` is now a Check of
  1.3 that names ExponentialFormulaAndLabelledStructures 2.3 as owner, in prose; 1.3 keeps only
  `n! = ∑ C(n, k) D_k` from PoissonApproximation 4.2 (1.2 dropped from its *Needs:*). Scope
  prose-target list, "Consumed, not restated", module docstring and body.md updated.
- **C01.** Fixed with the suggested wording; 2.26 dropped from the 2.1 *Needs:* (its route does
  not use it); body.md says 2.26 and 2.59 mark the boundary only. Verified against 2.26 on main.
- **C02.** Fixed: clause on the central edge added, verified on BLL p. 280 (1st case,
  parenthesis).
- **C03.** Fixed: normalisation stated (roles of `f`, `g` exchanged, `h(0) = 1` and outer value
  `1` at `0` in Stanley); verified on EC2 p. 3.
- **C04.** Fixed: Checks split one fact per bullet, with direct Checks and negative controls added
  for `atom`, `CombinatorialClass.sum`/`prod`, `LabelledClass.sum`/`prod`/`seq`,
  `Polygon.IsDiagonal`, `Polygon.Crosses`, `DyckWord.numPeaks` and the four tree relations (new
  negative controls `n^{n−2}` and `(n − 1) · freeTrees.count n`). New numbers in
  `notes/checks_prereview_fix.py` / `.out`.
- **C05.** Fixed: split into three bullets.
- **C06.** Fixed: the definition says why it is owned (no sortedness proof) and a Check states
  `rect d m = ofRowLens` of `d` copies of `m`; `YoungDiagram.ofRowLens` `#check`ed.
- **C07.** Fixed with the suggested wording.
- **N01.** Fixed (also two further double-space bullets in the contracts and references).
- **N02.** Fixed: written SETₖ, CYCₖ, MSETₖ, PSETₖ outside code spans (README and docstring).
- **N03.** Fixed: `moebius_inversion_top` and `logOf_eq_mk_iff` removed from contracts, *Needs:*
  and `#check` block.
- **N04.** Fixed. MarkovRandomFieldsAndAutoModels 2.1 (on main) does use subset inversion
  (`Finset.sum_powerset_neg_one_pow_card`) in the route of `canonicalPotential_spec`; named by link
  next to AssociationSchemes. AnalyticCombinatoricsSingularityAnalysis (open PR) named in prose in
  Scope and in the Asymptotics item of Beyond; body.md lists it among nearby owners (#3472), no
  depends-on since no route uses it.
- **N05.** Not changed (optional; the `hG` form compiles and is clear).
- **Q1.** Left for the owner; 2.1 unchanged.

Compile after the fixes: 30 `sorry` warnings, no other warnings or errors.
